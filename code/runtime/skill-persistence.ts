/**
 * Storage- and Database-Agnostic Verified Skill Store Persistence for Link Theory
 *
 * Wraps Link's pure-integer FIPS-180-4 SHA-256 `ContentAddressedSkillStore` behind a
 * minimal, fail-closed persistence contract (`SkillStorePersistence<Action>`) with:
 * 1. `createMemorySkillStore`: pure in-memory verified persistence for tests, sandboxes,
 *    and custom database/KV adapters.
 * 2. `loadSkillStoreFromFile` & `saveSkillStoreToFile`: atomic UTF-8 file persistence
 *    using symlink-safe sibling staging (`${resolvedPath}.staging` opened with
 *    `O_NOFOLLOW`, `fsyncSync`, and `renameSync`) with zero file deletion calls and
 *    pre-write dual-path SHA-256 envelope verification.
 * 3. `createFileBackedSkillStore`: `SkillStorePersistence<Action>` adapter with read-only
 *    non-throwing `inspect()` diagnostics.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls,
 * zero external npm packages, zero file deletion calls.
 */

import {
  closeSync,
  constants,
  fsyncSync,
  lstatSync,
  mkdirSync,
  openSync,
  readFileSync,
  renameSync,
  writeSync,
} from 'node:fs'
import { dirname, resolve } from 'node:path'
import {
  type ContentAddressedSkillStore,
  type SerializedSkillStoreEnvelope,
  loadVerifiedSkillStore,
  serializeVerifiedSkillStore,
} from '../base/untrusted-proposer-firewall'

/* ============================================================================
 * 1. Persistence Contract & Result Types
 * ========================================================================== */

const MAXIMUM_SKILL_STORE_FILE_BYTES = 16 * 1024 * 1024

export type SkillStorePersistenceLoadFailureReason =
  | 'invalid_json'
  | 'invalid_schema'
  | 'digest_mismatch'
  | 'io_error'

export type SkillStorePersistenceLoadResult<Action> =
  | {
      readonly ok: true
      readonly existed: true
      readonly store: ContentAddressedSkillStore<string, Action>
      readonly contentSha256: string
      readonly byteLength: bigint
    }
  | {
      readonly ok: true
      readonly existed: false
      readonly store: undefined
    }
  | {
      readonly ok: false
      readonly reason: SkillStorePersistenceLoadFailureReason
      readonly detail: string
    }

export type SkillStorePersistenceSaveFailureReason = 'invalid_envelope' | 'io_error'

export type SkillStorePersistenceSaveResult =
  | {
      readonly ok: true
      readonly contentSha256: string
      readonly byteLength: bigint
    }
  | {
      readonly ok: false
      readonly reason: SkillStorePersistenceSaveFailureReason
      readonly detail: string
    }

export interface SkillStorePersistence<Action> {
  load(): Promise<SkillStorePersistenceLoadResult<Action>>
  save(
    envelope: SerializedSkillStoreEnvelope<string, Action>,
  ): Promise<SkillStorePersistenceSaveResult>
}

export interface MemorySkillStore<Action> extends SkillStorePersistence<Action> {
  snapshotJson(): string | undefined
  writeRawJson(rawJson: string): void
}

export interface FileBackedSkillStoreInspection {
  readonly filePath: string
  readonly stagingPath: string
  readonly exists: boolean
  readonly byteLength: bigint
  readonly valid: boolean
  readonly contentSha256?: string
  readonly skillCount?: number
  readonly predicateCount?: number
  readonly failureReason?: SkillStorePersistenceLoadFailureReason
  readonly failureDetail?: string
}

export interface FileBackedSkillStore<Action> extends SkillStorePersistence<Action> {
  readonly filePath: string
  inspect(): FileBackedSkillStoreInspection
}

/* ============================================================================
 * 2. Envelope & Path Verification Helpers
 * ========================================================================== */

type VerifiedEnvelopeCheck =
  | {
      readonly ok: true
      readonly canonicalJson: string
      readonly contentSha256: string
      readonly byteLength: bigint
    }
  | {
      readonly ok: false
      readonly detail: string
    }

function isPlainRecord(value: unknown): value is Record<string, unknown> {
  if (typeof value !== 'object' || value === null || Array.isArray(value)) {
    return false
  }
  const prototype = Object.getPrototypeOf(value)
  if (prototype !== Object.prototype && prototype !== null) {
    return false
  }
  if (
    Object.prototype.hasOwnProperty.call(value, '__proto__') ||
    Object.prototype.hasOwnProperty.call(value, 'constructor') ||
    Object.prototype.hasOwnProperty.call(value, 'prototype')
  ) {
    return false
  }
  return true
}

function validateFilePath(filePath: unknown): string | undefined {
  if (typeof filePath !== 'string' || filePath.trim().length === 0) {
    return 'filePath must be a non-empty string'
  }
  if (filePath.includes('\0')) {
    return 'filePath must not contain NUL characters'
  }
  return undefined
}

function isErrorWithCode(error: unknown, expectedCode: string): boolean {
  return (
    typeof error === 'object' &&
    error !== null &&
    'code' in error &&
    (error as { readonly code?: unknown }).code === expectedCode
  )
}

function verifyEnvelopeForPersistence<Action>(
  envelope: SerializedSkillStoreEnvelope<string, Action>,
): VerifiedEnvelopeCheck {
  if (
    !isPlainRecord(envelope) ||
    typeof envelope.json !== 'string' ||
    typeof envelope.contentSha256 !== 'string' ||
    !isPlainRecord(envelope.store)
  ) {
    return {
      ok: false,
      detail: 'Envelope must be a plain object with string json, string contentSha256, and store',
    }
  }

  const storeKeys = Object.keys(envelope.store)
  const expectedStoreKeys: readonly string[] = [
    'schemaVersion',
    'skills',
    'predicates',
    'telemetry',
    'contentSha256',
  ]
  if (
    storeKeys.length !== expectedStoreKeys.length ||
    !expectedStoreKeys.every((key) => Object.prototype.hasOwnProperty.call(envelope.store, key))
  ) {
    return {
      ok: false,
      detail: 'envelope.store must contain exact keys schemaVersion, skills, predicates, telemetry, contentSha256',
    }
  }

  if (envelope.store.schemaVersion !== 1) {
    return {
      ok: false,
      detail: `Unsupported envelope.store.schemaVersion: ${String(envelope.store.schemaVersion)}`,
    }
  }

  const loaded = loadVerifiedSkillStore<string, Action>(envelope.json)
  if (!loaded.ok) {
    return {
      ok: false,
      detail: `Envelope failed verification (${loaded.reason}): ${loaded.detail}`,
    }
  }

  if (
    loaded.store.contentSha256 !== envelope.contentSha256 ||
    envelope.store.contentSha256 !== envelope.contentSha256
  ) {
    return {
      ok: false,
      detail: `Envelope contentSha256 mismatch: envelope=${envelope.contentSha256}, verified=${loaded.store.contentSha256}`,
    }
  }

  let canonicalFromJson: SerializedSkillStoreEnvelope<string, Action>
  try {
    canonicalFromJson = serializeVerifiedSkillStore<string, Action>({
      skills: loaded.store.skills,
      predicates: loaded.store.predicates,
      telemetry: loaded.store.telemetry,
    })
  } catch (error) {
    return {
      ok: false,
      detail: `Envelope JSON re-serialization failed: ${String(error)}`,
    }
  }

  let canonicalFromStore: SerializedSkillStoreEnvelope<string, Action>
  try {
    canonicalFromStore = serializeVerifiedSkillStore<string, Action>({
      skills: envelope.store.skills as ContentAddressedSkillStore<string, Action>['skills'],
      predicates: envelope.store.predicates as ContentAddressedSkillStore<string, Action>['predicates'],
      telemetry: envelope.store.telemetry as ContentAddressedSkillStore<string, Action>['telemetry'],
    })
  } catch (error) {
    return {
      ok: false,
      detail: `Envelope store re-serialization failed: ${String(error)}`,
    }
  }

  if (
    canonicalFromJson.contentSha256 !== envelope.contentSha256 ||
    canonicalFromStore.contentSha256 !== envelope.contentSha256 ||
    canonicalFromStore.json !== canonicalFromJson.json
  ) {
    return {
      ok: false,
      detail: `Envelope store and JSON payload mismatch: expected=${envelope.contentSha256}, jsonDigest=${canonicalFromJson.contentSha256}, storeDigest=${canonicalFromStore.contentSha256}`,
    }
  }

  const byteLength = BigInt(Buffer.byteLength(canonicalFromJson.json, 'utf8'))
  return {
    ok: true,
    canonicalJson: canonicalFromJson.json,
    contentSha256: canonicalFromJson.contentSha256,
    byteLength,
  }
}

function decodeVerifiedRawJson<Action>(rawJson: string): SkillStorePersistenceLoadResult<Action> {
  const byteLength = BigInt(Buffer.byteLength(rawJson, 'utf8'))
  const loaded = loadVerifiedSkillStore<string, Action>(rawJson)
  if (!loaded.ok) {
    return {
      ok: false,
      reason: loaded.reason,
      detail: loaded.detail,
    }
  }
  return {
    ok: true,
    existed: true,
    store: loaded.store,
    contentSha256: loaded.store.contentSha256,
    byteLength,
  }
}

/* ============================================================================
 * 3. Pure In-Memory Verified Skill Store Persistence
 * ========================================================================== */

/**
 * Create a pure in-memory `SkillStorePersistence<Action>` that validates every `load()`
 * via `loadVerifiedSkillStore` and every `save()` via `loadVerifiedSkillStore` +
 * `serializeVerifiedSkillStore` with exact SHA-256 digest matching.
 */
export function createMemorySkillStore<Action>(
  initialJson?: string,
): MemorySkillStore<Action> {
  if (initialJson !== undefined && typeof initialJson !== 'string') {
    throw new RangeError('initialJson must be a string when provided')
  }

  let currentRawJson: string | undefined = initialJson

  return {
    async load(): Promise<SkillStorePersistenceLoadResult<Action>> {
      if (currentRawJson === undefined) {
        return {
          ok: true,
          existed: false,
          store: undefined,
        }
      }
      return decodeVerifiedRawJson<Action>(currentRawJson)
    },

    async save(
      envelope: SerializedSkillStoreEnvelope<string, Action>,
    ): Promise<SkillStorePersistenceSaveResult> {
      const verified = verifyEnvelopeForPersistence<Action>(envelope)
      if (!verified.ok) {
        return {
          ok: false,
          reason: 'invalid_envelope',
          detail: verified.detail,
        }
      }
      currentRawJson = verified.canonicalJson
      return {
        ok: true,
        contentSha256: verified.contentSha256,
        byteLength: verified.byteLength,
      }
    },

    snapshotJson(): string | undefined {
      return currentRawJson
    },

    writeRawJson(rawJson: string): void {
      if (typeof rawJson !== 'string') {
        throw new RangeError('rawJson must be a string')
      }
      currentRawJson = rawJson
    },
  }
}

/* ============================================================================
 * 4. Atomic File-Backed Verified Skill Store Persistence
 * ========================================================================== */

/**
 * Load and cryptographically verify a persisted `ContentAddressedSkillStore<string, Action>`
 * from `filePath`. Rejects NUL bytes, symbolic links, directories, oversized files (> 16 MiB),
 * single-byte tampers, schema errors, and I/O failures.
 */
export function loadSkillStoreFromFile<Action>(
  filePath: string,
): SkillStorePersistenceLoadResult<Action> {
  const pathError = validateFilePath(filePath)
  if (pathError !== undefined) {
    return {
      ok: false,
      reason: 'io_error',
      detail: pathError,
    }
  }

  const resolvedPath = resolve(filePath)
  try {
    let fileStatus
    try {
      fileStatus = lstatSync(resolvedPath)
    } catch (error) {
      if (isErrorWithCode(error, 'ENOENT')) {
        return {
          ok: true,
          existed: false,
          store: undefined,
        }
      }
      throw error
    }

    if (fileStatus.isSymbolicLink()) {
      return {
        ok: false,
        reason: 'io_error',
        detail: `Refusing to load symbolic link: ${resolvedPath}`,
      }
    }
    if (!fileStatus.isFile()) {
      return {
        ok: false,
        reason: 'io_error',
        detail: `Target path is not a regular file: ${resolvedPath}`,
      }
    }
    if (fileStatus.size > MAXIMUM_SKILL_STORE_FILE_BYTES) {
      return {
        ok: false,
        reason: 'io_error',
        detail: `Skill store file size (${fileStatus.size} bytes) exceeds maximum limit (${MAXIMUM_SKILL_STORE_FILE_BYTES} bytes)`,
      }
    }

    const rawJson = readFileSync(resolvedPath, 'utf8')
    return decodeVerifiedRawJson<Action>(rawJson)
  } catch (error) {
    return {
      ok: false,
      reason: 'io_error',
      detail: `Failed to read skill store file '${resolvedPath}': ${String(error)}`,
    }
  }
}

/**
 * Verify envelope integrity and atomically persist a `SerializedSkillStoreEnvelope` to
 * `filePath` via symlink-safe sibling staging (`${resolvedPath}.staging` opened with
 * `O_NOFOLLOW` + `fsyncSync`) and atomic `renameSync`. Refuses to write corrupt or
 * mismatched envelopes, refuses symlink/directory targets, and never invokes file deletion APIs.
 */
export function saveSkillStoreToFile<Action>(
  filePath: string,
  envelope: SerializedSkillStoreEnvelope<string, Action>,
): SkillStorePersistenceSaveResult {
  const pathError = validateFilePath(filePath)
  if (pathError !== undefined) {
    return {
      ok: false,
      reason: 'io_error',
      detail: pathError,
    }
  }

  const verified = verifyEnvelopeForPersistence<Action>(envelope)
  if (!verified.ok) {
    return {
      ok: false,
      reason: 'invalid_envelope',
      detail: verified.detail,
    }
  }

  const resolvedPath = resolve(filePath)
  const parentDirectory = dirname(resolvedPath)
  if (resolvedPath === parentDirectory) {
    return {
      ok: false,
      reason: 'io_error',
      detail: `Refusing to persist skill store to filesystem root directory: ${resolvedPath}`,
    }
  }
  const stagingPath = `${resolvedPath}.staging`

  try {
    try {
      const targetStatus = lstatSync(resolvedPath)
      if (targetStatus.isSymbolicLink() || targetStatus.isDirectory() || !targetStatus.isFile()) {
        return {
          ok: false,
          reason: 'io_error',
          detail: `Target path must be a regular file (not a directory or symbolic link): ${resolvedPath}`,
        }
      }
    } catch (error) {
      if (!isErrorWithCode(error, 'ENOENT')) {
        throw error
      }
    }

    try {
      const stagingStatus = lstatSync(stagingPath)
      if (
        stagingStatus.isSymbolicLink() ||
        stagingStatus.isDirectory() ||
        !stagingStatus.isFile()
      ) {
        return {
          ok: false,
          reason: 'io_error',
          detail: `Staging path must not be a directory or symbolic link: ${stagingPath}`,
        }
      }
    } catch (error) {
      if (!isErrorWithCode(error, 'ENOENT')) {
        throw error
      }
    }

    mkdirSync(parentDirectory, { recursive: true })

    const noFollowFlag = typeof constants.O_NOFOLLOW === 'number' ? constants.O_NOFOLLOW : 0
    const openFlags = constants.O_WRONLY | constants.O_CREAT | constants.O_TRUNC | noFollowFlag
    const fileDescriptor = openSync(stagingPath, openFlags, 0o600)
    try {
      const payloadBuffer = Buffer.from(verified.canonicalJson, 'utf8')
      let bytesWritten = 0
      while (bytesWritten < payloadBuffer.length) {
        const writtenThisCall = writeSync(
          fileDescriptor,
          payloadBuffer,
          bytesWritten,
          payloadBuffer.length - bytesWritten,
        )
        if (writtenThisCall <= 0) {
          throw new Error('Zero bytes written while persisting staging skill store file')
        }
        bytesWritten += writtenThisCall
      }
      fsyncSync(fileDescriptor)
    } finally {
      closeSync(fileDescriptor)
    }

    renameSync(stagingPath, resolvedPath)
    return {
      ok: true,
      contentSha256: verified.contentSha256,
      byteLength: verified.byteLength,
    }
  } catch (error) {
    return {
      ok: false,
      reason: 'io_error',
      detail: `Failed to persist skill store file '${resolvedPath}': ${String(error)}`,
    }
  }
}

/**
 * Create a file-backed `SkillStorePersistence<Action>` wrapping atomic
 * `loadSkillStoreFromFile` and `saveSkillStoreToFile`, plus non-throwing read-only `inspect()`.
 */
export function createFileBackedSkillStore<Action>(
  filePath: string,
): FileBackedSkillStore<Action> {
  const pathError = validateFilePath(filePath)
  if (pathError !== undefined) {
    throw new RangeError(`createFileBackedSkillStore: ${pathError}`)
  }
  const resolvedPath = resolve(filePath)
  const stagingPath = `${resolvedPath}.staging`

  return {
    filePath: resolvedPath,

    async load(): Promise<SkillStorePersistenceLoadResult<Action>> {
      return loadSkillStoreFromFile<Action>(resolvedPath)
    },

    async save(
      envelope: SerializedSkillStoreEnvelope<string, Action>,
    ): Promise<SkillStorePersistenceSaveResult> {
      return saveSkillStoreToFile<Action>(resolvedPath, envelope)
    },

    inspect(): FileBackedSkillStoreInspection {
      try {
        let fileStatus
        try {
          fileStatus = lstatSync(resolvedPath)
        } catch (error) {
          if (isErrorWithCode(error, 'ENOENT')) {
            return {
              filePath: resolvedPath,
              stagingPath,
              exists: false,
              byteLength: 0n,
              valid: false,
            }
          }
          return {
            filePath: resolvedPath,
            stagingPath,
            exists: false,
            byteLength: 0n,
            valid: false,
            failureReason: 'io_error',
            failureDetail: `Failed to inspect skill store file '${resolvedPath}': ${String(error)}`,
          }
        }

        const loaded = loadSkillStoreFromFile<Action>(resolvedPath)
        if (!loaded.ok) {
          const byteLength = fileStatus.isFile() ? BigInt(fileStatus.size) : 0n
          return {
            filePath: resolvedPath,
            stagingPath,
            exists: true,
            byteLength,
            valid: false,
            failureReason: loaded.reason,
            failureDetail: loaded.detail,
          }
        }

        if (!loaded.existed) {
          return {
            filePath: resolvedPath,
            stagingPath,
            exists: false,
            byteLength: 0n,
            valid: false,
          }
        }

        return {
          filePath: resolvedPath,
          stagingPath,
          exists: true,
          byteLength: loaded.byteLength,
          valid: true,
          contentSha256: loaded.contentSha256,
          skillCount: loaded.store.skills.length,
          predicateCount: loaded.store.predicates.length,
        }
      } catch (error) {
        return {
          filePath: resolvedPath,
          stagingPath,
          exists: false,
          byteLength: 0n,
          valid: false,
          failureReason: 'io_error',
          failureDetail: `Unexpected error inspecting skill store file '${resolvedPath}': ${String(error)}`,
        }
      }
    },
  }
}
