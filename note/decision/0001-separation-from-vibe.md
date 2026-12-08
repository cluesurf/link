# Separation of Link from Vibe Theory

Date: 2026-12-07
Status: Accepted

## Context

Problem-solving intelligence can be studied as a purely mathematical theory of state differences, admissible transformations, memory retrieval, abstraction refinement, and bounded-resource search. Conflating general intelligence with a specific physical spacetime model or with experiential metaphysics obscures which theorems hold for any computational agent and which claims depend on physical postulates.

## Decision

Link (`@cluesurf/link`) is maintained as a standalone research package dedicated strictly to a general formal model of intelligence defined as problem-solving capability.

- Link makes no assumptions about underlying physical lattices, hyperbolic honeycombs, quantum cellular automata, or subjective experience.
- Vibe Theory remains dedicated to experiential reality and its physical evolution.
- Inside Link, Problem-Solving Intelligence, Mathematical Utility, and Experiential Valence are treated as formally orthogonal axes, backed by an explicit eight-state independence witness in Lean 4 (`Link.orthogonal_triad_independence`).
- Any bridge mapping Link's abstract operators onto a particular physical or hardware substrate belongs in an external study rather than inside `code/base/` or `code/proof/`.

## Consequences

- Every theorem in `code/proof/Link/` applies across arbitrary discrete transition systems, neural or associative operators, symbolic planners, and software agents.
- Reviewers can verify, critique, or adopt the formal intelligence model without accepting any cosmological or philosophical postulate.
- Operational benchmarks (`I_B(A, D)` and `ΔI / Δn`) evaluate problem-solving competence directly on substrate-independent environments.
