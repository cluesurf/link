# Separation of Link from Vibe Theory

Date: 2026-12-07
Status: Accepted

## Context

Problem-solving intelligence can be studied as a purely mathematical theory of state differences, admissible transformations, factored quotients, structured discrete quasimetrics, combinator compression, and bounded-resource search. Conflating general intelligence with a specific physical spacetime model or with experiential metaphysics obscures which theorems hold for any discrete computational agent and which claims depend on physical or experiential postulates.

## Decision

Link (`@cluesurf/link`) is maintained as a standalone research package dedicated strictly to a general formal model of intelligence defined as resource-bounded problem-solving capability.

- Link makes no assumptions about underlying physical lattices, hyperbolic honeycombs, quantum cellular automata, biological brains, or subjective experience.
- Vibe Theory remains dedicated to experiential reality and its physical evolution.
- Inside Link, problem-solving capability (`I_B`), multi-objective utility or viability orders (`Q = ℕ_∞ ×_lex ℕ_∞^m`), and first-person experiential valence are maintained as formally distinct concepts so that no theorem about problem solving presupposes subjective experience or a fixed preference order.
- Any bridge mapping Link's abstract discrete operators onto a specific physical or reversible substrate enters only as an optional clean-ancilla embedding (`U_f(x, y) = (x, (y + f(x)) mod 3)` with Bennett pebbling metered inside `B`), never as a reverse dependency inside `code/base/` or `code/proof/`.

## Consequences

- Every theorem in `code/proof/Link/` applies across arbitrary discrete transition systems, symbolic planners, structured discrete quasimetric engines, and software agents.
- Reviewers can audit, verify, critique, or adopt the formal intelligence model without accepting any cosmological or experiential postulate.
- Operational benchmarks (`I_B(A, F_eval)`) evaluate problem-solving competence directly on substrate-independent, zero-PRNG environments.
