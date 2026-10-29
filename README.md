# A verified Risch procedure in Lean 4

This repository is a research project toward a **machine-checked decision
procedure for elementary integration**:

> Given an elementary function `f`, either return an elementary `F` with
> `F' = f`, together with a proof, or return a proof that no such `F` exists.

The first target is the **transcendental elementary case** — towers of
exponentials and logarithms over a field with decidable constants. The
algebraic case is a separate research track. We do **not** claim to decide
integrability for every elementary expression in the unrestricted sense; that
is ruled out by Richardson's theorem (see `notes/feasibility.md` §2.1).

## Why this is interesting

- Risch's algorithm is one of the great results of computer algebra, but no
  complete formal verification of it exists in Lean, Coq, or Isabelle.
- Mathlib has differential fields, logarithmic derivatives, and the algebraic
  case of Liouville's theorem, but no transcendental towers, no
  Hermite/Rothstein–Trager reduction, no Risch differential equation solver,
  and no algebraic function field machinery.
- A verified implementation would be a reference artifact: a transparent,
  auditable baseline that SymPy, FriCAS, Maple, and Mathematica can be tested
  against.

## Honest scope

| Track | Scope | Status |
|---|---|---|
| v0 | Differential algebra foundations + Liouville's theorem + first non-elementarity proof | planned |
| v1 | Rational integration + transcendental Risch (exp/log towers) + certificates | planned |
| v2 | Restricted algebraic extensions (simple radicals, genus 0/1) | research |
| v3 | General algebraic case (divisors, Jacobians, torsion bounds) | open research |

Out of scope for v1: definite integrals, special functions (`erf`, `li`,
elliptic), numerical integration, general differential Galois theory.

Two obstructions shape the design:

1. **The constant problem.** Zero-testing in the constant field is undecidable
   in general (Richardson 1968). The theorem is therefore stated for fields
   with a decidable zero test on constants, and the algorithm returns a
   three-way result: *integral*, *not elementary*, or *outside the advertised
   class*.
2. **The algebraic case.** Risch's 1970 procedure depends on bounds for
   Jacobian torsion and divisor class groups. No CAS implements the full mixed
   transcendental–algebraic case, and Bronstein's second volume was never
   completed.

## Repository map

```
.
├── README.md                  this file
├── PLAN.md                    architecture, phases, milestones, risks
├── notes/
│   ├── feasibility.md         what is and is not decidable, and why
│   ├── formal-spec.md         draft definitions and theorem statements
│   └── lemma-map.md           paper lemma → Lean name → status
├── bibliography/
│   ├── references.bib         machine-readable bibliography
│   └── README.md              annotated reading order and access status
└── sources/
    ├── SOURCES.md             manifest: URL, size, SHA-256, paywalled list
    └── *.pdf                  open-access papers and theses
```

## Where to start reading

1. `notes/feasibility.md` — the case for the scope.
2. `PLAN.md` — what we are building and in what order.
3. `bibliography/README.md` — the papers, in reading order.

The shortest path into the mathematics:

- Risch (1969), *The problem of integration in finite terms* — the original
  transcendental algorithm.
- Rosenlicht (1972), *Integration in finite terms* — the cleanest proof of
  Liouville's theorem.
- Bronstein (1998), *Symbolic Integration Tutorial* — the algorithm in 40
  pages.
- Raab (2013), *Generalization of Risch's algorithm to special functions* —
  where the modern frontier is.

## Design in one paragraph

The trusted core is a **small certificate checker**. An untrusted producer —
which may use heuristics, an external CAS, or AI-generated search — emits
either a candidate antiderivative or a transcript of failed Risch conditions.
The checker verifies the candidate by differentiation, or verifies each
condition locally, and a soundness theorem connects `check = true` to the
mathematical statement. The long-term goal is a verified algorithm that does
not need the producer/checker split; the certificate architecture is how we
get a useful artifact early without compromising soundness.

## Quick start

```bash
lake build              # compile the library
lake env lean Test/Smoke.lean   # API smoke tests
./scripts/check_axioms.sh       # fail on sorryAx
```

The toolchain is pinned in `lean-toolchain` (Lean 4.35.0) and the Mathlib
revision in `lake-manifest.json`. CI additionally greps for `sorry`/`admit`.

### Known limit: rational-root search

`Risch.integrateRational` finds the rational residues by the rational root
theorem, enumerating divisors of the constant and leading coefficients of the
(primitive, squarefree) Rothstein–Trager resultant. That is correct and
complete, but its running time is exponential in the bit size of those
coefficients: on generated integrands with denominators of degree about 20
they reach 40 digits and the search does not finish. **Any runner or
executable that calls `integrateRational` (corpus script, CLI) must apply a
time limit outside the verified code.** A polynomial-time replacement
(Hensel lifting with rational reconstruction) is scheduled if realistic
integrands hit the limit (ADR 0003, task 8b).

## Status

Bootstrap complete (2026-10-29): the literature review, bibliography, source
archive, formal specification, project plan, and lemma map are in place. The
Lean package builds against Lean 4.35.0 and Mathlib `v4.35.0`, with
`Constants` (on top of Mathlib's `Differential`) in
`Risch/DifferentialAlgebra/Basic.lean`, a
smoke test, an axiom audit, and CI.

Not yet done: the 50-integral corpus, the reading pass over Rosenlicht and
Churchill, and every mathematical theorem after the definitions. See
`PLAN.md` §9.

## Contributing

The project is structured for human + AI collaboration. Working rules are in
`PLAN.md` §7. The short version: no invented lemma names, no `sorry` on
`main`, one theorem per change, and every paper lemma gets a row in
`notes/lemma-map.md`.
