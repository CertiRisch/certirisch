# ADR 0044 amendment A: the parametric front end over the flat field `FQ k`

**Status:** **signed off by the lead (2026-11-21) as draft v1** (A1 and A5); built on branch
`adr44-amendF` (§ "Build log").

**Requested by the lead (2026-11-21):** "if ADR 0044's user-facing parametric front end
(integrateP) still runs over QT k, switch it to FQ k (a small amendment to ADR 0044 if a signed-off
statement names QT; measured through Lean, verdicts unchanged on the 74 already answered), so the
364 become real answers."

## What runs over `QT k` today

- **`integrateP` is generic** in its `ConstSpan` field `K` (P-D6), and so are P-S0–P-S8. Nothing in
  the run changes.
- **One signed-off statement names `QT k`: P-S9 `integrateP_sound_indep`** (the meaning for
  algebraically independent values, through ADR 0039's S7 `evalQT_exists`). Over `FQ k` the answers
  have P-S5's meaning (generic in `K`), but not P-S9's "the reading `cᵢ ↦ γᵢ` exists" sentence.
- **The entry points that pick `QT k`:** `speccorpus`'s mode `param` (the corpus runner's default,
  `run_paramcorpus.py --field qt`), and the documentation (`Risch/ParamFront/Run.lean`'s module
  docstring: "Expressions with symbolic parameters are `ExprK (QT k)`"). There is no other
  user-facing parametric entry point (no parser or CLI over `ExprK`).

## The change

| | change | kind |
|---|---|---|
| A1 | **P-S9A `integrateP_sound_indepFQ`**: P-S9's statement with `FQ k`, `FQ.fvar k i` for `cvar k i`; proof: ADR 0047's F-S5 `evalFQ_exists`, then P-S5 (3 lines, as P-S9's). New file `Risch/ParamFront/SoundFQ.lean` (it needs both `Risch.ParamFront.Sound` and `Risch.FF.Span`) | **new signed-off statement** |
| A2 | P-S9 (over `QT k`) **unchanged**, kept: no signed-off statement or body is edited | — |
| A3 | the parametric front end's documented field becomes `FQ k`: `Run.lean`'s module docstring (the README has no parametric paragraph) | docs |
| A4 | `run_paramcorpus.py --field` defaults to `ff`; `corpus/param_ff_results.json` is the record of the front end's reach; `param` (over `QT k`) stays as a mode | untrusted script |
| A5 | `Test/Adr44Statements.lean`: P-S9A's copy (`type_of%` `rfl`, `#same_binders`); `scripts/test_adr44_statements.py`: two perturbations (P-S9A without `hγ`; with `QT k`'s `cvar` for `FQ.fvar`); RISCH-0044-1 names `Risch.PF.integrateP_sound_indepFQ` | **trust base** |

**Statement (A1):**

```lean
theorem integrateP_sound_indepFQ (k : ℕ) (prod : ExprK (FQ k) → Option RepCertK) (e : ExprK (FQ k))
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L),
        X′ = 1 →
        IntermediateField.adjoin C
          (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
        e.Defined ((algebraMap C L).comp κ) S X → (integrateP prod e).Holds κ S X
```

Proved on the branch (`Risch/ParamFront/SoundFQ.lean`, compiled against `adr47-build`).

## Measured through Lean (the compiled corpus records, 120 s, no lock)

`corpus/param_results.json` (`QT k`, ADR 0044's record) against `corpus/param_ff_results.json`
(`FQ k`, ADR 0047's record), on the 484 written entries:
- **The 74 answered over `QT k`: all 74 give the identical answer over `FQ k`** (the same kind and
  the same tower level `n`).
- **364 more are answered over `FQ k`** (438 in all; 364 of the 409 with three or more
  parameters), every one agreeing with Rubi's kind. None answered over `QT k` is lost.
- With A1, these 438 answers carry P-S9A's meaning: for any algebraically independent values of the
  parameters, the answer holds at those values.

## Checklist (CLAUDE.md), in brief

1. **Rule 9c:** unchanged from ADR 0044 (the run is the same function; only `K` is fixed).
2. **Degenerate settings:** `γ` not algebraically independent (e.g. `γ = 0`): excluded by `hγ`
   (P-S9's own hypothesis; without it the statement is false: `κ` cannot be a field map sending
   `c₀` to `0` and `1/c₀` anywhere). Constant parameters are covered by P-S5 at any `κ`.
4. **No unstated signatures:** A1 is stated and proved.
7. **Failure sites:** "the parameters cannot be read at independent values over `FQ k`" →
   `integrateP_sound_indepFQ`, `evalFQ_exists`.
8. **Mutation:** A1 is a corollary with no executable code; ADR 0044's and ADR 0047's specs cover
   the run and the field (both on the library, exit 0).
9. **Corpus reach:** measured through the Lean entry point, above.
10. **Non-vacuity:** P-S7 is generic in `K`, so it holds at `FQ k`.
11. **Routing:** not a routing change; the 74 previous answers are unchanged (above).

## Decision for the lead

Sign off A1 (the statement) and A5 (the trust-base additions); A3, A4 follow. After sign-off: the
statement-check additions, A3–A4, a docs merge of this amendment, and the code through the gate
(after ADR 0047's gate lands).

## Build log (2026-11-21)

- **A1:** `Risch/ParamFront/SoundFQ.lean`, imported from `Risch.lean`; `lake build Risch` passed.
- **A5 (trust base, signed off):** P-S9A's copy in `Test/Adr44Statements.lean` (`type_of%` `rfl`,
  `#same_binders`); two negative controls in `scripts/test_adr44_statements.py` (P-S9A without
  `hγ`; every parameter read as `c₀`). **One existing control's pattern was lengthened by a line**
  (P-S9 "without independence" now includes `∃ κ : QT k →+* C,`): P-S9A's copy made its old
  one-line pattern occur twice, which the harness reports as a failure. The perturbation itself is
  unchanged. Result: **2 positive, 23 negative controls, passed.** RISCH-0044-1 names
  `Risch.PF.integrateP_sound_indepFQ`.
- **A3:** `Run.lean`'s module docstring. **A4:** `run_paramcorpus.py --field` defaults to `ff`
  (selftest 0 failures).
- **Checks:** `preflight.sh` passed; `check_axioms.sh` passed (24,334 declarations; P-S9A uses `propext`, `Classical.choice`, `Quot.sound`); `check_lemma_map.py --audit` passed (812 signed-off statements checked).
