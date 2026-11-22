# Rule-9c audit: does v1's `risch_unknown_iff` meet the proposed stricter clause?

> Scratch audit (2026-11-15), requested by the lead before signing the rule-9c amendment
> (`RULE-9C-AMENDMENT.md`). No library change. The supporting proof is in `IffInvariance.lean`,
> compiled against `lake build Risch.P11b.Spec.Headlines` (exit 0).

## 1. The question

Proposed clause (v1 of the amendment): "any statement that claims completeness, totality, or an iff
for `unknown` holds only over answers whose checker accepts **at most one** answer per question
… and carries the invariance lemma that the cited questions do not depend on which checked answer
was given."

**The concern.** The PLD oracle's answer `yes m z` (`ExpLogDerivAns`, `Exp/Stages.lean:39`) is
checked by `z ≠ 0 ∧ α = m·η + Dz/z` (`yesOk`). Every `c·z`, `c` a nonzero constant, passes too.
So the yes-answers are **not canonical**. Can a later stage depend on which `z`?

## 2. Findings

### 2.1 Later stages do depend on `z`

`cancelExpStage` (`Exp/Cancel.lean:108–129`, executable `cancelExpStageX`, `:196–216`) is
Bronstein's PolyRischDECancelExp (p.213):
- on `yes m z` it integrates through `intExp η₀ b m z rde deriv c n` (`:131–`);
- `intExp` builds its sub-problems from `z`: `deriv (z * c.coeff i)` for `i + m = 0`, and `rde …`
  for the other exponents (`:134–`).

So the Risch DE and integration sub-problems, and any question they cite, are formed from the
chosen `z`. Replacing `z` by `c·z` scales their right-hand sides.

*Not demonstrated on an input:* whether the cited `PLDQ` values themselves differ. Their `α` comes
from left-hand coefficients, but the informational field `inst` carries the polynomial problem,
right-hand side included. *Our reading:* cited-*set* invariance under the choice of `z` should not
be assumed.

### 2.2 The actual run's cited questions are computed from `f`

`risch = rischW` runs `runUW combFam` (`Structure/Switch.lean:41`, `B1/Run.lean`). `combFam`
(`B1/Comb.lean`) is deterministic Lean code: the §7.3 heuristic plus B1, which integrates one
level down. There is **no producer and no classical choice** in it.

So the `qs` in `risch T f = .unknown qs` are a function of `(T, f)`. This meets the *original*
rule 9c ("computed by the run from `f`") and option (b), the general rule as decided.

### 2.3 The iff's right-hand side uses a classical choice

```lean
theorem risch_unknown_iff … (_h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ ∃ v logs roots, runUW trueOracle T f = .int v logs roots
```

`trueOracle` (`Exp/Spec/DriverDefs.lean:107`) answers `yes h.choose h.choose_spec.choose`: one
particular `z` among many. Taken literally, the right-hand side is a statement about *that* choice.

### 2.4 But the iff holds for every choice: verdict invariance

The proof (`runUW_trueOracle_int_iff`, `P11b/Spec/Headlines.lean:71`) uses only:
- `OracleCorrectAll trueOracle`;
- `OracleDecisive trueOracle`;
- `runUW_total`, `runUW_no`, `runUW_decided`, `runUW_int_check`, `transfer_negative`, all generic
  in the oracle.

**Proved in scratch** (`IffInvariance.lean`; axioms `[propext, Classical.choice, Quot.sound]`):
- `runUW_int_iff_of_correct (orc) (hc : OracleCorrectAll orc) (hd : OracleDecisive orc) T hreg f ρ`:
  `HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ ∃ v logs roots, runUW orc T f = .int v logs roots`.
- The `trueOracle` instance is re-derived from it in one line.
- `runUW_int_iff_oracles`: any two correct, decisive oracles agree on whether the run answers
  `int`.

**So the verdict on the iff's right-hand side is invariant under the choice of checked `z`.** The
iff does not depend on `trueOracle`'s classical choice. It is simply not stated in that
choice-free form.

## 3. Verdict

| clause | met? |
|---|---|
| original rule 9c (cited questions computed by the run from `f`) | **yes** (§2.2) |
| option (b), the general rule (cited questions may depend on `f` and checked answers; stated) | **yes** |
| amendment v1's "(a) canonical answers" for an iff | **no**: PLD yes-answers are not canonical (§1), and stages use `z` (§2.1) |
| amendment v1's "invariance lemma that cited questions do not depend on the checked answer" | **no**, and not true in general (§2.1). But the iff's right-hand side mentions no cited question |
| what the iff actually needs: its truth independent of the choice | **yes in substance** (§2.4), **not stated** |

**Conclusion.** `risch_unknown_iff` does not meet the amendment as drafted. But the drafted clause
asks for more than an iff needs: canonical answers *and* cited-set invariance. What an iff needs is
that its **right-hand side is a choice-free verdict**, i.e. invariance of the verdict, not of the
cited set. v1 has that in substance.

## 4. Proposed fix

1. **Library (small, proof-only, no signed-off statement changes):**
   - add `runUW_int_iff_of_correct` and `runUW_int_iff_oracles` (P11b/Spec);
   - re-prove `runUW_trueOracle_int_iff` from them (same statement).

   Optionally restate the iff for every correct, decisive oracle beside the signed-off headline:
   a *new* statement, so the headline itself is unchanged. That is about 40 lines. Tests: the
   existing headline test (`Test/Adr6Statements.lean` checks headline statements, which stay
   unchanged), plus a statement check for the new lemma.
2. **The amendment's text,** revised in `RULE-9C-AMENDMENT.md` v2. Completeness and `unknown`-iff
   statements must be **invariant under the choice of checked answers**, in one of two ways:
   - **(a) canonical answers**, with the invariance lemma; or
   - **(a′) the ∀-choice form:** proved for every correct answer function (every correct, decisive
     oracle), as `runUW_int_iff_of_correct`.
   
   Statements whose *conclusion* mentions cited questions (e.g. `risch_unknown_local_iff`'s
   `q.Good`) additionally need those questions computed by deterministic, verified procedures (as
   in v1, §2.2) or canonical answers.
3. **What it would take to get canonical z (not recommended):** normalize every PLD `yes` (e.g.
   `z` with a monic numerator and denominator). This changes the oracle family and `cancelExpStage`/
   `intExp`'s inputs, i.e. signed-off provenance bodies (P11b list, ADR 0005). (a′) gives the same
   guarantee without it.

**With fix 1 and the revised clause, v1 meets the amendment.**
- `risch_unknown_iff` meets it by (a′), once `runUW_int_iff_of_correct` is in the library.
- `risch_unknown_local_iff`'s cited `q` comes from `combFam`, which is deterministic.
