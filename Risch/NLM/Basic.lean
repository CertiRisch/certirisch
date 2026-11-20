import Risch.NLM.Defs

/-!
# ADR 0028: the statements proved at stage X1

X-S2 (`runG0X_integral_eq`, `runG0X_notElementary_eq`), X-S3 (`chain_integral`), and X-S9/X-S10
(`integral_holds_reads`, `integral_holds_forall`, with the helper `rho_ident`): Appendix A's text
and proofs, verbatim. Since ADR 0011 amendment B, X-S9/X-S10 here are stated for the
pre-amendment body (`integral_holdsPre_reads`, `integral_holdsPre_forall`); the signed-off
names, over the amended X9, are in `Risch/NLM/EvenPart.lean`.
-/

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly
open scoped Differential

universe u

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

section Statements

open Polynomial

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **X-S2. Provenance** (rule 9c): the answer is the chain's on the computed problem.
**Proved** (draft v2). -/
theorem runG0X_integral_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P} {v : Lvl 1}
    {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w) :
    chain (alphaOf P) (betaOf P) P.n P.F = .integral v c₀ w := by
  unfold runG0X at hr
  split at hr
  · cases hr
  · split at hr
    · rename_i hc
      cases hr
      exact hc
    · cases hr
    · cases hr

theorem runG0X_notElementary_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P}
    {j : ℕ} {m : ℤ} (hr : runG0X e = .notElementary P h j m) :
    chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m := by
  unfold runG0X at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · rename_i hc
      cases hr
      exact hc
    · cases hr

/-- **X-S3. The chain's `integral` is its identity** (exact equality in `Lvl 1`). **Proved**
(draft v2; review L-1's calibration). -/
theorem chain_integral {α β : Lvl 0} {n : ℕ} {F v : Lvl 1} {c₀ : ℚ} {w : Lvl 0}
    (h : chain α β n F = .integral v c₀ w) :
    Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F := by
  unfold chain at h
  split at h
  · split_ifs at h with hid
    cases h
    exact hid
  · cases h
  · cases h

/-- `ρ` of the certificate's identity, for any `ρ` respecting `Dη` (helper; proved). -/
theorem rho_ident (P : G0XProblem) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =
      ρ (Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w) := by
  simp only [map_add, map_mul, map_div₀, map_ratCast, ← hD, Differential.logDeriv]

/-- X-S9 for X9's body as signed off before ADR 0011 amendment B (`HoldsPre`): Appendix A's
text and proof, verbatim but for the name and `HoldsPre`. X-S9 itself, over the amended meaning,
is `Risch/NLM/EvenPart.lean`'s `integral_holds_reads`. -/
theorem integral_holdsPre_reads {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (H : (G0XResult.integral P h v c₀ w).HoldsPre S X) :
    Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F := by
  obtain ⟨-, ρ, -, hD, -, hF, hid⟩ := H
  rw [rho_ident P ρ hD] at hid
  exact ρ.injective (hid.symm.trans hF)

/-- X-S10 for `HoldsPre` (as `integral_holdsPre_reads`). X-S10 itself is `Risch/NLM/EvenPart.lean`'s
`integral_holds_forall`. -/
theorem integral_holdsPre_forall {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (H : (G0XResult.integral P h v c₀ w).HoldsPre S X)
    (ρ' : Lvl 1 →+* L) (hD' : ∀ g, ρ' (Dη (alphaOf P) (betaOf P) P.n g) = (ρ' g)′)
    (hF' : e.eval S X = ρ' P.F) :
    e.eval S X = (ρ' v)′ + (c₀ : L) * Differential.logDeriv (ρ' (Lvl.t 0)) + ρ' (Lvl.up w) := by
  rw [rho_ident P ρ' hD', integral_holdsPre_reads S X P h v c₀ w H, hF']

end Statements

end G0X

end Risch.NLM
