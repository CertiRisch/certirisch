import Risch.JacK.Defs
import Risch.Const.Biquadratic

/-!
# ADR 0027 T23: the kernel criterion is not vacuous (stage K0)

T23 (signed off 2026-11-14 with K0–K5, Appendix A of ADR 0027 draft v2, verbatim): some `kcheck`
call passes, together with an embedding that agrees with `e`. The instance is Appendix B's pair
`7·D` on `y² = x⁵ + 3x⁴ + 2x³ + 4` at `p = 7`, `D = (0, 2)`: `X = (x² − 5x − 6, −(108x + 122)/7)`,
a pair at the centre `6`. `kcheck … = true` is checked by the kernel (`decide +kernel`, about a
second; no `native_decide`, rule 3). `X` is rational, so any embedding `ℚ(√−2) → ℚ̄_7` agrees; one
comes from a square root of `−2` in the algebraically closed `ℚ̄_7` (`QF.liftF`).
-/

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.Tor Risch.Jac CompPoly

namespace NonVacuous

local notation "X" => Lvl.x 0

instance : Fact (¬ IsSquare (-2 : ℚ)) := QF.fact_not_isSquare (by decide)

/-- `y² = x⁵ + 3x⁴ + 2x³ + 4`. -/
def P7 : Lvl 0 := X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 4

/-- `7·D` for `D = (0, 2)` (Cantor; PARI/GP and Appendix B agree). -/
def X7 : MP (QF (-2)) := ⟨ofList ([-6, -5, 1].map fun q : ℚ => (q : QF (-2))),
  ofList ([-122/7, -108/7].map fun q : ℚ => (q : QF (-2)))⟩

/-- The embedding at `p = 7` (rational data: `s`, `k`, `sk` are irrelevant). -/
abbrev e7 : PEmb := ⟨7, 0, 1, 0⟩

instance : Fact (Nat.Prime e7.p) := ⟨by decide⟩

/-- The producer's witnesses (`kprod P7 e7 X7`). -/
def w7 : KWit := ⟨[(6, 2)], [(-185/216, 0), (31/216, 0)], [2, 0, 6, 2], [3, 6, 2, 5, 1]⟩

theorem kcheck_X7 : kcheck P7 e7 X7 w7 = true := by decide +kernel

theorem ratMP_X7 : ratMP X7 = true := by decide +kernel

end NonVacuous

open NonVacuous in
/-- **T23 (T7 is not vacuous; the honest control).** Some `kcheck` call passes, together with an
embedding that agrees with `e` (v2, review L-1: `∃ σ, EmbAgrees`; the four Appendix B kernel elements
are instances). -/
theorem kcheck_nonvacuous :
    ∃ (P : Lvl 0) (d : ℚ) (_ : Fact (¬ IsSquare d)) (e : PEmb) (_ : Fact (Nat.Prime e.p))
      (X : MP (QF d)) (w : KWit), kcheck P e X w = true ∧
        ∃ σ : QF d →+* PadicAlgCl e.p, EmbAgrees σ e (ratMP X) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C (2 : PadicAlgCl 7))
    (by rw [Polynomial.degree_X_pow_add_C (by norm_num)]; norm_num)
  have hr2 : r * r = ((-2 : ℚ) : PadicAlgCl 7) := by
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    push_cast; linear_combination hr
  refine ⟨P7, -2, inferInstance, e7, inferInstance, X7, w7, kcheck_X7,
    (QF.liftF r hr2).toRingHom, Or.inl ratMP_X7⟩

end Risch.JacK
