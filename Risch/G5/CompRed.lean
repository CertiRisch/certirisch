import Risch.G5.RiemTorsRed
import Risch.G5.RiemReduced
import Risch.G5.RedPrincipal

/-!
# G5c milestone 4 (C5a-1, ADR 0038 amendment F): reduction facts for F-S2

* `linEqK_redDiv`: D-S3e as linear equivalence: `D = E + (a)` over `ℚ` gives `red D ∼ red E` on
  `C̄` (`red_principal` with `redFn`'s nonzero denominator, the support on `C̄` from
  `ptsRed_onCurve`).
* `redDiv_nsmul`: `red(N·D) = N·red D`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma redDiv_nsmul (f : PQ) (D : Divisor C) (N : ℕ) :
    redDiv (p := p) C f (N • D) = N • redDiv (p := p) C f D := by
  induction N with
  | zero =>
    rw [zero_smul, zero_smul]
    simp [redDiv]
  | succ N ih => rw [succ_nsmul, redDiv_add, ih, succ_nsmul]

/-- **D-S3e as linear equivalence.** -/
theorem linEqK_redDiv (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hp5 : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D E : Divisor C) (a : FF C) (hDE : PrincipalRel C D E a) :
    LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (redDiv (p := p) C f D)
      (redDiv (p := p) C f E) := by
  classical
  obtain ⟨hmod, hfp, -, -, -, hgw⟩ := goodRed5_unpack hp5
  have hfi := qInt_toPoly (p := p) f hfp
  obtain ⟨q, hq, b, hb⟩ := exists_coords_mul C hf gw hgw a
  have hb' : InR C (a * algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)) b := by
    rw [← IsScalarTower.algebraMap_apply, mul_comm]; exact hb
  have hq1 : (fun _ : Fin 1 => q) ≠ 0 := fun h => hq (congrFun h 0)
  have hqbar : (redFn (p := p) b q).2 ≠ 0 := by
    have := redPoly_ne_zero_of_pUnit (p := p) (primB p (fun _ : Fin 1 => q)) (primB_pUnit _ hq1)
    intro h0
    apply this
    funext k
    rw [Subsingleton.elim k 0]
    exact h0
  refine ⟨(redFn (p := p) b q).1, (redFn (p := p) b q).2, hqbar, fun P hP => ?_, fun P hP => ?_⟩
  · rw [Finsupp.coe_sub, Pi.sub_apply] at hP
    have : redDiv (p := p) C f D P ≠ 0 ∨ redDiv (p := p) C f E P ≠ 0 := by
      by_contra h0; push Not at h0; exact hP (by rw [h0.1, h0.2, sub_zero])
    rcases this with h | h <;>
    · obtain ⟨v, -, hne⟩ := exists_ptsRed_ne C f _ P h
      exact ptsRed_onCurve C f hf gw hgw hfi v P hne
  · have := red_principal C f hf gw hp5 hgcd D E a hDE b q hq hb' P hP
    rw [this, Finsupp.coe_sub, Pi.sub_apply]
    rfl

end Risch.G5
