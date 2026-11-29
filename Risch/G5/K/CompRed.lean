import Risch.G5.K.RiemTorsRed
import Risch.G5.K.RiemReduced

/-!
# ADR 0058 part A S2: D-S3e as linear equivalence, through `σ₀` (G5 `CompRed`, `CompAux` over `K`)

`main`'s `redDiv_nsmul`, `redDiv_zsmul`, `linEqK_redDiv`, `inDisc_default` with the readings through
`σ₀ : K →+* ℚ_[R.p]` at a good service prime `R` (`R.Realizes σ₀`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K] in
lemma inDisc_defaultK {W : Type} [Inhabited W] (R : DegOnePrime K) (xA yA : K) :
    inDiscK R xA yA (default : PlaceWK K W) = false := by
  simp only [inDiscK, Bool.and_eq_false_iff]
  left; left; rfl

section Padic

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma redDiv_nsmulσ (f : Poly K) (D : Risch.GC.K.Divisor C) (N : ℕ) :
    redDivσ σ₀ C f (N • D) = N • redDivσ σ₀ C f D := by
  induction N with
  | zero =>
    rw [zero_smul, zero_smul]
    simp [redDivσ]
  | succ N ih => rw [succ_nsmul, redDivσ_add, ih, succ_nsmul]

lemma redDiv_zsmulσ (f : Poly K) (r : ℤ) (D : Risch.GC.K.Divisor C) :
    redDivσ σ₀ C f (r • D) = r • redDivσ σ₀ C f D := by
  unfold redDivσ
  rw [Finsupp.sum_of_support_subset (r • D) Finsupp.support_smul
    (fun v m => m • ptsRedσ σ₀ C f v) (fun _ _ => zero_smul _ _), Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

end Padic

variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

/-- **D-S3e as linear equivalence** (over `K`, through `σ₀`). -/
theorem linEqK_redDivσ (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D E : Risch.GC.K.Divisor C) (a : FF C) (hDE : Risch.GC.K.PrincipalRel C D E a) :
    G5.LinEqK C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) (redDivσ σ₀ C f D)
      (redDivσ σ₀ C f E) := by
  classical
  obtain ⟨hmod, hfp, -, -, -, hgw⟩ := goodRed5_unpackK R hp5
  have hfi := qInt_toPolyσ R hR f hfp
  obtain ⟨q, hq, b, hb⟩ := exists_coords_mulK C hf gw hgw a
  have hb' : InRK C (a * algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) q)) b := by
    rw [← IsScalarTower.algebraMap_apply, mul_comm]; exact hb
  have hq1 : (fun _ : Fin 1 => q) ≠ 0 := fun h => hq (congrFun h 0)
  have hqbar : (redFnσ σ₀ b q).2 ≠ 0 := by
    have := redPoly_ne_zero_of_pUnitσ R hR (primBσ σ₀ (fun _ : Fin 1 => q)) (primB_pUnitK R hR _ hq1)
    intro h0
    apply this
    funext k
    rw [Subsingleton.elim k 0]
    exact h0
  refine ⟨(redFnσ σ₀ b q).1, (redFnσ σ₀ b q).2, hqbar, fun P hP => ?_, fun P hP => ?_⟩
  · rw [Finsupp.coe_sub, Pi.sub_apply] at hP
    have : redDivσ σ₀ C f D P ≠ 0 ∨ redDivσ σ₀ C f E P ≠ 0 := by
      by_contra h0; push Not at h0; exact hP (by rw [h0.1, h0.2, sub_zero])
    rcases this with h | h <;>
    · obtain ⟨v, -, hne⟩ := exists_ptsRed_neσ σ₀ C f _ P h
      exact ptsRed_onCurveσ σ₀ C f hf gw hgw hfi v P hne
  · have := red_principalσ R hR C f hf gw hp5 hgcd D E a hDE b q hq hb' P hP
    rw [this, Finsupp.coe_sub, Pi.sub_apply]
    rfl

end Risch.G5.K
