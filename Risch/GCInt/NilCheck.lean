import Risch.GCInt.Nil

/-!
# ADR 0032 stage GI2: no finite residues from the checks (Decisions 5)

`checkHerm` and `checkNil` give, at every place of `L` where `x` has no pole, `res_p(r dx) = 0`
(`GReal.res_r_finite`), through `DPlace.res_nil`: `r = G/D₁` with `G = Σ rⱼ bⱼ` integral (in the order
of G1's basis), `D₁ = r.d` squarefree (the Bézout pair), and `Gᵏ = D₁·Q` (the multiplication table).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

section Coords

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {c : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma vecL_congr {u v : List PQ} (h : ∀ i < C.n, lget u i = lget v i) : vecL B C u = vecL B C v :=
  Finset.sum_congr rfl fun i _ => by rw [h i i.2]

lemma val_eq_vecL (e : BElt) : e.val C B = vecL B C e.c * (ιA (tp e.d))⁻¹ := by
  rw [BElt.val, vecL, ← Fin.sum_univ_eq_sum_range (fun j => ιA (tp (lget e.c j)) * bE C B j)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl

lemma isIntegral_vecL (h : BasisFacts C B c) (u : List PQ) : IsIntegral (Polynomial ℚ) (vecL B C u) := by
  have : Module.Finite (Polynomial ℚ) (ord h) := Module.Finite.of_basis (bO h)
  exact (IsIntegral.of_finite (Polynomial ℚ) (⟨_, vecL_mem h u⟩ : ord h)).map (ord h).val

/-- `checkNil`: `Gᵏ = D₁·Q` in `FF C`. -/
lemma nil_eq (h : BasisFacts C B c) {R : BElt} {k : ℕ} {Q : List PQ}
    (hn : checkNil C c R k Q = true) :
    vecL B C R.c ^ k = ιA (tp R.d) * vecL B C Q := by
  simp only [checkNil, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hn
  rw [← vecL_cpow h, ← vecL_lscale]
  refine vecL_congr fun i hi => ?_
  rw [hn.2 i hi, lget_lscale]

end Coords

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- At a place where `x` has no pole, an element integral over `ℚ[x]` has no pole. -/
lemma DPlace.NN_toFF (p : DPlace Ck L) (hx : NN (p.φ R.x)) {z : FF inp.C}
    (hz : IsIntegral (Polynomial ℚ) z) : NN (p.φ (R.toFF z)) := by
  obtain ⟨S, hS⟩ : ∃ S : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck S = p.φ R.x := by
    rcases hx with h | h
    · exact ⟨0, by rw [map_zero, h]⟩
    · exact exists_coe_of_order_nonneg h
  refine NN_of_isIntegral (IsIntegral.map_of_comp_eq
    (Polynomial.eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) S) (p.φ.comp R.toFF) ?_ hz)
  refine Polynomial.ringHom_ext (fun q => ?_) ?_
  · exact congrArg (· q) (Subsingleton.elim
      (((algebraMap (PowerSeries Ck) (LaurentSeries Ck)).comp
        (Polynomial.eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) S)).comp Polynomial.C)
      (((p.φ.comp R.toFF).comp (algebraMap (Polynomial ℚ) (FF inp.C))).comp Polynomial.C))
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, LaurentSeries.coe_algebraMap, hS]
    rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF inp.C), RatFunc.algebraMap_X,
      ← xF, R.toFF_xF]

lemma checkCurveG_max {c : GCert} (hc : checkCurveG inp c = true) : checkMaxAt inp.C c.B c.mc = true := by
  simp only [checkCurveG, checkSupp, checkMax, Bool.and_eq_true] at hc
  exact hc.1.1.1.2.1.1.1.1.1.1.1

/-- **No finite residue (Decisions 5):** with `checkHerm` and `checkNil`, `res_p(r dx) = 0` at every
place where `x` has no pole. -/
theorem GReal.res_r_finite (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (p : DPlace Ck L) (hx : NN (p.φ R.x)) : p.res (R.eVal c.B c.hw.r) = 0 := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hh
  have hd : c.hw.r.d ≠ 0 := hh.1.1.2
  have hb : tp c.hw.s * tp c.hw.r.d + tp c.hw.t * derivative (tp c.hw.r.d) = 1 := by
    have := congrArg CPolynomial.toPoly hh.1.2
    rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
      CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this
  have hvx : ∀ q : PQ, R.vx q = aeval R.x (tp q) := fun q => (aeval_def _ _).symm
  rw [← R.toFF_val, val_eq_vecL, map_mul, map_inv₀, R.toFF_ιA, hvx, ← div_eq_mul_inv]
  refine DPlace.res_nil R p (k := c.k) hb ?_ (DPlace.NN_toFF R p hx (isIntegral_vecL hmax _))
    (DPlace.NN_toFF R p hx (isIntegral_vecL hmax c.Q)) hx ?_
  · rw [← map_pow, nil_eq hmax hn, map_mul, R.toFF_ιA, hvx]
  · rw [← hvx, ← R.toFF_ιA]; exact (_root_.map_ne_zero _).2 (ιA_ne hd)

/-- **`r dx` has no pole at a finite place (Decisions 5).** -/
theorem GReal.NN_r_finite (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (p : DPlace Ck L) (hx : NN (p.φ R.x)) : NN (p.φ (R.eVal c.B c.hw.r) * p.w) := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hh
  have hd : c.hw.r.d ≠ 0 := hh.1.1.2
  have hb : tp c.hw.s * tp c.hw.r.d + tp c.hw.t * derivative (tp c.hw.r.d) = 1 := by
    have := congrArg CPolynomial.toPoly hh.1.2
    rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
      CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this
  have hvx : ∀ q : PQ, R.vx q = aeval R.x (tp q) := fun q => (aeval_def _ _).symm
  rw [← R.toFF_val, val_eq_vecL, map_mul, map_inv₀, R.toFF_ιA, hvx, ← div_eq_mul_inv]
  refine DPlace.NN_nil R p (k := c.k) hb ?_ (DPlace.NN_toFF R p hx (isIntegral_vecL hmax _))
    (DPlace.NN_toFF R p hx (isIntegral_vecL hmax c.Q)) hx ?_
  · rw [← map_pow, nil_eq hmax hn, map_mul, R.toFF_ιA, hvx]
  · rw [← hvx, ← R.toFF_ιA]; exact (_root_.map_ne_zero _).2 (ιA_ne hd)

end Risch.GCInt
