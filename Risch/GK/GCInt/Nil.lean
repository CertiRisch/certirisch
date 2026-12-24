import Risch.GK.GCInt.Witnessed

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI2: no finite residues from the checks (Decisions 5)

Ported from `Risch/GCInt/Nil.lean and Risch/GCInt/NilCheck.lean` (ADR 0065 §28.49, route R): only the declarations in
the closure of class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field
`K` for `ℚ`; same bodies and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is
unchanged. Its original description follows.

`checkHerm` and `checkNil` give, at every place of `L` where `x` has no pole, `res_p(r dx) = 0`
(`GReal.res_r_finite`), through `DPlace.res_nil`: `r = G/D₁` with `G = Σ rⱼ bⱼ` integral (in the order
of G1's basis), `D₁ = r.d` squarefree (the Bézout pair), and `Gᵏ = D₁·Q` (the multiplication table).
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (DPlace NN NN_of_isIntegral exists_coe_of_order_nonneg)

open Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.Hyp Risch.Hyp.Laurent
open Risch.GC hiding Place bE vecL

local notation "tp" => CPolynomial.toPoly

section Coords

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {c : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma vecL_congr {u v : List (Poly K)} (h : ∀ i < C.n, lget u i = lget v i) : vecL B C u = vecL B C v :=
  Finset.sum_congr rfl fun i _ => by rw [h i i.2]

lemma val_eq_vecL (e : BElt K) : e.val C B = vecL B C e.c * (ιA (tp e.d))⁻¹ := by
  rw [BElt.val, vecL, ← Fin.sum_univ_eq_sum_range (fun j => ιA (tp (lget e.c j)) * bE C B j)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl

end Coords

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

/-- At a place where `x` has no pole, an element integral over `K[x]` has no pole. -/
lemma DPlace.NN_toFF (p : DPlace Ck L) (hx : NN (p.φ R.x)) {z : FF inp.C}
    (hz : IsIntegral (Polynomial K) z) : NN (p.φ (R.toFF z)) := by
  obtain ⟨S, hS⟩ : ∃ S : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck S = p.φ R.x := by
    rcases hx with h | h
    · exact ⟨0, by rw [map_zero, h]⟩
    · exact exists_coe_of_order_nonneg h
  refine NN_of_isIntegral (IsIntegral.map_of_comp_eq
    (Polynomial.eval₂RingHom (algebraMap K (PowerSeries Ck)) S) (p.φ.comp R.toFF) ?_ hz)
  refine Polynomial.ringHom_ext (fun q => ?_) ?_
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, LaurentSeries.coe_algebraMap,
      powerSeries_algebraMap_K, HahnSeries.ofPowerSeries_C]
    rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, R.toFF_algebraMap_K,
      place_algebraMap_K _ p.φ_C, laurent_algebraMap_K]
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, LaurentSeries.coe_algebraMap, hS]
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF inp.C), RatFunc.algebraMap_X,
      ← xF, R.toFF_xF]

/-! ## The per-place statement (Decisions 5) -/

section Place

open scoped Differential

/-- At any place, with the derivation as a value: `ld (φ x) = φ(x′)·w` (§4.3 item 1). -/
lemma DPlace.ld_x (p : DPlace Ck L) : ld (p.φ R.x) = p.φ (R.x′) * p.w := p.deriv R.x

/-- **Where `x′ = 1` is used** (§4.3 item 6): at any place, `w = ld (φ x)`. -/
lemma DPlace.w_eq (p : DPlace Ck L) : p.w = ld (p.φ R.x) := by
  rw [DPlace.ld_x, R.x_deriv, map_one, one_mul]

end Place

end Risch.GK.GCInt
