import Risch.AlgC.M2.RB.ResDivKPt
import Risch.AlgC.M2.RB.ResDivKAvg
import Risch.AlgC.M2.RB.ResDivKDeg
import Risch.AlgC.M2.RB.ResListedK
import Risch.AlgC.M1.ResDivAll
import Risch.K0.DivToK

/-!
# ADR 0058 part B, B3: the residue relation of `resDivNF` (M2-S19K, third part)

At a `DPlace` `p` over a `Kᵢ`-place `Q` via `τ` (index `e`): the place below in `FF C` (`exists_under`)
and `p` over it (`dover_of_DOverK`, `embRK ∘ bcMap = embR`). At infinity and over unlisted places the
residue and the multiplicity are `0`; over a listed ℚ-place `w`, `Q` is the place of one `bcAt w μₖ`
(part A's `b2_local_w`), M1's residue formula holds without rational residues (`res_listed_gen`), its
root `θ` is a root of `τ(μₖ)` (the centres agree: `overPlσ_of_DOverK`, `overPl_iff_root_ofσ'`,
`lb_pt_root_injective`), and `π_ρ(e·r(θ)) = τ(e·Tr(r)/deg μₖ)` (`avgOver_poly_root`, `trK_nred_map`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open IsDedekindDomain

section Down

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible inp.C.toPolyK)]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

lemma embRK_bcMap (R : AlgReal inp Ck L) (τ : K →+* Ck) (z : FF inp.C) :
    embRK K R τ (bcMap K inp.C z) = embR R z := by
  have h : (embRK K R τ).comp (bcMap K inp.C) = embR R := by
    refine ffHom_ext_Q inp.C ((embRK K R τ).comp (bcMap K inp.C)) (embR R) ?_ ?_
    · rw [RingHom.comp_apply, bcMap_x, Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X, embR_x]
    · rw [RingHom.comp_apply, bcMap_y, embRK_y, embR_y]
  exact DFunLike.congr_fun h z

/-- **`p` over a `K`-place lies over the place below**, with the product of the indices. -/
lemma dover_of_DOverK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    {v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))} {e : ℕ}
    (hD : DOverK K R τ p (.inl v) e) {P : HeightOneSpectrum (OC inp.C)} {e' : ℕ}
    (hlo : LiesOver inp.C K (.inl v) (.inl P) e') : DOver R p (.inl P) (e * e') := by
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hD.1; omega) (by have := hlo.1; omega)),
    fun a j ha hj => ?_⟩
  have hb : bcMap K inp.C a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hv := hlo.2 a
  rw [hj, ← WithZero.exp_nsmul] at hv
  have := hD.2 _ (j * e') hb (by rw [hv]; congr 1; simp; ring)
  rw [embRK_bcMap] at this
  rw [this]; push_cast; ring

/-- At a `DPlace` over an infinite `K`-place, `x` has a pole. -/
lemma neg_order_of_DOverK_inf (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K)) {e : ℕ} (hD : DOverK K R τ p (.inr w) e) :
    ∃ e' : ℤ, 0 < e' ∧ (p.φ R.x).orderTop = ((-e' : ℤ) : WithTop ℤ) := by
  have hX : algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) X ∈ w.1.asIdeal := w.2
  have hlt := (w.1.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange K).atInf) _).2 hX
  have hx0 : xF (inp.C.baseChange K) ≠ 0 := by
    rw [Risch.GC.K.xF_eq_algebraMap]; intro h0
    exact X_ne_zero (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hxval : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)) =
      (w.1.valuation (FF (inp.C.baseChange K).atInf)
        (algebraMap K[X] (FF (inp.C.baseChange K).atInf) X))⁻¹ := by
    simp only [Risch.GC.K.Place.val]
    rw [Risch.GC.K.phiInf_xF, map_inv₀, Risch.GC.K.xF_eq_algebraMap (C := (inp.C.baseChange K).atInf)]
  have hne : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]
    exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx0)
  have hX0 : w.1.valuation (FF (inp.C.baseChange K).atInf)
      (algebraMap K[X] (FF (inp.C.baseChange K).atInf) X) ≠ 0 := by
    rw [hxval] at hne; exact fun h0 => hne (by rw [h0, inv_zero])
  have hgt : 1 < Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)) := by
    rw [hxval]; exact (one_lt_inv₀ (zero_lt_iff.2 hX0)).2 hlt
  have hxord := hD.2 (xF (inp.C.baseChange K))
    (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K)))) hx0
    (by rw [neg_neg, WithZero.exp_log hne])
  have hxR : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  rw [hxR] at hxord
  have hlog : 0 < WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (xF (inp.C.baseChange K))) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hgt
  have hφx0 : p.φ R.x ≠ 0 := by
    have := (_root_.map_ne_zero (embRK K R τ)).2 hx0
    rw [hxR] at this
    exact (_root_.map_ne_zero _).2 this
  have he := hD.1
  have hneg : (p.φ R.x).order < 0 := by
    rw [hxord]; have : (1 : ℤ) ≤ e := by exact_mod_cast he
    nlinarith
  rcases DPlace.cases R p with ⟨hx, -⟩ | ⟨e', he', hxe⟩
  · exfalso
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφx0] at hx
    have : (0 : ℤ) ≤ (p.φ R.x).order := by exact_mod_cast hx
    omega
  · exact ⟨e', he', hxe⟩

end Down

section Unlisted

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "tp" => CPolynomial.toPoly

/-- **Over an unlisted ℚ-place the residue is `0`** (M1's `resDiv_forall`, its unlisted branch, which
does not read `hres`; copied). -/
lemma res_zero_unlisted (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (hlen : inp.num.length ≤ inp.C.n) [Fact (Irreducible inp.C.toPolyK)]
    (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : HeightOneSpectrum (OC inp.C)) (k : ℕ)
    (hP : DOver R p (.inl P) k)
    (hun : ∀ fw ∈ (resDivOf F inp).2.1.fins, ∀ w ∈ fw.places, ¬ PlaceIs inp.C w P.asIdeal) :
    p.res (R.gVal - g0Val R) = 0 := by
  classical
  obtain ⟨hk, hD⟩ := hP
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, hcop⟩ := herm_sound hh
  obtain ⟨-, -, hfac⟩ := factorQ_spec _ hR0
  have hx := order_x_nonneg R p P k hD
  rcases DPlace.cases R p with ⟨-, e, he, hse⟩ | ⟨e, he, hxe⟩
  swap
  · exfalso; rw [hxe] at hx; exact absurd hx (by norm_cast; omega)
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
  have hDsep : ((tp HW.r.d).map (algebraMap ℚ Ck)).Separable :=
    Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
  obtain ⟨hup, -⟩ := up_decomp hS hd hlen R
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add,
    DPlace.res_fin hS R p hT hx he hse inp.C.n (fun k => (tp (lget HW.r.c k)).map (algebraMap ℚ Ck)) hDsep]
  split_ifs with hDα
  · exfalso
    obtain ⟨pe, hpe, hπα⟩ := factor_root hR0 hDα
    obtain ⟨hπm, hπirr, -⟩ := hfac pe hpe
    -- `π(x)` has positive order at `p`, so `π ∈ v`
    have hπ0 : algebraMap ℚ[X] (FF inp.C) (tp pe.1) ≠ 0 := by
      intro h0; exact hπirr.ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
    have hvne : Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1)) ≠ 0 := by
      simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 hπ0
    have hord := hD _ (-WithZero.log (Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1))))
      hπ0 (by rw [neg_neg, WithZero.exp_log hvne])
    rw [phi_embR_ιA, ← eval₂_map] at hord
    have hφ0 : ((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x) ≠ 0 := by
      rw [eval₂_map, ← phi_embR_ιA]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hπ0)
    obtain ⟨h0, hc⟩ := coeff_zero_eval₂ (RingHom.id Ck) (p.φ R.x) hx ((tp pe.1).map (algebraMap ℚ Ck))
    rw [RingHom.comp_id] at h0 hc
    rw [eval₂_id, hπα] at hc
    have hpos : 1 ≤ (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order := by
      have h00 : 0 ≤ (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0] at h0; exact_mod_cast h0
      by_contra hlt
      have : (((tp pe.1).map (algebraMap ℚ Ck)).eval₂ (HahnSeries.C (Γ := ℤ) (R := Ck)) (p.φ R.x)).order = 0 := by
        omega
      exact HahnSeries.coeff_orderTop_ne (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, this]) hc
    rw [hord] at hpos
    have hj : 0 < -WithZero.log (Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1))) := by
      by_contra hle; push Not at hle; nlinarith
    have hlt : Place.val inp.C (.inl P) (algebraMap ℚ[X] (FF inp.C) (tp pe.1)) < 1 := by
      rw [← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have hmem : algebraMap ℚ[X] (OC inp.C) (tp pe.1) ∈ P.asIdeal :=
      (P.valuation_lt_one_iff_mem (K := FF inp.C) _).1 hlt
    obtain ⟨i, hi⟩ := listed_of_pi_mem F hS pe.1 hπm hπirr P hmem
    exact hun _ (by rw [resDivOf_s]; exact List.mem_map.2 ⟨pe, hpe, rfl⟩) _ (List.get_mem _ _) hi
  · simp


end Unlisted

end Risch.AlgC.M2
