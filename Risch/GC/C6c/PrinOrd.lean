import Risch.GC.C6c.PrinLin

/-!
# ADR 0065 C6c-2, toward S6: `prinOfC`'s conditions read valuations

Under `precC`, at a listed finite place `v` the finite conditions of `u` vanish iff `v(z_u/δ) ≤ exp(−m_v)`
(`condFin_zero_iff`); at a place `w` at infinity the conditions of `u` (on the accepted `Bi`, through
`t^M·φ(z_u) = Σ recip(uⱼ)·Biⱼ`) vanish iff `w(z_u) ≤ exp(e·M − lo)` (`condInf_zero_iff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]

section Zero

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]

/-- The conditions at a place with an expansion vanish iff the first `t` coefficients of the true series do. -/
lemma condVecB_zero_iff {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts D B mc)
    (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))] (hμm : (tp w.μ).Monic)
    {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε)
    (t : ℕ) (ht : t ≤ w.ys.length) (u : List (Poly K)) :
    (∀ r, (condVecB D B w t u).getD r 0 = 0) ↔
      ∀ k < t, PowerSeries.coeff k (Risch.GC.K.numTrue hmax hε u) = 0 := by
  have hd : 0 < w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (Fact.out : Irreducible (tp w.μ)).natDegree_pos
  have happ := Risch.GC.K.approx_num hmax hμm hε u
  have hnred : ∀ p : Poly K, nred w.μ p = 0 ↔ ∀ q < w.μ.natDegree, (nred w.μ p).coeff q = 0 := by
    intro p
    refine ⟨fun h q _ => by rw [h, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero],
      fun h => ?_⟩
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    ext q
    rw [Polynomial.coeff_zero, ← CPolynomial.coeff_toPoly]
    by_cases hq : q < w.μ.natDegree
    · exact h q hq
    · rw [CPolynomial.coeff_toPoly, Risch.GC.K.toPoly_nred hμm]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have := Polynomial.natDegree_modByMonic_lt (tp p) hμm (fun h1 =>
        (Fact.out : Irreducible (tp w.μ)).not_isUnit (h1 ▸ isUnit_one))
      rw [← CPolynomial.natDegree_toPoly] at this
      omega
  have hform : condVecB D B w t u = (List.range (t * w.μ.natDegree)).map fun r =>
      (nred w.μ (lget (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).1
        (r / w.μ.natDegree))).coeff (r % w.μ.natDegree) := by
    unfold condVecB resCoords
    exact Risch.AlgC.M2.flatMap_range_mapK _ hd (fun k q => (nred w.μ (lget (w.elemSeries D B
      (max (w.M + 1) (w.ys.length + 1)) u).1 k)).coeff q) t
  rw [hform]
  constructor
  · intro h k hk
    rw [← happ k (by omega), ← Risch.GC.K.ev_nred hμm, (hnred _).2 fun q hq => ?_, map_zero]
    have := h (k * w.μ.natDegree + q)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by nlinarith),
      Option.map_some, Option.getD_some, show (k * w.μ.natDegree + q) / w.μ.natDegree = k by
        rw [show k * w.μ.natDegree + q = q + w.μ.natDegree * k by ring, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt hq, zero_add],
      show (k * w.μ.natDegree + q) % w.μ.natDegree = q by
        rw [show k * w.μ.natDegree + q = q + w.μ.natDegree * k by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hq]] at this
    exact this
  · intro h r
    by_cases hr : r < t * w.μ.natDegree
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
      have hk : r / w.μ.natDegree < t := (Nat.div_lt_iff_lt_mul hd).2 hr
      have h0 : nred w.μ (lget (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).1
          (r / w.μ.natDegree)) = 0 := by
        rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, happ _ (by omega)]; exact h _ hk
      rw [h0, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

end Zero

section Fin

variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  {B : OrderBasis K} {mc : MaxCert K} {Bs : OrderBasis K} {mcs : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **The finite conditions read the valuation** at a listed place (under `finBand`'s `ok`). -/
theorem condFin_zero_iff (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (k : ℕ) (hk : k < s.fins.length) (i : ℕ)
    (hi : i < s.fins[k].places.length) {δ : Poly K} (hδ : tp δ ≠ 0) (m : ℤ)
    (hok : (Risch.GC.K.finBand C B δ (s.fins[k].places[i]) (-m) []).2.2 = true) (u : List (Poly K))
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal) :
    (∀ r, (condFinC C B δ (s.fins[k].places[i]) m u).getD r 0 = 0) ↔
      Risch.GC.K.Place.val C (.inl v) (Risch.GC.K.vecL B C u / ιA (tp δ)) ≤ WithZero.exp (-m) := by
  have hfw := hs.fibs _ (List.getElem_mem hk)
  have hw := placeFacts_fin hs (List.getElem_mem hk) (List.getElem_mem hi)
  have pcw := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (tp (s.fins[k].places[i]).μ)) := ⟨S.sound _ _ pcw.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pcw.μlc
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_of C B mc hs.fin s.fins[k] hfw ⟨i, hi⟩
  have hvv : v = v0 := (huniq v).1 hv
  subst hvv
  have hεw : Risch.GC.K.IsExpansion C (s.fins[k].places[i]) (RingEquiv.refl _) ε := hε
  set w := s.fins[k].places[i] with hwdef
  have hok' := hok
  simp only [Risch.GC.K.finBand, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨hD, hd⟩, hN⟩ := hok'
  rw [hbr, neg_neg, Risch.GC.K.orderTop_iff_of_mul (Risch.GC.K.order_qSer hμm δ hD hd)
    (Risch.GC.K.eps_mul_qSer hs.fin hεw u hδ) m]
  have hlo : (Risch.GC.K.finBand C B δ w (-m) []).1 =
      ((sord w.μ (max (w.M + 1) (w.ys.length + 1)) (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1))
        (denExcept B C.n C.n) (w.xs (max (w.M + 1) (w.ys.length + 1)))) +
        sord w.μ (max (w.M + 1) (w.ys.length + 1)) (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) δ
        (w.xs (max (w.M + 1) (w.ys.length + 1)))) : ℕ) : ℤ) + m := by
    simp only [Risch.GC.K.finBand]; push_cast; ring
  rw [condFinC_eq, condVecB_zero_iff hs.fin w hμm hεw _ (by rw [hlo]; push_cast at hN; omega) u]
  rw [hlo]
  constructor
  · intro h j hj; exact h j (by push_cast at hj; omega)
  · intro h j hj; exact h j (by push_cast; omega)

end Fin

section Inf

variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δs : List ℤ} {Bs : OrderBasis K}
  {mcs : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

lemma tp_recip_zero (k : ℕ) : tp (recip (0 : Poly K) k) = 0 := by
  rw [tp_recip]; simp

/-- **`Σ recip(uⱼ)·Biⱼ = t^M·φ(z_u)`** on the accepted bases, for `u` of weight `≤ M`. -/
lemma vecL_uStarC_eq (hA : AC.checkAccept C B mc Bi mci δs = true) (M : ℕ) (u : List (Poly K))
    (hdeg : ∀ j < C.n, lget u j ≠ 0 → ((lget u j).natDegree : ℤ) + δs.getD j 0 ≤ M) :
    Risch.GC.K.vecL Bi C.atInf (uStarC C.n M δs u) =
      xF C.atInf ^ M * Risch.GC.K.phiInf C (Risch.GC.K.vecL B C u) := by
  have hmax : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis
    (Risch.GC.K.checkMaxAt_of_checkMax (C5c.accept_checkMax hA))
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci := Risch.GC.K.checkMaxAt_basis (C5c.accept_checkMaxAt_inf hA)
  obtain ⟨-, hδ0, hδ1⟩ := C5c.accept_delta_facts hA
  have hδnn : ∀ j < C.n, 0 ≤ δs.getD j 0 := fun j hj => by
    rcases hδ1 j hj with rfl | h
    · have : δs.getD 0 0 = δs.getD 0 1 := by
        cases δs with
        | nil => simp at hδ0
        | cons a l => rfl
      rw [this, hδ0]
    · omega
  have hT : xF C.atInf ≠ 0 := C5c.xF_atInf_ne_zero C
  simp only [Risch.GC.K.vecL, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) < C.n := j.2
  have hlget : lget (uStarC C.n M δs u) j = recip (lget u j) (((M : ℤ) - δs.getD j 0).toNat) := by
    unfold uStarC
    rw [lget, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rw [hlget, Risch.GC.K.bv_eq_elem hmaxI, Risch.GC.K.bv_eq_elem hmax]
  by_cases h0 : lget u j = 0
  · rw [h0, tp_recip_zero, CPolynomial.toPoly_zero, zero_smul, zero_smul, map_zero, mul_zero]
  have hd := hdeg j hj h0
  set k := ((M : ℤ) - δs.getD j 0).toNat with hk
  have hkM : (k : ℤ) + δs.getD j 0 = M := by
    rw [hk, Int.toNat_of_nonneg (by have := hδnn j hj; omega)]; ring
  have hdk : (tp (lget u j)).natDegree ≤ k := by
    rw [← CPolynomial.natDegree_toPoly]; omega
  have hrec := Risch.GC.K.phiInf_recip C (lget u j) k hdk
  have hel : Risch.GC.K.phiInf C (B.elem C j) = algebraMap (RatFunc K) (FF C.atInf)
      ((RatFunc.X : RatFunc K) ^ (-(δs.getD j 0))) * Bi.elem C.atInf j := by
    have := C5c.phiInf_elem hA j
    rwa [KR.elemR_eq_elem, KR.elemR_eq_elem] at this
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hrec, hel]
  have hX : algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δs.getD j 0))) =
      (xF C.atInf ^ (δs.getD j 0))⁻¹ := by rw [map_zpow₀, zpow_neg]; rfl
  rw [hX]
  have hM' : xF C.atInf ^ M = xF C.atInf ^ k * xF C.atInf ^ (δs.getD j 0) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hT, hkM]
  rw [hM']
  field_simp

/-- **The conditions at infinity read the valuation** (under `precC`'s band bounds). -/
theorem condInf_zero_iff (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    (i : ℕ) (hi : i < s.inf.places.length) (M : ℕ) (lo : ℤ)
    (hok1 : sord (s.inf.places[i]).μ (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
      ((s.inf.places[i]).elemSeries C.atInf Bi
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1)) []).2 <
      max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
    (hok2 : ((sord (s.inf.places[i]).μ (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
      ((s.inf.places[i]).elemSeries C.atInf Bi
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1)) []).2 : ℕ) : ℤ) + lo ≤
      (s.inf.places[i]).ys.length)
    (u : List (Poly K)) (hdeg : ∀ j < C.n, lget u j ≠ 0 → ((lget u j).natDegree : ℤ) + δs.getD j 0 ≤ M)
    (w : Risch.GC.K.InfPlace C) (hw : Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal) :
    (∀ r, (condAtInfC C.atInf Bi (s.inf.places[i]) lo (uStarC C.n M δs u)).getD r 0 = 0) ↔
      Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL B C u) ≤
        WithZero.exp ((s.inf.places[i]).e * (M : ℤ) - lo) := by
  have hc := placeFacts_inf hs (List.getElem_mem hi)
  rw [hs.piInf] at hc
  have pc := Risch.GC.K.placeCheck_of hc
  have : Fact (Irreducible (tp (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨w0, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_inf_of C Bs mcs hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
  obtain rfl : w = w0 := (huniq w).1 hw
  have hε' : Risch.GC.K.IsExpansion C.atInf (s.inf.places[i]) (RingEquiv.refl _) ε := hε
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci := Risch.GC.K.checkMaxAt_basis (C5c.accept_checkMaxAt_inf hA)
  set wp := s.inf.places[i] with hwp
  set o := sord wp.μ (max (wp.M + 1) (wp.ys.length + 1))
      (wp.elemSeries C.atInf Bi (max (wp.M + 1) (wp.ys.length + 1)) []).2 with ho
  have hQ : (Risch.GC.K.rhoW wp (tp (denExcept Bi C.atInf.n C.atInf.n))).order = (o : ℕ∞) :=
    Risch.GC.K.order_eq_of_sord hμm (Risch.GC.K.approx_sevalQ hμm le_rfl _ (Risch.GC.K.approx_xs wp _)) hok1
  have hz : ε (Risch.GC.K.vecL Bi C.atInf (uStarC C.n M δs u)) *
      ofPS (Risch.GC.K.Kμ wp.μ) (Risch.GC.K.rhoW wp (tp (denExcept Bi C.atInf.n C.atInf.n))) =
      ofPS (Risch.GC.K.Kμ wp.μ) (Risch.GC.K.numTrue hmaxI hε' (uStarC C.n M δs u)) := by
    rw [Risch.GC.K.numTrue, map_mul, Risch.GC.K.ofPS_sigma, ← Risch.GC.K.eps_algebraMap hε']
    rfl
  rw [condAtInfC_eq, condVecB_zero_iff hmaxI wp hμm hε' _ (by omega) _]
  have step : (∀ k < ((o : ℤ) + lo).toNat, PowerSeries.coeff k (Risch.GC.K.numTrue hmaxI hε' (uStarC C.n M δs u)) = 0)
      ↔ (lo : WithTop ℤ) ≤ (ε (Risch.GC.K.vecL Bi C.atInf (uStarC C.n M δs u))).orderTop := by
    rw [Risch.GC.K.orderTop_iff_of_mul hQ hz lo]
    constructor
    · intro h j hj; exact h j (by omega)
    · intro h j hj; exact h j (by omega)
  rw [step, vecL_uStarC_eq hA M u hdeg, map_mul, map_pow, HahnSeries.orderTop_mul,
    Risch.AlgC.M4.P6.orderTop_npowP, Risch.GC.K.orderTop_t hε' pc, hbr]
  cases h : (ε (Risch.GC.K.phiInf C (Risch.GC.K.vecL B C u))).orderTop with
  | top => simp
  | coe o' =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    simp only [nsmul_eq_mul]
    constructor <;> intro h <;> nlinarith

end Inf

end Risch.GC.C6c
