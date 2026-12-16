import Risch.GC.K.G3b
import Risch.GC.K.Sep

/-!
# ADR 0029 stage G4a: principal divisors (D-S6)

A passing `checkPrin` certificate proves `D = E + (a)` for `a = δₐ⁻¹ Σ uₖ bₖ`:

* `a · a⁻¹ = 1` from the structure constants (`prodCoords` is G1's `cmul`), so `a ≠ 0` and `a` is a
  unit at every place no witness names;
* at a listed finite place, an exact `ordFin` is the true order (the denominator's order is exact,
  and so is the numerator's below the precision: `order_eq_of_sord`);
* at an infinite place (all are listed), an exact `ordInf` is the true order, through `phiInf`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly IsDedekindDomain

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-! ## Generic facts -/

section Generic

/-- **Exact orders through an exact denominator.** If `z · Q = S` with `ord Q = o` and `ord S = k`,
then `ord z = k − o`. -/
lemma orderTop_eq_of_mul {Kc : Type} [Field Kc] {z : LaurentSeries Kc} {Q S : PowerSeries Kc} {o k : ℕ}
    (hQ : Q.order = o) (hS : S.order = k) (hz : z * ofPS Kc Q = ofPS Kc S) :
    z.orderTop = (((k : ℤ) - o : ℤ) : WithTop ℤ) := by
  have h := congrArg HahnSeries.orderTop hz
  rw [HahnSeries.orderTop_mul, orderTop_ofPS hQ, orderTop_ofPS hS] at h
  revert h
  cases z.orderTop with
  | top => simp
  | coe a =>
    intro h
    rw [← WithTop.coe_add, WithTop.coe_inj] at h
    rw [WithTop.coe_inj]; omega

/-- A valuation pinned by the bridge at every level is `exp (−t)`. -/
lemma val_eq_of_bridge {x : WithZero (Multiplicative ℤ)} {t : ℤ}
    (h : ∀ k : ℤ, x ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ (t : WithTop ℤ)) :
    x = WithZero.exp (-t) := by
  have hle : x ≤ WithZero.exp (-t) := (h (-t)).2 (by simp)
  have hnot : ¬ x ≤ WithZero.exp (-t - 1) := fun hx => by
    have := (h (-t - 1)).1 hx
    rw [WithTop.coe_le_coe] at this; omega
  have hx0 : x ≠ 0 := fun h0 => hnot (h0 ▸ zero_le)
  rw [← WithZero.exp_log hx0] at hle hnot ⊢
  rw [WithZero.exp_le_exp] at hle hnot
  rw [WithZero.exp_inj]  -- `log x = -t`
  omega

end Generic

/-! ## `a · a⁻¹ = 1` -/

section Unit

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma vecL_ext {u v : List (Poly K)} (h : ∀ i < C.n, lget u i = lget v i) : vecL B C u = vecL B C v := by
  simp only [vecL]
  exact Finset.sum_congr rfl fun i _ => by rw [h i i.2]

lemma vecL_lscale (a : (Poly K)) (u : List (Poly K)) :
    vecL B C (lscale a u) = ιA (CPolynomial.toPoly a) * vecL B C u := by
  simp only [vecL, Finset.mul_sum, lget_lscale, CPolynomial.toPoly_mul, Algebra.smul_def]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]

lemma leqN_spec {n : ℕ} {u v : List (Poly K)} (h : leqN n u v = true) : ∀ i < n, lget u i = lget v i := by
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1.1

/-- `vecL u · vecL u' = δ δ'` from the structure-constant check. -/
lemma vecL_mul_of_leqN {mc : MaxCert K} (hmax : BasisFacts C B mc) {u u' : List (Poly K)} {δ δ' : (Poly K)}
    (h : leqN C.n (prodCoords C.n mc u u') (lscale (δ * δ') mc.one) = true) :
    vecL B C u * vecL B C u' = ιA (CPolynomial.toPoly δ) * ιA (CPolynomial.toPoly δ') := by
  rw [← vecL_cmul hmax, show cmul mc C.n u u' = prodCoords C.n mc u u' from rfl, vecL_ext (leqN_spec h),
    vecL_lscale, vecL_one hmax, mul_one, CPolynomial.toPoly_mul, map_mul]

end Unit

/-! ## Exact orders at a finite place -/

section Fin

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
  (hmax : BasisFacts C B mc) {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

local notation "ιA" => algebraMap (Polynomial K) (FF C)

include hmax hμm hε in
/-- An exact `ordFin` is the true order. -/
lemma ord_of_ordFin {δ : (Poly K)} (hδ : CPolynomial.toPoly δ ≠ 0) {u : List (Poly K)} {t : ℤ}
    (h : ordFin C B δ w u = some t) :
    (ε (vecL B C u / ιA (CPolynomial.toPoly δ))).orderTop = (t : WithTop ℤ) := by
  unfold ordFin at h
  generalize hfb : finBand C B δ w 0 u = fb at h
  obtain ⟨lo, num, ok⟩ := fb
  simp only [finBand, Prod.mk.injEq] at hfb
  obtain ⟨rfl, rfl, rfl⟩ := hfb
  simp only at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hD, hd⟩, -⟩, hk⟩ := hc
  rw [Option.some_inj] at h
  rw [← h, orderTop_eq_of_mul (order_qSer hμm δ hD hd) (order_eq_of_sord hμm (approx_num hmax hμm hε u) hk)
    (eps_mul_qSer hmax hε u hδ)]
  congr 1

end Fin

/-! ## Exact orders at an infinite place -/

section Inf

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {Bi : OrderBasis K} {w : (PlaceWK K W)}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck S C.atInf Bi pXK w)

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

include hμm pc hε in
/-- The exact order at an infinite place, through the identity `φ(b)·t^S·Q̃ = vecL powBK (K := K) a`. -/
lemma ord_inf_exact (b : FF C) (S : ℤ) (a : List (Poly K)) (Qt : K[X]) (hQ0 : Qt.coeff 0 ≠ 0)
    (hid : phiInf C b * xF C.atInf ^ S * ιI Qt = vecL (powBK (K := K) C.atInf.n) C.atInf a)
    (hk : sord w.μ w.ys.length (w.elemSeries C.atInf (powBK (K := K) C.n) (max (w.M + 1) (w.ys.length + 1)) a).1 <
      w.ys.length) :
    (ε (phiInf C b)).orderTop = ((((sord w.μ w.ys.length
      (w.elemSeries C.atInf (powBK (K := K) C.n) (max (w.M + 1) (w.ys.length + 1)) a).1 : ℕ) : ℤ) - w.e * S : ℤ) :
        WithTop ℤ) := by
  have hmul : ε (phiInf C b) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) = ofPS (Kμ w.μ) (numP hε a) := by
    rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid, eps_vecL_powB]
  have hord := order_eq_of_sord hμm (approx_numP hμm hε (T := max (w.M + 1) (w.ys.length + 1)) (by omega) a) hk
  have hn : C.atInf.n = C.n := rfl
  rw [hn] at hord
  have h := congrArg HahnSeries.orderTop hmul
  rw [HahnSeries.orderTop_mul, orderTop_den hε pc S Qt hQ0, orderTop_ofPS hord] at h
  revert h
  cases (ε (phiInf C b)).orderTop with
  | top => simp
  | coe c =>
    intro h
    rw [← WithTop.coe_add, WithTop.coe_inj] at h
    rw [WithTop.coe_inj]; omega

end Inf

/-! ## Assembly -/

section Assembly

lemma mem_zip3 {α β γ : Type*} (l1 : List α) (l2 : List β) (l3 : List γ) (k : ℕ) (hk : k < l1.length)
    (h2 : l2.length = l1.length) (h3 : l3.length = l1.length) (d2 : β) (d3 : γ) :
    ((l1[k], l2.getD k d2), l3.getD k d3) ∈ (l1.zip l2).zip l3 := by
  rw [List.mem_iff_getElem]
  refine ⟨k, by simp [List.length_zip, h2, h3, hk], ?_⟩
  simp [List.getElem_zip, List.getElem?_eq_getElem (h2 ▸ hk), List.getElem?_eq_getElem (h3 ▸ hk)]

lemma val_eq_one_of_le {x y : WithZero (Multiplicative ℤ)} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) :
    x = 1 :=
  le_antisymm hx (calc 1 = x * y := h.symm
    _ ≤ x * 1 := mul_le_mul' le_rfl hy
    _ = x := mul_one x)

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

/-- The coordinates `u` as a one-column matrix: its column is `u`. -/
lemma vecL_colN_single (B : OrderBasis K) (u : List (Poly K)) :
    vecL B C (colN (u.map fun c => [c]) C.n 0) = vecL B C u := by
  refine vecL_ext fun i hi => ?_
  rw [lget_colN _ _ _ _ hi]
  simp only [mget, lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases u[i]? <;> simp

/-- `checkPrin`'s checks after the support check (a proof helper: ADR 0054's closed-form entry
point `checkPrinP` has the same checks). -/
def checkPrinRest (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (s : (WSuppK K W)) (mD mE : Mults)
    (pc : PCert K) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma checkPrin_eq (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (mD mE : Mults) (pc : PCert K) :
    checkPrinK S C B mc Bi mci s mD mE pc =
      (checkSuppK S C B mc Bi mci s && checkPrinRest C B mc s mD mE pc) := by
  simp only [checkPrinK, checkPrinRest, Bool.and_assoc]

/-- D-S6 from `SuppFacts` and `checkPrin`'s checks after the support check (ADR 0054). -/
theorem prin_sound_of (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (mD mE : Mults) (pc : PCert K) (hs : SuppFacts S C B mc Bi mci s)
    (h : checkPrinRest C B mc s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  simp only [checkPrinRest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmD, hmE⟩, -⟩, -⟩, -⟩, -⟩, hleq⟩, hfinO⟩, hinfO⟩ := h
  obtain ⟨hBF, hBspan, hBi, hfib, hfi, hπ, -⟩ := id hs
  have hmax := hBF
  obtain ⟨D, hD⟩ := wdiv_exists_of C B mc Bi mci s mD hs hmD
  obtain ⟨E, hE⟩ := wdiv_exists_of C B mc Bi mci s mE hs hmE
  set δ := piPow (s.fins.map (·.π)) pc.aexp with hδdef
  set δ' := piPow (s.fins.map (·.π)) pc.aexp' with hδ'def
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib pc.aexp
  have hδ' := toPoly_piPow_ne_zero hmax s.fins hfib pc.aexp'
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have hδA' : ιA (CPolynomial.toPoly δ') ≠ 0 :=
    fun h0 => hδ' (algebraMap_injective C (h0.trans (map_zero _).symm))
  -- `a · a' = 1`
  set a' := vecL B C pc.u' / ιA (CPolynomial.toPoly δ')
  have hunit : aElem C B s pc * a' = 1 := by
    rw [aElem, div_mul_div_comm, vecL_mul_of_leqN hmax hleq, div_self (mul_ne_zero hδA hδA')]
  have ha0 : aElem C B s pc ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  obtain ⟨-, hl2D, hl3D⟩ := checkMults_spec hmD
  obtain ⟨hl1E, hl2E, hl3E⟩ := checkMults_spec hmE
  obtain ⟨hl1D, -, -⟩ := checkMults_spec hmD
  refine ⟨D, E, hD, hE, ha0, fun p => ?_⟩
  rw [show D p = wdivFun C s mD p from congrFun hD p, show E p = wdivFun C s mE p from congrFun hE p]
  rcases p with v | w
  · by_cases hn : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal
    · obtain ⟨fw, hfw, w, hw, hPl⟩ := hn
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hw
      rw [wdivFun_inl_of C hs hmD k hk i' hi' v hPl, wdivFun_inl_of C hs hmE k hk i' hi' v hPl]
      have hfwk := hfib _ (List.getElem_mem hk)
      obtain ⟨v₀, ε₀, hε₀, -, huniq, hbr⟩ := val_bridge_of C B mc hBF s.fins[k] hfwk ⟨i', hi'⟩
      obtain rfl : v = v₀ := (huniq v).1 hPl
      have pcw := placeCheck_of ((checkFibre_spec hfwk).1 _ (List.getElem_mem hi'))
      have : Fact (Irreducible (CPolynomial.toPoly s.fins[k].places[i'].μ)) :=
        ⟨S.sound _ _ pcw.μIrr⟩
      have hO := hfinO _ (mem_zip3 s.fins mD.fin mE.fin k hk hl1D hl1E [] [])
        _ (mem_zip3 s.fins[k].places _ _ i' hi' (hl2D k hk) (hl2E k hk) 0 0)
      have hord : (ε₀ (aElem C B s pc)).orderTop = _ :=
        ord_of_ordFin hmax (monic_of_lc pcw.μlc) hε₀ hδ hO
      rw [val_eq_of_bridge (x := Place.val C (.inl v) (aElem C B s pc))
        (t := (mD.fin.getD k []).getD i' 0 - (mE.fin.getD k []).getD i' 0) (fun j => by rw [hbr, hord])]
      congr 1; ring
    · push Not at hn
      rw [wdivFun_inl_zero C v hn, wdivFun_inl_zero C v hn, sub_zero, WithZero.exp_zero]
      have hv1 := val_piPow_unlisted hmax s.fins hfib pc.aexp v hn
      have hv1' := val_piPow_unlisted hmax s.fins hfib pc.aexp' v hn
      simp only [Place.val] at hv1 hv1' ⊢
      have hx : v.valuation (FF C) (aElem C B s pc) ≤ 1 := by
        rw [aElem, map_div₀, hv1, div_one]
        exact HeightOneSpectrum.valuation_le_one v (zOC hmax pc.u)
      have hx' : v.valuation (FF C) a' ≤ 1 := by
        rw [map_div₀, hv1', div_one]
        exact HeightOneSpectrum.valuation_le_one v (zOC hmax pc.u')
      exact val_eq_one_of_le hx hx' (by rw [← map_mul, hunit, map_one])
  · obtain ⟨i', hi', hPl⟩ := inf_listed_of C hs w
    rw [wdivFun_inr_of C hs hmD i' hi' w hPl, wdivFun_inr_of C hs hmE i' hi' w hPl]
    obtain ⟨w₀, ε₀, hε₀, -, huniq, hbr⟩ := val_bridge_inf_of C Bi mci hBi s.inf hπ hfi ⟨i', hi'⟩
    obtain rfl : w = w₀ := (huniq w).1 hPl
    have pcw : PlaceCheck S C.atInf Bi pXK s.inf.places[i'] := by
      have := placeCheck_of ((checkFibre_spec hfi).1 _ (List.getElem_mem hi')); rwa [hπ] at this
    have : Fact (Irreducible (CPolynomial.toPoly s.inf.places[i'].μ)) :=
      ⟨S.sound _ _ pcw.μIrr⟩
    have hO := hinfO _ (mem_zip3 s.inf.places mD.inf mE.inf i' hi' hl3D hl3E 0 0)
    -- unfold `ordInf`
    unfold ordInf at hO
    generalize hic : infCoords C B (pc.u.map fun c => [c]) δ [0] = SA at hO
    obtain ⟨S, As⟩ := SA
    simp only at hO
    split_ifs at hO with hk
    rw [Option.some_inj] at hO
    set Q := δ * denExcept B C.n C.n
    have hQ : CPolynomial.toPoly Q ≠ 0 := by
      rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
    have hn0 : 0 < C.n := by have := (hmax.order).valid.2; omega
    have hid := phiInf_basis C hmax (pc.u.map fun c => [c]) δ hδ [0] 0 hn0
    rw [hic] at hid
    simp only [List.getD_cons_zero, zpow_zero, one_mul, vecL_colN_single] at hid
    have hord := ord_inf_exact (monic_of_lc pcw.μlc) hε₀ pcw (aElem C B s pc) S (As.getD 0 [])
      _ (coeff_zero_recip Q hQ) hid hk
    rw [hO] at hord
    rw [val_eq_of_bridge (x := Place.val C (.inr w) (aElem C B s pc)) (t := mD.inf.getD i' 0 - mE.inf.getD i' 0)
      (fun j => by rw [hbr, hord])]
    congr 1; ring

variable (S) in
/-- **D-S6 (G4a).** A passing principal-divisor certificate proves `D = E + (a)`. -/
theorem prin_sound (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (mD mE : Mults) (pc : PCert K) (h : checkPrinK S C B mc Bi mci s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  rw [checkPrin_eq, Bool.and_eq_true] at h
  exact prin_sound_of C B mc Bi mci s mD mE pc (checkSupp_facts C h.1) h.2

end Assembly

end Risch.GC.K
