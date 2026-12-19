import Risch.GC.C6c.PrinInv

/-!
# ADR 0065 C6c-2, toward S6: the kernel vector's function, and exact readings

* `genC`: a nonzero kernel vector gives `f = z_u/δ` with `div f = wdiv s m` (`rowsC_zero_iff`, then CG-1 at
  degree `0`: `principal_of_mem_LSub`).
* `ordFin_exactC`, `ordInf_exactC`: under `precC` the checker's readings return the order.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain Matrix
open Risch.AlgC (IrrCertSystem)
open Risch.AlgC.M2 (combUK monoUK extVK)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δs : List ℤ} {Bs : OrderBasis K}
  {mcs : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma vecL_combUK_ne (hmax : Risch.GC.K.BasisFacts C B mc) (M : ℕ)
    (v : Fin (unkC C.n M δs).length → K) (hv0 : v ≠ 0) :
    Risch.GC.K.vecL B C (combUK C.n (unkC C.n M δs) (extVK v)) ≠ 0 := by
  obtain ⟨c, hc'⟩ := Function.ne_iff.1 hv0
  have hx := coeff_combUK_getElemC (n := C.n) (M := M) (δs' := δs) (extVK v) c.1 c.2
  have hi := ((mem_unkC _ _ _ _).1 (List.getElem_mem c.2)).1
  simp only [extVK, c.2, dite_true, Fin.eta] at hx
  intro h0
  have hnil : Risch.GC.K.vecL B C [] = 0 := by simp [Risch.GC.K.vecL, lget]
  have := Risch.GC.K.lget_eq_of_vecL_eq hmax (h0.trans hnil.symm) _ hi
  rw [this, show lget ([] : List (Poly K)) _ = 0 from rfl, CPolynomial.toPoly_zero, coeff_zero] at hx
  exact hc' hx.symm

/-- **The kernel vector's function is the principal function.** -/
theorem genC (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    {m : Mults} (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true)
    (E : Risch.GC.K.Divisor C) (a : FF C) (hE : ⇑E = Risch.GC.K.wdivFun C s m) (ha : Risch.GC.K.PrincipalRel C E 0 a)
    (v : Fin (unkC C.n (boundC (deltaC s m).natDegree m) δs).length → K)
    (hv : prinMatC C B Bi δs s m *ᵥ v = 0) (hv0 : v ≠ 0) :
    Risch.GC.K.PrincipalRel C E 0
      (Risch.GC.K.vecL B C (combUK C.n (unkC C.n (boundC (deltaC s m).natDegree m) δs) (extVK v)) /
        ιA (tp (deltaC s m))) := by
  classical
  set u := combUK C.n (unkC C.n (boundC (deltaC s m).natDegree m) δs) (extVK v) with hu
  have hδ : tp (deltaC s m) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp (deltaC s m)) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  have hdeg : ∀ j < C.n, lget u j ≠ 0 → ((lget u j).natDegree : ℤ) + δs.getD j 0 ≤ boundC (deltaC s m).natDegree m :=
    fun j hj h0 => deg_combUK_leC (extVK v) j hj h0
  obtain ⟨hvalsF, hvalsI⟩ := (rowsC_zero_iff hA hs hm hp u hdeg).1 ((rows_of_ker hA hs hp v).1 hv)
  have hune := vecL_combUK_ne hs.fin _ v hv0
  set f := Risch.GC.K.vecL B C u / ιA (tp (deltaC s m)) with hf
  have hf0 : f ≠ 0 := div_ne_zero hune hδA
  have hmem : f ∈ Risch.GC.K.LSub C (-E) := by
    intro P
    rw [Finsupp.neg_apply, hE]
    rcases P with v' | w
    · by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
          Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v'.asIdeal
      · obtain ⟨k, hk, i, hi, hv'⟩ := hn
        rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v' hv']
        exact hvalsF k hk i hi v' hv'
      · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ Risch.GC.K.PlaceIs C w v'.asIdeal := by
          intro fw hfw w hw hP
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          exact hn ⟨k, hk, i, hi, hP⟩
        rw [Risch.GC.K.wdivFun_inl_zero C v' hun, neg_zero, WithZero.exp_zero, hf, div_eq_mul_inv,
          Risch.AlgC.M2.placeVal_mulK, Risch.AlgC.M2.placeVal_invK,
          Risch.GC.K.val_piPow_unlisted hs.fin s.fins hs.fibs _ v' hun, inv_one, mul_one]
        show v'.valuation (FF C) (Risch.GC.K.vecL B C u) ≤ 1
        rw [show Risch.GC.K.vecL B C u = algebraMap (Risch.GC.K.OC C) (FF C) (Risch.GC.K.zOC hs.fin u) from rfl,
          HeightOneSpectrum.valuation_of_algebraMap]
        exact v'.intValuation_le_one _
    · obtain ⟨⟨i, hi⟩, hw⟩ := Risch.AlgC.M4.P6.inf_listed hs w
      have h4 := hvalsI i hi w hw
      have hval := Risch.AlgC.M4.P6.val_poly_inf hs ⟨i, hi⟩ w hw _ hδ
      rw [Risch.GC.K.wdivFun_inr_of C hs hm i hi w hw, hf, div_eq_mul_inv, Risch.AlgC.M2.placeVal_mulK,
        Risch.AlgC.M2.placeVal_invK, hval, ← WithZero.exp_neg]
      simp only [List.get_eq_getElem] at hval ⊢
      calc Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL B C u) *
            WithZero.exp (-(((s.inf.places[i].e * (deltaC s m).natDegree : ℕ) : ℤ)))
          ≤ WithZero.exp ((s.inf.places[i]).e * ((boundC (deltaC s m).natDegree m : ℕ) : ℤ) -
              ((s.inf.places[i]).e * (((boundC (deltaC s m).natDegree m : ℕ) : ℤ) - (deltaC s m).natDegree) + m.inf.getD i 0)) *
            WithZero.exp (-(((s.inf.places[i].e * (deltaC s m).natDegree : ℕ) : ℤ))) := by gcongr
        _ = WithZero.exp (-m.inf.getD i 0) := by
          rw [← WithZero.exp_add]; congr 1; push_cast; ring
  have hdegE : C5c.Divisor.deg C (-E) = 0 := by
    rw [C5c.deg_neg, deg_eq_zero_of_principal hA E a ha, neg_zero]
  have hp' := C5c.principal_of_mem_LSub hA (-E) hdegE f hmem hf0
  refine ⟨hf0, fun P => ?_⟩
  have h1 := hp'.2 P
  rw [Risch.AlgC.M2.placeVal_invK, Finsupp.coe_zero, Pi.zero_apply, Finsupp.neg_apply, zero_sub, neg_neg] at h1
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub, ← inv_inv (Risch.GC.K.Place.val C P f), h1, ← WithZero.exp_neg]

/-- **`ordFin` is exact** under `precC`'s two band conditions. -/
theorem ordFin_exactC (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (k : ℕ) (hk : k < s.fins.length) (i : ℕ)
    (hi : i < s.fins[k].places.length) {δ : Poly K} (hδ : tp δ ≠ 0) (m : ℤ)
    (hok : (Risch.GC.K.finBand C B δ (s.fins[k].places[i]) (-m) []).2.2 = true)
    (hok0 : (Risch.GC.K.finBand C B δ (s.fins[k].places[i]) 0 []).2.2 = true) (u : List (Poly K)) (f : FF C)
    (hu : Risch.GC.K.vecL B C u = ιA (tp δ) * f)
    (hf : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal →
      Risch.GC.K.Place.val C (.inl v) f = WithZero.exp (-m)) :
    Risch.GC.K.ordFin C B δ (s.fins[k].places[i]) u = some m := by
  have hfw := hs.fibs _ (List.getElem_mem hk)
  have hw := placeFacts_fin hs (List.getElem_mem hk) (List.getElem_mem hi)
  have pcw := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (tp (s.fins[k].places[i]).μ)) := ⟨S.sound _ _ pcw.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pcw.μlc
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_of C B mc hs.fin s.fins[k] hfw ⟨i, hi⟩
  have hεw : Risch.GC.K.IsExpansion C (s.fins[k].places[i]) (RingEquiv.refl _) ε := hε
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  have hfz : f = Risch.GC.K.vecL B C u / ιA (tp δ) := by rw [hu, mul_div_cancel_left₀ _ hδA]
  have hzo : (ε f).orderTop = (m : WithTop ℤ) :=
    Risch.AlgC.M1.orderTop_of_val m (hf v0 ((huniq v0).2 rfl)) (hbr f)
  set w := s.fins[k].places[i] with hwdef
  have hok0' := hok0
  simp only [Risch.GC.K.finBand, Bool.and_eq_true, decide_eq_true_eq] at hok hok0'
  obtain ⟨⟨hD, hd⟩, hN⟩ := hok
  obtain ⟨-, hN0⟩ := hok0'
  have hq := Risch.GC.K.order_qSer (B := B) (C := C) hμm δ hD hd
  have hmul := Risch.GC.K.eps_mul_qSer hs.fin hεw u hδ
  rw [← hfz] at hmul
  have hnumT : (HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.numTrue hs.fin hεw u)).orderTop =
      ((m + ((sord w.μ (max (w.M + 1) (w.ys.length + 1)) (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1))
        (denExcept B C.n C.n) (w.xs (max (w.M + 1) (w.ys.length + 1)))) +
        sord w.μ (max (w.M + 1) (w.ys.length + 1)) (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) δ
        (w.xs (max (w.M + 1) (w.ys.length + 1)))) : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← hmul, HahnSeries.orderTop_mul, hzo, Risch.GC.K.orderTop_ofPS hq]; rfl
  obtain ⟨o, ho, hoeq⟩ : ∃ o : ℕ, (Risch.GC.K.numTrue hs.fin hεw u).order = o ∧
      (o : ℤ) = m + ((sord w.μ (max (w.M + 1) (w.ys.length + 1)) (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1))
        (denExcept B C.n C.n) (w.xs (max (w.M + 1) (w.ys.length + 1)))) +
        sord w.μ (max (w.M + 1) (w.ys.length + 1)) (sevalQ w.μ (max (w.M + 1) (w.ys.length + 1)) δ
        (w.xs (max (w.M + 1) (w.ys.length + 1)))) : ℕ) : ℤ) := by
    cases h : (Risch.GC.K.numTrue hs.fin hεw u).order with
    | top =>
      rw [PowerSeries.order_eq_top] at h
      rw [h, map_zero, HahnSeries.orderTop_zero] at hnumT
      exact absurd hnumT WithTop.top_ne_coe
    | coe o =>
      rw [Risch.GC.K.orderTop_ofPS h, WithTop.coe_inj] at hnumT
      exact ⟨o, rfl, hnumT⟩
  have hepos := pcw.e_pos
  push_cast at hN hN0
  have hkN : sord w.μ w.ys.length (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 = o :=
    Risch.GC.K.sord_eq_of_order hμm (Risch.GC.K.approx_num hs.fin hμm hεw u) ho (by omega) (by omega)
  unfold Risch.GC.K.ordFin Risch.GC.K.finBand
  simp only [sub_zero]
  rw [hkN, if_pos]
  · congr 1; push_cast; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hD, hd⟩, by push_cast; omega⟩, by omega⟩

lemma natDeg_zero_P : (0 : Poly K).natDegree = 0 := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero]

/-- **`infCoords`' shift is at most `kMaxC − deg Q`** for `u` of weight `≤ M`. -/
lemma infS_le (M : ℕ) (δ : Poly K) (u : List (Poly K)) (hn0 : 0 < C.n)
    (hdeg : ∀ j < C.n, lget u j ≠ 0 → ((lget u j).natDegree : ℤ) + δs.getD j 0 ≤ M) :
    (Risch.GC.K.infCoords C B (u.map fun c => [c]) δ [0]).1 ≤
      (kMaxC C B δs M : ℤ) - (δ * denExcept B C.n C.n).natDegree := by
  set inner : ℕ → ℕ := fun i => (List.range C.n).foldl (fun b j =>
    max b (((M : ℤ) - δs.getD j 0).toNat + (denExcept B C.n j).natDegree + (lget (B.num.getD j []) i).natDegree)) 0
    with hinner
  have hkM : ∀ i < C.n, inner i + C.infExp * i ≤ kMaxC C B δs M := fun i hi =>
    (Risch.AlgC.M1.le_foldl_max' (List.range C.n) (fun i => inner i + C.infExp * i) 0).2 i (List.mem_range.2 hi)
  have hcol : ∀ j i, i < C.n → lget (colN (u.map fun c => [c]) C.n j) i = if j = 0 then lget u i else 0 := by
    intro j i hi
    simp only [colN, lget, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases h : u[i]? <;> rcases j with _ | j <;> simp
  have hK : ∀ j < C.n, ((List.range C.n).foldl (fun a i => max a
      ((lget (numPolyL B C.n (colN (u.map fun c => [c]) C.n j)) i).natDegree + C.infExp * i)) 0 : ℕ)
      ≤ kMaxC C B δs M := by
    intro j hj
    refine Risch.AlgC.M1.foldl_max_le _ _ 0 _ (Nat.zero_le _) fun i hi => ?_
    have hi := List.mem_range.1 hi
    refine le_trans (Nat.add_le_add_right ?_ _) (hkM i hi)
    rw [numPolyL, C2.lget_numPolyL_foldl, CPolynomial.natDegree_toPoly, tp_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j' hj' => ?_
    have hj' := Finset.mem_range.1 hj'
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, hcol j j' hj']
    have hle : (((M : ℤ) - δs.getD j' 0).toNat + (denExcept B C.n j').natDegree +
        (lget (B.num.getD j' []) i).natDegree) ≤ inner i :=
      (Risch.AlgC.M1.le_foldl_max' (List.range C.n) (fun j => ((M : ℤ) - δs.getD j 0).toNat +
        (denExcept B C.n j).natDegree + (lget (B.num.getD j []) i).natDegree) 0).2 j' (List.mem_range.2 hj')
    split_ifs with hj0
    · by_cases hu0 : lget u j' = 0
      · rw [hu0, CPolynomial.toPoly_zero, zero_mul, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have := hdeg j' hj' hu0
        refine (Polynomial.natDegree_mul_le).trans ?_
        refine le_trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
        rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]
        omega
    · rw [CPolynomial.toPoly_zero, zero_mul, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
  simp only [Risch.GC.K.infCoords]
  refine Risch.AlgC.M1.foldl_max_le _ id _ _ ?_ fun x hx => ?_
  · rw [Risch.GC.K.getD_map_range _ _ hn0]
    have := hK 0 hn0
    simp only [List.map_map, Risch.GC.K.getD_map_range _ _ hn0, Function.comp, List.getD_cons_zero]
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    have := hK j hj
    have h0 : ([0] : List ℤ).getD j 0 = 0 := by rcases j with _ | j <;> simp
    simp only [id, List.map_map, Risch.GC.K.getD_map_range _ _ hj, Function.comp, h0]
    omega

/-- `wdiv` of the zero multiplicities is `0`. -/
lemma wdivFun_zeroOnK (s : Risch.GC.K.WSuppK K W) :
    Risch.GC.K.wdivFun C s (Risch.AlgC.M2.zeroOnK s) = ⇑(0 : Risch.GC.K.Divisor C) := by
  classical
  funext P
  rw [Finsupp.coe_zero, Pi.zero_apply]
  rcases P with v | w
  · simp only [Risch.GC.K.wdivFun]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨fm, hfm, hwk'⟩ := List.mem_flatMap.1 hwk
    have h2 : fm.2 ∈ (Risch.AlgC.M2.zeroOnK s).fin := (List.of_mem_zip (show (fm.1, fm.2) ∈ _ from hfm)).2
    simp only [Risch.AlgC.M2.zeroOnK, List.mem_map] at h2
    obtain ⟨fw, -, hfw⟩ := h2
    have h3 : wk.2 ∈ fm.2 := (List.of_mem_zip (show (wk.1, wk.2) ∈ _ from hwk')).2
    rw [← hfw, List.mem_map] at h3
    obtain ⟨_, -, h4⟩ := h3
    rw [← h4]; simp
  · simp only [Risch.GC.K.wdivFun]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    have h3 : wk.2 ∈ (Risch.AlgC.M2.zeroOnK s).inf := (List.of_mem_zip (show (wk.1, wk.2) ∈ _ from hwk)).2
    simp only [Risch.AlgC.M2.zeroOnK, List.mem_map] at h3
    obtain ⟨_, -, h4⟩ := h3
    rw [← h4]; simp

/-- **`ordInf` is exact** under `precC`'s bound through `kMaxC`. -/
theorem ordInf_exactC (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    {m : Mults} (hm : Risch.GC.K.checkMults s m = true) (E : Risch.GC.K.Divisor C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s m) (f : FF C) (hf : Risch.GC.K.PrincipalRel C E 0 f)
    (i : ℕ) (hi : i < s.inf.places.length) {δ : Poly K} (hδ : tp δ ≠ 0) (M : ℕ) (u : List (Poly K))
    (hdeg : ∀ j < C.n, lget u j ≠ 0 → ((lget u j).natDegree : ℤ) + δs.getD j 0 ≤ M)
    (hu : Risch.GC.K.vecL B C u = ιA (tp δ) * f)
    (hprec : ((s.inf.places[i]).e : ℤ) * ((kMaxC C B δs M : ℤ) - (δ * denExcept B C.n C.n).natDegree) +
      m.inf.getD i 0 < (s.inf.places[i]).ys.length) :
    Risch.GC.K.ordInf C B δ (s.inf.places[i]) u = some (m.inf.getD i 0) := by
  have hn0 : 0 < C.n := by have := (hs.fin.order).valid.2; omega
  have hc := placeFacts_inf hs (List.getElem_mem hi)
  rw [hs.piInf] at hc
  obtain ⟨w0, ε, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_inf_of C Bs mcs hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
  have hP : Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w0.1.asIdeal := (huniq w0).2 rfl
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  have hvu : Risch.GC.K.vecL B C u ≠ 0 := by rw [hu]; exact mul_ne_zero hδA hf.1
  have hE0 := wdivFun_zeroOnK (C := C) s
  -- the value of the element `ordInf` reads
  have hfz : f = Risch.GC.K.vecL B C u / ιA (tp δ) := by rw [hu, mul_div_cancel_left₀ _ hδA]
  have hcol : Risch.GC.K.vecL B C (colN (u.map fun c => [c]) C.n 0) = Risch.GC.K.vecL B C u := by
    simp only [Risch.GC.K.vecL]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [colN, lget, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
      Option.map_some, Option.getD_some]
    cases h : u[(j : ℕ)]? <;> simp
  have hid := Risch.GC.K.phiInf_basis C hs.fin (u.map fun c => [c]) δ hδ [0] 0 hn0
  rw [List.getD_cons_zero, zpow_zero, one_mul, hcol, ← hfz] at hid
  set Sx := (Risch.GC.K.infCoords C B (u.map fun c => [c]) δ [0]).1 with hSx
  set Q := δ * denExcept B C.n C.n with hQ
  have hQ0 : tp Q ≠ 0 := by
    rw [hQ, CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (Risch.GC.K.toPoly_denAll_ne_zero hs.fin)
  have hfv : Risch.GC.K.Place.val C (.inr w0) f = WithZero.exp (-(m.inf.getD i 0)) := by
    rw [hf.2, hE, Risch.GC.K.wdivFun_inr_of C hs hm i hi w0 hP, Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  have he := e_eq_eInf hs ⟨i, hi⟩ w0 hP
  simp only [List.get_eq_getElem] at he
  have hval : w0.1.valuation (FF C.atInf) (Risch.GC.K.infElem (C := C) B δ u) =
      WithZero.exp (-(m.inf.getD i 0) - (s.inf.places[i]).e * Sx) := by
    rw [Risch.GC.K.infElem, ← hid, map_mul, map_mul, map_zpow₀, C5c.val_xF_atInf,
      C5c.val_unit_inf w0 _ (Risch.GC.K.coeff_zero_recip Q hQ0), mul_one]
    change Risch.GC.K.Place.val C (.inr w0) f * _ = _
    rw [hfv, ← WithZero.exp_zsmul, ← WithZero.exp_add, he]
    congr 1; simp only [smul_eq_mul]; ring
  have hSle := infS_le (δs := δs) (B := B) M δ u hn0 hdeg
  rw [← hSx, ← hQ] at hSle
  have hepos := (Risch.GC.K.placeCheck_of hc).e_pos
  have hN1 : 0 < (s.inf.places[i]).ys.length := by
    have := (Risch.GC.K.placeCheck_of hc).unif.1; omega
  have hlen : (-(WithZero.log (w0.1.valuation (FF C.atInf) (Risch.GC.K.infElem (C := C) B δ u)))).toNat <
      (s.inf.places[i]).ys.length := by
    rw [hval, WithZero.log_exp]
    have : ((s.inf.places[i]).e : ℤ) * Sx ≤ (s.inf.places[i]).e * ((kMaxC C B δs M : ℤ) - Q.natDegree) :=
      mul_le_mul_of_nonneg_left hSle (by positivity)
    omega
  obtain ⟨t, ht⟩ := Risch.GC.K.ordInf_some_of_bound hs.fin hc w0.1 hP δ hδ u hvu hlen
  rw [ht, Risch.GC.K.ordInf_value_of hs hm (Risch.AlgC.M2.checkMults_zeroOnK s) E 0 hE hE0.symm f hf δ hδ u hu
    i hi t ht]
  simp [Risch.AlgC.M2.zeroOnK, List.getD_eq_getElem?_getD]

end Risch.GC.C6c
