import Risch.AlgC.M4.P6.PrinKerP

/-!
# ADR 0062 P6-S6 (completeness): `prinOfP`'s kernel

- `mulVec_prinP`: the matrix applied to `v` is the rows of `combUK v`;
- `rowsP_zero_iff`: the rows of a weight-`≤ M` element vanish iff its values at the listed places are within bounds;
- `prinP_kernel_ne`: a principal divisor gives a nonzero kernel vector;
- `eq_const_of_noPolesP`: `L(0) = K` on P (`weight_le_of_val` with `M = 0`);
- `prinP_gen`: any nonzero kernel vector is `δ·q·a`, `q ∈ K*`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.GC.K Risch.Linear Polynomial Risch.AlgC.M2 IsDedekindDomain Matrix
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `prinOfP`'s column map. -/
def colP (C : Curve K) (s : WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) : List K :=
  condAllK C s m u ++ condInfP C s m M dδ u

/-- `prinOfP`'s matrix. -/
def prinMatP (C : Curve K) (s : WSuppK K W) (m : Mults) (M dδ : ℕ) (us : List (ℕ × ℕ)) :
    Matrix (Fin (colP C s m M dδ (monoUK C.n 0 0)).length) (Fin us.length) K :=
  fun r c => ((us.map fun c => colP C s m M dδ (monoUK C.n c.1 c.2)).getD c []).getD r 0

lemma mulVec_prinP (C : Curve K) (s : WSuppK K W) (m : Mults) (M dδ : ℕ) (us : List (ℕ × ℕ))
    (hL : LinLK C.n us (colP C s m M dδ)) (v : Fin us.length → K) (r) :
    (prinMatP C s m M dδ us *ᵥ v) r = (colP C s m M dδ (combUK C.n us (extVK v))).getD r 0 := by
  rw [hL.2]
  simp only [Matrix.mulVec, dotProduct, prinMatP]
  rw [← Fin.sum_univ_eq_sum_range (fun c => extVK v c * _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [extVK, c.2, dite_true, Fin.eta]
  rw [mul_comm]
  congr 2
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getD_eq_getElem _ _ c.2]

lemma unkP_bound (n M : ℕ) : ∀ c < (unkP n M).length,
    ((unkP n M).getD c (0, 0)).1 + ((unkP n M).getD c (0, 0)).2 ≤ M := fun c hc => by
  rw [List.getD_eq_getElem _ _ hc]
  exact ((mem_unkP n M _).1 (List.getElem_mem hc)).2

section Supp

variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- The precision clauses at infinity, read as `condInfP`'s band bound. -/
lemma precPP_band {m : Mults} (hm : checkMults s m = true) (hp : precPP C s m = true) :
    ∀ wm ∈ s.inf.places.zip m.inf,
      (((boundOfP C s m : ℕ) : ℤ) - (deltaP s m).natDegree + wm.2).toNat ≤ wm.1.ys.length := by
  intro wm hwm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwm
  obtain ⟨-, -, h3⟩ := checkMults_spec hm
  have hi' : i < s.inf.places.length := by simp at hi; omega
  have := (precPP_inf hm hp i hi').2
  rw [List.getElem_zip]
  rw [List.getD_eq_getElem _ _ (by omega)] at this
  simp only
  omega

/-- The columns are linear. -/
lemma linL_colP (hs : SuppFacts S C B mc Bi mci s) (hmaxP : BasisFacts C (powBK C.n) (mcPowP C)) {mcI : MaxCert K}
    (hmaxI : BasisFacts C.atInf (powBK C.atInf.n) mcI) {m : Mults} (hm : checkMults s m = true)
    (hp : precPP C s m = true) :
    LinLK C.n (unkP C.n (boundOfP C s m)) (colP C s m (boundOfP C s m) (deltaP s m).natDegree) :=
  linLK_append (linL_condAllK hs hmaxP m (precPP_fin hp) _)
    (linL_condInfP hs hmaxI m _ _ (precPP_band hm hp) _ (unkP_bound _ _))

/-- **The rows read the values** (an element of weight `≤ M`). -/
lemma rowsP_zero_iff (hs : SuppFacts S C B mc Bi mci s) (hmaxP : BasisFacts C (powBK C.n) (mcPowP C))
    {mcI : MaxCert K} (hmaxI : BasisFacts C.atInf (powBK C.atInf.n) mcI) (hE : C.infExp = 1) {m : Mults}
    (hm : checkMults s m = true) (hp : precPP C s m = true) (u : List (Poly K))
    (hdeg : ∀ k < C.n, lget u k ≠ 0 → (lget u k).natDegree + k ≤ boundOfP C s m) :
    (∀ r, (colP C s m (boundOfP C s m) (deltaP s m).natDegree u).getD r 0 = 0) ↔
      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (OC C)),
        PlaceIs C (s.fins[k].places[i]) v.asIdeal →
          Place.val C (.inl v) (vecL (powBK C.n) C u) ≤ WithZero.exp (-(tWK s m k i : ℤ))) ∧
      (∀ i (hi : i < s.inf.places.length) (w : InfPlace C), PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
        Place.val C (.inr w) (vecL (powBK C.n) C u) ≤
          WithZero.exp ((boundOfP C s m : ℤ) -
            (((boundOfP C s m : ℕ) : ℤ) - (deltaP s m).natDegree + m.inf.getD i 0).toNat)) := by
  obtain ⟨-, -, h3⟩ := checkMults_spec hm
  rw [colP, allZero_append, condAllK_zero_iff hs hmaxP m hm (precPP_fin hp) u, condInfP, allZero_flatMap]
  refine and_congr Iff.rfl ⟨fun h i hi w hw => ?_, fun h wm hwm => ?_⟩
  · have hmem : (s.inf.places[i], m.inf.getD i 0) ∈ s.inf.places.zip m.inf := by
      refine List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip, h3]; omega, ?_⟩
      rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega)]
    have hb := h _ hmem
    exact (condInfBlock_iff hs hmaxI ⟨i, hi⟩ (precPP_inf hm hp i hi).1 w hw u _ hdeg _
      (precPP_band hm hp _ hmem) hE).1 hb
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwm
    have hi' : i < s.inf.places.length := by simp at hi; omega
    rw [List.getElem_zip]
    obtain ⟨w, -, -, -, huniq, -⟩ := val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi'⟩
    have hw : PlaceIs C.atInf (s.inf.places.get ⟨i, hi'⟩) w.1.asIdeal := (huniq w).2 rfl
    have hband := precPP_band hm hp _ hwm
    rw [List.getElem_zip] at hband
    refine (condInfBlock_iff hs hmaxI ⟨i, hi'⟩ (precPP_inf hm hp i hi').1 w hw u _ hdeg _ hband hE).2 ?_
    have := h i hi' w hw
    rwa [List.getD_eq_getElem _ _ (by omega)] at this

/-- The hypotheses of P6-S6 on the curve and support (bundled). -/
structure CtxP (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) : Prop where
  hs : SuppFacts S C B mc Bi mci s
  hC : ClassPShape C
  hsq : (topF C.n C.toPoly).Separable
  hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))
  hmaxP : BasisFacts C (powBK C.n) (mcPowP C)
  hspan : OrderBasis.span C (powBK C.n) = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C))
  hmaxI : BasisFacts C.atInf (powBK C.atInf.n) (mcPowP C.atInf)

lemma CtxP.hE {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W} (hc : CtxP S C B mc Bi mci s) :
    C.infExp = 1 := Risch.AlgC.M4.infExp_eq_one C hc.hC hc.hsq

lemma boundOfP_ge {C : Curve K} {s : WSuppK K W} {m : Mults} (i : ℕ) (hi : i < m.inf.length) :
    ((deltaP s m).natDegree : ℤ) - m.inf.getD i 0 ≤ boundOfP C s m := by
  have h1 : minInfP m ≤ m.inf.getD i 0 := by
    rw [List.getD_eq_getElem _ _ hi]
    unfold minInfP
    have := Risch.GC.K.le_foldl_max_list (m.inf.map (- ·)) 0
    have key : ∀ (l : List ℤ) (a : ℤ), l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons b l ih =>
        intro a
        obtain ⟨h1, h2⟩ := ih (min a b)
        refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h1.trans (min_le_right _ _)
        · exact h2 x hx
    exact (key m.inf 0).2 _ (List.getElem_mem hi)
  unfold boundOfP boundPrinP
  omega

lemma boundOfP_ge0 {C : Curve K} {s : WSuppK K W} {m : Mults} :
    ((deltaP s m).natDegree : ℤ) ≤ boundOfP C s m := by
  have h1 : minInfP m ≤ 0 := by
    unfold minInfP
    have key : ∀ (l : List ℤ) (a : ℤ), l.foldl min a ≤ a := by
      intro l; induction l with
      | nil => intro a; simp
      | cons b l ih => intro a; exact (ih _).trans (min_le_left _ _)
    exact key _ _
  unfold boundOfP boundPrinP
  omega

/-- **A principal divisor gives a nonzero kernel vector** of `prinOfP`'s matrix. -/
theorem prinP_kernel_ne (hc : CtxP S C B mc Bi mci s) {m : Mults} (hm : checkMults s m = true)
    (hp : precPP C s m = true) (E : Divisor C) (a : FF C) (hE : ⇑E = wdivFun C s m) (ha : PrincipalRel C E 0 a) :
    ∃ x : Fin (unkP C.n (boundOfP C s m)).length → K,
      prinMatP C s m (boundOfP C s m) (deltaP s m).natDegree (unkP C.n (boundOfP C s m)) *ᵥ x = 0 ∧ x ≠ 0 := by
  classical
  obtain ⟨-, -, h3⟩ := checkMults_spec hm
  have he1 : ∀ w ∈ s.inf.places, w.e = 1 := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (precPP_inf hm hp i hi).1
  set M := boundOfP C s m with hMdef
  set us := unkP C.n M with hus
  obtain ⟨u0, hu0, hdeg⟩ := exists_clearedP hc.hs hc.hC hc.hsq hc.hsm hc.hmaxP hc.hspan m hm he1 E a hE ha M
    (fun i hi => boundOfP_ge i (by omega))
  have hδ : tp (deltaP s m) ≠ 0 := toPoly_piPow_ne_zero hc.hs.fin s.fins hc.hs.fibs _
  have hδA : ιA (tp (deltaP s m)) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  have hz00 : ιA (tp (deltaP s m)) * a ≠ 0 := mul_ne_zero hδA ha.1
  set x0 : ℕ → K := fun c => (tp (lget u0 (us.getD c (0, 0)).1)).coeff (us.getD c (0, 0)).2 with hx0
  have hrep := combUK_coeffsP (n := C.n) (M := M) u0 (fun k hk h0 => by
    rw [← CPolynomial.natDegree_toPoly]
    exact hdeg k hk fun h => h0 (by rw [h, CPolynomial.toPoly_zero]))
  have hvec : vecL (powBK C.n) C (combUK C.n us x0) = ιA (tp (deltaP s m)) * a := by
    rw [← hu0, Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB]
    exact Finset.sum_congr rfl fun k hk => by rw [hrep k (Finset.mem_range.1 hk)]
  have hdeg0 : ∀ k < C.n, lget (combUK C.n us x0) k ≠ 0 → (lget (combUK C.n us x0) k).natDegree + k ≤ M := by
    intro k hk h0
    have : lget (combUK C.n us x0) k = lget u0 k := tp_injectiveP (hrep k hk)
    rw [this] at h0 ⊢; exact hdeg k hk h0
  have hL := linL_colP hc.hs hc.hmaxP hc.hmaxI hm hp
  refine ⟨fun c => x0 c, ?_, ?_⟩
  · funext r
    rw [mulVec_prinP C s m M _ us hL, Pi.zero_apply, combUK_congr C.n us _ x0 fun c hc => by simp [extVK, hc]]
    refine ((rowsP_zero_iff hc.hs hc.hmaxP hc.hmaxI hc.hE hm hp _ hdeg0).2 ⟨fun k hk i hi v hv => ?_,
      fun i hi w hw => ?_⟩) r
    · rw [hvec]
      have h1 := val_piPow_listedK hc.hs k hk i hi (aexpOfK s m) (aexpOfK_length hm) v hv
      have h2 := val_a_eqK m E a hE ha (.inl v)
      rw [wdivFun_inl_of C hc.hs hm k hk i hi v hv] at h2
      have h3 := tWK_eq hc.hs m hm k hk i hi
      simp only [Risch.GC.K.Place.val] at h1 h2 ⊢
      rw [Valuation.map_mul, show deltaP s m = piPow (s.fins.map (·.π)) (aexpOfK s m) from rfl, h1, h2,
        ← WithZero.exp_add, WithZero.exp_le_exp]
      omega
    · rw [hvec, placeVal_mulK]
      have hval := val_poly_inf hc.hs ⟨i, hi⟩ w hw (deltaP s m) hδ
      rw [show (s.inf.places.get ⟨i, hi⟩).e = 1 from (precPP_inf hm hp i hi).1, one_mul] at hval
      have h2 := val_a_eqK m E a hE ha (.inr w)
      rw [wdivFun_inr_of C hc.hs hm i hi w hw] at h2
      rw [hval, h2, ← WithZero.exp_add, WithZero.exp_le_exp]
      have hb := boundOfP_ge (C := C) (s := s) (m := m) i (by omega)
      omega
  · intro h0
    apply hz00
    rw [← hvec, Risch.GC.K.vecL_powB]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hzero : tp (lget (combUK C.n us x0) k) = 0 := by
      ext j
      rw [coeff_combUK C.n us x0 k j (Finset.mem_range.1 hk), coeff_zero]
      refine Finset.sum_eq_zero fun c hc => ?_
      have := congrFun h0 ⟨c, Finset.mem_range.1 hc⟩
      simp only [Pi.zero_apply] at this
      simp [this]
    rw [hzero, map_zero, zero_mul]

/-- **`L(0) = K` on P**: a function with no poles is a constant. -/
lemma eq_const_of_noPolesP (hc : CtxP S C B mc Bi mci s) (z : FF C)
    (hfin : ∀ v : HeightOneSpectrum (OC C), v.valuation (FF C) z ≤ 1)
    (hinf : ∀ w : InfPlace C, Place.val C (.inr w) z ≤ 1) : ∃ q : K, z = ιA (Polynomial.C q) := by
  classical
  have hzint : z ∈ integralClosure (Polynomial K) (FF C) := by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z hfin
    rw [← hy]; exact y.2
  obtain ⟨u, -, hu⟩ := exists_coords_of hc.hmaxP hc.hspan z hzint
  have hw := weight_le_of_val C hc.hC hc.hsq hc.hsm u 0 (fun w => by rw [hu, WithZero.exp_zero]; exact hinf w)
  refine ⟨(tp (lget u 0)).coeff 0, ?_⟩
  rw [← hu, Risch.GC.K.vecL_powB, Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one]
    congr 1
    by_cases h0 : lget u 0 = 0
    · rw [h0]; simp
    · have hd := hw 0 (by have := hc.hC.1; omega) h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero (p := tp (lget u 0))
        (by rw [← CPolynomial.natDegree_toPoly]; omega)]
      simp
  · intro k hk hk0
    by_cases h0 : lget u k = 0
    · rw [h0, CPolynomial.toPoly_zero, map_zero, zero_mul]
    · have := hw k (Finset.mem_range.1 hk) h0; omega
  · intro h; exact absurd (Finset.mem_range.2 (by have := hc.hC.1; omega)) h

lemma vecL_nilP : vecL (powBK C.n) C [] = 0 := by
  rw [Risch.GC.K.vecL_powB]
  exact Finset.sum_eq_zero fun k _ => by
    rw [show lget ([] : List (Poly K)) k = 0 from rfl, CPolynomial.toPoly_zero, map_zero, zero_mul]

set_option maxHeartbeats 1000000 in
/-- **A nonzero kernel vector is a generator** (times a nonzero constant). -/
theorem prinP_gen (hc : CtxP S C B mc Bi mci s) {m : Mults} (hm : checkMults s m = true)
    (hp : precPP C s m = true) (E : Divisor C) (a : FF C) (hE : ⇑E = wdivFun C s m) (ha : PrincipalRel C E 0 a)
    (v : Fin (unkP C.n (boundOfP C s m)).length → K)
    (hv : prinMatP C s m (boundOfP C s m) (deltaP s m).natDegree (unkP C.n (boundOfP C s m)) *ᵥ v = 0)
    (hv0 : v ≠ 0) :
    ∃ q : K, q ≠ 0 ∧ vecL (powBK C.n) C (combUK C.n (unkP C.n (boundOfP C s m)) (extVK v)) =
      ιA (tp (deltaP s m)) * (ιA (Polynomial.C q) * a) := by
  classical
  obtain ⟨-, -, h3⟩ := checkMults_spec hm
  revert v
  set M := boundOfP C s m with hMdef
  set us := unkP C.n M with hus
  intro v hv hv0
  set u := combUK C.n us (extVK v) with hudef
  have hlenA := aexpOfK_length hm
  have hδ : tp (deltaP s m) ≠ 0 := toPoly_piPow_ne_zero hc.hs.fin s.fins hc.hs.fibs _
  have hδA : ιA (tp (deltaP s m)) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  have hL := linL_colP hc.hs hc.hmaxP hc.hmaxI hm hp
  have hdegu : ∀ k < C.n, lget u k ≠ 0 → (lget u k).natDegree + k ≤ M := fun k hk h0 => by
    rw [CPolynomial.natDegree_toPoly]
    exact deg_combUK_leP (extVK v) k hk fun h => h0 ((CPolynomial.toPoly_eq_zero_iff _).1 h)
  have hrows : ∀ r, (colP C s m M (deltaP s m).natDegree u).getD r 0 = 0 := by
    intro r
    by_cases hr : r < (colP C s m M (deltaP s m).natDegree (monoUK C.n 0 0)).length
    · have h1 := congrFun hv ⟨r, hr⟩
      have h2 := mulVec_prinP C s m M (deltaP s m).natDegree us hL v ⟨r, hr⟩
      rw [h1, Pi.zero_apply] at h2
      exact h2.symm
    · rw [List.getD_eq_default]
      rw [hL.1 _ (monoUK C.n 0 0), ← hMdef]; omega
  obtain ⟨hvalsF, hvalsI⟩ := (rowsP_zero_iff hc.hs hc.hmaxP hc.hmaxI hc.hE hm hp u hdegu).1 hrows
  have hune : vecL (powBK C.n) C u ≠ 0 := by
    obtain ⟨c, hc'⟩ := Function.ne_iff.1 hv0
    have hx := coeff_combUK_getElemP (n := C.n) (M := M) (extVK v) c.1 c.2
    have hi := ((mem_unkP _ _ _).1 (List.getElem_mem c.2)).1
    simp only [extVK, c.2, dite_true, Fin.eta] at hx
    intro h0
    have := lget_eq_of_vecL_eq hc.hmaxP (h0.trans vecL_nilP.symm) _ hi
    rw [← hudef] at hx
    rw [this, show lget ([] : List (Poly K)) _ = 0 from rfl, CPolynomial.toPoly_zero, coeff_zero] at hx
    exact hc' hx.symm
  set y := vecL (powBK C.n) C u / ιA (tp (deltaP s m)) * a⁻¹ with hy
  have hyu : vecL (powBK C.n) C u = y * ιA (tp (deltaP s m)) * a := by
    rw [hy]; field_simp [ha.1, hδA]
  have hfin : ∀ v' : HeightOneSpectrum (OC C), v'.valuation (FF C) y ≤ 1 := by
    intro v'
    by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
        PlaceIs C (s.fins[k].places[i]) v'.asIdeal
    · obtain ⟨k, hk, i, hi, hv'⟩ := hn
      have h1 := val_piPow_listedK hc.hs k hk i hi (aexpOfK s m) hlenA v' hv'
      have h2 := val_a_eqK m E a hE ha (.inl v')
      rw [wdivFun_inl_of C hc.hs hm k hk i hi v' hv'] at h2
      have h3 := tWK_eq hc.hs m hm k hk i hi
      have h4 := hvalsF k hk i hi v' hv'
      simp only [Risch.GC.K.Place.val] at h1 h2 h4
      rw [hyu, Valuation.map_mul, Valuation.map_mul, show deltaP s m = piPow (s.fins.map (·.π)) (aexpOfK s m)
        from rfl, h1, h2, mul_assoc, ← WithZero.exp_add] at h4
      refine M1.le_one_of_mul_exp (h4.trans (le_of_eq ?_))
      congr 1; omega
    · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v'.asIdeal := by
        intro fw hfw w hw hP
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hn ⟨k, hk, i, hi, hP⟩
      have h2 := val_a_eqK m E a hE ha (.inl v')
      rw [wdivFun_inl_zero C v' hun] at h2
      simp only [Risch.GC.K.Place.val, neg_zero, WithZero.exp_zero] at h2
      have h1 := val_piPow_unlisted hc.hs.fin s.fins hc.hs.fibs (aexpOfK s m) v' hun
      simp only [Risch.GC.K.Place.val] at h1
      have : v'.valuation (FF C) (vecL (powBK C.n) C u) ≤ 1 := by
        rw [show vecL (powBK C.n) C u = algebraMap (OC C) (FF C) (zOC hc.hmaxP u) from rfl,
          HeightOneSpectrum.valuation_of_algebraMap]
        exact v'.intValuation_le_one _
      rwa [hyu, Valuation.map_mul, Valuation.map_mul, show deltaP s m = piPow (s.fins.map (·.π)) (aexpOfK s m)
        from rfl, h1, h2, mul_one, mul_one] at this
  have hinf : ∀ w : InfPlace C, Place.val C (.inr w) y ≤ 1 := by
    intro w
    obtain ⟨⟨i, hi⟩, hw⟩ := inf_listed hc.hs w
    have h4 := hvalsI i hi w hw
    have hval := val_poly_inf hc.hs ⟨i, hi⟩ w hw (deltaP s m) hδ
    rw [show (s.inf.places.get ⟨i, hi⟩).e = 1 from (precPP_inf hm hp i hi).1, one_mul] at hval
    have h2 := val_a_eqK m E a hE ha (.inr w)
    rw [wdivFun_inr_of C hc.hs hm i hi w hw] at h2
    rw [hyu, placeVal_mulK, placeVal_mulK, hval, h2, mul_assoc, ← WithZero.exp_add] at h4
    refine M1.le_one_of_mul_exp (h4.trans ?_)
    rw [WithZero.exp_le_exp]
    have hb := boundOfP_ge (C := C) (s := s) (m := m) i (by omega)
    omega
  obtain ⟨q, hq⟩ := eq_const_of_noPolesP hc y hfin hinf
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    apply hune
    rw [hyu, hq, Polynomial.C_0, map_zero, zero_mul, zero_mul]
  · rw [hyu, hq]; ring

end Supp

end Risch.AlgC.M4.P6
