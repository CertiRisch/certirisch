import Risch.GC.K.InfBand
import Risch.GC.K.Sep

/-!
# Divisors: the G3b statements (ADR 0029, D-S4 and D-S5)

`L_basis` (Hess Thm 5.1 as a certificate) and `L_eq_bot`, assembled from the key lemma's
hypotheses at every listed fibre (`localData_fin`) and at infinity (`localData_inf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial CompPoly IsDedekindDomain

section K4

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K)

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma lget_colN (N : Mat K) (n j l : ℕ) (hl : l < n) : lget (colN N n j) l = mget N l j := by
  simp [colN, lget, List.getD_eq_getElem?_getD, hl]

/-- K4 entrywise: `Σⱼ N[l][j] S[j][k] = (h δ) [l = k]`. -/
lemma k4_entry {N S : Mat K} {n : ℕ} {hd : (Poly K)}
    (hK : meq (mmul N S n n n) ((mid n).map (·.map (hd * ·))) n n = true) (l k : ℕ) (hl : l < n) (hk : k < n) :
    ∑ j ∈ Finset.range n, CPolynomial.toPoly (mget N l j) * CPolynomial.toPoly (mget S j k) =
      if l = k then CPolynomial.toPoly hd else 0 := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq] at hK
  have := congrArg CPolynomial.toPoly (hK l hl k hk)
  have e1 : mget (mmul N S n n n) l k = ((List.range n).map fun t => mget N l t * mget S t k).sum := by
    simp [mget, mmul, List.getD_eq_getElem?_getD, hl, hk]
  have e2 : mget ((mid n).map (·.map (hd * ·))) l k = hd * (if l = k then 1 else 0) := by
    simp [mget, mid, List.getD_eq_getElem?_getD, hl, hk]
  rw [e1, e2, toPoly_list_sum, List.map_map, list_sum_range] at this
  simp only [Function.comp_apply, CPolynomial.toPoly_mul] at this
  rw [this]
  split_ifs <;> simp [CPolynomial.toPoly_one, CPolynomial.toPoly_zero]

/-- K4 in the function field: `h · b_k = Σⱼ S[j][k] vⱼ` with `vⱼ = δ⁻¹ Σₗ N[l][j] bₗ`. -/
lemma h_mul_bv {N S : Mat K} {h δ : (Poly K)}
    (hK : meq (mmul N S C.n C.n C.n) ((mid C.n).map (·.map (h * δ * ·))) C.n C.n = true)
    (hδ : CPolynomial.toPoly δ ≠ 0) (k : Fin C.n) :
    ιA (CPolynomial.toPoly h) * bv B C k = ∑ j ∈ Finset.range C.n,
      ιA (CPolynomial.toPoly (mget S j k)) * (vecL B C (colN N C.n j) / ιA (CPolynomial.toPoly δ)) := by
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h0 => hδ (algebraMap_injective C (h0.trans (map_zero _).symm))
  have key : ∑ j ∈ Finset.range C.n, ιA (CPolynomial.toPoly (mget S j k)) * vecL B C (colN N C.n j) =
      ιA (CPolynomial.toPoly h * CPolynomial.toPoly δ) * bv B C k := by
    simp only [vecL, Finset.mul_sum, Algebra.smul_def]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      rw [show (∑ j ∈ Finset.range C.n, ιA (CPolynomial.toPoly (mget S j k)) *
          ιA (CPolynomial.toPoly (lget (colN N C.n j) k))) =
          ιA (∑ j ∈ Finset.range C.n, CPolynomial.toPoly (mget N k j) * CPolynomial.toPoly (mget S j k)) by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [lget_colN N C.n j k k.2, map_mul, mul_comm],
        k4_entry hK k k k.2 k.2, if_pos rfl, CPolynomial.toPoly_mul]
    · intro l _ hlk
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rw [show (∑ j ∈ Finset.range C.n, ιA (CPolynomial.toPoly (mget S j k)) *
          ιA (CPolynomial.toPoly (lget (colN N C.n j) l))) =
          ιA (∑ j ∈ Finset.range C.n, CPolynomial.toPoly (mget N l j) * CPolynomial.toPoly (mget S j k)) by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [lget_colN N C.n j l l.2, map_mul, mul_comm],
        k4_entry hK l k l.2 k.2, if_neg (fun e => hlk (Fin.ext e)), map_zero, zero_mul]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, key, map_mul]
  field_simp

end K4

lemma list_sum_flatMap' {α : Type*} (L : List α) (f : α → List ℤ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- A sum over `zip` with every term but the `k`-th zero. -/
lemma sum_zip_single {α β : Type*} (l : List α) (ms : List β) (hlen : ms.length = l.length)
    (F : α × β → ℤ) (k : ℕ) (hk : k < l.length)
    (hz : ∀ t (ht : t < l.length), t ≠ k → F (l[t], ms[t]'(hlen ▸ ht)) = 0) :
    ((l.zip ms).map F).sum = F (l[k], ms[k]'(hlen ▸ hk)) := by
  induction l generalizing ms k with
  | nil => simp at hk
  | cons a l ih =>
    cases ms with
    | nil => simp at hlen
    | cons b ms =>
      simp only [List.length_cons, add_left_inj] at hlen
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rcases k with _ | k
      · have hrest : ((l.zip ms).map F).sum = 0 := by
          rw [List.sum_eq_zero]
          intro x hx
          obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.1 hx
          obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.1 huv
          have ht1 : t < l.length := by simp at ht; omega
          rw [← htu, List.getElem_zip]
          exact hz (t + 1) (by simp; omega) (by omega)
        simp [hrest]
      · have h0 : F (a, b) = 0 := hz 0 (by simp) (by omega)
        rw [h0, zero_add]
        exact ih ms hlen k (by simpa using hk) (fun t ht htk => hz (t + 1) (by simp; omega) (by omega))

section Listed

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] {B : OrderBasis K} {mc : MaxCert K}

/-- Two places of one checked fibre never name the same prime. -/
lemma placeIs_inj (hmax : BasisFacts D B mc) (fw : (FibreWK K W)) (h : checkFibreK S D B fw = true)
    {i i' : Fin fw.places.length} (hii : i ≠ i') {Q : Ideal (OC D)}
    (h1 : PlaceIs D (fw.places.get i) Q) (h2 : PlaceIs D (fw.places.get i') Q) : False := by
  obtain ⟨P, hinj, hP, -, hcomp⟩ := fibre_complete_of_basis B mc hmax fw h
  obtain ⟨ε1, hε1, hv1⟩ := h1
  obtain ⟨ε2, hε2, hv2⟩ := h2
  exact hii (hinj ((eq_of_expansion hmax fw h P hP hcomp i hε1 hv1).symm.trans
    (eq_of_expansion hmax fw h P hP hcomp i' hε2 hv2)))

/-- Places of fibres over distinct `π` never name the same prime. -/
lemma placeIs_disjoint {fw fw' : (FibreWK K W)} (h : checkFibreK S D B fw = true) (h' : checkFibreK S D B fw' = true)
    (hne : fw.π ≠ fw'.π) {w w' : (PlaceWK K W)} (hw : w ∈ fw.places) (hw' : w' ∈ fw'.places)
    {Q : Ideal (OC D)} [hQ : Q.IsPrime] (h1 : PlaceIs D w Q) (h2 : PlaceIs D w' Q) : False := by
  have pc := placeCheck_of ((checkFibre_spec h).1 w hw)
  have pc' := placeCheck_of ((checkFibre_spec h').1 w' hw')
  have m1 := pi_mem_of_placeIs ((checkFibre_spec h).1 w hw) h1
  have m2 := pi_mem_of_placeIs ((checkFibre_spec h').1 w' hw') h2
  have hi := S.sound _ _ pc.πIrr
  have hi' := S.sound _ _ pc'.πIrr
  have hm := monic_of_lc pc.πlc
  have hm' := monic_of_lc pc'.πlc
  have hcop : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly fw'.π) := by
    rw [hi.coprime_iff_not_dvd]
    intro hd
    exact hne (CPolynomial.toPoly_injective
      (Polynomial.eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hd)))
  obtain ⟨a, b, hab⟩ := hcop
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one]
  have := Q.add_mem (Q.mul_mem_left (algebraMap (Polynomial K) (OC D) a) m1)
    (Q.mul_mem_left (algebraMap (Polynomial K) (OC D) b) m2)
  rwa [← map_mul, ← map_mul, ← map_add, hab, map_one] at this

end Listed

section WDiv

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
  {mci : MaxCert K} {s : (WSuppK K W)} {m : Mults}

lemma checkSupp_spec (hs : checkSuppK S C B mc Bi mci s = true) :
    checkMax C B mc = true ∧ checkMaxAt C.atInf Bi mci = true ∧ (∀ fw ∈ s.fins, checkFibreK S C B fw = true) ∧
      checkFibreK S C.atInf Bi s.inf = true ∧ s.inf.π = pXK ∧
      ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j → (s.fins[i]?.map (·.π)).getD 0 ≠
        (s.fins[j]?.map (·.π)).getD 0 := by
  simp only [checkSuppK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := id hs
  refine ⟨h1, h2, h3, h4, h5, fun i j hi hj hij => ?_⟩
  have := h6 i (by simpa using hi) j (by simpa using hj)
  simp only [hij, false_or] at this
  simpa [lget, List.getD_eq_getElem?_getD, List.getElem?_map] using this

lemma checkMults_spec (hm : checkMults s m = true) :
    m.fin.length = s.fins.length ∧ (∀ k (hk : k < s.fins.length),
      (m.fin.getD k []).length = s.fins[k].places.length) ∧ m.inf.length = s.inf.places.length := by
  simp only [checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  refine ⟨h1, fun k hk => ?_, h3⟩
  have hk' : k < m.fin.length := by omega
  have := h2 (s.fins[k], m.fin[k]) (by
    rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] using this

/-- `wdivFun` at a listed finite place is its multiplicity. -/
lemma wdivFun_inl_of (hs : SuppFacts S C B mc Bi mci s) (hm : checkMults s m = true) (k : ℕ)
    (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C s.fins[k].places[i] v.asIdeal) :
    wdivFun C s m (.inl v) = (m.fin.getD k []).getD i 0 := by
  classical
  obtain ⟨hBF, hBspan, -, hfib, -, -, hdist⟩ := id hs
  have hmax := hBF
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hm
  simp only [wdivFun, List.map_flatMap]
  rw [list_sum_flatMap']
  have hkm : k < m.fin.length := by omega
  rw [sum_zip_single s.fins m.fin hl1 (fun fm => ((fm.1.places.zip fm.2).map fun wk =>
      if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum) k hk]
  · have hlk : (m.fin[k]'hkm).length = s.fins[k].places.length := by
      have := hl2 k hk; rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm] at this
    rw [sum_zip_single _ _ hlk (fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0) i hi]
    · rw [if_pos hv]
      show m.fin[k][i]'(by rw [hlk]; exact hi) = (m.fin.getD k []).getD i 0
      rw [List.getD_eq_getElem m.fin [] hkm, List.getD_eq_getElem (m.fin[k]) 0 (by rw [hlk]; exact hi)]
    · intro t ht hti
      rw [if_neg]
      intro ht'
      exact placeIs_inj hmax s.fins[k] (hfib _ (List.getElem_mem _)) (i := ⟨i, hi⟩) (i' := ⟨t, ht⟩)
        (fun e => hti (congrArg Fin.val e).symm) hv ht'
  · intro t ht htk
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨⟨u, mu⟩, huv, rfl⟩ := List.mem_map.1 hx
    simp only
    rw [if_neg]
    intro hu
    have hne : s.fins[t].π ≠ s.fins[k].π := by
      have := hdist t k ht hk htk
      simpa [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hk] using this
    exact placeIs_disjoint (hfib _ (List.getElem_mem _)) (hfib _ (List.getElem_mem _)) hne
      (List.of_mem_zip huv).1 (List.getElem_mem hi) hu hv

lemma wdivFun_inl (hs : checkSuppK S C B mc Bi mci s = true) (hm : checkMults s m = true) (k : ℕ)
    (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C s.fins[k].places[i] v.asIdeal) :
    wdivFun C s m (.inl v) = (m.fin.getD k []).getD i 0 :=
  wdivFun_inl_of C (checkSupp_facts C hs) hm k hk i hi v hv

/-- `wdivFun` at a listed infinite place is its multiplicity. -/
lemma wdivFun_inr_of (hs : SuppFacts S C B mc Bi mci s) (hm : checkMults s m = true) (i : ℕ)
    (hi : i < s.inf.places.length) (w : InfPlace C) (hw : PlaceIs C.atInf s.inf.places[i] w.1.asIdeal) :
    wdivFun C s m (.inr w) = m.inf.getD i 0 := by
  classical
  obtain ⟨-, -, hBi, -, hfi, -, -⟩ := id hs
  obtain ⟨-, -, hl3⟩ := checkMults_spec hm
  simp only [wdivFun]
  rw [sum_zip_single s.inf.places m.inf hl3 (fun wk => if PlaceIs C.atInf wk.1 w.1.asIdeal then wk.2 else 0) i hi]
  · rw [if_pos hw, List.getD_eq_getElem m.inf 0 (by omega)]
  · intro t ht hti
    rw [if_neg]
    intro ht'
    exact placeIs_inj hBi s.inf hfi (i := ⟨i, hi⟩) (i' := ⟨t, ht⟩)
      (fun e => hti (congrArg Fin.val e).symm) hw ht'

lemma wdivFun_inr (hs : checkSuppK S C B mc Bi mci s = true) (hm : checkMults s m = true) (i : ℕ)
    (hi : i < s.inf.places.length) (w : InfPlace C) (hw : PlaceIs C.atInf s.inf.places[i] w.1.asIdeal) :
    wdivFun C s m (.inr w) = m.inf.getD i 0 :=
  wdivFun_inr_of C (checkSupp_facts C hs) hm i hi w hw

/-- At a finite place no listed witness names, `wdivFun` is `0`. -/
lemma wdivFun_inl_zero (v : HeightOneSpectrum (OC C))
    (hv : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal) : wdivFun C s m (.inl v) = 0 := by
  classical
  simp only [wdivFun]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
  obtain ⟨fm, hfm, hwk'⟩ := List.mem_flatMap.1 hwk
  rw [if_neg (hv fm.1 (List.of_mem_zip hfm).1 wk.1 (List.of_mem_zip hwk').1)]

/-- Every infinite place is named by a witness of the fibre at infinity (S9's completeness). -/
lemma inf_listed_of (hs : SuppFacts S C B mc Bi mci s) (w : InfPlace C) :
    ∃ (i : ℕ) (hi : i < s.inf.places.length), PlaceIs C.atInf s.inf.places[i] w.1.asIdeal := by
  obtain ⟨-, -, hBi, -, hfi, hπ, -⟩ := id hs
  obtain ⟨P, -, hP, -, hcomp⟩ := fibre_complete_of_basis Bi mci hBi s.inf hfi
  have hX : CPolynomial.toPoly s.inf.π = Polynomial.X := by rw [hπ, pXK, CPolynomial.X_toPoly]
  haveI := w.1.isPrime
  have hlo : w.1.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly s.inf.π}) := by
    rw [hX]
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X).eq_of_le
      (Ideal.comap_ne_top _ w.1.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact w.2
  obtain ⟨i, hi⟩ := hcomp _ w.1.isPrime hlo
  obtain ⟨ε, hε, hv⟩ := hP i
  exact ⟨i, i.2, ε, hε, hi ▸ hv⟩

lemma inf_listed (hs : checkSuppK S C B mc Bi mci s = true) (w : InfPlace C) :
    ∃ (i : ℕ) (hi : i < s.inf.places.length), PlaceIs C.atInf s.inf.places[i] w.1.asIdeal :=
  inf_listed_of C (checkSupp_facts C hs) w

end WDiv

section LSub

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

lemma algebraMap_rat_eq (q : K) : algebraMap K (FF C) q = algebraMap (Polynomial K) (FF C) (Polynomial.C q) := by
  rw [← Polynomial.algebraMap_eq (R := K), ← IsScalarTower.algebraMap_apply]

/-- Rational constants have valuation `≤ 1` at every place. -/
lemma val_rat_le_one (p : Place C) (q : K) : Place.val C p (algebraMap K (FF C) q) ≤ 1 := by
  rw [algebraMap_rat_eq]
  cases p with
  | inl v =>
    exact HeightOneSpectrum.valuation_le_one v (algebraMap (Polynomial K) (OC C) (Polynomial.C q))
  | inr w =>
    simp only [Place.val]
    rw [show phiInf C (algebraMap (Polynomial K) (FF C) (Polynomial.C q)) =
        algebraMap (Polynomial K) (FF C.atInf) (Polynomial.C q) from
      by rw [← algebraMap_rat_eq, phiInf_const, ← Polynomial.algebraMap_eq (R := K),
        ← IsScalarTower.algebraMap_apply]]
    exact HeightOneSpectrum.valuation_le_one w.1 (algebraMap (Polynomial K) (OC C.atInf) (Polynomial.C q))

lemma Place.val_mul (p : Place C) (a b : FF C) : Place.val C p (a * b) = Place.val C p a * Place.val C p b := by
  cases p <;> simp [Place.val]

lemma Place.val_add_le (p : Place C) {a b : FF C} {g} (ha : Place.val C p a ≤ g) (hb : Place.val C p b ≤ g) :
    Place.val C p (a + b) ≤ g := by
  cases p with
  | inl v => exact Valuation.map_add_le _ ha hb
  | inr w => simp only [Place.val, map_add] at *; exact Valuation.map_add_le _ ha hb

/-- `L(D)` as a `K`-submodule. -/
noncomputable def LSub (D : Divisor C) : Submodule K (FF C) where
  carrier := LSpace C D
  zero_mem' := fun p => by cases p <;> simp [Place.val]
  add_mem' := fun ha hb p => Place.val_add_le C p (ha p) (hb p)
  smul_mem' := fun q z hz p => by
    rw [Algebra.smul_def, Place.val_mul]
    exact le_trans (mul_le_of_le_one_left' (val_rat_le_one C p q)) (hz p)

end LSub

section Spec

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
  (mci : MaxCert K) (s : (WSuppK K W))
  (m : Mults) (lc : LCert K)

variable (S) in
/-- The `L(D)` check, unpacked. -/
structure LSpec : Prop where
  supp : SuppFacts S C B mc Bi mci s
  mults : checkMults s m = true
  dlen : lc.d.length = C.n
  k4 : meq (mmul lc.N lc.S C.n C.n C.n) ((mid C.n).map (·.map
    (piPow (s.fins.map (·.π)) lc.hexp * piPow (s.fins.map (·.π)) lc.dexp * ·))) C.n C.n = true
  k4g : ∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length),
    (m.fin.getD k []).getD i 0 ≤ ((lc.gexp.getD k 0 * s.fins[k].places[i].e : ℕ) : ℤ)
  fin : ∀ k (hk : k < s.fins.length),
    (s.fins[k].places.zip (m.fin.getD k [])).all (fun wm => (List.range C.n).all fun j =>
      memFin C B (piPow (s.fins.map (·.π)) lc.dexp) wm.1 wm.2 (colN lc.N C.n j)) = true ∧
    leftInv (lc.L.getD k []) (psiFin C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) s.fins[k] (m.fin.getD k [])) = true
  inf2 : (s.inf.places.zip m.inf).all (fun wm =>
      (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).2.all fun a =>
        memInf C (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).1 wm.1 wm.2 a) = true
  inf6 : leftInv lc.Linf (psiInf C (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).1
      (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).2 s.inf m.inf) = true
  glen : lc.gexp.length = s.fins.length
  Llen : lc.L.length = s.fins.length
  dxlen : lc.dexp.length = s.fins.length
  hxlen : lc.hexp.length = s.fins.length

lemma checkL_spec (h : checkLK S C B mc Bi mci s m lc = true) : LSpec S C B mc Bi mci s m lc := by
  simp only [checkLK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hm⟩, -⟩, -⟩, -⟩, -⟩, hdl⟩, hdxl⟩, hhxl⟩, hgl⟩, hLl⟩, hK4⟩, hK4g⟩, hfin⟩, hinf⟩ := h
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hm
  refine ⟨checkSupp_facts C hs, hm, hdl, hK4, ?_, ?_, ?_, ?_, hgl, hLl, hdxl, hhxl⟩
  · intro k hk i hi
    simp only [List.all_eq_true, decide_eq_true_eq] at hK4g
    have hmem : ((s.fins[k], m.fin[k]'(by omega)), lc.gexp[k]'(by omega)) ∈ (s.fins.zip m.fin).zip lc.gexp := by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
    have := hK4g _ hmem
    have hlk : (m.fin[k]'(by omega)).length = s.fins[k].places.length := by
      have := hl2 k hk; rwa [List.getD_eq_getElem m.fin [] (by omega)] at this
    have hmem2 : (s.fins[k].places[i], (m.fin[k]'(by omega))[i]'(by omega)) ∈
        s.fins[k].places.zip (m.fin[k]'(by omega)) := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
    have h2 := this _ hmem2
    rw [List.getD_eq_getElem m.fin [] (by omega), List.getD_eq_getElem _ 0 (by omega),
      List.getD_eq_getElem lc.gexp 0 (by omega)]
    exact h2
  · intro k hk
    simp only [List.all_eq_true, Bool.and_eq_true] at hfin
    have hmem : ((s.fins[k], m.fin[k]'(by omega)), lc.L[k]'(by omega)) ∈ (s.fins.zip m.fin).zip lc.L := by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
    obtain ⟨h1, h2⟩ := hfin _ hmem
    rw [List.getD_eq_getElem m.fin [] (by omega), List.getD_eq_getElem lc.L [] (by omega)]
    exact ⟨by simpa [List.all_eq_true] using h1, h2⟩
  · exact hinf.1
  · exact hinf.2

end Spec

section Unlisted

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}

/-- **U1.** At a finite place no witness names, no listed fibre's `π` lies in the prime. -/
lemma pi_not_mem_unlisted (hmax : BasisFacts C B mc) (fw : (FibreWK K W)) (hfw : checkFibreK S C B fw = true)
    (v : HeightOneSpectrum (OC C)) (hv : ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal) :
    algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly fw.π) ∉ v.asIdeal := by
  intro hmem
  obtain ⟨P, -, hP, -, hcomp⟩ := fibre_complete_of_basis B mc hmax fw hfw
  have hne : fw.places ≠ [] := by
    intro h0
    have h2 := (checkFibre_spec hfw).2.1
    rw [h0] at h2
    have := (hmax.order).valid.2
    simp at h2; omega
  obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ hne
  have hirr := S.sound _ _ (placeCheck_of ((checkFibre_spec hfw).1 w0 hw0)).πIrr
  have hlo : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible hirr).eq_of_le
      (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  obtain ⟨i, hi⟩ := hcomp _ v.isPrime hlo
  obtain ⟨ε, hε, hvi⟩ := hP i
  exact hv _ (List.get_mem _ _) ⟨ε, hε, hi ▸ hvi⟩

/-- An element of `K[x]` whose prime factors avoid `v` has valuation `1` there. -/
lemma intValuation_list_prod_eq_one (v : HeightOneSpectrum (OC C)) (L : List (Poly K))
    (hL : ∀ q ∈ L, algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly q) ∉ v.asIdeal) :
    v.intValuation (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly L.prod)) = 1 := by
  induction L with
  | nil => simp [CPolynomial.toPoly_one]
  | cons q L ih =>
    rw [List.prod_cons, CPolynomial.toPoly_mul, map_mul, map_mul,
      HeightOneSpectrum.intValuation_eq_one_iff.2 (hL q (List.mem_cons_self ..)),
      ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)), one_mul]

/-- **U2.** `δ = Π πᵢ^kᵢ` has valuation `1` at a finite place no witness names. -/
lemma val_piPow_unlisted (hmax : BasisFacts C B mc) (fins : List (FibreWK K W))
    (hfib : ∀ fw ∈ fins, checkFibreK S C B fw = true) (ex : List ℕ) (v : HeightOneSpectrum (OC C))
    (hv : ∀ fw ∈ fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (Polynomial K) (FF C)
      (CPolynomial.toPoly (piPow (fins.map (·.π)) ex))) = 1 := by
  simp only [Place.val]
  rw [show algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (fins.map (·.π)) ex)) =
      algebraMap (OC C) (FF C) (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly (piPow (fins.map (·.π)) ex)))
    from rfl, HeightOneSpectrum.valuation_of_algebraMap]
  refine intValuation_list_prod_eq_one v _ fun q hq => ?_
  obtain ⟨⟨π, k⟩, hpk, rfl⟩ := List.mem_map.1 hq
  obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 (List.of_mem_zip hpk).1
  intro hmem
  rw [CPolynomial.toPoly_pow, map_pow] at hmem
  exact pi_not_mem_unlisted hmax fw (hfib fw hfw) v (hv fw hfw) (v.isPrime.mem_of_pow_mem _ hmem)

end Unlisted

section Members

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}

lemma fibre_nonempty (hmax : BasisFacts C B mc) {fw : (FibreWK K W)} (hfw : checkFibreK S C B fw = true) :
    fw.places ≠ [] := by
  intro h0
  have h2 := (checkFibre_spec hfw).2.1
  rw [h0] at h2
  have := (hmax.order).valid.2
  simp at h2; omega

lemma toPoly_pi_ne_zero (hmax : BasisFacts C B mc) {fw : (FibreWK K W)} (hfw : checkFibreK S C B fw = true) :
    CPolynomial.toPoly fw.π ≠ 0 := by
  obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil _ (fibre_nonempty hmax hfw)
  exact (S.sound _ _ (placeCheck_of ((checkFibre_spec hfw).1 w0 hw0)).πIrr).ne_zero

/-- `δ = Π πᵢ^kᵢ ≠ 0`. -/
lemma toPoly_piPow_ne_zero (hmax : BasisFacts C B mc) (fins : List (FibreWK K W))
    (hfib : ∀ fw ∈ fins, checkFibreK S C B fw = true) (ex : List ℕ) :
    CPolynomial.toPoly (piPow (fins.map (·.π)) ex) ≠ 0 := by
  unfold piPow
  generalize hL : ((fins.map (·.π)).zip ex).map (fun pk => pk.1 ^ pk.2) = L
  have hL' : ∀ q ∈ L, CPolynomial.toPoly q ≠ 0 := by
    intro q hq
    rw [← hL] at hq
    obtain ⟨⟨π, k⟩, hpk, rfl⟩ := List.mem_map.1 hq
    obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 (List.of_mem_zip hpk).1
    rw [CPolynomial.toPoly_pow]
    exact pow_ne_zero _ (toPoly_pi_ne_zero hmax (hfib fw hfw))
  clear hL
  induction L with
  | nil => simp [CPolynomial.toPoly_one]
  | cons q L ih =>
    rw [List.prod_cons, CPolynomial.toPoly_mul]
    exact mul_ne_zero (hL' q (List.mem_cons_self ..)) (ih fun q hq => hL' q (List.mem_cons_of_mem _ hq))

lemma xF_eq_algebraMap : xF C = algebraMap (Polynomial K) (FF C) X := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C), RatFunc.algebraMap_X]; rfl

/-- `ord ε(xⁱ) ≥ 0` at a finite place. -/
lemma orderTop_xpow_nonneg {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε) (i : ℕ) :
    (0 : WithTop ℤ) ≤ (ε (xF C ^ i)).orderTop := by
  rw [map_pow, Key.orderTop_pow']
  have h0 : (0 : WithTop ℤ) ≤ (ε (xF C)).orderTop := by
    rw [xF_eq_algebraMap]; exact orderTop_nonneg hε (algebraMap (Polynomial K) (OC C) X)
  exact nsmul_nonneg h0 i

end Members

section Membership

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
  {mci : MaxCert K} {s : (WSuppK K W)} {m : Mults} {lc : LCert K}

/-- Membership at a finite place named by a listed witness. -/
lemma mem_fin_named (sp : LSpec S C B mc Bi mci s m lc) (k : ℕ) (hk : k < s.fins.length) (i' : ℕ)
    (hi' : i' < s.fins[k].places.length) (v : HeightOneSpectrum (OC C))
    (hPl : PlaceIs C s.fins[k].places[i'] v.asIdeal) (j : ℕ) (hj : j < C.n) (i : ℕ) :
    Place.val C (.inl v) (xF C ^ i * vElem C B s lc j) ≤ WithZero.exp ((m.fin.getD k []).getD i' 0) := by
  obtain ⟨hBF, hBspan, -, hfib, -, -, -⟩ := sp.supp
  have hmax := hBF
  have hfw := hfib _ (List.getElem_mem hk)
  obtain ⟨v₀, ε₀, hε₀, hv₀, huniq, hbr, -⟩ := fibre_place B mc hmax s.fins[k] hfw ⟨i', hi'⟩
  obtain rfl : v = v₀ := (huniq v).1 hPl
  have pc := placeCheck_of ((checkFibre_spec hfw).1 _ (List.getElem_mem hi'))
  haveI : Fact (Irreducible (CPolynomial.toPoly s.fins[k].places[i'].μ)) :=
    ⟨S.sound _ _ pc.μIrr⟩
  have hbr' := hbr (xF C ^ i * vElem C B s lc j) ((m.fin.getD k []).getD i' 0)
  change HeightOneSpectrum.valuation (FF C) v (xF C ^ i * vElem C B s lc j) ≤ _ ↔ _ at hbr'
  change HeightOneSpectrum.valuation (FF C) v (xF C ^ i * vElem C B s lc j) ≤ _
  rw [hbr']
  -- K2 at this place
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec sp.mults
  have hlk := hl2 k hk
  have hmemF := (sp.fin k hk).1
  simp only [List.all_eq_true, List.mem_range] at hmemF
  have hzip : (s.fins[k].places[i'], (m.fin.getD k []).getD i' 0) ∈ s.fins[k].places.zip (m.fin.getD k []) := by
    have hi2 : i' < (m.fin.getD k []).length := by rw [hlk]; exact hi'
    rw [List.mem_iff_getElem]
    refine ⟨i', by rw [List.length_zip, hlk, min_self]; exact hi', ?_⟩
    rw [List.getElem_zip, List.getD_eq_getElem _ 0 hi2]
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib lc.dexp
  have hv := ord_of_memFin hmax (monic_of_lc pc.μlc) hε₀ hδ (hmemF _ hzip j hj)
  rw [map_mul, HahnSeries.orderTop_mul]
  calc (((-((m.fin.getD k []).getD i' 0)) : ℤ) : WithTop ℤ) = 0 + (((-((m.fin.getD k []).getD i' 0)) : ℤ) : WithTop ℤ) :=
        (zero_add _).symm
    _ ≤ _ := add_le_add (orderTop_xpow_nonneg hε₀ i) hv

/-- Membership at a finite place no witness names (`D = 0` there). -/
lemma mem_fin_unnamed (sp : LSpec S C B mc Bi mci s m lc) (v : HeightOneSpectrum (OC C))
    (hv : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal) (j : ℕ) (i : ℕ) :
    Place.val C (.inl v) (xF C ^ i * vElem C B s lc j) ≤ WithZero.exp 0 := by
  obtain ⟨hBF, hBspan, -, hfib, -, -, -⟩ := sp.supp
  have hmax := hBF
  have hδ := val_piPow_unlisted hmax s.fins hfib lc.dexp v hv
  rw [WithZero.exp_zero]
  simp only [Place.val] at hδ ⊢
  rw [vElem, map_mul, map_div₀, hδ, div_one, map_pow]
  have hx : v.valuation (FF C) (xF C) ≤ 1 := by
    rw [xF_eq_algebraMap]
    exact HeightOneSpectrum.valuation_le_one v (algebraMap (Polynomial K) (OC C) X)
  have hL : v.valuation (FF C) (vecL B C (colN lc.N C.n j)) ≤ 1 :=
    HeightOneSpectrum.valuation_le_one v (zOC hmax (colN lc.N C.n j))
  exact mul_le_one' (pow_le_one' hx i) hL

/-- Membership at an infinite place (every infinite place is named; `i ≤ dⱼ`). -/
lemma mem_inf (sp : LSpec S C B mc Bi mci s m lc) (i' : ℕ) (hi' : i' < s.inf.places.length) (w : InfPlace C)
    (hPl : PlaceIs C.atInf s.inf.places[i'] w.1.asIdeal) (j : ℕ) (hj : j < C.n) (i : ℕ)
    (hid : (i : ℤ) ≤ lc.d.getD j 0) :
    Place.val C (.inr w) (xF C ^ i * vElem C B s lc j) ≤ WithZero.exp (m.inf.getD i' 0) := by
  obtain ⟨hBF, hBspan, hBi, hfib, hfi, hπ, -⟩ := sp.supp
  have hmax := hBF
  obtain ⟨w₀, ε₀, hε₀, hv₀, huniq, hbr, -⟩ := fibre_place Bi mci hBi s.inf hfi ⟨i', hi'⟩
  obtain rfl : w.1 = w₀ := (huniq w.1).1 hPl
  have pc : PlaceCheck S C.atInf Bi pXK s.inf.places[i'] := by
    have := placeCheck_of ((checkFibre_spec hfi).1 _ (List.getElem_mem hi')); rwa [hπ] at this
  haveI : Fact (Irreducible (CPolynomial.toPoly s.inf.places[i'].μ)) := ⟨S.sound _ _ pc.μIrr⟩
  change w.1.valuation (FF C.atInf) (phiInf C (xF C ^ i * vElem C B s lc j)) ≤ _
  rw [hbr]
  set δ := piPow (s.fins.map (·.π)) lc.dexp
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib lc.dexp
  set Q := δ * denExcept B C.n C.n
  have hQ : CPolynomial.toPoly Q ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  set b := (xF C) ^ (lc.d.getD j 0) * (vecL B C (colN lc.N C.n j) / algebraMap (Polynomial K) (FF C)
    (CPolynomial.toPoly δ))
  -- K2∞ at this place
  obtain ⟨-, -, hl3⟩ := checkMults_spec sp.mults
  have hm2 := sp.inf2
  simp only [List.all_eq_true] at hm2
  have hzip : (s.inf.places[i'], m.inf.getD i' 0) ∈ s.inf.places.zip m.inf := by
    have hi2 : i' < m.inf.length := by rw [hl3]; exact hi'
    rw [List.mem_iff_getElem]
    refine ⟨i', by rw [List.length_zip, hl3, min_self]; exact hi', ?_⟩
    rw [List.getElem_zip, List.getD_eq_getElem _ 0 hi2]
  have hAs : (infCoords C B lc.N δ lc.d).2.length = C.n := by simp [infCoords]
  have hAmem : (infCoords C B lc.N δ lc.d).2.getD j [] ∈ (infCoords C B lc.N δ lc.d).2 := by
    rw [List.getD_eq_getElem _ [] (by omega)]; exact List.getElem_mem _
  have hb := ord_of_memInf (monic_of_lc pc.μlc) hε₀ pc b (infCoords C B lc.N δ lc.d).1
    ((infCoords C B lc.N δ lc.d).2.getD j []) _ (coeff_zero_recip Q hQ) (phiInf_basis C hmax lc.N δ hδ lc.d j hj)
    (hm2 _ hzip _ hAmem)
  -- `xⁱ v = x^{i-d} · b`
  have hx0 : xF C ≠ 0 := xF_ne_zero C
  have hsplit : xF C ^ i * vElem C B s lc j = (xF C) ^ ((i : ℤ) - lc.d.getD j 0) * b := by
    simp only [b, vElem, ← mul_assoc, ← zpow_add₀ hx0, sub_add_cancel, zpow_natCast]
    rfl
  rw [hsplit, map_mul, map_mul, HahnSeries.orderTop_mul, map_zpow₀, map_zpow₀, phiInf_xF, map_inv₀]
  have ht := orderTop_t hε₀ pc
  have htinv : ((ε₀ (xF C.atInf))⁻¹).orderTop = ((-(s.inf.places[i'].e : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← zpow_neg_one, orderTop_zpow ht]; congr 1; simp only [mul_neg, mul_one]; rfl
  rw [orderTop_zpow htinv]
  have hnn : (0 : WithTop ℤ) ≤ (((-(s.inf.places[i'].e : ℤ)) * ((i : ℤ) - lc.d.getD j 0) : ℤ) : WithTop ℤ) :=
    WithTop.coe_le_coe.2 (by nlinarith [Nat.zero_le s.inf.places[i'].e])
  calc ((-(m.inf.getD i' 0) : ℤ) : WithTop ℤ) = 0 + ((-(m.inf.getD i' 0) : ℤ) : WithTop ℤ) := (zero_add _).symm
    _ ≤ _ := add_le_add hnn hb

/-- **Membership:** every certified basis element lies in `L(D)`. -/
lemma basisL_mem (sp : LSpec S C B mc Bi mci s m lc) (D : Divisor C) (hD : ⇑D = wdivFun C s m)
    (ji : LIdx C lc) : basisL C B s lc ji ∈ LSpace C D := by
  intro p
  rw [show D p = wdivFun C s m p from congrFun hD p]
  obtain ⟨j, i⟩ := ji
  simp only [basisL]
  rcases p with v | w
  · by_cases hn : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal
    · obtain ⟨fw, hfw, w, hw, hPl⟩ := hn
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hw
      rw [wdivFun_inl_of C sp.supp sp.mults k hk i' hi' v hPl]
      exact mem_fin_named sp k hk i' hi' v hPl j j.2 i
    · push_neg at hn
      rw [wdivFun_inl_zero C v hn]
      exact mem_fin_unnamed sp v hn j i
  · obtain ⟨i', hi', hPl⟩ := inf_listed_of C sp.supp w
    rw [wdivFun_inr_of C sp.supp sp.mults i' hi' w hPl]
    have hid : (i : ℤ) ≤ lc.d.getD j 0 := by have := i.2; omega
    exact mem_inf sp i' hi' w hPl j j.2 i hid

/-- `span ⊆ L(D)`. -/
lemma span_le_LSpace (sp : LSpec S C B mc Bi mci s m lc) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    Submodule.span K (Set.range (basisL C B s lc)) ≤ LSub C D :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun ji => basisL_mem sp D hD ji)

lemma toPoly_list_prod (L : List (Poly K)) : CPolynomial.toPoly L.prod = (L.map CPolynomial.toPoly).prod :=
  map_list_prod (CPolynomial.ringEquiv (R := K)) L

/-- `π_k^{e_k} ∣ piPow ps ex`. -/
lemma pi_pow_dvd_piPow (fins : List (FibreWK K W)) (ex : List ℕ) (k : ℕ) (hk : k < fins.length)
    (hex : k < ex.length) :
    CPolynomial.toPoly fins[k].π ^ ex[k] ∣ CPolynomial.toPoly (piPow (fins.map (·.π)) ex) := by
  rw [piPow, toPoly_list_prod]
  refine List.dvd_prod (List.mem_map.2 ⟨fins[k].π ^ ex[k], List.mem_map.2 ⟨(fins[k].π, ex[k]), ?_, rfl⟩,
    CPolynomial.toPoly_pow _ _⟩)
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩

/-- `ord_t ofPS(S) ≥ k` from `tᵏ ∣ S`. -/
lemma le_orderTop_of_X_pow_dvd {Kc : Type} [Field Kc] {S : PowerSeries Kc} {k : ℕ}
    (h : PowerSeries.X ^ k ∣ S) : ((k : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ Kc S).orderTop := by
  by_cases h0 : HahnSeries.ofPowerSeries ℤ Kc S = 0
  · rw [h0, HahnSeries.orderTop_zero]; exact le_top
  · have := ((ofPS_order_iff S k).2 h).resolve_left h0
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
    exact_mod_cast this

/-- **Completeness, step 1:** `z ∈ L(D) ⇒ g z ∈ O` (K4g; Dedekind). -/
lemma gz_mem (sp : LSpec S C B mc Bi mci s m lc) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (z : FF C)
    (hz : z ∈ LSpace C D) :
    ∃ a : OC C, algebraMap (OC C) (FF C) a =
      algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp)) * z := by
  obtain ⟨hBF, hBspan, -, hfib, -, -, -⟩ := sp.supp
  have hmax := hBF
  set g := piPow (s.fins.map (·.π)) lc.gexp
  suffices hval : ∀ v : HeightOneSpectrum (OC C),
      v.valuation (FF C) (algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly g) * z) ≤ 1 by
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := OC C) (FF C)
      (algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly g) * z) hval
    exact ⟨a, ha⟩
  intro v
  have hzv := hz (.inl v)
  rw [show D (.inl v) = wdivFun C s m (.inl v) from congrFun hD _] at hzv
  simp only [Place.val] at hzv
  rw [map_mul]
  have hg1 : v.valuation (FF C) (algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly g)) ≤ 1 :=
    HeightOneSpectrum.valuation_le_one v (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly g))
  by_cases hn : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal
  · obtain ⟨fw, hfw, w, hw, hPl⟩ := hn
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
    obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hw
    rw [wdivFun_inl_of C sp.supp sp.mults k hk i' hi' v hPl] at hzv
    have hfk := hfib _ (List.getElem_mem hk)
    obtain ⟨v₀, ε₀, hε₀, hv₀, huniq, hbr, -⟩ := fibre_place B mc hmax s.fins[k] hfk ⟨i', hi'⟩
    obtain rfl : v = v₀ := (huniq v).1 hPl
    have pc := placeCheck_of ((checkFibre_spec hfk).1 _ (List.getElem_mem hi'))
    haveI : Fact (Irreducible (CPolynomial.toPoly s.fins[k].places[i'].μ)) :=
      ⟨S.sound _ _ pc.μIrr⟩
    have hgk : lc.gexp.length = s.fins.length := sp.glen
    -- `ord g ≥ g_k · e`
    have hord : (((lc.gexp.getD k 0 * s.fins[k].places[i'].e : ℕ) : ℤ) : WithTop ℤ) ≤
        (ε₀ (algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly g))).orderTop := by
      rw [eps_algebraMap hε₀]
      refine le_orderTop_of_X_pow_dvd ?_
      have h1 := pi_pow_dvd_piPow s.fins lc.gexp k hk (by omega)
      have h2 : PowerSeries.X ^ s.fins[k].places[i'].e ∣ rhoW s.fins[k].places[i'] (CPolynomial.toPoly s.fins[k].π) :=
        (X_pow_dvd_rho_pi pc _).2 le_rfl
      rw [List.getD_eq_getElem _ 0 (by omega), mul_comm, pow_mul]
      exact (pow_dvd_pow_of_dvd h2 _).trans (by
        rw [← map_pow]; exact map_dvd (rhoW s.fins[k].places[i']) h1)
    have hgv := (hbr _ (-((lc.gexp.getD k 0 * s.fins[k].places[i'].e : ℕ) : ℤ))).2 (by rwa [neg_neg])
    change v.valuation (FF C) _ ≤ _ at hgv
    have hk4g := sp.k4g k hk i' hi'
    calc v.valuation (FF C) (algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly g)) * v.valuation (FF C) z
        ≤ WithZero.exp (-((lc.gexp.getD k 0 * s.fins[k].places[i'].e : ℕ) : ℤ)) *
          WithZero.exp ((m.fin.getD k []).getD i' 0) := mul_le_mul' hgv hzv
      _ = WithZero.exp (-((lc.gexp.getD k 0 * s.fins[k].places[i'].e : ℕ) : ℤ) + (m.fin.getD k []).getD i' 0) :=
          (WithZero.exp_add _ _).symm
      _ ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  · push_neg at hn
    rw [wdivFun_inl_zero C v hn, WithZero.exp_zero] at hzv
    exact mul_le_one' hg1 hzv

/-- **Completeness, steps 2–3:** `h g z = Σⱼ rⱼ(x) vⱼ` with polynomial `rⱼ` (S4 and K4). -/
lemma hgz_comb (sp : LSpec S C B mc Bi mci s m lc) (z : FF C) (a : OC C)
    (ha : algebraMap (OC C) (FF C) a =
      algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp)) * z) :
    ∃ r : ℕ → K[X], algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp) *
        CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp)) * z =
      ∑ j ∈ Finset.range C.n, algebraMap (Polynomial K) (FF C) (r j) * vElem C B s lc j := by
  obtain ⟨hBF, hBspan, -, hfib, -, -, -⟩ := sp.supp
  have hmax := hBF
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib lc.dexp
  have hspan := hBspan
  have ha' : (a : FF C) ∈ B.span C := by rw [hspan]; exact a.2
  rw [OrderBasis.span, Submodule.mem_span_range_iff_exists_fun] at ha'
  obtain ⟨β, hβ⟩ := ha'
  refine ⟨fun j => ∑ k : Fin C.n, β k * CPolynomial.toPoly (mget lc.S j k), ?_⟩
  rw [map_mul, mul_assoc, ← ha, show algebraMap (OC C) (FF C) a = (a : FF C) from rfl, ← hβ,
    ← bv_eq_elem hmax, Finset.mul_sum]
  simp only [Algebra.smul_def]
  rw [Finset.sum_congr rfl fun k _ => show algebraMap (Polynomial K) (FF C)
      (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp)) * (algebraMap (Polynomial K) (FF C) (β k) * bv B C k) =
      algebraMap (Polynomial K) (FF C) (β k) * (algebraMap (Polynomial K) (FF C)
        (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp)) * bv B C k) by ring]
  simp only [h_mul_bv B sp.k4 hδ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vElem, map_mul]; ring

/-- Distinct listed fibre polynomials are coprime. -/
lemma coprime_pi (hmax : BasisFacts C B mc) {fw fw' : (FibreWK K W)} (h : checkFibreK S C B fw = true)
    (h' : checkFibreK S C B fw' = true) (hne : fw.π ≠ fw'.π) :
    IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly fw'.π) := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (fibre_nonempty hmax h)
  obtain ⟨w', hw'⟩ := List.exists_mem_of_ne_nil _ (fibre_nonempty hmax h')
  have pc := placeCheck_of ((checkFibre_spec h).1 w hw)
  have pc' := placeCheck_of ((checkFibre_spec h').1 w' hw')
  have hi := S.sound _ _ pc.πIrr
  have hi' := S.sound _ _ pc'.πIrr
  rw [hi.coprime_iff_not_dvd]
  intro hd
  exact hne (CPolynomial.toPoly_injective (Polynomial.eq_of_monic_of_associated (monic_of_lc pc.πlc)
    (monic_of_lc pc'.πlc) (hi.associated_of_dvd hi' hd)))

/-- `piPow` as a `Finset` product. -/
lemma toPoly_piPow (fins : List (FibreWK K W)) (ex : List ℕ) (hex : ex.length = fins.length) :
    CPolynomial.toPoly (piPow (fins.map (·.π)) ex) = ∏ k : Fin fins.length,
      CPolynomial.toPoly fins[k].π ^ ex.getD k 0 := by
  rw [piPow, toPoly_list_prod]
  induction fins generalizing ex with
  | nil => simp
  | cons f fins ih =>
    cases ex with
    | nil => simp at hex
    | cons e ex =>
      simp only [List.length_cons, add_left_inj] at hex
      rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.map_cons, List.prod_cons, ih ex hex]
      simp [Fin.prod_univ_succ, CPolynomial.toPoly_pow]

/-- **Completeness, step 4:** at each listed fibre, `π^{h_k + g_k}` divides every `rⱼ` (the key lemma). -/
lemma fibre_dvd (sp : LSpec S C B mc Bi mci s m lc) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (z : FF C)
    (hz : z ∈ LSpace C D) (r : ℕ → K[X])
    (hr : algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp) *
        CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp)) * z =
      ∑ j ∈ Finset.range C.n, algebraMap (Polynomial K) (FF C) (r j) * vElem C B s lc j)
    (k : ℕ) (hk : k < s.fins.length) (j : ℕ) (hj : j < C.n) :
    CPolynomial.toPoly s.fins[k].π ^ (lc.hexp.getD k 0 + lc.gexp.getD k 0) ∣ r j := by
  obtain ⟨hBF, hBspan, -, hfib, -, -, -⟩ := sp.supp
  have hmax := hBF
  have hfw := hfib _ (List.getElem_mem hk)
  set fw := s.fins[k]
  set ms := m.fin.getD k []
  obtain ⟨-, hl2, -⟩ := checkMults_spec sp.mults
  have hlen : ms.length = fw.places.length := hl2 k hk
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib lc.dexp
  choose vf εf hεf hvf huniq hbr hπm using fun i => fibre_place B mc hmax fw hfw i
  have hpc : ∀ i : Fin fw.places.length, PlaceCheck S C B fw.π (fw.places.get i) :=
    fun i => placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ i))
  haveI : ∀ i : Fin fw.places.length, Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) :=
    fun i => ⟨S.sound _ _ (hpc i).μIrr⟩
  have H := localData_fin C B mc hmax fw hfw εf hεf ms hlen lc.N _ hδ (lc.L.getD k []) (sp.fin k hk).1
    (sp.fin k hk).2
  -- `h g = π^{h_k + g_k} · G'`
  have hfac : ∃ G' : K[X], CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp) *
      CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp) =
      CPolynomial.toPoly fw.π ^ (lc.hexp.getD k 0 + lc.gexp.getD k 0) * G' := by
    rw [toPoly_piPow s.fins lc.hexp sp.hxlen, toPoly_piPow s.fins lc.gexp sp.glen, ← Finset.prod_mul_distrib]
    refine ⟨∏ l ∈ (Finset.univ : Finset (Fin s.fins.length)).erase ⟨k, hk⟩,
      CPolynomial.toPoly s.fins[l].π ^ lc.hexp.getD l 0 *
      CPolynomial.toPoly s.fins[l].π ^ lc.gexp.getD l 0, ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin s.fins.length)), pow_add]
    rfl
  obtain ⟨G', hG'⟩ := hfac
  have hzF : (aeval (xF C)).toRingHom (CPolynomial.toPoly fw.π ^ (lc.hexp.getD k 0 + lc.gexp.getD k 0) * G') * z =
      ∑ j : Fin C.n, (aeval (xF C)).toRingHom (r j) *
        (vecL B C (colN lc.N C.n j) / algebraMap (Polynomial K) (FF C)
          (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.dexp))) := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_xF]
    rw [← hG', hr, ← Fin.sum_univ_eq_sum_range (fun j => algebraMap (Polynomial K) (FF C) (r j) * vElem C B s lc j)]
    rfl
  have hzord : ∀ i : Fin fw.places.length, ((-(ms.getD i 0) : ℤ) : WithTop ℤ) ≤ (εf i z).orderTop := by
    intro i
    have hPl : PlaceIs C (fw.places.get i) (vf i).asIdeal := ((huniq i (vf i)).2 rfl)
    have hzv := hz (.inl (vf i))
    rw [show D (.inl (vf i)) = wdivFun C s m (.inl (vf i)) from congrFun hD _,
      wdivFun_inl_of C sp.supp sp.mults k hk i i.2 (vf i) hPl] at hzv
    exact (hbr i z _).1 hzv
  exact Key.fin_dvd (monic_of_lc (hpc ⟨0, by
      have := fibre_nonempty hmax hfw; exact List.length_pos_of_ne_nil this⟩).πlc) H _ G'
    (fun j : Fin C.n => r j) z hzF hzord ⟨j, hj⟩

/-- **Completeness, step 5:** `h·g` divides every `rⱼ` (the listed `π` are pairwise coprime). -/
lemma gh_dvd (sp : LSpec S C B mc Bi mci s m lc) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (z : FF C)
    (hz : z ∈ LSpace C D) (r : ℕ → K[X])
    (hr : algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp) *
        CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp)) * z =
      ∑ j ∈ Finset.range C.n, algebraMap (Polynomial K) (FF C) (r j) * vElem C B s lc j)
    (j : ℕ) (hj : j < C.n) :
    CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp) *
      CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp) ∣ r j := by
  obtain ⟨hBF, hBspan, -, hfib, -, -, hdist⟩ := sp.supp
  have hmax := hBF
  rw [toPoly_piPow s.fins lc.hexp sp.hxlen, toPoly_piPow s.fins lc.gexp sp.glen, ← Finset.prod_mul_distrib]
  simp_rw [← pow_add]
  refine Finset.prod_dvd_of_coprime ?_ fun k _ => fibre_dvd sp D hD z hz r hr k k.2 j hj
  intro a _ b _ hab
  refine IsCoprime.pow (coprime_pi hmax (hfib _ (List.getElem_mem _)) (hfib _ (List.getElem_mem _)) ?_)
  have := hdist a b a.2 b.2 (Fin.val_ne_of_ne hab)
  simpa [List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem b.2] using this

/-- **Completeness, steps 6–7:** with `λⱼ = rⱼ/(h g)`, `z = Σ λⱼ(x) vⱼ`, and the key lemma at infinity
bounds `deg λⱼ ≤ dⱼ`; so `z` lies in the span of the certified basis. -/
lemma mem_span (sp : LSpec S C B mc Bi mci s m lc) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (z : FF C)
    (hz : z ∈ LSpace C D) : z ∈ Submodule.span K (Set.range (basisL C B s lc)) := by
  obtain ⟨hBF, hBspan, hBi, hfib, hfi, hπ, -⟩ := sp.supp
  have hmax := hBF
  obtain ⟨a, ha⟩ := gz_mem sp D hD z hz
  obtain ⟨r, hr⟩ := hgz_comb sp z a ha
  set P := CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp) *
    CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.gexp)
  have hP : P ≠ 0 := mul_ne_zero (toPoly_piPow_ne_zero hmax s.fins hfib _) (toPoly_piPow_ne_zero hmax s.fins hfib _)
  choose lam hlam using fun j : Fin C.n => gh_dvd sp D hD z hz r hr j j.2
  have hPF : algebraMap (Polynomial K) (FF C) P ≠ 0 :=
    fun h => hP (algebraMap_injective C (h.trans (map_zero _).symm))
  have hzl : z = ∑ j : Fin C.n, (aeval (xF C)) (lam j) * vElem C B s lc j := by
    apply mul_left_cancel₀ hPF
    rw [hr, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => algebraMap (Polynomial K) (FF C) (r j) *
      vElem C B s lc j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlam j, map_mul, mul_assoc]; simp only [aeval_xF]; rfl
  -- the key lemma at infinity
  set δ := piPow (s.fins.map (·.π)) lc.dexp
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib lc.dexp
  have hpc : ∀ i : Fin s.inf.places.length, PlaceCheck S C.atInf Bi pXK (s.inf.places.get i) := fun i => by
    have := placeCheck_of ((checkFibre_spec hfi).1 _ (List.get_mem _ i)); rwa [hπ] at this
  have : ∀ i : Fin s.inf.places.length, Fact (Irreducible (CPolynomial.toPoly (s.inf.places.get i).μ)) :=
    fun i => ⟨S.sound _ _ (hpc i).μIrr⟩
  choose wf εf hεf hvf huniq hbr using fun i => val_bridge_inf_of C Bi mci hBi s.inf hπ hfi i
  obtain ⟨-, -, hl3⟩ := checkMults_spec sp.mults
  have H := localData_inf C B mc hmax Bi s.inf hπ hfi εf hεf m.inf hl3 lc.N δ hδ lc.d lc.Linf sp.inf2 sp.inf6
  have hzord : ∀ i : Fin s.inf.places.length, ((-(m.inf.getD i 0) : ℤ) : WithTop ℤ) ≤
      (((εf i).comp (phiInf C : FF C →+* FF C.atInf)) z).orderTop := by
    intro i
    have hzv := hz (.inr (wf i))
    rw [show D (.inr (wf i)) = wdivFun C s m (.inr (wf i)) from congrFun hD _,
      wdivFun_inr_of C sp.supp sp.mults i i.2 (wf i) ((huniq i (wf i)).2 rfl)] at hzv
    exact (hbr i z _).1 hzv
  have hdeg := Key.inf_deg (xF_ne_zero C) (fun j : Fin C.n => lc.d.getD j 0) H lam z hzl hzord
  -- expand into the span
  rw [hzl]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℤ) ≤ lc.d.getD j 0
  · rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, ⟨k, by omega⟩⟩, rfl⟩)
  · rw [hdeg j k (by omega), zero_smul, zero_mul]; exact Submodule.zero_mem _

end Membership

section Indep

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
  {mci : MaxCert K} {s : (WSuppK K W)} {m : Mults} {lc : LCert K}

/-- The `vⱼ` are a `K(x)`-basis: `h bₖ = Σⱼ Sⱼₖ vⱼ` (K4), so they span, and there are `n` of them. -/
lemma vElem_indep (sp : LSpec S C B mc Bi mci s m lc) :
    LinearIndependent (RatFunc K) (fun j : Fin C.n => vElem C B s lc j) := by
  obtain ⟨hBF, hBspan, -, hfib, -, -, -⟩ := sp.supp
  have hmax := hBF
  have hδ := toPoly_piPow_ne_zero hmax s.fins hfib lc.dexp
  have hh := toPoly_piPow_ne_zero hmax s.fins hfib lc.hexp
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_
    (by rw [Fintype.card_fin, finrank_FF C (hmax.order).valid.1])
  rw [← (bK hmax).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [bK_apply]
  set h := CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.hexp)
  have hmem : h • bv B C k ∈ Submodule.span (RatFunc K) (Set.range fun j : Fin C.n => vElem C B s lc j) := by
    rw [Algebra.smul_def, h_mul_bv B sp.k4 hδ k]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_range.1 hj⟩, rfl⟩)
  have hhK : algebraMap K[X] (RatFunc K) h ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hh
  have : bv B C k = (algebraMap K[X] (RatFunc K) h)⁻¹ • (h • bv B C k) := by
    rw [← algebraMap_smul (RatFunc K) h (bv B C k), smul_smul, inv_mul_cancel₀ hhK, one_smul]
  rw [this]; exact Submodule.smul_mem _ _ hmem

/-- The certified basis `{xⁱ vⱼ}` is `K`-linearly independent. -/
lemma basisL_indep (sp : LSpec S C B mc Bi mci s m lc) : LinearIndependent K (basisL C B s lc) := by
  have hA : LinearIndependent K[X] (fun j : Fin C.n => vElem C B s lc j) :=
    (vElem_indep sp).restrict_scalars' K[X]
  rw [Fintype.linearIndependent_iff] at hA ⊢
  intro g hg ji
  set p : Fin C.n → K[X] := fun j => ∑ i : Fin (lc.d.getD j 0 + 1).toNat, Polynomial.C (g ⟨j, i⟩) * X ^ (i : ℕ)
  have hp : ∑ j, p j • vElem C B s lc j = 0 := by
    rw [← hg, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [p, Finset.sum_smul, basisL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    simp only [← aeval_xF, map_mul, map_pow, aeval_X, aeval_C]
    ring
  have h0 := congrArg (Polynomial.coeff · (ji.2 : ℕ)) (hA p hp ji.1)
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h0
  rw [Finset.sum_eq_single ji.2 (fun i _ hi => if_neg (fun h => hi (Fin.ext h.symm)))
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at h0
  exact h0

end Indep

section Headline

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

/-- D-S4 from the unpacked check (ADR 0054: the closed-form entry point `checkLP` gives `LSpec`
too). -/
theorem L_basis_of (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (m : Mults) (lc : LCert K) (sp : LSpec S C B mc Bi mci s m lc) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span K (Set.range (basisL C B s lc)) ∧
      LinearIndependent K (basisL C B s lc) := by
  obtain ⟨D, hD⟩ := wdiv_exists_of C B mc Bi mci s m sp.supp sp.mults
  refine ⟨D, hD, Set.ext fun z => ⟨fun hz => mem_span sp D hD z hz, fun hz => span_le_LSpace sp D hD hz⟩,
    basisL_indep sp⟩

variable (S) in
/-- **D-S4 (G3b), the certified basis of `L(D)`** (Hess Thm 5.1): for the divisor `D` the
witnessed divisor denotes, `L(D)` is the `K`-span of `{xⁱ vⱼ : 0 ≤ i ≤ dⱼ}`, which is linearly
independent; so `ℓ(D) = Σⱼ max(0, dⱼ + 1)`. -/
theorem L_basis (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (m : Mults) (lc : LCert K) (h : checkLK S C B mc Bi mci s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span K (Set.range (basisL C B s lc)) ∧
      LinearIndependent K (basisL C B s lc) :=
  L_basis_of C B mc Bi mci s m lc (checkL_spec C B mc Bi mci s m lc h)

variable (S) in
/-- **D-S5 (G3b).** A certificate with every `dⱼ < 0` proves `L(D) = 0` (`d` read through `getD`, as
`basisL` reads it; v2, review M-2). -/
theorem L_eq_bot (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W))
    (m : Mults) (lc : LCert K) (h : checkLK S C B mc Bi mci s m lc = true) (hd : ∀ j < C.n, lc.d.getD j 0 < 0) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧ LSpace C D = {0} := by
  obtain ⟨D, hD, hL, -⟩ := L_basis S C B mc Bi mci s m lc h
  refine ⟨D, hD, ?_⟩
  have hE : IsEmpty (LIdx C lc) := ⟨fun ji => by
    have := ji.2.2; have := hd ji.1 ji.1.2; omega⟩
  rw [hL, Set.range_eq_empty, Submodule.span_empty, Submodule.bot_coe]

end Headline


end Risch.GC.K
