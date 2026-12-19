import Risch.GC.C6c.PrinKer

/-!
# ADR 0065 C6c-2, toward S6: the rows read the divisor; kernel vectors are the principal function

* `rowsC_zero_iff`: the rows of `u` (weight `≤ M`) vanish iff `v(z_u/δ) ≤ exp(−m_v)` at every listed finite place
  and `w(z_u) ≤ exp(e·deg δ − m_w)` at every place at infinity.
* `kernelC_ne`: a principal `wdiv s m` gives a nonzero kernel vector (the coordinates of `δ·a`).
* `genC`: every nonzero kernel vector gives `f = z_u/δ` with `div f = wdiv s m` (CG-1, at degree `0`).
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

/-- **The rows read the values** (an element of weight `≤ M`). -/
theorem rowsC_zero_iff (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    {m : Mults} (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true) (u : List (Poly K))
    (hdeg : ∀ j < C.n, lget u j ≠ 0 →
      ((lget u j).natDegree : ℤ) + δs.getD j 0 ≤ boundC (deltaC s m).natDegree m) :
    (∀ r, (colC C B Bi δs s m u).getD r 0 = 0) ↔
      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal →
          Risch.GC.K.Place.val C (.inl v) (Risch.GC.K.vecL B C u / ιA (tp (deltaC s m))) ≤
            WithZero.exp (-((m.fin.getD k []).getD i 0))) ∧
      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
          Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL B C u) ≤
            WithZero.exp ((s.inf.places[i]).e * ((boundC (deltaC s m).natDegree m : ℕ) : ℤ) -
              ((s.inf.places[i]).e * (((boundC (deltaC s m).natDegree m : ℕ) : ℤ) - (deltaC s m).natDegree) +
                m.inf.getD i 0))) := by
  obtain ⟨hl1, hl2, hl3⟩ := Risch.GC.K.checkMults_spec hm
  obtain ⟨hpF, hpI⟩ := precC_spec hp
  have hδ : tp (deltaC s m) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  rw [colC, Risch.AlgC.M4.P6.allZero_append]
  refine and_congr ?_ ?_
  · unfold condAllC
    rw [Risch.AlgC.M2.flatMap_zero_iffK, Risch.AlgC.M1.forall_mem_zip_iff hl1.symm]
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    have hdl : (m.fin[k]'(hl1 ▸ hk)).length = s.fins[k].places.length := by
      have := hl2 k hk
      rwa [List.getD_eq_getElem _ _ (hl1 ▸ hk)] at this
    simp only
    rw [Risch.AlgC.M2.flatMap_zero_iffK, Risch.AlgC.M1.forall_mem_zip_iff hdl.symm]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp only
    have hfd : (s.fins[k], m.fin[k]'(hl1 ▸ hk)) ∈ s.fins.zip m.fin :=
      List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
    have hwd : (s.fins[k].places[i], (m.fin[k]'(hl1 ▸ hk))[i]'(hdl ▸ hi)) ∈
        s.fins[k].places.zip (m.fin[k]'(hl1 ▸ hk)) :=
      List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
    have hok := (hpF _ hfd _ hwd).1
    have hk' : k < m.fin.length := by omega
    have hi' : i < (m.fin[k]'hk').length := by omega
    have hgd : (m.fin.getD k []).getD i 0 = (m.fin[k]'(hl1 ▸ hk))[i]'(hdl ▸ hi) := by
      rw [List.getD_eq_getElem _ _ hk']
      exact List.getD_eq_getElem _ _ hi'
    constructor
    · intro h v hv
      rw [hgd]
      exact (condFin_zero_iff hs k hk i hi hδ _ hok u v hv).1 h
    · intro h
      have hfw := hs.fibs _ (List.getElem_mem hk)
      obtain ⟨v, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of C B mc hs.fin s.fins[k] hfw ⟨i, hi⟩
      have hv : Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal := (huniq v).2 rfl
      refine (condFin_zero_iff hs k hk i hi hδ _ hok u v hv).2 ?_
      have := h v hv
      rwa [hgd] at this
  · unfold condInfC
    rw [Risch.AlgC.M2.flatMap_zero_iffK, Risch.AlgC.M1.forall_mem_zip_iff hl3.symm]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp only
    have hwm : (s.inf.places[i], m.inf[i]'(hl3 ▸ hi)) ∈ s.inf.places.zip m.inf :=
      List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
    obtain ⟨h1, h2, -⟩ := hpI _ hwm
    have hgd : m.inf.getD i 0 = m.inf[i]'(hl3 ▸ hi) := List.getD_eq_getElem _ _ (hl3 ▸ hi)
    rw [hgd]
    constructor
    · intro h w hw
      exact (condInf_zero_iff hA hs i hi _ _ h1 (by simp only at h2; linarith) u hdeg w hw).1 h
    · intro h
      obtain ⟨w, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_inf_of C Bs mcs hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
      have hw : Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal := (huniq w).2 rfl
      exact (condInf_zero_iff hA hs i hi _ _ h1 (by simp only at h2; linarith) u hdeg w hw).2 (h w hw)

/-- `prinOfC`'s matrix. -/
def prinMatC (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) :
    Matrix (Fin (colC C B Bi δs s m (monoUK C.n 0 0)).length)
      (Fin (unkC C.n (boundC (deltaC s m).natDegree m) δs).length) K :=
  fun r c => (((unkC C.n (boundC (deltaC s m).natDegree m) δs).map fun c =>
    colC C B Bi δs s m (monoUK C.n c.1 c.2)).getD c []).getD r 0

lemma mulVec_prinC (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (hL : Risch.AlgC.M2.LinLK C.n (unkC C.n (boundC (deltaC s m).natDegree m) δs) (colC C B Bi δs s m))
    (v : Fin (unkC C.n (boundC (deltaC s m).natDegree m) δs).length → K) (r) :
    (prinMatC C B Bi δs s m *ᵥ v) r =
      (colC C B Bi δs s m (combUK C.n (unkC C.n (boundC (deltaC s m).natDegree m) δs) (extVK v))).getD r 0 := by
  rw [hL.2]
  simp only [Matrix.mulVec, dotProduct, prinMatC]
  rw [← Fin.sum_univ_eq_sum_range (fun c => extVK v c * _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [extVK, c.2, dite_true, Fin.eta]
  rw [mul_comm]
  congr 2
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getD_eq_getElem _ _ c.2]

/-- A principal divisor has degree `0`. -/
lemma deg_eq_zero_of_principal (hA : AC.checkAccept C B mc Bi mci δs = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (ha : Risch.GC.K.PrincipalRel C E 0 a) : C5c.Divisor.deg C E = 0 := by
  have h : C5c.divOf C a ha.1 = E := by
    ext P
    have h1 := C5c.val_divOf ha.1 P
    rw [ha.2 P, WithZero.exp_inj] at h1
    simp at h1; omega
  rw [← h]; exact C5c.deg_divOf hA ha.1

/-- The rows of a combination of `unkC` vanish iff the kernel equation holds. -/
lemma rows_of_ker (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    {m : Mults} (hp : precC C B Bi δs s m = true)
    (v : Fin (unkC C.n (boundC (deltaC s m).natDegree m) δs).length → K) :
    prinMatC C B Bi δs s m *ᵥ v = 0 ↔
      ∀ r, (colC C B Bi δs s m (combUK C.n (unkC C.n (boundC (deltaC s m).natDegree m) δs) (extVK v))).getD r 0 = 0 := by
  have hL := linL_colC hA hs hp (unkC C.n (boundC (deltaC s m).natDegree m) δs)
  constructor
  · intro hv r
    by_cases hr : r < (colC C B Bi δs s m (monoUK C.n 0 0)).length
    · have h1 := congrFun hv ⟨r, hr⟩
      rw [mulVec_prinC C B Bi δs s m hL v ⟨r, hr⟩, Pi.zero_apply] at h1
      exact h1
    · rw [List.getD_eq_default]
      rw [hL.1 _ (monoUK C.n 0 0)]; omega
  · intro h
    funext r
    rw [mulVec_prinC C B Bi δs s m hL v r, Pi.zero_apply]
    exact h r

/-- **A principal `wdiv s m` gives a nonzero kernel vector.** -/
theorem kernelC_ne (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    {m : Mults} (hm : Risch.GC.K.checkMults s m = true) (hp : precC C B Bi δs s m = true)
    (E : Risch.GC.K.Divisor C) (a : FF C) (hE : ⇑E = Risch.GC.K.wdivFun C s m) (ha : Risch.GC.K.PrincipalRel C E 0 a) :
    ∃ x : Fin (unkC C.n (boundC (deltaC s m).natDegree m) δs).length → K, x ≠ 0 ∧ prinMatC C B Bi δs s m *ᵥ x = 0 := by
  classical
  obtain ⟨-, -, h3⟩ := Risch.GC.K.checkMults_spec hm
  set M := boundC (deltaC s m).natDegree m with hM
  set us := unkC C.n M δs with hus
  obtain ⟨u0, hlen0, hu0, hdeg0⟩ := exists_clearedC hA hs m hm E a hE ha
  have hδ : tp (deltaC s m) ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  have hδA : ιA (tp (deltaC s m)) ≠ 0 := fun h => hδ (Risch.GC.K.algebraMap_injective C (h.trans (map_zero _).symm))
  set x0 : ℕ → K := fun c => (tp (lget u0 (us.getD c (0, 0)).1)).coeff (us.getD c (0, 0)).2 with hx0
  have hrep : ∀ j < C.n, tp (lget (combUK C.n us x0) j) = tp (lget u0 j) := fun j hj =>
    combUK_coeffsC u0 hdeg0 j hj
  have hcomb : combUK C.n us x0 = u0 := by
    refine List.ext_getElem (by rw [Risch.AlgC.M2.length_combUK, hlen0]) fun j h1 h2 => ?_
    have hj : j < C.n := by rwa [Risch.AlgC.M2.length_combUK] at h1
    have := CPolynomial.toPoly_injective (hrep j hj)
    rw [lget, lget, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
    exact this
  refine ⟨fun c => x0 c, ?_, ?_⟩
  · -- `δ·a ≠ 0` has a nonzero coordinate, whose leading coefficient is a component
    intro hx
    have hz : Risch.GC.K.vecL B C u0 ≠ 0 := by rw [hu0]; exact mul_ne_zero hδA ha.1
    obtain ⟨j, hj, hj0⟩ : ∃ j < C.n, lget u0 j ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hz
      have : ∀ i < C.n, lget u0 i = lget ([] : List (Poly K)) i := fun i hi => by rw [hno i hi]; rfl
      rw [Risch.GC.K.vecL]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [this i i.2]; simp [lget]
    have hmemu : (j, (lget u0 j).natDegree) ∈ us := (mem_unkC _ _ _ _).2 ⟨hj, hdeg0 j hj hj0⟩
    obtain ⟨c0, hc0, hc0e⟩ := List.getElem_of_mem hmemu
    have h0 := congrFun hx ⟨c0, hc0⟩
    simp only [Pi.zero_apply, hx0, List.getD_eq_getElem _ _ hc0, hc0e] at h0
    apply hj0
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    apply Polynomial.leadingCoeff_eq_zero.1
    rw [Polynomial.leadingCoeff, ← CPolynomial.natDegree_toPoly]
    exact h0
  · rw [rows_of_ker hA hs hp]
    have hext : combUK C.n us (extVK fun c : Fin us.length => x0 c) = combUK C.n us x0 :=
      Risch.AlgC.M2.combUK_congr _ _ _ _ fun c hc => by simp [extVK, hc]
    rw [hext, hcomb]
    refine (rowsC_zero_iff hA hs hm hp u0 hdeg0).2 ⟨fun k hk i hi v hv => ?_, fun i hi w hw => ?_⟩
    · rw [hu0, mul_div_cancel_left₀ _ hδA, Risch.AlgC.M2.val_a_eqK m E a hE ha (.inl v),
        Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v hv]
    · rw [hu0, Risch.AlgC.M2.placeVal_mulK,
        Risch.AlgC.M4.P6.val_poly_inf hs ⟨i, hi⟩ w hw _ hδ, Risch.AlgC.M2.val_a_eqK m E a hE ha (.inr w),
        Risch.GC.K.wdivFun_inr_of C hs hm i hi w hw, ← WithZero.exp_add, WithZero.exp_le_exp]
      simp only [List.get_eq_getElem]
      push_cast
      nlinarith

end Risch.GC.C6c
