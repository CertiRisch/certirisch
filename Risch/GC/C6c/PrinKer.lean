import Risch.GC.C6c.PrinOrd

/-!
# ADR 0065 C6c-2, toward S6: the kernel of `prinOfC`'s system

* `exists_clearedC`: for `div a = wdiv s m`, `δ·a` (`δ = deltaC s m`) lies in `L(M·(x)_∞)` (`M = boundC`), so its
  coordinates on `B` have `deg uⱼ + δⱼ ≤ M` (C5c-2's `LSpace_xInf_coords`): they are a combination of `unkC`.
* `kernel_condC`: those coordinates satisfy every condition (`condFin_zero_iff`, `condInf_zero_iff`).
* `gen_condC`: conversely, coordinates of weight `≤ M` satisfying every condition give `f = z_u/δ` with
  `div f ≥ wdiv s m`; at degree `0` (a principal divisor), `div f = wdiv s m` exactly (CG-1).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δs : List ℤ} {Bs : OrderBasis K}
  {mcs : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-! ### The unknowns `unkC` -/

section Unk

open Risch.AlgC.M2 (combUK monoUK)

lemma mem_unkC (n M : ℕ) (δs : List ℤ) (x : ℕ × ℕ) :
    x ∈ unkC n M δs ↔ x.1 < n ∧ (x.2 : ℤ) + δs.getD x.1 0 ≤ M := by
  simp only [unkC, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, l, hl, rfl⟩; exact ⟨hk, by simp only; omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, by omega, rfl⟩

lemma unkC_nodup (n M : ℕ) (δs : List ℤ) : (unkC n M δs).Nodup := by
  rw [unkC, List.nodup_flatMap]
  refine ⟨fun k _ => (List.nodup_range).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
  rw [Function.onFun, List.disjoint_left]
  intro x hx hx'
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l', -, h⟩ := List.mem_map.1 hx'
  exact hab (Prod.mk.inj h).1.symm

variable {n M : ℕ} {δs' : List ℤ}

lemma coeff_combUK_getElemC (v : ℕ → K) (c0 : ℕ) (hc0 : c0 < (unkC n M δs').length) :
    (tp (lget (combUK n (unkC n M δs') v) (unkC n M δs')[c0].1)).coeff (unkC n M δs')[c0].2 = v c0 := by
  have hi := ((mem_unkC n M δs' _).1 (List.getElem_mem hc0)).1
  rw [Risch.AlgC.M2.coeff_combUK n _ v _ _ hi, Finset.sum_eq_single c0]
  · rw [List.getD_eq_getElem _ _ hc0, if_pos rfl]
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [List.getD_eq_getElem _ _ hb, if_neg]
    intro h
    exact hne ((unkC_nodup n M δs').getElem_inj_iff.1 (by rw [h]))
  · intro h; exact absurd (Finset.mem_range.2 hc0) h

lemma coeff_combUK_not_memC (v : ℕ → K) (i j : ℕ) (hi : i < n) (hp : (i, j) ∉ unkC n M δs') :
    (tp (lget (combUK n (unkC n M δs') v) i)).coeff j = 0 := by
  rw [Risch.AlgC.M2.coeff_combUK n _ v _ _ hi]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [List.getD_eq_getElem _ _ hc, if_neg]
  intro h; exact hp (h ▸ List.getElem_mem hc)

lemma deg_combUK_leC (v : ℕ → K) (i : ℕ) (hi : i < n) (h0 : lget (combUK n (unkC n M δs') v) i ≠ 0) :
    ((lget (combUK n (unkC n M δs') v) i).natDegree : ℤ) + δs'.getD i 0 ≤ M := by
  have h0' : tp (lget (combUK n (unkC n M δs') v) i) ≠ 0 := fun h => h0 (CPolynomial.toPoly_injective
    (by rw [h, CPolynomial.toPoly_zero]))
  by_contra hc
  apply h0'
  apply Polynomial.leadingCoeff_eq_zero.1
  rw [Polynomial.leadingCoeff]
  refine coeff_combUK_not_memC v i _ hi fun hm => hc ?_
  have := ((mem_unkC n M δs' _).1 hm).2
  rw [CPolynomial.natDegree_toPoly]; exact this

lemma combUK_coeffsC (u : List (Poly K))
    (hu : ∀ k < n, lget u k ≠ 0 → ((lget u k).natDegree : ℤ) + δs'.getD k 0 ≤ M) (i : ℕ) (hi : i < n) :
    tp (lget (combUK n (unkC n M δs') fun c =>
      (tp (lget u ((unkC n M δs').getD c (0, 0)).1)).coeff ((unkC n M δs').getD c (0, 0)).2) i) = tp (lget u i) := by
  ext j
  by_cases hp : (i, j) ∈ unkC n M δs'
  · obtain ⟨c0, hc0, hc0e⟩ := List.getElem_of_mem hp
    have := coeff_combUK_getElemC (n := n) (M := M) (δs' := δs')
      (fun c => (tp (lget u ((unkC n M δs').getD c (0, 0)).1)).coeff ((unkC n M δs').getD c (0, 0)).2) c0 hc0
    rw [hc0e] at this
    rw [this, List.getD_eq_getElem _ _ hc0, hc0e]
  · rw [coeff_combUK_not_memC _ i j hi hp]
    symm
    by_cases h0 : lget u i = 0
    · rw [h0, CPolynomial.toPoly_zero, coeff_zero]
    · apply coeff_eq_zero_of_natDegree_lt
      have := hu i hi h0
      by_contra hc
      exact hp ((mem_unkC n M δs' _).2 ⟨hi, by rw [← CPolynomial.natDegree_toPoly] at hc; simp only; omega⟩)

end Unk

/-- The witness's `e` at a place at infinity is the ramification index of `(t)`. -/
lemma e_eq_eInf (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (i : Fin s.inf.places.length)
    (w : Risch.GC.K.InfPlace C) (hw : Risch.GC.K.PlaceIs C.atInf (s.inf.places.get i) w.1.asIdeal) :
    (s.inf.places.get i).e = C5c.eInf C w := by
  have h1 := Risch.AlgC.M4.P6.val_poly_inf hs i w hw pXK (by rw [pXK, CPolynomial.X_toPoly]; exact X_ne_zero)
  have h2 : Risch.GC.K.Place.val C (.inr w) (ιA (tp pXK)) = WithZero.exp (C5c.eInf C w : ℤ) := by
    show w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (ιA (tp pXK))) = _
    rw [pXK, CPolynomial.X_toPoly, ← C5c.xF_eq_algebraMap, Risch.GC.K.phiInf_xF, map_inv₀,
      C5c.val_xF_atInf, ← WithZero.exp_neg, neg_neg]
  rw [h2, WithZero.exp_inj] at h1
  have hd : (pXK : Poly K).natDegree = 1 := by
    rw [CPolynomial.natDegree_toPoly, pXK, CPolynomial.X_toPoly, natDegree_X]
  rw [hd, mul_one] at h1
  exact_mod_cast h1.symm

lemma vecL_eq_sum_elem (hmax : Risch.GC.K.BasisFacts C B mc) (u : List (Poly K)) :
    Risch.GC.K.vecL B C u = ∑ j : Fin C.n, tp (lget u j) • B.elemR C j := by
  rw [Risch.GC.K.vecL, Risch.GC.K.bv_eq_elem hmax, KR.elemR_eq_elem]

lemma lget_ofFun (c : Fin C.n → K[X]) (j : ℕ) (hj : j < C.n) :
    tp (lget ((List.range C.n).map fun i => if h : i < C.n then CPolynomial.ringEquiv.symm (c ⟨i, h⟩) else 0) j) =
      c ⟨j, hj⟩ := by
  rw [lget, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range, dif_pos hj]
  have := CPolynomial.ringEquiv_apply (R := K) (CPolynomial.ringEquiv.symm (c ⟨j, hj⟩))
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

/-- **`δ·a` has coordinates of weight `≤ M`** (`M = boundC`): it lies in `L(M·(x)_∞)`. -/
theorem exists_clearedC (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (E : Risch.GC.K.Divisor C) (a : FF C)
    (hE : ⇑E = Risch.GC.K.wdivFun C s m) (ha : Risch.GC.K.PrincipalRel C E 0 a) :
    ∃ u0 : List (Poly K), u0.length = C.n ∧ Risch.GC.K.vecL B C u0 = ιA (tp (deltaC s m)) * a ∧
      ∀ j < C.n, lget u0 j ≠ 0 → ((lget u0 j).natDegree : ℤ) + δs.getD j 0 ≤ boundC (deltaC s m).natDegree m := by
  classical
  set δ := deltaC s m with hδdef
  set M := boundC δ.natDegree m with hM
  have hlenA := Risch.AlgC.M2.aexpOfK_length hm
  have hδ : tp δ ≠ 0 := Risch.GC.K.toPoly_piPow_ne_zero hs.fin s.fins hs.fibs _
  set z0 := ιA (tp δ) * a with hz0
  have hmem : z0 ∈ Risch.GC.K.LSpace C (M • C5c.xInf C) := by
    intro P
    rcases P with v | w
    · rw [Finsupp.smul_apply, C5c.xInf_inl, smul_zero, WithZero.exp_zero]
      show v.valuation (FF C) z0 ≤ 1
      rw [hz0, Valuation.map_mul]
      by_cases hn : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
          Risch.GC.K.PlaceIs C (s.fins[k].places[i]) v.asIdeal
      · obtain ⟨k, hk, i, hi, hv⟩ := hn
        have h1 := Risch.AlgC.M2.val_piPow_listedK hs k hk i hi (Risch.AlgC.M2.aexpOfK s m) hlenA v hv
        have h2 := Risch.AlgC.M2.val_a_eqK m E a hE ha (.inl v)
        rw [Risch.GC.K.wdivFun_inl_of C hs hm k hk i hi v hv] at h2
        have h3 := Risch.AlgC.M2.tWK_eq hs m hm k hk i hi
        simp only [Risch.GC.K.Place.val] at h1 h2
        rw [show δ = piPow (s.fins.map (·.π)) (Risch.AlgC.M2.aexpOfK s m) from rfl, h1, h2, ← WithZero.exp_add,
          ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega
      · have hun : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ Risch.GC.K.PlaceIs C w v.asIdeal := by
          intro fw hfw w hw hP
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          exact hn ⟨k, hk, i, hi, hP⟩
        have h2 := Risch.AlgC.M2.val_a_eqK m E a hE ha (.inl v)
        rw [Risch.GC.K.wdivFun_inl_zero C v hun] at h2
        simp only [Risch.GC.K.Place.val, neg_zero, WithZero.exp_zero] at h2
        rw [h2, mul_one]
        exact Risch.GC.K.val_poly_le_one v _
    · obtain ⟨i, hi⟩ := Risch.AlgC.M4.P6.inf_listed hs w
      obtain ⟨-, -, h3⟩ := Risch.GC.K.checkMults_spec hm
      have hval := Risch.AlgC.M4.P6.val_poly_inf hs i w hi δ hδ
      have he := e_eq_eInf hs i w hi
      have h2 := Risch.AlgC.M2.val_a_eqK m E a hE ha (.inr w)
      rw [Risch.GC.K.wdivFun_inr_of C hs hm i i.2 w hi] at h2
      rw [Finsupp.smul_apply, C5c.xInf_inr, nsmul_eq_mul, hz0, Risch.AlgC.M2.placeVal_mulK, hval, h2,
        ← WithZero.exp_add, WithZero.exp_le_exp, he]
      obtain ⟨hmin0, hmink⟩ := minInfP_le m
      have hmi : Risch.AlgC.M4.P6.minInfP m ≤ m.inf.getD i 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hmink _ (List.getElem_mem _)
      have hM1 : ((δ.natDegree : ℤ) - Risch.AlgC.M4.P6.minInfP m) ≤ (M : ℤ) := by
        rw [hM, boundC]; exact Int.self_le_toNat _
      have hepos : 0 < C5c.eInf C w := C5c.eInf_pos w
      have hprod : ((M : ℤ) - δ.natDegree) ≤ (C5c.eInf C w : ℤ) * ((M : ℤ) - δ.natDegree) := by
        have : (0 : ℤ) ≤ (M : ℤ) - δ.natDegree := by omega
        have : (1 : ℤ) ≤ C5c.eInf C w := by exact_mod_cast hepos
        nlinarith
      push_cast
      nlinarith
  obtain ⟨c, hc, hdeg⟩ := C5c.LSpace_xInf_coords hA M hmem
  refine ⟨(List.range C.n).map fun i => if h : i < C.n then CPolynomial.ringEquiv.symm (c ⟨i, h⟩) else 0,
    by simp, ?_, fun j hj h0 => ?_⟩
  · rw [hc, vecL_eq_sum_elem hs.fin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lget_ofFun c j j.2]
  · have h0' : c ⟨j, hj⟩ ≠ 0 := fun h => h0 (CPolynomial.toPoly_injective
      (by rw [lget_ofFun c j hj, h, CPolynomial.toPoly_zero]))
    have := hdeg ⟨j, hj⟩ h0'
    rw [CPolynomial.natDegree_toPoly, lget_ofFun c j hj]
    exact this

end Risch.GC.C6c
