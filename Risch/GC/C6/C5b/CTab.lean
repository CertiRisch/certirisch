import Risch.GC.C5b.TabAlg
import Risch.GC.C6.C5b.Dual
import Risch.GC.C6.C5b.InfBoundK

/-!
# ADR 0065 C5b-2: C1's multiplication table as a `Table` over `K[x]` (common to both routes)

Under C1's `checkAccept`, `w₀ = 1`, and the table `c_{ijk} = m3 mc i j k` of `wᵢw_j = Σ_k c_{ijk}w_k` is commutative,
unital at `0` and associative (by the linear independence of C1's basis over `K[x]`). Coordinates in C1's basis
(`InBK`) are unique, and multiply by the table: `InBK z u → InBK z' v → InBK (z z') (u ⋆ v)`.
-/

open Polynomial Risch.GC CompPoly

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

omit [Fact (Irreducible C.toPolyK)] in
theorem checkMax_of_accept (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) : checkMax C B mc = true := by
  have h := hA; unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1

omit [Fact (Irreducible C.toPolyK)] in
/-- The basis facts of C1's certificate. -/
theorem basisFacts_of_accept [Nontrivial (FF C)] (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    Risch.GC.KR.BasisFacts C B mc := by
  have hmax := checkMax_of_accept hA
  exact Risch.GC.KR.checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1)

theorem indep_of_accept (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    LinearIndependent (Polynomial K) (B.elemR C) := by
  have := nontrivial_of_checkMax C (checkMax_of_accept hA)
  have hf := basisFacts_of_accept (mc := mc) hA
  have h := Risch.GC.KR.bv_indepA hf
  rwa [Risch.GC.KR.bv_eq_elem hf] at h

theorem elemR_mul (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (i j : Fin C.n) :
    B.elemR C i * B.elemR C j = ∑ k : Fin C.n, tp (m3 mc i j k) • B.elemR C k := by
  have := nontrivial_of_checkMax C (checkMax_of_accept hA)
  have hf := basisFacts_of_accept (mc := mc) hA
  have h := Risch.GC.KR.bv_mul hf i j
  rwa [Risch.GC.KR.bv_eq_elem hf] at h

omit [Fact (Irreducible C.toPolyK)] in
theorem n_pos_of_accept (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) : 0 < C.n := by
  have := (Risch.GC.C4b.OverK.accept_facts hA).1; omega

/-- `w₀ = 1`. -/
theorem elemR_zero (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    B.elemR C ⟨0, n_pos_of_accept hA⟩ = 1 := by
  have h := hA
  unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hone0⟩, hone⟩, -⟩ := h
  have := nontrivial_of_checkMax C (checkMax_of_accept hA)
  have hf := (basisFacts_of_accept (mc := mc) hA).order
  have hden : tp (lget B.den 0) ≠ 0 := fun h0 =>
    hf.den_ne 0 (n_pos_of_accept hA) (CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact h0))
  rw [OrderBasis.elemR, Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one, hone0]
    rw [map_inv₀, mul_inv_cancel₀]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF C)).injective).2
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).2 hden)
  · intro r hr hr0
    have h0 := hone r (Finset.mem_range.1 hr)
    rcases h0 with h0 | h0
    · exact absurd h0 hr0
    · simp only [h0, CPolynomial.toPoly_zero, map_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.2 (n_pos_of_accept hA)) h0

/-- Coefficient comparison in C1's basis. -/
theorem coord_unique (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) {u v : Fin C.n → Polynomial K}
    (h : ∑ k, u k • B.elemR C k = ∑ k, v k • B.elemR C k) : u = v := by
  have hg : ∑ k, (u k - v k) • B.elemR C k = 0 := by
    have h0 := sub_eq_zero.2 h
    rw [← Finset.sum_sub_distrib] at h0
    exact (Finset.sum_congr rfl fun k _ => sub_smul _ _ _).trans h0
  have hind := indep_of_accept hA
  rw [Fintype.linearIndependent_iff] at hind
  exact funext fun k => sub_eq_zero.1 (hind (fun k => u k - v k) hg k)

theorem table_comm (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (i j : Fin C.n) :
    (fun k : Fin C.n => tp (m3 mc i j k)) = fun k : Fin C.n => tp (m3 mc j i k) :=
  coord_unique hA (u := fun k : Fin C.n => tp (m3 mc i j k)) (v := fun k : Fin C.n => tp (m3 mc j i k))
    ((elemR_mul hA i j).symm.trans ((mul_comm _ _).trans (elemR_mul hA j i)))

theorem table_unit (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (j : Fin C.n) :
    (fun k : Fin C.n => tp (m3 mc 0 j k)) = fun k : Fin C.n => if j = k then (1 : Polynomial K) else 0 := by
  refine coord_unique hA ?_
  have h := elemR_mul hA ⟨0, n_pos_of_accept hA⟩ j
  rw [elemR_zero hA, one_mul] at h
  rw [← show (∑ k : Fin C.n, tp (m3 mc (⟨0, n_pos_of_accept hA⟩ : Fin C.n) j k) • B.elemR C k) =
    ∑ k : Fin C.n, tp (m3 mc 0 j k) • B.elemR C k from rfl, ← h]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

theorem table_assoc (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (i j k : Fin C.n) :
    (fun m : Fin C.n => ∑ l : Fin C.n, tp (m3 mc i j l) * tp (m3 mc l k m)) =
      fun m : Fin C.n => ∑ l : Fin C.n, tp (m3 mc j k l) * tp (m3 mc i l m) := by
  have e1 : B.elemR C i * B.elemR C j * B.elemR C k =
      ∑ m : Fin C.n, (∑ l : Fin C.n, tp (m3 mc i j l) * tp (m3 mc l k m)) • B.elemR C m := by
    rw [elemR_mul hA i j, Finset.sum_mul]
    simp_rw [smul_mul_assoc, elemR_mul hA, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have e2 : B.elemR C i * (B.elemR C j * B.elemR C k) =
      ∑ m : Fin C.n, (∑ l : Fin C.n, tp (m3 mc j k l) * tp (m3 mc i l m)) • B.elemR C m := by
    rw [elemR_mul hA j k, Finset.mul_sum]
    simp_rw [mul_smul_comm, elemR_mul hA, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  exact coord_unique hA (u := fun m : Fin C.n => ∑ l : Fin C.n, tp (m3 mc i j l) * tp (m3 mc l k m))
    (v := fun m : Fin C.n => ∑ l : Fin C.n, tp (m3 mc j k l) * tp (m3 mc i l m))
    (e1.symm.trans ((mul_assoc _ _ _).trans e2))

/-- **C1's table**, with its identities. -/
noncomputable def tab1 (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) : Table (Polynomial K) C.n where
  T i j k := tp (m3 mc i j k)
  z := ⟨0, n_pos_of_accept hA⟩
  isTab :=
    { comm := fun i j k => by
        show tp (m3 mc i j k) = tp (m3 mc j i k)
        exact congrFun (table_comm hA i j) k
      unit := fun j k => by
        show tp (m3 mc 0 j k) = if j = k then 1 else 0
        exact congrFun (table_unit hA j) k
      assoc := fun i j k m => by
        show ∑ l : Fin C.n, tp (m3 mc i j l) * tp (m3 mc l k m) = ∑ l : Fin C.n, tp (m3 mc j k l) * tp (m3 mc i l m)
        exact congrFun (table_assoc hA i j k) m }

theorem tab1_T (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (i j k : Fin C.n) :
    (tab1 hA).T i j k = tp (m3 mc i j k) := rfl

theorem tab1_z (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    (tab1 hA).z = ⟨0, n_pos_of_accept hA⟩ := rfl

/-- Coordinates multiply by the table (for any table with C1's entries). -/
theorem InB_mul (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) {𝒯 : Table (Polynomial K) C.n}
    (h𝒯 : ∀ i j k, 𝒯.T i j k = tp (m3 mc i j k)) {z z' : FF C} {u v : Fin C.n → Polynomial K}
    (hz : InBK C B z u) (hz' : InBK C B z' v) :
    InBK C B (z * z') (TabAlg.coord ((TabAlg.ofCoord u : TabAlg 𝒯) * TabAlg.ofCoord v)) := by
  unfold InBK at *
  rw [hz, hz', Finset.sum_mul_sum]
  simp_rw [smul_mul_smul_comm, elemR_mul hA, Finset.smul_sum, smul_smul]
  simp only [TabAlg.coord_mul, TabAlg.coord_ofCoord, Finset.sum_smul, h𝒯]
  have e : ∀ f : Fin C.n → Fin C.n → Fin C.n → FF C, ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
    intro f
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun x => (x.2.2, x.1, x.2.1), invFun := fun y => (y.2.1, y.2.2, y.1),
        left_inv := fun x => rfl, right_inv := fun y => rfl } _ _ fun x => rfl
  exact e _

theorem InB_one (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) {𝒯 : Table (Polynomial K) C.n}
    (hz : 𝒯.z = ⟨0, n_pos_of_accept hA⟩) : InBK C B 1 (TabAlg.coord (1 : TabAlg 𝒯)) := by
  unfold InBK
  rw [Finset.sum_eq_single ⟨0, n_pos_of_accept hA⟩ (fun k _ hk => by
      rw [TabAlg.coord_one, hz]; simp [hk]) (by simp)]
  rw [TabAlg.coord_one, hz]
  simp only [ite_true, one_smul]
  exact (elemR_zero hA).symm

end Risch.GC.C5b.OverK
