import Risch.AlgC.M4.P6.PrinInfP
import Risch.AlgC.M2.RB.PrinKInv

/-!
# ADR 0062 P6-S6 (completeness): `combUK` over `unkP`, and `invOfP` succeeds

Milestone 2's `PrinKRep` and `PrinKInv` with P's unknowns `unkP n M` (`k + l ≤ M`) and structure constants `mcPowP`:
coordinates within the weight `M` are a `combUK` over `unkP` (`combUK_coeffsP`), and `invOfP` finds the inverse's
coordinates when some `u₀` of weight `≤ M′` has `vecL u · vecL u₀ = δδ′` (`invOfP_some`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.Linear Polynomial Risch.AlgC.M2 Matrix

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Rep

variable {n M : ℕ}

lemma coeff_combUK_getElemP (v : ℕ → K) (c0 : ℕ) (hc0 : c0 < (unkP n M).length) :
    (tp (lget (combUK n (unkP n M) v) (unkP n M)[c0].1)).coeff
      (unkP n M)[c0].2 = v c0 := by
  set us := unkP n M
  have hi := ((mem_unkP n M _).1 (List.getElem_mem hc0)).1
  rw [coeff_combUK n us v _ _ hi, Finset.sum_eq_single c0]
  · rw [List.getD_eq_getElem _ _ hc0, if_pos rfl]
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [List.getD_eq_getElem _ _ hb, if_neg]
    intro h
    exact hne ((unkP_nodup n M).getElem_inj_iff.1 (by rw [h]))
  · intro h; exact absurd (Finset.mem_range.2 hc0) h

lemma coeff_combUK_not_memP (v : ℕ → K) (i j : ℕ) (hi : i < n) (hp : (i, j) ∉ unkP n M) :
    (tp (lget (combUK n (unkP n M) v) i)).coeff j = 0 := by
  rw [coeff_combUK n _ v _ _ hi]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [List.getD_eq_getElem _ _ hc, if_neg]
  intro h; exact hp (h ▸ List.getElem_mem hc)

lemma deg_combUK_leP (v : ℕ → K) (i : ℕ) (hi : i < n)
    (h0 : tp (lget (combUK n (unkP n M) v) i) ≠ 0) :
    (tp (lget (combUK n (unkP n M) v) i)).natDegree + i ≤ M := by
  by_contra hc
  apply h0
  apply Polynomial.leadingCoeff_eq_zero.1
  exact coeff_combUK_not_memP v i _ hi fun hm => hc (by have := ((mem_unkP n M _).1 hm).2; dsimp only at this; omega)

lemma combUK_coeffsP (u : List (Poly K))
    (hu : ∀ k < n, tp (lget u k) ≠ 0 → (tp (lget u k)).natDegree + k ≤ M)
    (i : ℕ) (hi : i < n) :
    tp (lget (combUK n (unkP n M) fun c =>
      (tp (lget u ((unkP n M).getD c (0, 0)).1)).coeff
        ((unkP n M).getD c (0, 0)).2) i) = tp (lget u i) := by
  set us := unkP n M
  ext j
  by_cases hp : (i, j) ∈ us
  · obtain ⟨c0, hc0, hc0e⟩ := List.getElem_of_mem hp
    have := coeff_combUK_getElemP (n := n) (M := M)
      (fun c => (tp (lget u (us.getD c (0, 0)).1)).coeff (us.getD c (0, 0)).2) c0 hc0
    rw [hc0e] at this
    rw [this, List.getD_eq_getElem _ _ hc0, hc0e]
  · rw [coeff_combUK_not_memP _ i j hi hp]
    symm
    by_cases h0 : tp (lget u i) = 0
    · rw [h0, coeff_zero]
    · apply coeff_eq_zero_of_natDegree_lt
      have := hu i hi h0
      by_contra hc
      exact hp ((mem_unkP n M _).2 ⟨hi, by dsimp only; omega⟩)


end Rep

section Inv

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
lemma tp_symmP (p : K[X]) : tp (CPolynomial.ringEquiv.symm p) = p :=
  CPolynomial.ringEquiv.apply_symm_apply p

omit [CharZero K] [Fact (Irreducible C.toPolyK)] in
lemma tp_injectiveP {p q : Poly K} (h : tp p = tp q) : p = q := CPolynomial.ringEquiv.injective h

lemma coords_uniqueP (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (p q : ℕ → K[X])
    (h : ∑ k ∈ Finset.range C.n, ιA (p k) * yF C ^ k = ∑ k ∈ Finset.range C.n, ιA (q k) * yF C ^ k) :
    ∀ k < C.n, p k = q k := by
  let L : (ℕ → K[X]) → List (Poly K) := fun f => (List.range C.n).map fun k => CPolynomial.ringEquiv.symm (f k)
  have hL : ∀ f k, k < C.n → tp (lget (L f) k) = f k := fun f k hk => by
    simp only [L, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, tp_symmP]
  have hv : ∀ f, Risch.GC.K.vecL (powBK C.n) C (L f) = ∑ k ∈ Finset.range C.n, ιA (f k) * yF C ^ k := fun f => by
    rw [Risch.GC.K.vecL_powB]
    exact Finset.sum_congr rfl fun k hk => by rw [hL f k (Finset.mem_range.1 hk)]
  intro k hk
  have := Risch.GC.K.lget_eq_of_vecL_eq (u := L p) (v := L q) hmax (by rw [hv p, hv q]; exact h) k hk
  rw [← hL p k hk, ← hL q k hk, this]

lemma tp_prodCoords_combUKP (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (u : List (Poly K)) (us : List (ℕ × ℕ)) (x : ℕ → K)
    (i : ℕ) (hi : i < C.n) :
    tp (lget (prodCoords C.n (mcPowP C) u (combUK C.n us x)) i) = ∑ c ∈ Finset.range us.length,
      Polynomial.C (x c) * tp (lget (prodCoords C.n (mcPowP C) u
        (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) i) := by
  refine coords_uniqueP hmax (fun k => tp (lget (prodCoords C.n (mcPowP C) u (combUK C.n us x)) k))
    (fun k => ∑ c ∈ Finset.range us.length, Polynomial.C (x c) *
      tp (lget (prodCoords C.n (mcPowP C) u (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) k)) ?_ i hi
  rw [← Risch.GC.K.vecL_powB, show prodCoords C.n (mcPowP C) u (combUK C.n us x) =
    cmul (mcPowP C) C.n u (combUK C.n us x) from rfl, Risch.GC.K.vecL_cmul hmax, vecL_combUK, Finset.mul_sum]
  have hP : ∀ c, Risch.GC.K.vecL (powBK C.n) C u *
      Risch.GC.K.vecL (powBK C.n) C (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) =
      ∑ k ∈ Finset.range C.n, ιA (tp (lget (prodCoords C.n (mcPowP C) u
        (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) k)) * yF C ^ k := fun c => by
    rw [← Risch.GC.K.vecL_powB, show prodCoords C.n (mcPowP C) u _ = cmul (mcPowP C) C.n u _ from rfl,
      Risch.GC.K.vecL_cmul hmax]
  simp_rw [mul_left_comm (Risch.GC.K.vecL (powBK C.n) C u), hP, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]; ring

omit [CharZero K] in
lemma natDegree_lget_le_maxDegKP (P : List (Poly K)) (i : ℕ) : (lget P i).natDegree ≤ M2.maxDegK P := by
  unfold M2.maxDegK
  rw [List.foldl_map]
  by_cases hi : i < P.length
  · have := (M1.le_foldl_max' P (fun p : Poly K => p.natDegree) 0).2 _ (List.getElem_mem hi)
    rwa [show lget P i = P[i] by
      simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]]
  · rw [Risch.GC.K.lget_eq_zero (by omega)]
    rw [show (0 : Poly K).natDegree = 0 by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, natDegree_zero]]
    exact Nat.zero_le _

/-- **`invOfK` succeeds** when the inverse has coordinates within the bounds. -/
theorem invOfP_some (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (u : List (Poly K)) (δ δ' : Poly K) (M' : ℕ) (u0 : List (Poly K))
    (hdeg : ∀ k < C.n, tp (lget u0 k) ≠ 0 → (tp (lget u0 k)).natDegree + k ≤ M')
    (hprod : Risch.GC.K.vecL (powBK C.n) C u * Risch.GC.K.vecL (powBK C.n) C u0 = ιA (tp (δ * δ'))) :
    ∃ u', invOfP C u δ δ' M' = some u' ∧ u'.length = C.n ∧
      ∀ i < C.n, lget (prodCoords C.n (mcPowP C) u u') i = lget (lscale (δ * δ') (mcPowP C).one) i := by
  unfold invOfP
  dsimp only
  set us' := unkP C.n M' with hus'
  set Ps : List (List (Poly K)) := us'.map fun c => prodCoords C.n (mcPowP C) u (monoUK C.n c.1 c.2) with hPs
  set rhs := lscale (δ * δ') (mcPowP C).one with hrhs
  set D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs) with hD2
  have hPsc : ∀ c < us'.length, Ps.getD c [] =
      prodCoords C.n (mcPowP C) u (monoUK C.n (us'.getD c (0, 0)).1 (us'.getD c (0, 0)).2) := fun c hc => by
    rw [hPs, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getD_eq_getElem _ _ hc]
  -- the product of any combination, coordinate by coordinate
  have hlin : ∀ (x : ℕ → K) (i : ℕ), i < C.n → tp (lget (prodCoords C.n (mcPowP C) u (combUK C.n us' x)) i) =
      ∑ c ∈ Finset.range us'.length, Polynomial.C (x c) * tp (lget (Ps.getD c []) i) := fun x i hi => by
    rw [tp_prodCoords_combUKP hmax u us' x i hi]
    exact Finset.sum_congr rfl fun c hc => by rw [hPsc c (Finset.mem_range.1 hc)]
  -- degrees at most `D2`
  have hdegP : ∀ (x : ℕ → K) (i : ℕ), i < C.n →
      (tp (lget (prodCoords C.n (mcPowP C) u (combUK C.n us' x)) i)).natDegree ≤ D2 := fun x i hi => by
    rw [hlin x i hi]
    refine natDegree_sum_le_of_forall_le _ _ fun c hc => (natDegree_C_mul_le _ _).trans ?_
    rw [← CPolynomial.natDegree_toPoly]
    refine (natDegree_lget_le_maxDegKP _ i).trans (le_trans ?_ (le_max_left _ _))
    by_cases hcl : c < Ps.length
    · rw [List.getD_eq_getElem _ _ hcl]
      have := (M1.le_foldl_max' Ps M2.maxDegK 0).2 _ (List.getElem_mem hcl)
      exact this
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [M2.maxDegK]
  have hdegR : ∀ i, (tp (lget rhs i)).natDegree ≤ D2 := fun i => by
    rw [← CPolynomial.natDegree_toPoly]
    exact (natDegree_lget_le_maxDegKP _ i).trans (le_max_right _ _)
  -- a solution exists
  set x0 : ℕ → K := fun c => (tp (lget u0 (us'.getD c (0, 0)).1)).coeff (us'.getD c (0, 0)).2 with hx0
  have hrep := combUK_coeffsP (n := C.n) (M := M') u0 hdeg
  have hsol : ∀ i < C.n, tp (lget (prodCoords C.n (mcPowP C) u (combUK C.n us' x0)) i) = tp (lget rhs i) := by
    intro i hi
    have hv : Risch.GC.K.vecL (powBK C.n) C (prodCoords C.n (mcPowP C) u (combUK C.n us' x0)) = Risch.GC.K.vecL (powBK C.n) C rhs := by
      rw [show prodCoords C.n (mcPowP C) u _ = cmul (mcPowP C) C.n u _ from rfl, Risch.GC.K.vecL_cmul hmax, hrhs,
        Risch.GC.K.vecL_lscale, Risch.GC.K.vecL_one hmax, mul_one, ← hprod]
      congr 1
      rw [Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB]
      exact Finset.sum_congr rfl fun k hk => by rw [hrep k (Finset.mem_range.1 hk)]
    rw [Risch.GC.K.lget_eq_of_vecL_eq hmax hv i hi]
  set rows := C.n * (D2 + 1) with hrows
  -- the matrix applied to a vector
  have hrow : ∀ r : ℕ, r < rows → r / (D2 + 1) < C.n := fun r hr => by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; exact hr
  have hA : ∀ (x : Fin us'.length → K) (r : Fin rows),
      ((fun (r : Fin rows) (c : Fin us'.length) => (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1)) :
        Matrix (Fin rows) (Fin us'.length) K) *ᵥ x) r =
      (tp (lget (prodCoords C.n (mcPowP C) u (combUK C.n us' (extVK x))) (r / (D2 + 1)))).coeff (r % (D2 + 1)) := by
    intro x r
    rw [hlin _ _ (hrow r r.2), finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.mulVec, dotProduct, coeff_C_mul, extVK, Fin.is_lt, dite_true, Fin.eta,
      CPolynomial.coeff_toPoly]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hb : ∀ r : Fin rows, (fun r : Fin rows => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))) r =
      (tp (lget rhs (r / (D2 + 1)))).coeff (r % (D2 + 1)) := fun r => CPolynomial.coeff_toPoly _ _
  have hX0 : ((fun (r : Fin rows) (c : Fin us'.length) => (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1)) :
        Matrix (Fin rows) (Fin us'.length) K) *ᵥ fun c => x0 c) =
      fun r : Fin rows => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1)) := by
    funext r
    rw [hA, CPolynomial.coeff_toPoly, combUK_congr C.n us' _ x0 fun c hc => by simp [extVK, hc], hsol _ (hrow r r.2)]
  split
  · rename_i y hy
    exfalso
    have hspec := (M1.solveF_cases _ _ _ _).2 y hy
    obtain ⟨hyA, hyb⟩ := hspec
    apply hyb
    rw [← hX0]
    refine (Matrix.dotProduct_mulVec _ _ _).trans ?_
    refine (congrArg (· ⬝ᵥ (fun c : Fin us'.length => x0 c)) hyA).trans ?_
    exact zero_dotProduct _
  · rename_i x hx
    have hspec := (M1.solveF_cases _ _ _ _).1 x hx
    refine ⟨_, rfl, length_combUK _ _ _, fun i hi => tp_injectiveP ?_⟩
    ext t
    by_cases ht : t ≤ D2
    · have hr : i * (D2 + 1) + t < rows := by rw [hrows]; nlinarith
      have h1 := congrFun hspec ⟨i * (D2 + 1) + t, hr⟩
      rw [hA] at h1
      rw [CPolynomial.coeff_toPoly] at h1
      have hdiv : (i * (D2 + 1) + t) / (D2 + 1) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (i * (D2 + 1) + t) % (D2 + 1) = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hdiv, hmod] at h1
      exact h1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegP _ i hi) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegR i) (by omega))]
end Inv

end Risch.AlgC.M4.P6
