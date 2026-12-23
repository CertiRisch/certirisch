import Risch.GK.M2.RB.PsiSoundK
import Risch.GK.M2.RB.ReconK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): M2-S12b over `K` (the producer answers and passes)

Port of `Risch/AlgC/M2/RB/PsiOf.lean` over `K`:
* `rows_of_recon`: S12a's row identity read backwards (`blockRowK_psiBlock`, `sysRhsK_cast`);
* `checkPsi_of`: `checkPsi`'s conjuncts assemble;
* `exists_good_cs`: a starting solution from `exists_recon` over `K` (in `AlgebraicClosure K`), reduced mod `Rᵢ`, or
  `[1], [0], …` when every factor is linear over `K`;
* the solver over `K` (`zeroCols`, `zeroV`, `mulVec_zeroCols`) and **`psiOf_spec`**: for distinct monic irreducible
  `Rᵢ` over `K`, `psiOf` answers a `cs` that passes `checkPsi`.

Extra hypothesis: `[PresComplete K]` (every nonlinear factor's block is built). `ClassCBase K` gives
`FiniteDimensional ℚ K` (`finiteDimensional_K`) for `exists_recon`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.M2

open Polynomial CompPoly Risch Risch.NumField Risch.GC Risch.AlgCK Matrix

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- `0` as the default. -/
local instance instInhabitedKOf : Inhabited K := ⟨0⟩

/-- `ClassCBase K` makes `K` finite-dimensional over ℚ (`[K : ℚ] = d ≥ 1`). -/
theorem finiteDimensional_K : FiniteDimensional ℚ K :=
  Module.finite_of_finrank_pos (by rw [Risch.GK.M4.P6.finrank_K]; exact Risch.GK.M4.P6.d_pos)

/-- **S12a backwards.** A `cs` of the right shape that reconstructs every root solves the trace
equations. -/
theorem rows_of_recon [PresComplete K] (Rs : List (Poly K))
    (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) (cs : List (List (Poly K)))
    (hsh : ∀ i < Rs.length, ∀ k < (Rs.getD i 0).natDegree,
      ((cs.getD i []).getD k 0).natDegree < (Rs.getD i 0).natDegree)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]
    (hE : ∀ j < Rs.length, ∀ β ∈ rootsZK Ck (Rs.getD j 0), reconEK Rs cs β = β)
    (j : ℕ) (hj : j < Rs.length) (l : ℕ) (hl : l < (Rs.getD j 0).natDegree) :
    rowDotK (sysRowK Rs j l) (psiVec Rs cs) = sysRhsK Rs j l := by
  have hmem : ∀ i < Rs.length, Rs.getD i 0 ∈ Rs := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hlc : ∀ i < Rs.length, (Rs.getD i 0).leadingCoeff = 1 := fun i hi => by
    rw [CPolynomial.leadingCoeff_toPoly]; exact (hRs _ (hmem i hi)).1
  apply (algebraMap K Ck).injective
  rw [sysRow_dotK, map_sum, sysRhsK_cast Rs j l (hlc j hj) (hRs _ (hmem j hj)).2 hl,
    Finset.sum_congr rfl (fun i hi => blockRowK_psiBlock _ _ (hlc i (Finset.mem_range.1 hi))
      (hRs _ (hmem i (Finset.mem_range.1 hi))).2 (hlc j hj) (hRs _ (hmem j hj)).2 _
      (hsh i (Finset.mem_range.1 hi)) l hl), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have h := hE j hj β hβ
  unfold reconEK at h
  rw [h, pow_succ]

/-- The pairs are the rows `(j, l)`. -/
lemma mem_sysPairs (Rs : List (Poly K)) (pr : Array K × K) (h : pr ∈ sysPairsK Rs) :
    ∃ j < Rs.length, ∃ l < (Rs.getD j 0).natDegree, pr = (sysRowK Rs j l, sysRhsK Rs j l) := by
  simp only [sysPairsK, List.mem_flatMap, List.mem_range'_1, List.mem_map] at h
  obtain ⟨j, hj, l, hl, rfl⟩ := h
  exact ⟨j, by omega, l, by omega, rfl⟩

/-- **`checkPsi`'s conjuncts assemble.** -/
theorem checkPsi_of (Rs : List (Poly K)) (cs : List (List (Poly K)))
    (hlen : cs.length = Rs.length)
    (hlin : (Rs.any fun R => decide (2 ≤ R.natDegree)) = true →
      ∀ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree ∨ ∀ c ∈ cs.getD i [], c = 0)
    (hsh : ∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree ∧
      ∀ c ∈ cs.getD i [], c.natDegree < (Rs.getD i 0).natDegree)
    (hrows : ∀ pr ∈ sysPairsK Rs, rowDotK pr.1 (psiVec Rs cs) = pr.2) :
    checkPsi Rs cs = true := by
  simp only [checkPsi, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨hlen, ?_⟩, fun i hi => ⟨(hsh i hi).1, (hsh i hi).2⟩⟩, ?_⟩
  · by_cases hany : (Rs.any fun R => decide (2 ≤ R.natDegree)) = true
    · right
      intro i hi
      rcases hlin hany i hi with h | h
      · left; exact h
      · right; intro c hc; simp [h c hc]
    · left; simpa using hany
  · intro r hr
    rw [psiSystem_pairsK] at hr ⊢
    simp only [List.size_toArray, List.length_map] at hr
    have hp := hrows _ (List.getElem_mem hr)
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some]
    simpa [rowDotK, Array.getD_eq_getD_getElem?] using hp


section Good

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

omit [ClassCBase K] in
lemma zero_modByMonic' (R : (Poly K)) (hm : (tp R).Monic) : (0 : (Poly K)).modByMonic R = 0 := by
  rw [← CPolynomial.toPoly_inj, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _
    ((CPolynomial.monic_toPoly_iff R).2 hm), CPolynomial.toPoly_zero, Polynomial.zero_modByMonic]

omit [ClassCBase K] in
lemma cval_modByMonic (R : (Poly K)) (hm : (tp R).Monic) (c : (Poly K)) (ρ : Ck)
    (hρ : (tp R).eval₂ (algebraMap K Ck) ρ = 0) : cvalK ρ (c.modByMonic R) = cvalK ρ c := by
  have hmon : R.monic := (CPolynomial.monic_toPoly_iff R).2 hm
  unfold cvalK
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hmon]
  conv_rhs => rw [← Polynomial.modByMonic_add_div (tp c) (tp R)]
  rw [eval₂_add, eval₂_mul, hρ, zero_mul, add_zero]

omit [ClassCBase K] in
lemma reconE_congr (Rs : List (Poly K)) (cs cs' : List (List (Poly K)))
    (h : ∀ i < Rs.length, ∀ ρ ∈ rootsZK Ck (Rs.getD i 0), ∀ k < (Rs.getD i 0).natDegree,
      cvalK ρ ((cs'.getD i []).getD k 0) = cvalK ρ ((cs.getD i []).getD k 0)) (v : Ck) :
    reconEK Rs cs' v = reconEK Rs cs v := by
  unfold reconEK psiAtK
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun ρ hρ =>
    Finset.sum_congr rfl fun k hk => ?_
  rw [h i (Finset.mem_range.1 hi) ρ hρ k (Finset.mem_range.1 hk)]

end Good


section GoodCs

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

omit [ClassCBase K] in
/-- A linear monic factor has the one root `−a₀`. -/
lemma rootsZK_linear (R : Poly K) (hm : (tp R).Monic) (h1 : (tp R).natDegree = 1) :
    rootsZK Ck R = {algebraMap K Ck (-(tp R).coeff 0)} := by
  classical
  have heq := hm.eq_X_add_C h1
  have hmap : (tp R).map (algebraMap K Ck) = X - Polynomial.C (algebraMap K Ck (-(tp R).coeff 0)) := by
    conv_lhs => rw [heq]
    rw [Polynomial.map_add, map_X, Polynomial.map_C, map_neg, Polynomial.C_neg, sub_neg_eq_add]
  rw [rootsZK, hmap, roots_X_sub_C]
  rfl

omit [ClassCBase K] in
/-- On an element of `K`, `psiAtK c 1` multiplies by `c₀(ρ)`. -/
lemma psiAtK_one (c : List (Poly K)) (r q : K) :
    psiAtK c 1 (algebraMap K Ck r) (algebraMap K Ck q) = cvalK (algebraMap K Ck r) (c.getD 0 0) * algebraMap K Ck q := by
  unfold psiAtK
  rw [Finset.sum_range_one, coordAtK_one]

end GoodCs

/-- **A good starting solution.** Some `cs₀` of the right shape, with the linear maps `0` when some
factor is nonlinear, reconstructs every root (in `AlgebraicClosure K`): M2-S12's maps reduced mod
`Rᵢ` (their values at the roots are unchanged), or `[1], [0], …` when every factor is linear. -/
theorem exists_good_cs (Rs : List (Poly K)) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) :
    ∃ cs : List (List (Poly K)), cs.length = Rs.length ∧
      (∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree ∧
        ∀ c ∈ cs.getD i [], c.natDegree < (Rs.getD i 0).natDegree) ∧
      ((∃ R ∈ Rs, 2 ≤ R.natDegree) →
        ∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 → ∀ c ∈ cs.getD i [], c = 0) ∧
      ∀ j < Rs.length, ∀ β ∈ rootsZK (AlgebraicClosure K) (Rs.getD j 0), reconEK Rs cs β = β := by
  classical
  have hmem : ∀ i < Rs.length, Rs.getD i 0 ∈ Rs := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hR0 : ∀ i < Rs.length, Rs.getD i 0 ≠ 0 := fun i hi h => by
    have := (hRs _ (hmem i hi)).2; rw [h, CPolynomial.toPoly_zero] at this; exact not_irreducible_zero this
  have hd1 : ∀ i < Rs.length, 1 ≤ (Rs.getD i 0).natDegree := fun i hi => by
    rw [CPolynomial.natDegree_toPoly]; exact (hRs _ (hmem i hi)).2.natDegree_pos
  by_cases hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree
  · have := finiteDimensional_K (K := K)
    obtain ⟨cs, -, hlens, hz, hE⟩ := exists_recon (Ck := AlgebraicClosure K) Rs hnd hRs hnl
    set f : ℕ → (Poly K) → (Poly K) := fun i c => c.modByMonic (Rs.getD i 0) with hf
    have hget : ∀ i < Rs.length,
        ((List.range Rs.length).map fun i => (cs.getD i []).map (f i)).getD i [] = (cs.getD i []).map (f i) :=
      fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
          Option.getD_some]
    have hf0 : ∀ i < Rs.length, f i 0 = 0 := fun i hi => zero_modByMonic' _ (hRs _ (hmem i hi)).1
    refine ⟨(List.range Rs.length).map fun i => (cs.getD i []).map (f i), by simp, ?_, ?_, ?_⟩
    · intro i hi
      rw [hget i hi]
      refine ⟨by rw [List.length_map]; exact hlens i hi, fun c hc => ?_⟩
      obtain ⟨c0, -, rfl⟩ := List.mem_map.1 hc
      have hmon := (CPolynomial.monic_toPoly_iff (Rs.getD i 0)).2 (hRs _ (hmem i hi)).1
      rw [CPolynomial.natDegree_toPoly, hf, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hmon,
        CPolynomial.natDegree_toPoly]
      exact Polynomial.natDegree_modByMonic_lt _ (hRs _ (hmem i hi)).1
        fun h => (hRs _ (hmem i hi)).2.not_isUnit (h ▸ isUnit_one)
    · intro _ i hi h1 c hc
      rw [hget i hi] at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      rw [hz i hi h1 c0 hc0]
      exact hf0 i hi
    · intro j hj β hβ
      rw [reconE_congr Rs cs _ (fun i hi ρ hρ k _ => by
        have hg : ((cs.getD i []).map (f i)).getD k 0 = f i ((cs.getD i []).getD k 0) := by
          have := List.getD_map (cs.getD i []) 0 (n := k) (f i)
          rwa [hf0 i hi] at this
        rw [hget i hi, hg]
        exact cval_modByMonic _ (hRs _ (hmem i hi)).1 _ ρ ((mem_rootsZK (hR0 i hi) ρ).1 hρ))]
      exact hE β (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨_, hmem j hj, hβ⟩))
  · have hlin : ∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 := fun i hi => by
      have := hd1 i hi
      by_contra h
      exact hnl ⟨_, hmem i hi, by omega⟩
    have hget : ∀ i < Rs.length,
        ((List.range Rs.length).map fun i => if i = 0 then [(1 : (Poly K))] else [0]).getD i [] =
          if i = 0 then [(1 : (Poly K))] else [0] := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
    refine ⟨(List.range Rs.length).map fun i => if i = 0 then [(1 : (Poly K))] else [0], by simp, ?_,
      fun h => absurd h hnl, ?_⟩
    · intro i hi
      rw [hget i hi, hlin i hi]
      split_ifs <;> simp [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_one]
    · intro j hj β hβ
      have hroots : ∀ i < Rs.length, rootsZK (AlgebraicClosure K) (Rs.getD i 0) =
          {algebraMap K (AlgebraicClosure K) (-(tp (Rs.getD i 0)).coeff 0)} := fun i hi =>
        rootsZK_linear _ (hRs _ (hmem i hi)).1 (by rw [← CPolynomial.natDegree_toPoly]; exact hlin i hi)
      rw [hroots j hj, Finset.mem_singleton] at hβ
      subst hβ
      unfold reconEK
      have h0 : 0 < Rs.length := by omega
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h0) fun i hi hi0 => by
        rw [hroots i (Finset.mem_range.1 hi), Finset.sum_singleton, hlin i (Finset.mem_range.1 hi),
          avgOverF_algebraMap, psiAtK_one, hget i (Finset.mem_range.1 hi), if_neg hi0]
        simp [cvalK]]
      rw [hroots 0 h0, Finset.sum_singleton, hlin 0 h0, avgOverF_algebraMap, psiAtK_one, hget 0 h0, if_pos rfl]
      simp [cvalK, CPolynomial.toPoly_one]


/-! ### The unknown vector: sizes and the round trip `psiVec ∘ psiOfVec` -/

/-- The number of unknowns `Σ dᵢ²`. -/
def ncOf (Rs : List (Poly K)) : ℕ := ((Rs.map (·.natDegree)).map fun d => d * d).sum

omit [ClassCBase K] in
lemma toPoly_sumX (d : ℕ) (a : ℕ → K) :
    tp (((List.range d).map fun m => pCK (a m) * pXK ^ m).sum) =
      ∑ m ∈ Finset.range d, Polynomial.C (a m) * X ^ m := by
  rw [Risch.AlgC.M2.list_sum_range, CPolynomial.toPoly_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, CPolynomial.C_toPoly, pXK, CPolynomial.X_toPoly]

omit [ClassCBase K] in
lemma coeff_sumX (d : ℕ) (a : ℕ → K) (j : ℕ) (hj : j < d) :
    (((List.range d).map fun m => pCK (a m) * pXK ^ m).sum).coeff j = a j := by
  rw [CPolynomial.coeff_toPoly, toPoly_sumX, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range d) j, if_pos (Finset.mem_range.2 hj)]

omit [ClassCBase K] in
lemma natDegree_sumX (d : ℕ) (hd : 1 ≤ d) (a : ℕ → K) :
    (((List.range d).map fun m => pCK (a m) * pXK ^ m).sum).natDegree < d := by
  rw [CPolynomial.natDegree_toPoly, toPoly_sumX]
  have : (∑ m ∈ Finset.range d, Polynomial.C (a m) * X ^ m).natDegree ≤ d - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le (a m) m).trans (by have := Finset.mem_range.1 hm; omega)
  omega

omit [ClassCBase K] in
lemma ncOf_eq (Rs : List (Poly K)) : ncOf Rs = ∑ i ∈ Finset.range Rs.length, (Rs.getD i 0).natDegree *
    (Rs.getD i 0).natDegree := by
  have := Risch.AlgC.M2.sum_take_sq (Rs.map (·.natDegree)) Rs.length (by simp)
  rw [List.take_of_length_le (by simp)] at this
  rw [ncOf, this]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp [List.getD_eq_getElem?_getD, hi']

omit [ClassCBase K] in
lemma off_eq (Rs : List (Poly K)) (i : ℕ) (hi : i ≤ Rs.length) :
    (((Rs.map (·.natDegree)).take i).map fun d => d * d).sum =
      ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree := by
  rw [Risch.AlgC.M2.sum_take_sq _ i (by simpa using hi)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < Rs.length := by have := Finset.mem_range.1 ht; omega
  simp [List.getD_eq_getElem?_getD, ht']

omit [ClassCBase K] in
/-- **The round trip.** `psiVec` reads back what `psiOfVec` wrote. -/
theorem psiVec_psiOfVec (Rs : List (Poly K)) (y : Array K) :
    psiVec Rs (psiOfVec Rs y) = ((List.range (ncOf Rs)).map fun c => y.getD c 0).toArray := by
  set d : ℕ → ℕ := fun i => (Rs.getD i 0).natDegree with hd
  have hds : ∀ i, (Rs.map (·.natDegree)).getD i 0 = d i := fun i => by
    rw [show (0 : ℕ) = CPolynomial.natDegree (0 : (Poly K)) by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero], List.getD_map]
  unfold psiVec
  rw [ncOf_eq, ← Risch.AlgC.M2.flatMap_range_off (fun i => d i * d i) (fun c => y.getD c 0) Rs.length]
  simp only
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < Rs.length := List.mem_range.1 hi
  simp only [hds]
  refine List.map_congr_left fun mk hmk => ?_
  have hmk' : mk < d i * d i := List.mem_range.1 hmk
  have hdpos : 0 < d i := Nat.pos_of_ne_zero fun h => by rw [h] at hmk'; simp at hmk'
  have hget : (psiOfVec Rs y).getD i [] = (List.range (d i)).map fun k =>
      ((List.range (d i)).map fun m => pCK (y.getD ((((Rs.map (·.natDegree)).take i).map fun d => d * d).sum
        + m * d i + k) 0) * pXK ^ m).sum := by
    simp only [psiOfVec, hds]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi', Option.map_some,
      Option.getD_some]
  rw [hget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hdpos),
    Option.map_some, Option.getD_some, coeff_sumX _ _ _ (Nat.div_lt_of_lt_mul hmk'), off_eq Rs i hi'.le,
    Nat.add_assoc, Nat.div_add_mod' mk (d i)]


omit [ClassCBase K] in
lemma psiVec_size (Rs : List (Poly K)) (cs : List (List (Poly K))) : (psiVec Rs cs).size = ncOf Rs := by
  unfold psiVec
  simp only [List.size_toArray, List.length_flatMap, List.length_map, List.length_range]
  rw [ncOf_eq, ← Risch.AlgC.M2.list_sum_range]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  simp [List.getD_eq_getElem?_getD, hi']

omit [ClassCBase K] in
/-- Reading a block of a `flatMap` over a range. -/
lemma flatMap_getD (len : ℕ → ℕ) (h : ℕ → ℕ → K) : ∀ n, ∀ i < n, ∀ mk < len i,
    ((List.range n).flatMap fun i => (List.range (len i)).map (h i)).getD
      ((∑ t ∈ Finset.range i, len t) + mk) 0 = h i mk := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi mk hmk
    have hlen : ((List.range n).flatMap fun i => (List.range (len i)).map (h i)).length =
        ∑ t ∈ Finset.range n, len t := by
      rw [List.length_flatMap, ← Risch.AlgC.M2.list_sum_range]; simp
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge i n with hin | hin
    · have hlt : (∑ t ∈ Finset.range i, len t) + mk < ∑ t ∈ Finset.range n, len t := by
        have h1 := Finset.sum_range_succ len i
        have h2 := Finset.sum_le_sum_of_subset (f := len) (Finset.range_subset_range.2 (show i + 1 ≤ n by omega))
        omega
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hlt), ih i hin mk hmk]
    · have hin' : i = n := by omega
      subst hin'
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmk, Option.map_some,
        Option.getD_some]

omit [ClassCBase K] in
/-- `linCols`' entries are the offsets of the linear factors. -/
lemma mem_linCols (Rs : List (Poly K)) (c : ℕ) (hc : c ∈ linCols Rs) :
    ∃ i < Rs.length, (Rs.getD i 0).natDegree = 1 ∧
      c = ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree := by
  simp only [linCols, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hc
  obtain ⟨i, ⟨hi, h1⟩, rfl⟩ := hc
  refine ⟨i, hi, ?_, off_eq Rs i hi.le⟩
  have : (Rs.map (·.natDegree)).getD i 0 = (Rs.getD i 0).natDegree := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [← this]; exact h1

omit [ClassCBase K] in
/-- `psiVec` vanishes at a linear factor's column when that factor's map is `0`. -/
lemma psiVec_linCol (Rs : List (Poly K)) (cs : List (List (Poly K))) (i : ℕ) (hi : i < Rs.length)
    (h1 : (Rs.getD i 0).natDegree = 1) (hz : ∀ c ∈ cs.getD i [], c = 0) :
    (psiVec Rs cs).getD (∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree) 0 = 0 := by
  set ds := Rs.map (·.natDegree)
  have hds : ∀ i, ds.getD i 0 = (Rs.getD i 0).natDegree := fun i => by
    rw [show (0 : ℕ) = CPolynomial.natDegree (0 : (Poly K)) by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero], List.getD_map]
  set xB : ℕ → ℕ → K := fun i mk => ((cs.getD i []).getD (mk % ds.getD i 0) 0).coeff (mk / ds.getD i 0)
  have hx : psiVec Rs cs = ((List.range Rs.length).flatMap fun i =>
      (List.range (ds.getD i 0 * ds.getD i 0)).map (xB i)).toArray := rfl
  have hoff : ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree =
      (∑ t ∈ Finset.range i, ds.getD t 0 * ds.getD t 0) + 0 := by
    rw [add_zero]; exact Finset.sum_congr rfl fun t _ => by rw [hds]
  rw [hx, toArray_getDK, hoff, flatMap_getD (fun i => ds.getD i 0 * ds.getD i 0) xB Rs.length i hi 0
    (by rw [hds, h1]; norm_num)]
  have hc0 : (cs.getD i []).getD (0 % ds.getD i 0) 0 = 0 := by
    rcases hcs : cs.getD i [] with _ | ⟨c, l⟩
    · rfl
    · simp only [Nat.zero_mod, List.getD_cons_zero]; exact hz c (by rw [hcs]; exact List.mem_cons_self)
  show ((cs.getD i []).getD (0 % ds.getD i 0) 0).coeff (0 / ds.getD i 0) = 0
  rw [hc0, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero]


/-! ### The solver -/

section Solver

variable (zs : List ℕ) (nc : ℕ)

/-- The coefficient matrix with the columns `zs` zeroed (as `psiOf` builds it). -/
def zeroCols (rows : Array (Array K)) : Array (Array K) :=
  rows.map fun row => (List.range row.size).toArray.map fun c => if zs.contains c then 0 else row.getD c 0

/-- A solution with the unknowns `zs` set to `0` (as `psiOf` reads it). -/
def zeroV (x : Array K) : Array K :=
  (List.range nc).toArray.map fun c => if zs.contains c then 0 else x.getD c 0

omit [ClassCBase K] in
lemma getD_map_range (n : ℕ) (g : ℕ → K) (c : ℕ) :
    ((List.range n).toArray.map g).getD c 0 = if c < n then g c else 0 := by
  rw [show (List.range n).toArray.map g = ((List.range n).map g).toArray from Array.ext' (by simp), toArray_getDK,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]; rfl

omit [ClassCBase K] in
lemma getD_ge (a : Array K) (c : ℕ) (h : a.size ≤ c) : a.getD c 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]; rfl

omit [ClassCBase K] in
lemma array_ext_getD (a b : Array K) (hs : a.size = b.size) (h : ∀ c < a.size, a.getD c 0 = b.getD c 0) :
    a = b :=
  Array.ext hs fun c h1 h2 => by
    have := h c h1
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some] at this

omit [ClassCBase K] in
lemma zeroV_getD (x : Array K) (c : ℕ) (hc : c < nc) :
    (zeroV zs nc x).getD c 0 = if zs.contains c then 0 else x.getD c 0 := by
  rw [zeroV, getD_map_range, if_pos hc]

omit [ClassCBase K] in
lemma zeroV_size (x : Array K) : (zeroV zs nc x).size = nc := by simp [zeroV]

omit [ClassCBase K] in
/-- **The matrix row is `rowDot` against the zeroed solution.** -/
lemma mulVec_zeroCols (rows : Array (Array K)) (x : Array K) (r : ℕ) (hr : r < rows.size) :
    (Risch.Linear.Arr.toMatrix rows.size nc (zeroCols zs rows) *ᵥ Risch.Linear.Arr.toVec nc x) ⟨r, hr⟩ =
      rowDotK (rows.getD r #[]) (zeroV zs nc x) := by
  rw [Matrix.mulVec, dotProduct, rowDotK, zeroV_size, Risch.AlgC.M2.list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Risch.Linear.Arr.toMatrix, Risch.Linear.Arr.toVec, zeroCols, zeroV_getD zs nc x c c.2]
  have hrow : ((rows.map fun row => (List.range row.size).toArray.map fun c =>
      if zs.contains c then 0 else row.getD c 0).getD r #[]) =
      (List.range (rows.getD r #[]).size).toArray.map fun c =>
        if zs.contains c then 0 else (rows.getD r #[]).getD c 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hr, Option.map_some,
      Option.getD_some, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
  rw [hrow, getD_map_range]
  by_cases hc : (c : ℕ) < (rows.getD r #[]).size
  · rw [if_pos hc]
    split_ifs <;> simp
  · rw [if_neg hc, getD_ge _ _ (Nat.le_of_not_lt hc)]
    simp

end Solver

/-- The rows of `psiSystem` are the pairs' rows. -/
lemma psiSystem_getD (Rs : List (Poly K)) (r : ℕ) (hr : r < (sysPairsK Rs).length) :
    (psiSystem Rs).1.getD r #[] = ((sysPairsK Rs)[r]).1 ∧
      (psiSystem Rs).2.getD r 0 = ((sysPairsK Rs)[r]).2 := by
  rw [psiSystem_pairsK]
  constructor <;> simp [Array.getD_eq_getD_getElem?, hr]

lemma psiSystem_size (Rs : List (Poly K)) :
    (psiSystem Rs).1.size = (sysPairsK Rs).length := by
  rw [psiSystem_pairsK]; simp

omit [ClassCBase K] in
lemma sumX_one_zero (a : ℕ → K) (h : a 0 = 0) : ((List.range 1).map fun m => pCK (a m) * pXK ^ m).sum = 0 := by
  rw [← CPolynomial.toPoly_inj, toPoly_sumX, CPolynomial.toPoly_zero, Finset.sum_range_one, h, map_zero,
    zero_mul]

/-- The zeroed columns `psiOf` uses. -/
def zsOf (Rs : List (Poly K)) : List ℕ := if Rs.any (fun R => decide (2 ≤ R.natDegree)) then linCols Rs else []

lemma psiOf_eq (Rs : List (Poly K)) :
    psiOf Rs = match Risch.Linear.solveArr (psiSystem Rs).1.size (ncOf Rs)
        (zeroCols (zsOf Rs) (psiSystem Rs).1) (psiSystem Rs).2 with
      | .inl x => some (psiOfVec Rs (zeroV (zsOf Rs) (ncOf Rs) x))
      | .inr _ => none := rfl

omit [ClassCBase K] in
lemma zsOf_mem (Rs : List (Poly K)) (c : ℕ) (hc : (zsOf Rs).contains c = true) :
    (∃ R ∈ Rs, 2 ≤ R.natDegree) ∧ ∃ i < Rs.length, (Rs.getD i 0).natDegree = 1 ∧
      c = ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree := by
  unfold zsOf at hc
  by_cases hany : (Rs.any fun R => decide (2 ≤ R.natDegree)) = true
  · rw [if_pos hany, List.contains_iff_mem] at hc
    obtain ⟨R, hR, h2⟩ := List.any_eq_true.1 hany
    exact ⟨⟨R, hR, by simpa using h2⟩, mem_linCols Rs c hc⟩
  · rw [if_neg hany] at hc; simp at hc

omit [ClassCBase K] in
lemma zsOf_linear (Rs : List (Poly K)) (hany : (Rs.any fun R => decide (2 ≤ R.natDegree)) = true)
    (i : ℕ) (hi : i < Rs.length) (h1 : (Rs.getD i 0).natDegree = 1) :
    (zsOf Rs).contains (∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree) = true := by
  unfold zsOf
  rw [if_pos hany, List.contains_iff_mem, ← off_eq Rs i hi.le]
  simp only [linCols, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨i, ⟨hi, ?_⟩, rfl⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some] at h1 ⊢
  exact h1

omit [ClassCBase K] in
lemma off_lt_nc (Rs : List (Poly K)) (i : ℕ) (hi : i < Rs.length) (h1 : (Rs.getD i 0).natDegree = 1) :
    ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree < ncOf Rs := by
  rw [ncOf_eq]
  have e1 := Finset.sum_range_succ (fun t => (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree) i
  have e2 := Finset.sum_le_sum_of_subset (f := fun t => (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree)
    (Finset.range_subset_range.2 (show i + 1 ≤ Rs.length by omega))
  simp only [h1] at e1
  omega

omit [ClassCBase K] in
lemma getD_psiOfVec (Rs : List (Poly K)) (y : Array K) (i : ℕ) (hi : i < Rs.length) :
    (psiOfVec Rs y).getD i [] = (List.range (Rs.getD i 0).natDegree).map fun k =>
      ((List.range (Rs.getD i 0).natDegree).map fun m =>
        pCK (y.getD ((∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree)
          + m * (Rs.getD i 0).natDegree + k) 0) * pXK ^ m).sum := by
  have hds : (Rs.map (·.natDegree)).getD i 0 = (Rs.getD i 0).natDegree := by
    simp [List.getD_eq_getElem?_getD, hi]
  unfold psiOfVec
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  simp only [hds, off_eq Rs i hi.le]

/-- **A solution of the zeroed system, zeroed, passes.** -/
theorem checkPsi_psiOfVec (Rs : List (Poly K))
    (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) (x : Array K)
    (hx : Risch.Linear.Arr.toMatrix (psiSystem Rs).1.size (ncOf Rs) (zeroCols (zsOf Rs) (psiSystem Rs).1) *ᵥ
      Risch.Linear.Arr.toVec (ncOf Rs) x = Risch.Linear.Arr.toVec (psiSystem Rs).1.size (psiSystem Rs).2) :
    checkPsi Rs (psiOfVec Rs (zeroV (zsOf Rs) (ncOf Rs) x)) = true := by
  have hmem : ∀ i < Rs.length, Rs.getD i 0 ∈ Rs := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hd1 : ∀ i < Rs.length, 1 ≤ (Rs.getD i 0).natDegree := fun i hi => by
    rw [CPolynomial.natDegree_toPoly]; exact (hRs _ (hmem i hi)).2.natDegree_pos
  refine checkPsi_of Rs _ (by simp [psiOfVec]) ?_ ?_ ?_
  · intro hany i hi
    by_cases h2 : 2 ≤ (Rs.getD i 0).natDegree
    · exact Or.inl h2
    · right
      have h1 : (Rs.getD i 0).natDegree = 1 := by have := hd1 i hi; omega
      intro c hc
      rw [getD_psiOfVec Rs _ i hi, h1] at hc
      simp only [List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at hc
      rw [hc]
      refine sumX_one_zero (fun m => (zeroV (zsOf Rs) (ncOf Rs) x).getD
        ((∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree) + m * 1 + 0) 0) ?_
      show (zeroV (zsOf Rs) (ncOf Rs) x).getD
        ((∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree) + 0 * 1 + 0) 0 = 0
      rw [zero_mul, add_zero, add_zero, zeroV_getD _ _ x _ (off_lt_nc Rs i hi h1),
        if_pos (zsOf_linear Rs hany i hi h1)]
  · intro i hi
    rw [getD_psiOfVec Rs _ i hi]
    refine ⟨by simp, fun c hc => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    exact natDegree_sumX _ (hd1 i hi) _
  · intro pr hpr
    have hy : psiVec Rs (psiOfVec Rs (zeroV (zsOf Rs) (ncOf Rs) x)) = zeroV (zsOf Rs) (ncOf Rs) x := by
      rw [psiVec_psiOfVec]
      refine array_ext_getD _ _ (by simp [zeroV_size]) fun c hc => ?_
      simp only [List.size_toArray, List.length_map, List.length_range] at hc
      rw [toArray_getDK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
        Option.map_some, Option.getD_some]
    rw [hy]
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hpr
    obtain ⟨h1, h2⟩ := psiSystem_getD Rs r hr
    have hr' : r < (psiSystem Rs).1.size := by rw [psiSystem_size]; exact hr
    have := congrFun hx ⟨r, hr'⟩
    rw [mulVec_zeroCols _ _ _ x r hr', h1] at this
    rw [this, ← h2]
    rfl

/-- **M2-S12b (new; M-1, the producer answers and passes).** For distinct monic irreducible `Rᵢ`
(M2-S7c at the call site), `psiOf` finds a `cs` that passes (M2-S12's existence, with the linear maps
`0`, makes the restricted system consistent; `solveArr` answers a solution on a consistent system
(`solve_spec`); with every factor linear the system is `Σ cᵢ = 1`). Moved here from `Psi.lean` (signed
text unchanged). -/
theorem psiOf_spec [PresComplete K] (Rs : List (Poly K)) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R)) :
    ∃ cs, psiOf Rs = some cs ∧ checkPsi Rs cs = true := by
  obtain ⟨cs₀, -, hsh0, hz0, hE0⟩ := exists_good_cs Rs hnd hRs
  -- `psiVec cs₀` solves the zeroed system
  have hrow0 : ∀ pr ∈ sysPairsK Rs, rowDotK pr.1 (psiVec Rs cs₀) = pr.2 := by
    intro pr hpr
    obtain ⟨j, hj, l, hl, rfl⟩ := mem_sysPairs Rs pr hpr
    refine rows_of_recon Rs hRs cs₀ (fun i hi k hk => ?_) (Ck := AlgebraicClosure K) hE0 j hj l hl
    have hk' : k < (cs₀.getD i []).length := by rw [(hsh0 i hi).1]; exact hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    exact (hsh0 i hi).2 _ (List.getElem_mem hk')
  have hzero0 : zeroV (zsOf Rs) (ncOf Rs) (psiVec Rs cs₀) = psiVec Rs cs₀ := by
    refine array_ext_getD _ _ (by rw [zeroV_size, psiVec_size]) fun c hc => ?_
    rw [zeroV_size] at hc
    rw [zeroV_getD _ _ _ c hc]
    split_ifs with hzc
    · obtain ⟨hnl, i, hi, h1', rfl⟩ := zsOf_mem Rs c hzc
      exact (psiVec_linCol Rs cs₀ i hi h1' (hz0 hnl i hi h1')).symm
    · rfl
  have hM0 : Risch.Linear.Arr.toMatrix (psiSystem Rs).1.size (ncOf Rs) (zeroCols (zsOf Rs) (psiSystem Rs).1) *ᵥ
      Risch.Linear.Arr.toVec (ncOf Rs) (psiVec Rs cs₀) =
        Risch.Linear.Arr.toVec (psiSystem Rs).1.size (psiSystem Rs).2 := by
    funext ⟨r, hr⟩
    rw [mulVec_zeroCols _ _ _ _ r hr, hzero0]
    rw [psiSystem_size] at hr
    obtain ⟨h1, h2⟩ := psiSystem_getD Rs r hr
    rw [h1, hrow0 _ (List.getElem_mem hr), ← h2]
    rfl
  -- the solver answers (an inconsistency certificate would contradict `hM0`)
  have hspec := Risch.Linear.solve_spec (psiSystem Rs).1.size (ncOf Rs)
    (Risch.Linear.Arr.toMatrix (psiSystem Rs).1.size (ncOf Rs) (zeroCols (zsOf Rs) (psiSystem Rs).1))
    (Risch.Linear.Arr.toVec (psiSystem Rs).1.size (psiSystem Rs).2)
  rw [← Risch.Linear.solveArr_eq] at hspec
  rw [psiOf_eq]
  rcases hs : Risch.Linear.solveArr (psiSystem Rs).1.size (ncOf Rs)
      (zeroCols (zsOf Rs) (psiSystem Rs).1) (psiSystem Rs).2 with x | y
  · rw [hs] at hspec
    exact ⟨_, rfl, checkPsi_psiOfVec Rs hRs x hspec⟩
  · exfalso
    rw [hs] at hspec
    apply hspec.2
    rw [← hM0, Matrix.dotProduct_mulVec, hspec.1, zero_dotProduct]

end Risch.GK.M2
