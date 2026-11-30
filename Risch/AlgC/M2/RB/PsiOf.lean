import Risch.AlgC.M2.RB.Recon

/-!
# ADR 0058 part B, stage B2: M2-S12b (the producer answers and passes)

* `rows_of_recon`: S12a's row identity read backwards: a `cs` of the right shape with `E(β) = β` at
  every root solves every trace equation;
* `checkPsi_of`: `checkPsi`'s conjuncts assemble;
* the solver: `solveArr`'s `solve_spec` with a known solution (a `cs₀` from M2-S12, reduced mod `Rᵢ`)
  excludes the inconsistency certificate, and the zeroed solution still solves;
* M2-S12b `psiOf_spec`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt Risch.AlgC

local notation "tp" => CPolynomial.toPoly

/-- **S12a backwards.** A `cs` of the right shape that reconstructs every root solves the trace
equations. -/
theorem rows_of_recon (F : FactorDeliverable) (Rs : List PQ)
    (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) (cs : List (List PQ))
    (hsh : ∀ i < Rs.length, ∀ k < (Rs.getD i 0).natDegree,
      ((cs.getD i []).getD k 0).natDegree < (Rs.getD i 0).natDegree)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    (hE : ∀ j < Rs.length, ∀ β ∈ rootsZ Ck (Rs.getD j 0), reconE Rs cs β = β)
    (j : ℕ) (hj : j < Rs.length) (l : ℕ) (hl : l < (Rs.getD j 0).natDegree) :
    rowDot (sysRow F Rs j l) (psiVec Rs cs) = sysRhs Rs j l := by
  have hmem : ∀ i < Rs.length, Rs.getD i 0 ∈ Rs := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hlc : ∀ i < Rs.length, (Rs.getD i 0).leadingCoeff = 1 := fun i hi => by
    rw [CPolynomial.leadingCoeff_toPoly]; exact (hRs _ (hmem i hi)).1
  apply Rat.cast_injective (α := Ck)
  rw [sysRow_dot, Rat.cast_sum, sysRhs_cast Rs j l (hlc j hj) (hRs _ (hmem j hj)).2 hl,
    Finset.sum_congr rfl (fun i hi => blockRow_psiBlock F _ _ (hlc i (Finset.mem_range.1 hi))
      (hRs _ (hmem i (Finset.mem_range.1 hi))).2 (hlc j hj) (hRs _ (hmem j hj)).2 _
      (hsh i (Finset.mem_range.1 hi)) l hl), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have h := hE j hj β hβ
  unfold reconE at h
  rw [h, pow_succ]

/-- The pairs are the rows `(j, l)`. -/
lemma mem_sysPairs (F : FactorDeliverable) (Rs : List PQ) (pr : Array ℚ × ℚ) (h : pr ∈ sysPairs F Rs) :
    ∃ j < Rs.length, ∃ l < (Rs.getD j 0).natDegree, pr = (sysRow F Rs j l, sysRhs Rs j l) := by
  simp only [sysPairs, List.mem_flatMap, List.mem_range'_1, List.mem_map] at h
  obtain ⟨j, hj, l, hl, rfl⟩ := h
  exact ⟨j, by omega, l, by omega, rfl⟩

/-- **`checkPsi`'s conjuncts assemble.** -/
theorem checkPsi_of (F : FactorDeliverable) (Rs : List PQ) (cs : List (List PQ))
    (hlen : cs.length = Rs.length)
    (hlin : (Rs.any fun R => decide (2 ≤ R.natDegree)) = true →
      ∀ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree ∨ ∀ c ∈ cs.getD i [], c = 0)
    (hsh : ∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree ∧
      ∀ c ∈ cs.getD i [], c.natDegree < (Rs.getD i 0).natDegree)
    (hrows : ∀ pr ∈ sysPairs F Rs, rowDot pr.1 (psiVec Rs cs) = pr.2) :
    checkPsi F Rs cs = true := by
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
    rw [psiSystem_pairs] at hr ⊢
    simp only [List.size_toArray, List.length_map] at hr
    have hp := hrows _ (List.getElem_mem hr)
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some]
    simpa [rowDot, Array.getD_eq_getD_getElem?] using hp


section Good

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

lemma zero_modByMonic' (R : PQ) (hm : (tp R).Monic) : (0 : PQ).modByMonic R = 0 := by
  rw [← CPolynomial.toPoly_inj, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _
    ((CPolynomial.monic_toPoly_iff R).2 hm), CPolynomial.toPoly_zero, Polynomial.zero_modByMonic]

lemma cval_modByMonic (R : PQ) (hm : (tp R).Monic) (c : PQ) (ρ : Ck)
    (hρ : (tp R).eval₂ (algebraMap ℚ Ck) ρ = 0) : cval ρ (c.modByMonic R) = cval ρ c := by
  have hmon : R.monic := (CPolynomial.monic_toPoly_iff R).2 hm
  unfold cval
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hmon]
  conv_rhs => rw [← Polynomial.modByMonic_add_div (tp c) (tp R)]
  rw [eval₂_add, eval₂_mul, hρ, zero_mul, add_zero]

lemma reconE_congr (Rs : List PQ) (cs cs' : List (List PQ))
    (h : ∀ i < Rs.length, ∀ ρ ∈ rootsZ Ck (Rs.getD i 0), ∀ k < (Rs.getD i 0).natDegree,
      cval ρ ((cs'.getD i []).getD k 0) = cval ρ ((cs.getD i []).getD k 0)) (v : Ck) :
    reconE Rs cs' v = reconE Rs cs v := by
  unfold reconE psiAt
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun ρ hρ =>
    Finset.sum_congr rfl fun k hk => ?_
  rw [h i (Finset.mem_range.1 hi) ρ hρ k (Finset.mem_range.1 hk)]

end Good


section GoodCs

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- A linear monic factor has the one root `−a₀`. -/
lemma rootsZ_linear (R : PQ) (hm : (tp R).Monic) (h1 : (tp R).natDegree = 1) :
    rootsZ Ck R = {(((-(tp R).coeff 0 : ℚ)) : Ck)} := by
  classical
  have heq := hm.eq_X_add_C h1
  have hmap : (tp R).map (algebraMap ℚ Ck) = X - Polynomial.C (((-(tp R).coeff 0 : ℚ)) : Ck) := by
    conv_lhs => rw [heq]
    rw [Polynomial.map_add, map_X, Polynomial.map_C, eq_ratCast, Rat.cast_neg, Polynomial.C_neg,
      sub_neg_eq_add]
  rw [rootsZ, hmap, roots_X_sub_C]
  rfl

/-- On a rational, `psiAt c 1` multiplies by `c₀(ρ)`. -/
lemma psiAt_one_rat (c : List PQ) (r q : ℚ) :
    psiAt c 1 (r : Ck) (q : Ck) = cval (r : Ck) (c.getD 0 0) * (q : Ck) := by
  have hint : IsIntegral ℚ (r : Ck) := by
    have := isIntegral_algebraMap (R := ℚ) (A := Ck) (x := r); rwa [eq_ratCast] at this
  have hd : 1 ≤ (minpoly ℚ (r : Ck)).natDegree := minpoly.natDegree_pos hint
  have hrep : (q : Ck) = ∑ j : Fin 1, (((fun _ => q) j : ℚ) : Ck) * (r : Ck) ^ (j : ℕ) := by
    simp
  unfold psiAt
  rw [Finset.sum_range_one, hrep, coordAt_rep (r : Ck) 1 hd hint (fun _ => q) 0]
  simp

end GoodCs

/-- **A good starting solution.** Some `cs₀` of the right shape, with the linear maps `0` when some
factor is nonlinear, reconstructs every root (in `AlgebraicClosure ℚ`): M2-S12's maps reduced mod
`Rᵢ` (their values at the roots are unchanged), or `[1], [0], …` when every factor is linear. -/
theorem exists_good_cs (Rs : List PQ) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) :
    ∃ cs : List (List PQ), cs.length = Rs.length ∧
      (∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree ∧
        ∀ c ∈ cs.getD i [], c.natDegree < (Rs.getD i 0).natDegree) ∧
      ((∃ R ∈ Rs, 2 ≤ R.natDegree) →
        ∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 → ∀ c ∈ cs.getD i [], c = 0) ∧
      ∀ j < Rs.length, ∀ β ∈ rootsZ (AlgebraicClosure ℚ) (Rs.getD j 0), reconE Rs cs β = β := by
  classical
  have hmem : ∀ i < Rs.length, Rs.getD i 0 ∈ Rs := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hR0 : ∀ i < Rs.length, Rs.getD i 0 ≠ 0 := fun i hi h => by
    have := (hRs _ (hmem i hi)).2; rw [h, CPolynomial.toPoly_zero] at this; exact not_irreducible_zero this
  have hd1 : ∀ i < Rs.length, 1 ≤ (Rs.getD i 0).natDegree := fun i hi => by
    rw [CPolynomial.natDegree_toPoly]; exact (hRs _ (hmem i hi)).2.natDegree_pos
  by_cases hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree
  · obtain ⟨cs, -, hlens, hz, hE⟩ := exists_recon (Ck := AlgebraicClosure ℚ) Rs hnd hRs hnl
    set f : ℕ → PQ → PQ := fun i c => c.modByMonic (Rs.getD i 0) with hf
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
        exact cval_modByMonic _ (hRs _ (hmem i hi)).1 _ ρ ((mem_rootsZ (hR0 i hi) ρ).1 hρ))]
      exact hE β (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨_, hmem j hj, hβ⟩))
  · have hlin : ∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 := fun i hi => by
      have := hd1 i hi
      by_contra h
      exact hnl ⟨_, hmem i hi, by omega⟩
    have hget : ∀ i < Rs.length,
        ((List.range Rs.length).map fun i => if i = 0 then [(1 : PQ)] else [0]).getD i [] =
          if i = 0 then [(1 : PQ)] else [0] := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
    refine ⟨(List.range Rs.length).map fun i => if i = 0 then [(1 : PQ)] else [0], by simp, ?_,
      fun h => absurd h hnl, ?_⟩
    · intro i hi
      rw [hget i hi, hlin i hi]
      split_ifs <;> simp [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_one]
    · intro j hj β hβ
      have hroots : ∀ i < Rs.length, rootsZ (AlgebraicClosure ℚ) (Rs.getD i 0) =
          {((-(tp (Rs.getD i 0)).coeff 0 : ℚ) : AlgebraicClosure ℚ)} := fun i hi =>
        rootsZ_linear _ (hRs _ (hmem i hi)).1 (by rw [← CPolynomial.natDegree_toPoly]; exact hlin i hi)
      rw [hroots j hj, Finset.mem_singleton] at hβ
      subst hβ
      unfold reconE
      have h0 : 0 < Rs.length := by omega
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h0) fun i hi hi0 => by
        rw [hroots i (Finset.mem_range.1 hi), Finset.sum_singleton, hlin i (Finset.mem_range.1 hi),
          avgOver_rat, psiAt_one_rat, hget i (Finset.mem_range.1 hi), if_neg hi0]
        simp [cval]]
      rw [hroots 0 h0, Finset.sum_singleton, hlin 0 h0, avgOver_rat, psiAt_one_rat, hget 0 h0, if_pos rfl]
      simp [cval, CPolynomial.toPoly_one]


/-! ### The unknown vector: sizes and the round trip `psiVec ∘ psiOfVec` -/

/-- The number of unknowns `Σ dᵢ²`. -/
def ncOf (Rs : List PQ) : ℕ := ((Rs.map (·.natDegree)).map fun d => d * d).sum

/-- A list sum over `range` is a `Finset` sum. -/
lemma list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [List.range_eq_range', list_sum_range'_zero]

lemma toPoly_sumX (d : ℕ) (a : ℕ → ℚ) :
    tp (((List.range d).map fun m => pC (a m) * pX ^ m).sum) =
      ∑ m ∈ Finset.range d, Polynomial.C (a m) * X ^ m := by
  rw [list_sum_range, CPolynomial.toPoly_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pC, CPolynomial.C_toPoly, Risch.AlgC.M1.toPoly_pX]

lemma coeff_sumX (d : ℕ) (a : ℕ → ℚ) (j : ℕ) (hj : j < d) :
    (((List.range d).map fun m => pC (a m) * pX ^ m).sum).coeff j = a j := by
  rw [CPolynomial.coeff_toPoly, toPoly_sumX, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range d) j, if_pos (Finset.mem_range.2 hj)]

lemma natDegree_sumX (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℚ) :
    (((List.range d).map fun m => pC (a m) * pX ^ m).sum).natDegree < d := by
  rw [CPolynomial.natDegree_toPoly, toPoly_sumX]
  have : (∑ m ∈ Finset.range d, Polynomial.C (a m) * X ^ m).natDegree ≤ d - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le (a m) m).trans (by have := Finset.mem_range.1 hm; omega)
  omega

/-- Consecutive blocks fill a range. -/
lemma flatMap_range_off {α : Type*} (len : ℕ → ℕ) (g : ℕ → α) : ∀ n,
    (List.range n).flatMap (fun i => (List.range (len i)).map fun mk => g ((∑ t ∈ Finset.range i, len t) + mk)) =
      (List.range (∑ i ∈ Finset.range n, len i)).map g := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Finset.sum_range_succ, List.range_add, List.map_append,
      List.map_map]
    simp [Function.comp_def]

lemma ncOf_eq (Rs : List PQ) : ncOf Rs = ∑ i ∈ Finset.range Rs.length, (Rs.getD i 0).natDegree *
    (Rs.getD i 0).natDegree := by
  have := sum_take_sq (Rs.map (·.natDegree)) Rs.length (by simp)
  rw [List.take_of_length_le (by simp)] at this
  rw [ncOf, this]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp [List.getD_eq_getElem?_getD, hi']

lemma off_eq (Rs : List PQ) (i : ℕ) (hi : i ≤ Rs.length) :
    (((Rs.map (·.natDegree)).take i).map fun d => d * d).sum =
      ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree := by
  rw [sum_take_sq _ i (by simpa using hi)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < Rs.length := by have := Finset.mem_range.1 ht; omega
  simp [List.getD_eq_getElem?_getD, ht']

/-- **The round trip.** `psiVec` reads back what `psiOfVec` wrote. -/
theorem psiVec_psiOfVec (Rs : List PQ) (y : Array ℚ) :
    psiVec Rs (psiOfVec Rs y) = ((List.range (ncOf Rs)).map fun c => y.getD c 0).toArray := by
  set d : ℕ → ℕ := fun i => (Rs.getD i 0).natDegree with hd
  have hds : ∀ i, (Rs.map (·.natDegree)).getD i 0 = d i := fun i => by
    rw [show (0 : ℕ) = CPolynomial.natDegree (0 : PQ) by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero], List.getD_map]
  unfold psiVec
  rw [ncOf_eq, ← flatMap_range_off (fun i => d i * d i) (fun c => y.getD c 0) Rs.length]
  simp only
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < Rs.length := List.mem_range.1 hi
  simp only [hds]
  refine List.map_congr_left fun mk hmk => ?_
  have hmk' : mk < d i * d i := List.mem_range.1 hmk
  have hdpos : 0 < d i := Nat.pos_of_ne_zero fun h => by rw [h] at hmk'; simp at hmk'
  have hget : (psiOfVec Rs y).getD i [] = (List.range (d i)).map fun k =>
      ((List.range (d i)).map fun m => pC (y.getD ((((Rs.map (·.natDegree)).take i).map fun d => d * d).sum
        + m * d i + k) 0) * pX ^ m).sum := by
    simp only [psiOfVec, hds]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi', Option.map_some,
      Option.getD_some]
  rw [hget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hdpos),
    Option.map_some, Option.getD_some, coeff_sumX _ _ _ (Nat.div_lt_of_lt_mul hmk'), off_eq Rs i hi'.le,
    Nat.add_assoc, Nat.div_add_mod' mk (d i)]


lemma psiVec_size (Rs : List PQ) (cs : List (List PQ)) : (psiVec Rs cs).size = ncOf Rs := by
  unfold psiVec
  simp only [List.size_toArray, List.length_flatMap, List.length_map, List.length_range]
  rw [ncOf_eq, ← list_sum_range]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  simp [List.getD_eq_getElem?_getD, hi']

/-- Reading a block of a `flatMap` over a range. -/
lemma flatMap_getD (len : ℕ → ℕ) (h : ℕ → ℕ → ℚ) : ∀ n, ∀ i < n, ∀ mk < len i,
    ((List.range n).flatMap fun i => (List.range (len i)).map (h i)).getD
      ((∑ t ∈ Finset.range i, len t) + mk) 0 = h i mk := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi mk hmk
    have hlen : ((List.range n).flatMap fun i => (List.range (len i)).map (h i)).length =
        ∑ t ∈ Finset.range n, len t := by
      rw [List.length_flatMap, ← list_sum_range]; simp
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

/-- `linCols`' entries are the offsets of the linear factors. -/
lemma mem_linCols (Rs : List PQ) (c : ℕ) (hc : c ∈ linCols Rs) :
    ∃ i < Rs.length, (Rs.getD i 0).natDegree = 1 ∧
      c = ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree := by
  simp only [linCols, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hc
  obtain ⟨i, ⟨hi, h1⟩, rfl⟩ := hc
  refine ⟨i, hi, ?_, off_eq Rs i hi.le⟩
  have : (Rs.map (·.natDegree)).getD i 0 = (Rs.getD i 0).natDegree := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [← this]; exact h1

/-- `psiVec` vanishes at a linear factor's column when that factor's map is `0`. -/
lemma psiVec_linCol (Rs : List PQ) (cs : List (List PQ)) (i : ℕ) (hi : i < Rs.length)
    (h1 : (Rs.getD i 0).natDegree = 1) (hz : ∀ c ∈ cs.getD i [], c = 0) :
    (psiVec Rs cs).getD (∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree) 0 = 0 := by
  set ds := Rs.map (·.natDegree)
  have hds : ∀ i, ds.getD i 0 = (Rs.getD i 0).natDegree := fun i => by
    rw [show (0 : ℕ) = CPolynomial.natDegree (0 : PQ) by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero], List.getD_map]
  set xB : ℕ → ℕ → ℚ := fun i mk => ((cs.getD i []).getD (mk % ds.getD i 0) 0).coeff (mk / ds.getD i 0)
  have hx : psiVec Rs cs = ((List.range Rs.length).flatMap fun i =>
      (List.range (ds.getD i 0 * ds.getD i 0)).map (xB i)).toArray := rfl
  have hoff : ∑ t ∈ Finset.range i, (Rs.getD t 0).natDegree * (Rs.getD t 0).natDegree =
      (∑ t ∈ Finset.range i, ds.getD t 0 * ds.getD t 0) + 0 := by
    rw [add_zero]; exact Finset.sum_congr rfl fun t _ => by rw [hds]
  rw [hx, toArray_getD, hoff, flatMap_getD (fun i => ds.getD i 0 * ds.getD i 0) xB Rs.length i hi 0
    (by rw [hds, h1]; norm_num)]
  have hc0 : (cs.getD i []).getD (0 % ds.getD i 0) 0 = 0 := by
    rcases hcs : cs.getD i [] with _ | ⟨c, l⟩
    · rfl
    · simp only [Nat.zero_mod, List.getD_cons_zero]; exact hz c (by rw [hcs]; exact List.mem_cons_self)
  show ((cs.getD i []).getD (0 % ds.getD i 0) 0).coeff (0 / ds.getD i 0) = 0
  rw [hc0, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero]

end Risch.AlgC.M2
