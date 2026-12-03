import Risch.AlgC.M3.Scope
import Risch.AlgC.F2.Shift
import Risch.Rational.YunComplete

/-!
# ADR 0060 stage S1: the `S·Qⁿ` normalization is exact and complete

Signed off with ADR 0060 v3 (2026-12-02), Appendix A part 1, verbatim:
* M3-S0d `normSQ_spec` (exact: `T = S·Qⁿ`, `S` squarefree, `Q ≠ 0`);
* M3-S0e `normSQ_complete` (complete for the class);
* M3-S0c `S3_of_S2` (`S₂ ⊆ S₃`).

The proofs read Yun's factorization (`Risch.Poly.squarefreeFactor_eq_some`, Bronstein SI-I
Lemmas 1.7.1–1.7.2) through `toPoly`: `T = lc·∏ Aᵢ^(i+1)` with the `Aᵢ` monic, squarefree and pairwise
coprime. Completeness counts an irreducible factor `p` of a nontrivial `Aᵢ`: it occurs `i + 1` times in
`T`, and `s + n·m` times in `S·Qⁿ` with `s ≤ 1`.

**Cyclic-specific** (ADR 0060 §11): the class's own normalization.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial UniqueFactorizationMonoid Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
  Risch.G5

local notation "tp" => CPolynomial.toPoly

/-! ## Yun's factors over `ℚ`, read through `toPoly` -/

open Risch.Yun Risch.Poly CPolynomial in
/-- Yun's factors are monic, squarefree and pairwise coprime (the `Good` list inside
`squarefreeFactor_eq_some`'s proof, extracted). -/
lemma yun_good {A : PQ} (hA : A ≠ 0) : Risch.Yun.Good ((Risch.Poly.yun A).map tp) := by
  have hA' : tp A ≠ 0 := toPoly_ne_zero hA
  have hlc : A.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.mpr hA'
  set S := CPolynomial.C A.leadingCoeff⁻¹ * A with hSdef
  have hSp : tp S = Polynomial.C A.leadingCoeff⁻¹ * tp A := by
    rw [hSdef, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  have hSm : (tp S).Monic := by
    rw [hSp]; exact monic_C_mul_of_mul_leadingCoeff_eq_one
      (by rw [← CPolynomial.leadingCoeff_toPoly]; exact inv_mul_cancel₀ hlc)
  obtain ⟨Q, hQ, hEQ, hlen⟩ := exists_good _ hSm.ne_zero
  have hE : E 1 Q = tp S :=
    eq_of_monic_of_associated (monic_E (fun q hq => (hQ.1 q hq).1) 1) hSm hEQ
  have hE0 : (E 0 Q).Monic := monic_E (fun q hq => (hQ.1 q hq).1) 0
  have hS1 : tp S = E 0 Q * Q.prod := by rw [← hE, ← E_succ]
  have hS2 : tp (CPolynomial.derivative S) = E 0 Q * ys 1 Q := by
    rw [CPolynomial.derivative_toPoly, ← hE, derivative_E]
  have hg : tp (gcdU S (CPolynomial.derivative S)) = E 0 Q := by
    rw [CPolynomial.gcdU_eq, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, hS1, hS2]
    exact normalize_gcd_mul hE0 (isCoprime_prod_ys one_ne_zero hQ)
  obtain ⟨Q', hQ', hT⟩ := yunLoop_spec (S.natDegree + 1) (S / gcdU S (CPolynomial.derivative S))
    (CPolynomial.derivative S / gcdU S (CPolynomial.derivative S)) [] Q hQ
    (by rw [CPolynomial.natDegree_toPoly]; exact hlen)
    (by rw [toPoly_div', hS1, hg, mul_div_cancel_left₀ _ hE0.ne_zero])
    (by rw [toPoly_div', hS2, hg, mul_div_cancel_left₀ _ hE0.ne_zero])
  have hyun : (yun A).map tp = Q' := by
    rw [List.map_nil, List.nil_append] at hQ'; exact hQ'
  rw [hyun]; exact (hT.good hQ).1

/-- Yun's factorization passes `squarefreeFactor`'s check. -/
lemma yun_valid {A : PQ} (hA : A ≠ 0) :
    Risch.Poly.IsSquarefreeFactorization A (Risch.Poly.yun A) := by
  have h := Risch.Poly.squarefreeFactor_eq_some (K := ℚ) hA
  unfold Risch.Poly.squarefreeFactor at h
  rw [if_neg hA] at h
  by_cases hv : Risch.Poly.IsSquarefreeFactorization A (Risch.Poly.yun A)
  · exact hv
  · simp only [if_neg hv] at h; cases h

/-- A list product over `List.range` is a `Finset` product. -/
lemma prod_map_range {M : Type*} [CommMonoid M] (g : ℕ → M) (m : ℕ) :
    ((List.range m).map g).prod = ∏ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

/-- `toPoly` of a product over `List.range`. -/
lemma toPoly_prod_range (g : ℕ → PQ) (m : ℕ) :
    tp ((List.range m).map g).prod = ∏ i ∈ Finset.range m, tp (g i) := by
  induction m with
  | zero => simp [CPolynomial.toPoly_one]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, CPolynomial.toPoly_mul, ih,
      Finset.prod_range_succ]; simp

/-- `E w L = ∏ᵢ L[i]^(i + w)` as a `Finset` product. -/
lemma E_eq_prod (L : List ℚ[X]) (w : ℕ) :
    Risch.Yun.E w L = ∏ i ∈ Finset.range L.length, L.getD i 1 ^ (i + w) := by
  induction L generalizing w with
  | nil => simp [Risch.Yun.E]
  | cons a R ih =>
    rw [Risch.Yun.E, ih, List.length_cons, Finset.prod_range_succ', mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp only [List.getD_cons_succ]; ring_nf
    · simp

/-- The `i`-th Yun factor as a Mathlib polynomial (`1` past the end). -/
noncomputable abbrev yf (A : PQ) (i : ℕ) : ℚ[X] := tp ((Risch.Poly.yun A).getD i 1)

lemma yf_eq (A : PQ) (i : ℕ) : yf A i = ((Risch.Poly.yun A).map tp).getD i 1 := by
  rw [yf, ← List.getD_map (Risch.Poly.yun A) 1 (n := i) CPolynomial.toPoly, CPolynomial.toPoly_one]

/-- Each factor is monic and squarefree. -/
lemma yf_good {A : PQ} (hA : A ≠ 0) (i : ℕ) : (yf A i).Monic ∧ Squarefree (yf A i) := by
  rw [yf_eq]
  rcases Nat.lt_or_ge i ((Risch.Poly.yun A).map tp).length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact (yun_good hA).1 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact ⟨monic_one, squarefree_one⟩

/-- Distinct factors are coprime. -/
lemma yf_coprime {A : PQ} (hA : A ≠ 0) {i j : ℕ} (hij : i ≠ j) : IsCoprime (yf A i) (yf A j) := by
  rw [yf_eq, yf_eq]
  set L := (Risch.Poly.yun A).map tp
  rcases Nat.lt_or_ge i L.length with hi | hi
  · rcases Nat.lt_or_ge j L.length with hj | hj
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      have hp := List.pairwise_iff_getElem.1 (yun_good hA).2
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact hp i j hi hj h
      · exact (hp j i hj hi h).symm
    · rw [List.getD_eq_default _ _ hj]; exact isCoprime_one_right
  · rw [List.getD_eq_default _ _ hi]; exact isCoprime_one_left

/-- `T = lc(T)·∏ Aᵢ^(i+1)` through `toPoly`. -/
lemma toPoly_eq_yf_prod {A : PQ} (hA : A ≠ 0) :
    tp A = Polynomial.C A.leadingCoeff *
      ∏ i ∈ Finset.range (Risch.Poly.yun A).length, yf A i ^ (i + 1) := by
  have h := (yun_valid hA).1
  have h2 := congrArg tp h
  rw [Risch.Poly.toPoly_expand] at h2
  rw [← h2]
  congr 1
  have h3 := Risch.Poly.prod_mapIdx_toPoly (Risch.Poly.yun A) 0
  simp only [add_zero] at h3
  rw [h3, E_eq_prod, List.length_map]
  exact Finset.prod_congr rfl fun i _ => by rw [yf_eq]

/-- A product over indices of pairwise coprime squarefree factors, some replaced by `1`, is
squarefree. -/
lemma squarefree_prod_ite {A : PQ} (hA : A ≠ 0) (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    Squarefree (∏ i ∈ Finset.range m, if P i then yf A i else 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, squarefree_mul_iff]
    refine ⟨(IsCoprime.prod_left fun i hi => ?_).isRelPrime, ih, ?_⟩
    · have hne : i ≠ m := by simp at hi; omega
      split_ifs
      · exact yf_coprime hA hne
      · exact isCoprime_one_right
      · exact isCoprime_one_left
      · exact isCoprime_one_left
    · split_ifs
      · exact (yf_good hA m).2
      · exact squarefree_one

/-! ## M3-S0d, M3-S0e -/

/-- One factor's exponent: `k = (k mod n) + n·⌊k/n⌋` with `k mod n ∈ {0, 1}`. -/
lemma ite_mul_pow (f : ℚ[X]) {k n : ℕ} (h : k % n ≤ 1) :
    (if k % n = 1 then f else 1) * (f ^ (k / n)) ^ n = f ^ k := by
  rw [← pow_mul]
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, mul_comm (k / n) n]
  split_ifs with h1
  · rw [h1, pow_one]
  · rw [show k % n = 0 by omega, pow_zero]

/-- `normSQ`'s guard and outputs, read off. -/
lemma normSQ_eq {n : ℕ} {T S Q : PQ} (h : normSQ n T = some (S, Q)) :
    (∀ i < (Risch.Poly.yun T).length, (i + 1) % n ≤ 1 ∨ (Risch.Poly.yun T).getD i 1 = 1) ∧
    S = pC T.leadingCoeff * ((List.range (Risch.Poly.yun T).length).map fun i =>
      if (i + 1) % n = 1 then (Risch.Poly.yun T).getD i 1 else 1).prod ∧
    Q = ((List.range (Risch.Poly.yun T).length).map fun i =>
      (Risch.Poly.yun T).getD i 1 ^ ((i + 1) / n)).prod := by
  unfold normSQ at h
  simp only at h
  split_ifs at h with hg
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun i hi => ?_, rfl, rfl⟩
    have := List.all_eq_true.1 hg i (List.mem_range.2 hi)
    simpa [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] using this

/-- **M3-S0d. The normalization is exact:** `T = S·Qⁿ`, `S` squarefree, `Q ≠ 0`. -/
theorem normSQ_spec (n : ℕ) (T S Q : PQ) (hT : T ≠ 0) (h : normSQ n T = some (S, Q)) :
    T = S * Q ^ n ∧ sqfreeQ S = true ∧ Q ≠ 0 := by
  obtain ⟨hg, rfl, rfl⟩ := normSQ_eq h
  set m := (Risch.Poly.yun T).length
  have hlc : T.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.mpr (Risch.Poly.toPoly_ne_zero hT)
  have hS : tp (pC T.leadingCoeff * ((List.range m).map fun i =>
      if (i + 1) % n = 1 then (Risch.Poly.yun T).getD i 1 else 1).prod) =
      Polynomial.C T.leadingCoeff * ∏ i ∈ Finset.range m, if (i + 1) % n = 1 then yf T i else 1 := by
    rw [CPolynomial.toPoly_mul, pC, CPolynomial.C_toPoly, toPoly_prod_range]
    exact congrArg (Polynomial.C T.leadingCoeff * ·) (Finset.prod_congr rfl fun i _ => by
      split_ifs <;> simp [CPolynomial.toPoly_one])
  have hQ : tp ((List.range m).map fun i => (Risch.Poly.yun T).getD i 1 ^ ((i + 1) / n)).prod =
      ∏ i ∈ Finset.range m, yf T i ^ ((i + 1) / n) := by
    rw [toPoly_prod_range]; exact Finset.prod_congr rfl fun i _ => by rw [CPolynomial.toPoly_pow]
  refine ⟨?_, ?_, ?_⟩
  · apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, hS, hQ, toPoly_eq_yf_prod hT, mul_assoc,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine congrArg (Polynomial.C T.leadingCoeff * ·) (Finset.prod_congr rfl fun i hi => ?_)
    rcases hg i (Finset.mem_range.1 hi) with hm | h1
    · exact (ite_mul_pow (yf T i) hm).symm
    · have : yf T i = 1 := by rw [yf, h1, CPolynomial.toPoly_one]
      simp [this]
  · rw [Risch.AlgC.F2.sqfreeQ_iff, hS]
    exact (squarefree_mul_iff.2 ⟨(isUnit_C.2 hlc.isUnit).isRelPrime_left, (isUnit_C.2 hlc.isUnit).squarefree,
      squarefree_prod_ite (hA := hT) _ m⟩)
  · intro h0
    have := congrArg tp h0
    rw [hQ, CPolynomial.toPoly_zero, Finset.prod_eq_zero_iff] at this
    obtain ⟨i, -, hi⟩ := this
    exact (yf_good hT i).1.ne_zero (pow_eq_zero_iff'.1 hi).1

/-- **M3-S0e. The normalization is complete for the class:** if `T = S·Qⁿ` with `S` squarefree, the
split is found. -/
theorem normSQ_complete (n : ℕ) (hn : 2 ≤ n) (T S Q : PQ) (hT : T ≠ 0) (hS : sqfreeQ S = true)
    (hQ : Q ≠ 0) (h : T = S * Q ^ n) : (normSQ n T).isSome := by
  classical
  unfold normSQ
  simp only
  rw [if_pos]; · rfl
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  by_cases h1 : (Risch.Poly.yun T).getD i 1 = 1
  · exact Or.inr h1
  left
  set m := (Risch.Poly.yun T).length
  have hf1 : yf T i ≠ 1 := fun h' => h1 (CPolynomial.toPoly_injective (by rw [← yf, h', CPolynomial.toPoly_one]))
  obtain ⟨hmon, hsq⟩ := yf_good hT i
  have hf0 := hmon.ne_zero
  have hnu : ¬ IsUnit (yf T i) := fun hu => hf1 (hmon.isUnit_iff.1 hu)
  obtain ⟨p, hp⟩ := exists_mem_normalizedFactors hf0 hnu
  have hpp : Prime p := prime_of_normalized_factor p hp
  have hpd : p ∣ yf T i := dvd_of_mem_normalizedFactors hp
  -- `p` occurs `i + 1` times in `T`
  have hlc : T.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.mpr (Risch.Poly.toPoly_ne_zero hT)
  set rest := Polynomial.C T.leadingCoeff * ∏ j ∈ (Finset.range m).erase i, yf T j ^ (j + 1)
  have hTr : tp T = yf T i ^ (i + 1) * rest := by
    rw [toPoly_eq_yf_prod hT, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hi)]; ring
  have hrest0 : rest ≠ 0 := by
    refine mul_ne_zero (by simpa using hlc) (Finset.prod_ne_zero_iff.2 fun j _ =>
      pow_ne_zero _ (yf_good hT j).1.ne_zero)
  have hnrest : p ∉ normalizedFactors rest := by
    intro hm
    have hd := dvd_of_mem_normalizedFactors hm
    rcases hpp.dvd_or_dvd hd with hc | hc
    · exact hpp.not_isUnit (isUnit_of_dvd_unit hc (isUnit_C.2 hlc.isUnit))
    · obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hpp _).1 hc
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      exact hpp.not_isUnit ((yf_coprime hT hji).isUnit_of_dvd' (hpp.dvd_of_dvd_pow hpj) hpd)
  have hcountT : Multiset.count p (normalizedFactors (tp T)) = i + 1 := by
    rw [hTr, normalizedFactors_mul (pow_ne_zero _ hf0) hrest0, normalizedFactors_pow,
      Multiset.count_add, Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem ((squarefree_iff_nodup_normalizedFactors hf0).1 hsq) hp,
      Multiset.count_eq_zero.2 hnrest]; ring
  -- and `s + n·m` times in `S·Qⁿ`, with `s ≤ 1`
  have hS0 : tp S ≠ 0 := Risch.Poly.toPoly_ne_zero (by rintro rfl; simp at h; exact hT h)
  have hQ0 : tp Q ≠ 0 := Risch.Poly.toPoly_ne_zero hQ
  have hsqS : Squarefree (tp S) := (Risch.AlgC.F2.sqfreeQ_iff S).1 hS
  have hcS : Multiset.count p (normalizedFactors (tp S)) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.1 ((squarefree_iff_nodup_normalizedFactors hS0).1 hsqS) p
  have hcount2 : Multiset.count p (normalizedFactors (tp T)) =
      Multiset.count p (normalizedFactors (tp S)) + n * Multiset.count p (normalizedFactors (tp Q)) := by
    rw [h, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, normalizedFactors_mul hS0 (pow_ne_zero _ hQ0),
      normalizedFactors_pow, Multiset.count_add, Multiset.count_nsmul]
  rw [hcountT] at hcount2
  rw [hcount2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact hcS

/-! ## M3-S0c -/

/-- `supC n S` is `wⁿ = S` for `superF`. -/
lemma superF_supC {n : ℕ} (hn : 2 ≤ n) (S : PQ) : superF (supC n S) = some S := by
  unfold superF supC
  rw [if_pos]
  · simp
  · simp only [Bool.and_eq_true, Curve.Valid, decide_eq_true_eq, beq_iff_eq, List.length_cons,
      List.length_replicate, List.drop_one, List.tail_cons, List.all_eq_true]
    exact ⟨⟨hn, by omega⟩, fun x hx => by simp [List.eq_of_mem_replicate hx]⟩

/-- **M3-S0c. `S₂ ⊆ S₃`.** -/
theorem S3_of_S2 (inp : AlgInput) (h : S2 inp) : S3 inp := by
  obtain ⟨hS, hd⟩ := h
  refine ⟨?_, hd⟩
  have hS' := hS
  unfold superM1 inScope5 at hS'
  cases hT : superF inp.C with
  | none => simp [hT] at hS'
  | some T =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hS'
    obtain ⟨⟨hg, hge⟩, hsq⟩ := hS'
    have hn := two_le_n_of_superF hT
    have hsqT : Squarefree (tp T) := (Risch.AlgC.F2.sqfreeQ_iff T).1 hsq
    have hT0 : T ≠ 0 := by rintro rfl; simp [CPolynomial.toPoly_zero] at hsqT
    obtain ⟨⟨S, Q⟩, hSQ⟩ := Option.isSome_iff_exists.1
      (normSQ_complete inp.C.n hn T T 1 hT0 hsq one_ne_zero (by rw [one_pow, mul_one]))
    obtain ⟨hTSQ, hsqS, hQ0⟩ := normSQ_spec _ _ _ _ hT0 hSQ
    -- `Q` is a unit (`Q² ∣ T`, `T` squarefree), so `deg S = deg T`
    have hQu : IsUnit (tp Q) := by
      apply hsqT
      rw [hTSQ, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow]
      exact Dvd.dvd.mul_left (by rw [← sq]; exact pow_dvd_pow _ hn) _
    have hS0 : tp S ≠ 0 := Risch.Poly.toPoly_ne_zero (by rintro rfl; simp [hTSQ] at hT0)
    have hdeg : S.natDegree = T.natDegree := by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, hTSQ, CPolynomial.toPoly_mul,
        CPolynomial.toPoly_pow, natDegree_mul hS0 (pow_ne_zero _ (Risch.Poly.toPoly_ne_zero hQ0)),
        natDegree_pow, natDegree_eq_zero_of_isUnit hQu]; simp
    unfold kumIn normC
    simp only [hT, hSQ, Option.map_some]
    unfold kumSqf
    rw [superF_supC hn]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hsqS, ?_⟩
    simp only [supC]
    rw [hdeg, kumGenus_eq_supGenus _ _ hg]; exact hge

end Risch.AlgC.M3
