import Risch.GK.M2.RB.AvgK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): `ψ` and `E` are `K`-linear

Port of the linear-algebra part of `Risch/AlgC/M2/RB/PsiSound.lean` and `PsiSem.lean` over `K`:

* `mem_rootsZK`, `rootsZK_disjoint` (roots of distinct monic irreducible factors over `K` are disjoint),
  `minpoly_rootsZK` (a root's minimal polynomial over `K` is its factor);
* `pow_coeffs_uniqueK`, `adjoin_repK` (every element of `K(ρ)` is `Σ_{j<d} aⱼ ρʲ`, `aⱼ ∈ K`, through Mathlib's power
  basis of `K⟮ρ⟯`, in place of ℚ's `NF` embedding), `coordAtK_rep`;
* `psiAtK_rep`, `psiAtK_add`, `psiAtK_smul` (`K`-scalars), `psiAtK_zero`;
* `reconEK_add`, `reconEK_smul`, `reconEK_zero` on elements algebraic over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.M2

open Polynomial CompPoly Risch.AlgCK

local notation "tp" => CPolynomial.toPoly

section Roots

variable {K : Type} [Field K] [DecidableEq K] {Ck : Type} [Field Ck] [Algebra K Ck]

/-- (Shared with group 5's semantic layer: the one copy of `ne_zero_of_lcK`, `mem_rootsZK`, `minpoly_rootsZK`,
`rootsZK_disjoint`, on any field `Ck` over `K`.) -/

theorem ne_zero_of_lcK {p : Poly K} (h : p.leadingCoeff = 1) : p ≠ 0 := by
  rintro rfl
  rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero, leadingCoeff_zero] at h
  exact zero_ne_one h

lemma mem_rootsZK {q : Poly K} (hq : q ≠ 0) (α : Ck) :
    α ∈ rootsZK Ck q ↔ (tp q).eval₂ (algebraMap K Ck) α = 0 := by
  classical
  rw [rootsZK, Multiset.mem_toFinset, mem_roots_map_of_injective (algebraMap K Ck).injective]
  intro h0; exact hq (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

lemma minpoly_rootsZK (R : Poly K) (hm : (tp R).Monic) (hirr : Irreducible (tp R)) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck R) : minpoly K ρ = tp R := by
  have hR0 : R ≠ 0 := fun h => by rw [h, CPolynomial.toPoly_zero] at hirr; exact not_irreducible_zero hirr
  exact (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact (mem_rootsZK hR0 ρ).1 hρ) hm).symm

/-- Two distinct monic irreducible factors over `K` share no root. -/
lemma rootsZK_disjoint {p q : Poly K} (hp : p.leadingCoeff = 1 ∧ Irreducible (tp p))
    (hq : q.leadingCoeff = 1 ∧ Irreducible (tp q)) (hpq : p ≠ q) :
    Disjoint (rootsZK Ck p) (rootsZK Ck q) := by
  have hm : ∀ r : Poly K, r.leadingCoeff = 1 → (tp r).Monic := fun r hr => by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hr]
  refine Finset.disjoint_left.2 fun α hαp hαq => hpq ?_
  exact CPolynomial.toPoly_injective ((minpoly_rootsZK p (hm p hp.1) hp.2 α hαp).symm.trans
    (minpoly_rootsZK q (hm q hq.1) hq.2 α hαq))

end Roots

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]
lemma isIntegral_of_rootsZK (R : Poly K) (hm : (tp R).Monic) (hirr : Irreducible (tp R)) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck R) : IsIntegral K ρ := by
  have hR0 : R ≠ 0 := fun h => by rw [h, CPolynomial.toPoly_zero] at hirr; exact not_irreducible_zero hirr
  exact ⟨tp R, hm, (mem_rootsZK hR0 ρ).1 hρ⟩

/-- Below `ρ`'s degree over `K`, the coefficients of `Σ aⱼ ρʲ` are unique. -/
lemma pow_coeffs_uniqueK (ρ : Ck) (d : ℕ) (hd : d ≤ (minpoly K ρ).natDegree) (hint : IsIntegral K ρ)
    (a b : Fin d → K)
    (h : ∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ) = ∑ j, algebraMap K Ck (b j) * ρ ^ (j : ℕ)) : a = b := by
  set q : K[X] := ∑ j : Fin d, C (a j - b j) * X ^ (j : ℕ)
  have hq : aeval ρ q = 0 := by
    simp only [q, map_sum, map_mul, aeval_C, map_pow, aeval_X, map_sub, sub_mul,
      Finset.sum_sub_distrib, h, sub_self]
  have hq0 : q = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero K ρ hne hq
    have h2 : q.degree < d := by
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun j _ => ?_
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr j.isLt)
    rw [degree_eq_natDegree (minpoly.ne_zero hint)] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (not_lt.2 (by exact_mod_cast hd))
  funext j
  have := congrArg (fun p => p.coeff j) hq0
  simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j (fun i _ hij => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hij)
    (by simp)] at this
  simp only [ite_true] at this
  exact sub_eq_zero.1 this

/-- Every element of `K(ρ)` is `Σ_{j<d} aⱼ ρʲ`, `aⱼ ∈ K`, `d = deg R`. -/
lemma adjoin_repK (R : Poly K) (hm : (tp R).Monic) (hirr : Irreducible (tp R)) (ρ : Ck)
    (hρ : ρ ∈ rootsZK Ck R) (w : Ck) (hw : w ∈ IntermediateField.adjoin K {ρ}) :
    ∃ a : Fin R.natDegree → K, w = ∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ) := by
  have hint := isIntegral_of_rootsZK R hm hirr ρ hρ
  set pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim = R.natDegree := by
    rw [IntermediateField.adjoin.powerBasis_dim, minpoly_rootsZK R hm hirr ρ hρ, CPolynomial.natDegree_toPoly]
  set w' : IntermediateField.adjoin K {ρ} := ⟨w, hw⟩
  have hsum := pb.basis.sum_repr w'
  refine ⟨fun j => pb.basis.repr w' (Fin.cast hdim.symm j), ?_⟩
  have hcoe := congrArg (fun z : IntermediateField.adjoin K {ρ} => (z : Ck)) hsum
  simp only [PowerBasis.coe_basis] at hcoe
  rw [show w = (w' : Ck) from rfl, ← hcoe, IntermediateField.coe_sum]
  refine Fintype.sum_equiv (finCongr hdim) _ _ fun j => ?_
  simp only [Algebra.smul_def, finCongr_apply]
  rfl

/-- `coordAtK` reads a representation below the degree. -/
lemma coordAtK_rep (ρ : Ck) (d : ℕ) (hd : d ≤ (minpoly K ρ).natDegree) (hint : IsIntegral K ρ)
    (a : Fin d → K) (k : ℕ) :
    coordAtK (K := K) d ρ (∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ)) k = if hk : k < d then a ⟨k, hk⟩ else 0 := by
  have hex : ∃ b : Fin d → K, ∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ) =
      ∑ j, algebraMap K Ck (b j) * ρ ^ (j : ℕ) := ⟨a, rfl⟩
  have hch : Classical.choose hex = a :=
    pow_coeffs_uniqueK ρ d hd hint _ _ (Classical.choose_spec hex).symm
  unfold coordAtK
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  split_ifs with hk
  · rw [hch]
  · rfl

section Linear

variable (R : Poly K) (hm : (tp R).Monic) (hirr : Irreducible (tp R)) (ρ : Ck) (hρ : ρ ∈ rootsZK Ck R)
include hm hirr hρ

lemma psiAtK_rep (c : List (Poly K)) (a : Fin R.natDegree → K) :
    psiAtK c R.natDegree ρ (∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ)) =
      ∑ k ∈ Finset.range R.natDegree, cvalK ρ (c.getD k 0) *
        algebraMap K Ck (if hk : k < R.natDegree then a ⟨k, hk⟩ else 0) := by
  have hmin := minpoly_rootsZK R hm hirr ρ hρ
  have hint := isIntegral_of_rootsZK R hm hirr ρ hρ
  unfold psiAtK
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordAtK_rep ρ R.natDegree (by rw [hmin, CPolynomial.natDegree_toPoly]) hint a k]

lemma psiAtK_add (c : List (Poly K)) (w₁ w₂ : Ck) (h₁ : w₁ ∈ IntermediateField.adjoin K {ρ})
    (h₂ : w₂ ∈ IntermediateField.adjoin K {ρ}) :
    psiAtK c R.natDegree ρ (w₁ + w₂) = psiAtK c R.natDegree ρ w₁ + psiAtK c R.natDegree ρ w₂ := by
  obtain ⟨a, rfl⟩ := adjoin_repK R hm hirr ρ hρ w₁ h₁
  obtain ⟨b, rfl⟩ := adjoin_repK R hm hirr ρ hρ w₂ h₂
  have hab : ∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ) + ∑ j, algebraMap K Ck (b j) * ρ ^ (j : ℕ) =
      ∑ j, algebraMap K Ck ((a + b) j) * ρ ^ (j : ℕ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, map_add]; ring
  rw [hab, psiAtK_rep R hm hirr ρ hρ, psiAtK_rep R hm hirr ρ hρ, psiAtK_rep R hm hirr ρ hρ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp only [Pi.add_apply, map_add, map_zero] <;> ring

lemma psiAtK_smul (c : List (Poly K)) (q : K) (w : Ck) (hw : w ∈ IntermediateField.adjoin K {ρ}) :
    psiAtK c R.natDegree ρ (algebraMap K Ck q * w) = algebraMap K Ck q * psiAtK c R.natDegree ρ w := by
  obtain ⟨a, rfl⟩ := adjoin_repK R hm hirr ρ hρ w hw
  have hqa : algebraMap K Ck q * ∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ) =
      ∑ j, algebraMap K Ck ((q • a) j) * ρ ^ (j : ℕ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp [smul_eq_mul]; ring
  rw [hqa, psiAtK_rep R hm hirr ρ hρ, psiAtK_rep R hm hirr ρ hρ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [smul_eq_mul]
  ring

lemma psiAtK_zero (c : List (Poly K)) : psiAtK c R.natDegree ρ 0 = 0 := by
  have h0 : (0 : Ck) = ∑ j : Fin R.natDegree, algebraMap K Ck ((0 : Fin R.natDegree → K) j) * ρ ^ (j : ℕ) := by
    simp
  conv_lhs => rw [h0]
  rw [psiAtK_rep R hm hirr ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> simp

end Linear

section Recon

variable (Rs : List (Poly K)) (hRs : ∀ R ∈ Rs, (tp R).Monic ∧ Irreducible (tp R)) (cs : List (List (Poly K)))
include hRs

lemma getD_mem_of_lt (i : ℕ) (hi : i < Rs.length) : Rs.getD i 0 ∈ Rs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi

lemma reconEK_add (v w : Ck) (hv : IsAlgebraic K v) (hw : IsAlgebraic K w) :
    reconEK Rs cs (v + w) = reconEK Rs cs v + reconEK Rs cs w := by
  unfold reconEK
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hmem := getD_mem_of_lt Rs hRs i (Finset.mem_range.1 hi)
  rw [avgOverF_add ρ v w hv hw,
    psiAtK_add _ (hRs _ hmem).1 (hRs _ hmem).2 ρ hρ _ _ _ (avgOverF_mem_adjoin ρ v) (avgOverF_mem_adjoin ρ w)]

lemma reconEK_smul (q : K) (v : Ck) (hv : IsAlgebraic K v) :
    reconEK Rs cs (algebraMap K Ck q * v) = algebraMap K Ck q * reconEK Rs cs v := by
  unfold reconEK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hmem := getD_mem_of_lt Rs hRs i (Finset.mem_range.1 hi)
  rw [avgOverF_smul ρ v q hv, psiAtK_smul _ (hRs _ hmem).1 (hRs _ hmem).2 ρ hρ _ _ _ (avgOverF_mem_adjoin ρ v)]

lemma reconEK_zero : reconEK Rs cs (0 : Ck) = 0 := by
  unfold reconEK
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun ρ hρ => ?_
  have hmem := getD_mem_of_lt Rs hRs i (Finset.mem_range.1 hi)
  have h0 : avgOverF K ρ (0 : Ck) = 0 := by simpa using avgOverF_algebraMap (F := K) ρ 0
  rw [h0, psiAtK_zero _ (hRs _ hmem).1 (hRs _ hmem).2 ρ hρ]

end Recon

end Risch.GK.M2
