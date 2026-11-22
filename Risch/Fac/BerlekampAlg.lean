import Risch.Fac.RRef

/-!
# F1a: Berlekamp's matrix and the Berlekamp subalgebra (for ADR 0052 F-S1)

For `f` monic of degree `n` over `𝔽_p`, a vector `v` is in the null space of `berlekampAt p f`
(F-D1) iff the polynomial `φ(v) = Σ_{i<n} v_i Xⁱ` satisfies `f ∣ φ(v)^p − φ(v)`
(`nullEq_berlekampAt_iff`): column `i` of the matrix is `X^{ip} mod f − Xⁱ`, and
`Σ v_i X^{ip} = φ(v)^p` in characteristic `p` (`ZMod.expand_card`). GCL §8.4 (pp. 347–352).
-/

open Polynomial CompPoly Risch.GC Risch.NumField

namespace Risch.AlgC

section Alg

variable (p : ℕ) [Fact p.Prime]

/-- `φ(v) = Σ_{i<n} v_i Xⁱ`. -/
noncomputable def phiP (n : ℕ) (v : ℕ → ZMod p) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range n, C (v i) * X ^ i

theorem coeff_phiP (n : ℕ) (v : ℕ → ZMod p) (j : ℕ) :
    (phiP p n v).coeff j = if j < n then v j else 0 := by
  simp only [phiP, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_ite_eq (Finset.range n) j, iteP (Finset.mem_range.2 h)]
  · exact Finset.sum_eq_zero fun i hi => by
      rw [iteN (fun h' => h (by rw [h']; exact Finset.mem_range.1 hi))]

theorem degree_phiP_lt (n : ℕ) (v : ℕ → ZMod p) : (phiP p n v).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_phiP, iteN (by omega)]

/-- The basis polynomial of a vector, as `berlekamp` builds it (F-D1's body). -/
def bvec (n : ℕ) (w : List (ZMod p)) : Poly (ZMod p) :=
  ((List.range n).map fun i => CPolynomial.C (w.getD i 0) * CPolynomial.X ^ i).sum

theorem toPoly_bvec (n : ℕ) (w : List (ZMod p)) :
    CPolynomial.toPoly (bvec p n w) = phiP p n (fun i => w.getD i 0) := by
  rw [bvec, toPoly_list_sum, List.map_map, phiP, ← Risch.GC.list_sum_range]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.C_toPoly, CPolynomial.X_toPoly]

theorem toPoly_qfold (f xp : Poly (ZMod p)) (hm : (CPolynomial.toPoly f).Monic)
    (hxp : CPolynomial.toPoly xp = X ^ p % CPolynomial.toPoly f) (i : ℕ) :
    CPolynomial.toPoly ((List.range i).foldl (fun acc _ => (acc * xp) % f) (1 % f)) =
      X ^ (p * i) % CPolynomial.toPoly f := by
  induction i with
  | zero =>
    rw [List.range_zero, List.foldl_nil, toPoly_mod_monic hm, CPolynomial.toPoly_one, mul_zero,
      pow_zero]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toPoly_mod_monic hm,
      CPolynomial.toPoly_mul, ih, hxp, ← Polynomial.mul_mod, ← pow_add, mul_add, mul_one]

/-- The entries of Berlekamp's matrix: row `j`, column `i` is `coeff_j (X^{ip} mod f) − δᵢⱼ`. -/
theorem ent_berlekampAt (f : Poly (ZMod p)) (hm : (CPolynomial.toPoly f).Monic) (j i : ℕ)
    (hj : j < f.natDegree) (hi : i < f.natDegree) :
    ent p (berlekampAt p f) j i =
      (X ^ (p * i) % CPolynomial.toPoly f).coeff j - if i = j then 1 else 0 := by
  have hxp : CPolynomial.toPoly (powMod p f CPolynomial.X p) = X ^ p % CPolynomial.toPoly f := by
    rw [toPoly_powMod p f CPolynomial.X hm, CPolynomial.X_toPoly]
  unfold ent berlekampAt
  simp only
  rw [getD_range_map_gen, iteP hj, getD_range_map_gen, iteP hi, getD_range_map_gen, iteP hi,
    getD_range_map_gen, iteP hj, CPolynomial.coeff_toPoly, toPoly_qfold p f _ hm hxp]

/-- **The Berlekamp subalgebra.** For `f` monic of degree `n ≥ 1`, `v` is in the null space of
Berlekamp's matrix iff `f ∣ φ(v)^p − φ(v)`. -/
theorem nullEq_berlekampAt_iff (f : Poly (ZMod p)) (hm : (CPolynomial.toPoly f).Monic)
    (v : ℕ → ZMod p) :
    NullEq p (berlekampAt p f) f.natDegree v ↔
      CPolynomial.toPoly f ∣ phiP p f.natDegree v ^ p - phiP p f.natDegree v := by
  set F := CPolynomial.toPoly f with hF
  set n := f.natDegree with hn
  have hnF : F.natDegree = n := (CPolynomial.natDegree_toPoly f).symm
  have hF0 : F ≠ 0 := hm.ne_zero
  have hlen : (berlekampAt p f).length = n := by simp [berlekampAt, hn]
  set S := ∑ i ∈ Finset.range n, C (v i) * (X ^ (p * i) % F) with hS
  set φ := phiP p n v with hφ
  have hdegF : F.degree = n := by rw [degree_eq_natDegree hF0, hnF]
  have hSdeg : S.degree < n := by
    rw [hS]
    refine Finset.sum_induction _ (fun q : (ZMod p)[X] => q.degree < n)
      (fun a b ha hb => (degree_add_le a b).trans_lt (max_lt ha hb))
      (by rw [degree_zero]; exact WithBot.bot_lt_coe n) fun i _ => ?_
    refine (degree_mul_le _ _).trans_lt ?_
    refine (add_le_add degree_C_le le_rfl).trans_lt ?_
    rw [zero_add, ← hdegF]; exact degree_mod_lt _ hF0
  have hφdeg : φ.degree < n := degree_phiP_lt p n v
  -- the rows against `v`
  have hrow : ∀ j < n, dotR p ((berlekampAt p f).getD j []) n v = (S - φ).coeff j := by
    intro j hj
    unfold dotR
    rw [coeff_sub, hS, finsetSum_coeff, hφ, coeff_phiP, iteP hj]
    have : ∀ i ∈ Finset.range n, ((berlekampAt p f).getD j []).getD i 0 * v i =
        (C (v i) * (X ^ (p * i) % F)).coeff j - if i = j then v i else 0 := by
      intro i hi
      change ent p (berlekampAt p f) j i * v i = _
      rw [ent_berlekampAt p f hm j i hj (Finset.mem_range.1 hi), coeff_C_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      iteP (Finset.mem_range.2 hj)]
  -- `S ≡ φ^p (mod f)`
  have hSp : F ∣ S - φ ^ p := by
    have hexp : φ ^ p = ∑ i ∈ Finset.range n, C (v i) * X ^ (p * i) := by
      rw [hφ, ← ZMod.expand_card, phiP, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    rw [hexp, hS, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have h := EuclideanDomain.div_add_mod (X ^ (p * i) : (ZMod p)[X]) F
    exact ⟨-(C (v i) * (X ^ (p * i) / F)), by linear_combination (C (v i)) * h⟩
  constructor
  · intro hnull
    have hSφ : S = φ := by
      have h0 : S - φ = 0 := by
        apply Polynomial.ext
        intro j
        rw [coeff_zero]
        by_cases hj : j < n
        · rw [← hrow j hj]; exact hnull j (by rw [hlen]; exact hj)
        · exact coeff_eq_zero_of_degree_lt
            ((degree_sub_le _ _).trans_lt (max_lt hSdeg hφdeg) |>.trans_le (by exact_mod_cast not_lt.1 hj))
      exact sub_eq_zero.1 h0
    rw [← hSφ] at hSp ⊢
    have := dvd_neg.2 hSp
    rwa [neg_sub] at this
  · intro hdvd j hj
    rw [hlen] at hj
    rw [hrow j hj]
    have hd : F ∣ S - φ := by
      have : S - φ = (S - φ ^ p) + (φ ^ p - φ) := by ring
      rw [this]; exact dvd_add hSp hdvd
    have hz : S - φ = 0 := eq_zero_of_dvd_of_degree_lt hd
      (by rw [hdegF]; exact (degree_sub_le _ _).trans_lt (max_lt hSdeg hφdeg))
    rw [hz, coeff_zero]

/-- `berlekamp`'s basis polynomials (F-D1's body). -/
def bpolys (f : Poly (ZMod p)) : List (Poly (ZMod p)) :=
  (nullspace p (berlekampAt p f) f.natDegree).map (bvec p f.natDegree)

/-- **(B1)** Every basis polynomial is in the Berlekamp subalgebra. -/
theorem bpolys_mem (f : Poly (ZMod p)) (hm : (CPolynomial.toPoly f).Monic) :
    ∀ b ∈ bpolys p f, CPolynomial.toPoly f ∣ CPolynomial.toPoly b ^ p - CPolynomial.toPoly b := by
  intro b hb
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
  rw [toPoly_bvec, ← nullEq_berlekampAt_iff p f hm]
  exact nullspace_mem p _ _ w hw

/-- **(B2)** The basis polynomials span the Berlekamp subalgebra (polynomials of degree `< n`
with `f ∣ a^p − a`). -/
theorem bpolys_span (f : Poly (ZMod p)) (hm : (CPolynomial.toPoly f).Monic) (a : (ZMod p)[X])
    (ha : a.degree < f.natDegree) (hfa : CPolynomial.toPoly f ∣ a ^ p - a) :
    a ∈ Submodule.span (ZMod p) {x | ∃ b ∈ bpolys p f, x = CPolynomial.toPoly b} := by
  set n := f.natDegree
  set v : ℕ → ZMod p := fun i => a.coeff i with hv
  have hphi : phiP p n v = a := by
    ext j
    rw [coeff_phiP]
    split_ifs with hj
    · rfl
    · exact (coeff_eq_zero_of_degree_lt (ha.trans_le (by exact_mod_cast not_lt.1 hj))).symm
  have hnull : NullEq p (berlekampAt p f) n v := by
    rw [nullEq_berlekampAt_iff p f hm, hphi]; exact hfa
  have hsp := nullspace_span p _ n v hnull
  set st := rref p (berlekampAt p f) n
  have hsum : a = ((nsFree st.2 n).map fun j =>
      v j • CPolynomial.toPoly (bvec p n (nsVec p st.1 st.2 n j))).sum := by
    ext k
    rw [Polynomial.coeff_list_sum, List.map_map]
    by_cases hk : k < n
    · rw [show a.coeff k = v k from rfl, hsp k hk]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, lcoeff_apply, coeff_smul, smul_eq_mul, toPoly_bvec, coeff_phiP,
        iteP hk]
    · rw [coeff_eq_zero_of_degree_lt (ha.trans_le (by exact_mod_cast not_lt.1 hk))]
      symm
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
      simp only [Function.comp, lcoeff_apply, coeff_smul, smul_eq_mul, toPoly_bvec, coeff_phiP,
        iteN hk, mul_zero]
  rw [hsum]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  rw [bpolys, nullspace_eq]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, hj, rfl⟩, rfl⟩

end Alg

end Risch.AlgC
