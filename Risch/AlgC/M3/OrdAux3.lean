import Risch.AlgC.M3.OrdRedK3

/-!
# ADR 0060 stage S5a: `ordRedK3`'s search, its unknowns, and the lifts (helpers for `ordRedK_sound3`)
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.AlgC.M1

section

variable (p : ℕ) [Fact p.Prime]

lemma toPoly_oRedP_zero : CPolynomial.toPoly (oRedP p 0) = 0 := by
  ext j
  rw [oRedP, Risch.JacK.tp_ofList]
  have : ∀ i, oRedQ p ((0 : PQ).coeff i) = 0 := fun i => by
    rw [CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero]; simp [oRedQ]
  rcases Nat.lt_or_ge j (CPolynomial.natDegree (0 : PQ) + 1) with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, this]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp

lemma oRedP_zero : oRedP p 0 = 0 :=
  CPolynomial.toPolyLinearEquiv.injective (by
    rw [CPolynomial.toPolyLinearEquiv_apply, CPolynomial.toPolyLinearEquiv_apply, toPoly_oRedP_zero,
      CPolynomial.toPoly_zero])

/-- The coefficients of `liftPF a` are the values of `a`'s. -/
lemma coeff_liftPF (a : PF p) (i : ℕ) : (liftPF p a).coeff i = (((a.coeff i).val : ℕ) : ℚ) := by
  rw [CPolynomial.coeff_toPoly, liftPF, Risch.JacK.tp_ofList]
  rcases Nat.lt_or_ge i (a.natDegree + 1) with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    have : a.coeff i = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    rw [this]; simp

/-- **`oRedP` undoes `liftPF`** (on `toPoly`). -/
lemma toPoly_oRedP_liftPF (a : PF p) : CPolynomial.toPoly (oRedP p (liftPF p a)) = CPolynomial.toPoly a := by
  ext j
  rw [oRedP, Risch.JacK.tp_ofList, ← CPolynomial.coeff_toPoly]
  rcases Nat.lt_or_ge j ((liftPF p a).natDegree + 1) with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range, coeff_liftPF, oRedQ,
      Rat.num_natCast, Rat.den_natCast, Nat.cast_one, inv_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val,
      CPolynomial.coeff_toPoly]
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    have h0 : (liftPF p a).coeff j = 0 := by
      rw [CPolynomial.coeff_toPoly]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)
    rw [coeff_liftPF] at h0
    have : (a.coeff j).val = 0 := by exact_mod_cast h0
    rw [ZMod.val_eq_zero] at this
    exact this.symm

lemma mem_ordUnknowns3 (n d : ℕ) (s : WSupp) (m : Mults) (N k l : ℕ) (h : (k, l) ∈ ordUnknowns3 n d s m N) :
    k < n ∧ (n : ℤ) * l + k * d ≤ topW3 n (Nat.gcd n d) s m N := by
  unfold ordUnknowns3 at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨k', hk', hmem⟩ := h
  split_ifs at hmem with hneg
  · simp at hmem
  · obtain ⟨l', hl', he⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    rw [← h1, ← h2]
    rw [List.mem_range] at hl'
    refine ⟨hk', ?_⟩
    have h0 : 0 ≤ topW3 n (Nat.gcd n d) s m N - k' * d := by push Not at hneg; exact hneg
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp at hk'
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hq := Int.toNat_of_nonneg (Int.ediv_nonneg h0 hn'.le)
    have hl2 : (l' : ℤ) ≤ (topW3 n (Nat.gcd n d) s m N - k' * d) / n := by omega
    have h3 := Int.ediv_mul_le (topW3 n (Nat.gcd n d) s m N - k' * d) (show (n : ℤ) ≠ 0 by omega)
    nlinarith

lemma ordUnknowns3_nodup (n d : ℕ) (s : WSupp) (m : Mults) (N : ℕ) : (ordUnknowns3 n d s m N).Nodup := by
  unfold ordUnknowns3
  refine List.nodup_flatMap.2 ⟨fun k _ => ?_, ?_⟩
  · split_ifs
    · exact List.nodup_nil
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
  · refine List.Nodup.pairwise_of_forall_ne (List.nodup_range) fun k _ k' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x h1 h2
    have e : ∀ (k₀ : ℕ), x ∈ (if topW3 n (Nat.gcd n d) s m N - (k₀ : ℤ) * d < 0 then [] else
        (List.range ((topW3 n (Nat.gcd n d) s m N - (k₀ : ℤ) * d) / n).toNat.succ).map fun (l : ℕ) =>
          ((k₀, l) : ℕ × ℕ)) → x.1 = k₀ := by
      intro k₀ hx
      split_ifs at hx
      · simp at hx
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl
    exact hne ((e k h1).symm.trans (e k' h2))

/-- An answer of `ordSearch3` is solvable and in range. -/
lemma ordSearch3_some (C : Curve) (f : PQ) (s : WSupp) (m : Mults) :
    ∀ (k N M : ℕ), ordSearch3 p C f s m N k = some M → N ≤ M ∧ M < N + k ∧ solvableN3 p C f s m M = true := by
  intro k
  induction k with
  | zero => intro N M h; simp [ordSearch3] at h
  | succ k ih =>
    intro N M h
    unfold ordSearch3 at h
    split_ifs at h with hs
    · cases h; exact ⟨le_rfl, by omega, hs⟩
    · obtain ⟨h1, h2, h3⟩ := ih (N + 1) M h
      exact ⟨by omega, by omega, h3⟩

/-- A solvable `M` in range makes `ordSearch3` answer. -/
lemma ordSearch3_isSome (C : Curve) (f : PQ) (s : WSupp) (m : Mults) :
    ∀ (k N M : ℕ), N ≤ M → M < N + k → solvableN3 p C f s m M = true → ∃ M', ordSearch3 p C f s m N k = some M' := by
  intro k
  induction k with
  | zero => intro N M h1 h2; omega
  | succ k ih =>
    intro N M h1 h2 hM
    unfold ordSearch3
    split_ifs with hs
    · exact ⟨N, rfl⟩
    · have hNM : N ≠ M := fun h => hs (h ▸ hM)
      exact ih (N + 1) M (by omega) (by omega) hM

end

end Risch.AlgC.M3
