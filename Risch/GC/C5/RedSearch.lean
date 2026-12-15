import Risch.GC.C5.RedGood

/-!
# ADR 0065 C5a: S2 in its signed-off form, and S3 (the prime search is total and sound)
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC

namespace Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

/-- **C5a-S2 (G1, the reduction case: reduction is good outside `badBound`).** -/
theorem goodRedC_of_not_dvd (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ)
    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (q : ℕ) [Fact q.Prime]
    (hq : ¬ q ∣ badBound C B mc Bi mci) : goodRedC q C B mc Bi mci δ = true :=
  goodRedC_of_not_dvd' q hA hq

lemma searchFrom_spec (g : ℕ → Bool) : ∀ (fuel s : ℕ), (∃ m, s ≤ m ∧ m < s + fuel ∧ g m = true) →
    ∃ r, searchFrom g fuel s = some r ∧ g r = true
  | 0, s, ⟨m, h1, h2, _⟩ => absurd h2 (by omega)
  | fuel + 1, s, ⟨m, h1, h2, hm⟩ => by
    unfold searchFrom
    by_cases hs : g s = true
    · exact ⟨s, by rw [if_pos hs], hs⟩
    · rw [if_neg hs]
      have hms : m ≠ s := by rintro rfl; exact hs hm
      exact searchFrom_spec g fuel (s + 1) ⟨m, by omega, by omega, hm⟩

lemma lc_ne_zero {a : Poly ℚ} (h : a ≠ 0) : a.leadingCoeff ≠ 0 := by
  rw [CPolynomial.leadingCoeff_toPoly, Ne, Polynomial.leadingCoeff_eq_zero]
  intro h0; exact h (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))

/-- The facts of `checkMaxAt` that make `nonvanish` nonzero (with `w ≠ 0` supplied). -/
lemma nonvanish_ne {C : Curve ℚ} {B : OrderBasis ℚ} {c : MaxCert ℚ} (hM : checkMaxAt C B c = true) (hw : c.w ≠ 0) :
    ∀ r ∈ nonvanish C.n B c, r ≠ 0 := by
  simp only [checkMaxAt, Bool.and_eq_true] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hl2⟩, hdj⟩, hdet'⟩, -⟩, -⟩, ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hst⟩, -⟩, -⟩, -⟩⟩, -, -⟩ := hM
  have hp : c.p ≠ 0 := by
    rintro h0
    have := congrArg CPolynomial.toPoly (beq_iff_eq.1 hst)
    simp [h0, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly] at this
  intro r hr
  simp only [nonvanish, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨d, hd, rfl⟩ | rfl | rfl | rfl
  · refine lc_ne_zero ?_
    simp only [beq_iff_eq] at hl2
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hdj
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have := (hdj j (by omega)).1
    rwa [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  · refine lc_ne_zero ?_
    rw [mdet_T (fun i j => lget (B.num.getD j []) i)]
    simpa using hdet'
  · exact lc_ne_zero hp
  · exact lc_ne_zero hw

/-- `badBound ≠ 0` under C1's `checkAccept`. -/
lemma badBound_ne_zero {C : Curve ℚ} {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (h : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) : badBound C B mc Bi mci ≠ 0 := by
  simp only [Risch.GC.AC.checkAccept, checkMax, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, -⟩, hw⟩, hMI⟩, hX⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hwI : mci.w ≠ 0 := by
    have hX' : mci.p = pXK := by simpa using hX
    have hb := hMI
    simp only [checkMaxAt, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨⟨⟨⟨⟨⟨-, -⟩, hbez⟩, -⟩, -⟩, -⟩, -⟩⟩, -, -⟩ := hb
    rintro h0
    have := congrArg (fun a => (CPolynomial.toPoly a).eval 0) (beq_iff_eq.1 hbez)
    simp [h0, hX', CPolynomial.toPoly_add, CPolynomial.toPoly_mul, Risch.GC.pXK, CPolynomial.X_toPoly] at this
  have h1 := nonvanish_ne hM (by simpa using hw)
  have h2 := nonvanish_ne (C := C.atInf) hMI hwI
  unfold badBound
  refine Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (List.prod_ne_zero ?_)) (List.prod_ne_zero ?_)
  · simp only [List.mem_map, not_exists, not_and]
    intro r _ h0; exact r.den_nz h0
  · simp only [List.mem_map, List.mem_append, List.mem_filter, bne_iff_ne, not_exists, not_and]
    intro r hr h0
    have hr0 : r ≠ 0 := by
      rcases hr with (hr | hr) | ⟨a, ⟨-, ha⟩, rfl⟩
      · exact h1 r hr
      · exact h2 r hr
      · exact lc_ne_zero ha
    exact hr0 (Rat.num_eq_zero.1 (Int.natAbs_eq_zero.1 h0))

/-- **C5a-S3 (the prime search is total and sound).** -/
theorem primeSearchC_spec (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ)
    (δ : List ℤ) (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ q, primeSearchC C B mc Bi mci δ = some q ∧ ∃ hq : q.Prime, q ≠ 2 ∧
      (haveI : Fact q.Prime := ⟨hq⟩; goodRedC q C B mc Bi mci δ = true) := by
  set N := badBound C B mc Bi mci with hN
  have hN0 : N ≠ 0 := badBound_ne_zero hA
  have h2N : 2 ∣ N := by rw [hN]; unfold badBound; exact (dvd_mul_right 2 _).mul_right _
  set p := (N + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : ¬ p ∣ N := fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 (Nat.minFac_dvd _)))
  have hp2 : p ≠ 2 := by rintro h; exact hpN (h ▸ h2N)
  set g : ℕ → Bool := fun p => if h : p.Prime then (haveI : Fact p.Prime := ⟨h⟩; p ≠ 2 && goodRedC p C B mc Bi mci δ)
    else false
  have hgp : g p = true := by
    simp only [g, hp, dite_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hp2, @goodRedC_of_not_dvd C B mc Bi mci δ hA p ⟨hp⟩ hpN⟩
  obtain ⟨r, hr, hgr⟩ := searchFrom_spec g (N + 3) 0 ⟨p, Nat.zero_le _, by
    have := Nat.minFac_le (n := N + 1) (by omega); omega, hgp⟩
  refine ⟨r, hr, ?_⟩
  simp only [g] at hgr
  split_ifs at hgr with hrp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgr
  exact ⟨hrp, hgr⟩

end Risch.GC.C5

