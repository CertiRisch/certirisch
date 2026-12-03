import Risch.AlgC.M3.NonWeier3

/-!
# ADR 0060 stage S1b: the base-point prime search on K1 (M1-S23ᵇ's K1 text)

The K1 text (ADR 0060 Appendix A part 2, verbatim) of M1-S23ᵇ `primeOfB_spec`, replaced by the K1
bodies (review H-1: with `supGenus` the search never answers at `gcd ≥ 3`).

**What changes from milestone 1's proof.** G5-S10′'s `exists_good_prime5_inv` read `inScope5`
(`gcd = 1`) only for `|holoIdx| = g`, `g ≥ 1` and `deg f ≥ 1`. `exists_good_prime_inv_g` is its proof
with those three facts as hypotheses, for any `g`. On K1 they come from `holoIdx_length` (M3-S8) and
`kumSqf`. The prime selection itself (finitely many rationals, a prime `≡ 1 (mod n)` past their
denominators) is unchanged.

**Cyclic-specific** (ADR 0060 §11): the torsion test's base point and Taylor matrix on `yⁿ = T`.
-/

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Risch.NumField

set_option linter.unusedSectionVars false

/-- M1's `basePt_sound` for `basePt3`. -/
theorem basePt3_sound (C : Curve) (f : PQ) (hf : superF C = some f) (x₀ y₀ : ℚ)
    (hA : basePt3 C = some (x₀, y₀)) :
    y₀ ^ C.n = f.eval x₀ ∧ y₀ ≠ 0 ∧ nonWeier53 C.n f x₀ y₀ = true := by
  unfold basePt3 at hA
  rw [hf] at hA
  dsimp only at hA
  obtain ⟨x, -, hx⟩ := firstM_some _ _ _ hA
  split_ifs at hx with h0
  obtain ⟨y, hy, hxy⟩ := Option.bind_eq_some_iff.1 hx
  split_ifs at hxy with hW
  cases hxy
  have hpow := ratRoot_pow hy
  have hn := two_le_n_of_superF hf
  refine ⟨hpow, fun h => h0 ?_, hW⟩
  rw [← hpow, h, zero_pow (by omega)]

/-- **G5-S10′'s proof, for any `g`.** With `|holoIdx n D| = g`, `g ≥ 1`, `D ≥ 1` and a nonsingular
`g × g` Taylor matrix, there are arbitrarily large eligible primes where `A` is integral and non-branch
and `invL`'s first `d` rows are a left inverse mod `p`, for every `d ≤ g`. -/
theorem exists_good_prime_inv_g (C : Curve) (f : PQ) (hf : superF C = some f) (g : ℕ)
    (hlen : (holoIdx C.n f.natDegree).length = g) (hg1 : 1 ≤ g) (hD : 1 ≤ f.natDegree)
    (xA yA : ℚ) (hy : yA ≠ 0)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hdet : (tayMat C.n f xA yA g).det ≠ 0) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ g →
        leftInvP p (invL C.n f xA yA g d) (taylorM C.n f xA yA d) d = true := by
  set n := C.n
  set D := f.natDegree
  have hn2 : 2 ≤ n := two_le_n_of_superF hf
  have hlc : f.coeff f.natDegree ≠ 0 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]
    have hf0 : (f : Polynomial ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by simp [D, CPolynomial.natDegree_toPoly, h0]
      omega
    exact Polynomial.leadingCoeff_ne_zero.2 hf0
  -- the finitely many rationals to read at `p`
  let Q : List ℚ := [xA, yA, f.coeff f.natDegree] ++
    (List.range (D + 1)).map f.coeff ++
    (List.range (gw.s.natDegree + 1)).map gw.s.coeff ++
    (List.range (gw.t.natDegree + 1)).map gw.t.coeff ++
    (List.range (g + 1)).flatMap (fun d => (taylorM n f xA yA d).flatten) ++
    (List.range g).flatMap (fun a => (List.range g).map fun i => invEnt n f xA yA g a i)
  obtain ⟨p, hp, hpN, hpmod⟩ := Nat.exists_prime_gt_modEq_one (ratBound Q + B + 2) (k := n) (by omega)
  have hQ : ∀ q ∈ Q, pInt p q = true := fun q hq => pInt_of_lt p q (by have := le_ratBound hq; omega)
  have hp1 : 1 < p := hp.one_lt
  have hyQ : yA ∈ Q := by simp [Q]
  have hyb := le_ratBound hyQ
  refine ⟨p, by omega, ?_, hQ xA (by simp [Q]), pUnit_of_lt p yA hy (by omega), ?_⟩
  · -- `p` is eligible
    unfold goodRed5
    have hmod : p % n = 1 := by
      have := hpmod
      unfold Nat.ModEq at this
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hpoly : ∀ a : PQ, (∀ i ≤ a.natDegree, pInt p (a.coeff i) = true) → polyInt p a = true := by
      intro a ha
      unfold polyInt
      simp only [List.all_eq_true, List.mem_range]
      intro i hi
      exact ha i (by omega)
    have hpf : polyInt p f = true := hpoly f fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))))
    have hps : polyInt p gw.s = true := hpoly gw.s fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))))
    have hpt : polyInt p gw.t = true := hpoly gw.t fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))
    have hlcu : pUnit p (f.coeff f.natDegree) = true := by
      have hmem : f.coeff f.natDegree ∈ Q := by simp [Q]
      have := le_ratBound hmem
      exact pUnit_of_lt p _ hlc (by omega)
    have hp2 : p ≠ 2 := by omega
    rw [hpf, hps, hpt, hlcu]
    simp [hp, hmod, hp2, hgw]
  · -- the left inverses
    intro d hd1 hdg
    unfold leftInvP
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨by simp [invL], ?_⟩, ?_⟩, ?_⟩
    · intro r hr
      simp only [invL, List.mem_map, List.mem_range] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      refine ⟨by simp [taylorM]; exact hlen.symm, ?_⟩
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hQ _ (by simp only [Q, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]; right; exact ⟨a, by omega, i, hi, rfl⟩)
    · intro r hr x hx
      exact hQ _ (by
        simp only [Q, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_flatten]
        left; right; exact ⟨d, by omega, r, hr, hx⟩)
    · intro a ha b hb
      rw [invL_mul n f xA yA g d hdg hlen hdet a b ha hb, sub_self]
      exact pZero_zero p hp1

/-- The Taylor determinant of `nonWeier53` as a matrix determinant. -/
lemma tayMat_det_of_nonWeier53 (C : Curve) (f : PQ) (hf : superF C = some f) (h : kumSqf C = true)
    (x₀ y₀ : ℚ) (hW : nonWeier53 C.n f x₀ y₀ = true) :
    (tayMat C.n f x₀ y₀ (kumGenus C.n f.natDegree)).det ≠ 0 := by
  obtain ⟨hn2, -, hd⟩ := Risch.AlgC.M2.kumSqf_shape h hf
  have hlen := holoIdx_length C.n f.natDegree hn2 (by omega)
  have hW' := hW
  unfold nonWeier53 at hW'
  rw [bne_iff_ne, ne_eq] at hW'
  rwa [tayMat, ← detQ_eq_det _ _ (by simp [taylorM]; exact hlen)
    (fun r hr => by
      simp only [taylorM, List.mem_map] at hr
      obtain ⟨ij, -, rfl⟩ := hr
      exact length_taylorRow _ _ _ _ _ _)]

section PrimeHelpers

open Matrix

/-- With a nonsingular Taylor matrix, `taylorInv3`'s rows are the rows of its inverse. -/
lemma taylorInv3_eq_invL (n : ℕ) (f : PQ) (x₀ y₀ : ℚ)
    (hdet : (tayMat n f x₀ y₀ (kumGenus n f.natDegree)).det ≠ 0) :
    taylorInv3 n f x₀ y₀ = invL n f x₀ y₀ (kumGenus n f.natDegree) (kumGenus n f.natDegree) := by
  classical
  set g := kumGenus n f.natDegree with hg
  set M := tayMat n f x₀ y₀ g with hM
  have hA : (fun i j : Fin g => sget ((taylorM n f x₀ y₀ g).getD j []) i) = Mᵀ := by
    ext i j; simp [hM, tayMat, toMatQ]
  have hAu : IsUnit (Mᵀ).det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hdet
  unfold taylorInv3 invL
  dsimp only
  rw [hA]
  apply List.map_congr_left
  intro a ha
  rw [List.mem_range] at ha
  rcases hs : Risch.Linear.solveF g g Mᵀ (fun i => if (i : ℕ) = a then 1 else 0) with x | y
  · have hx := (solveF_cases g g Mᵀ _).1 x hs
    have hx' : x = (Mᵀ)⁻¹ *ᵥ (fun i : Fin g => if (i : ℕ) = a then (1 : ℚ) else 0) := by
      rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAu, Matrix.one_mulVec]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [invEnt]
    rw [dif_pos hj, dif_pos ⟨ha, hj⟩, hx']
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp only [↓reduceIte, mul_one]
      rw [hM, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
    · intro b _ hb
      have : (b : ℕ) ≠ a := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · obtain ⟨h1, h2⟩ := (solveF_cases g g Mᵀ _).2 y hs
    exfalso
    apply h2
    have hy : y = 0 := by
      have := congrArg (fun v => v ᵥ* (Mᵀ)⁻¹) h1
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hAu] using this
    simp [hy]

end PrimeHelpers

end Risch.AlgC.M3

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.G5 Risch.AlgC.M3

/-- **M3-K1-primeOfB_spec (`primeOfB_spec`; source: M1-S23ᵇ [the prime search answers, and its answer is a D5 prime]).** Generated K1 text (ADR 0060 part 2). -/
theorem primeOfB_spec3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (B : ℕ) :
    (∃ fuel p, Risch.AlgC.M3.primeOfB3 C f gw x₀ y₀ B fuel = some p) ∧
    ∀ fuel p, Risch.AlgC.M3.primeOfB3 C f gw x₀ y₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p x₀ = true ∧ pUnit p y₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true := by
  classical
  obtain ⟨hon, hy0, hW⟩ := basePt3_sound C f hf x₀ y₀ hA
  obtain ⟨hn2, hg1, hd⟩ := Risch.AlgC.M2.kumSqf_shape h hf
  have hlen := holoIdx_length C.n f.natDegree hn2 (by omega)
  have hdet := tayMat_det_of_nonWeier53 C f hf h x₀ y₀ hW
  have hTI := taylorInv3_eq_invL C.n f x₀ y₀ hdet
  have hsound : ∀ fuel p, Risch.AlgC.M3.primeOfB3 C f gw x₀ y₀ B fuel = some p →
      B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p x₀ = true ∧ pUnit p y₀ = true ∧
      ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true := by
    intro fuel p hp
    unfold primeOfB3 at hp
    have hmem := List.mem_of_find?_eq_some hp
    have hok := List.find?_some hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hmem
    unfold primeOKB3 at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    refine ⟨by omega, h1, h2, h3, fun d hd1 hdg => ⟨(taylorInv3 C.n f x₀ y₀).take d, ?_⟩⟩
    have := h4 (d - 1) (by omega)
    rwa [Nat.sub_add_cancel hd1] at this
  refine ⟨?_, hsound⟩
  obtain ⟨p, hBp, hp5, hx, hy, hL⟩ :=
    exists_good_prime_inv_g C f hf _ hlen hg1 (by omega) x₀ y₀ hy0 gw hgw hdet B
  have hok : primeOKB3 C.n f gw x₀ y₀ p = true := by
    unfold primeOKB3
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨hp5, hx⟩, hy⟩, fun d' hd' => ?_⟩
    rw [hTI, take_invL _ _ _ _ _ _ (by omega)]
    exact hL (d' + 1) (by omega) (by omega)
  refine ⟨p - B, ?_⟩
  unfold primeOfB3
  cases hfind : ((List.range (p - B)).map fun i => B + 1 + i).find? (primeOKB3 C.n f gw x₀ y₀) with
  | some q => exact ⟨q, rfl⟩
  | none =>
    exfalso
    have := List.find?_eq_none.1 hfind p
      (List.mem_map.2 ⟨p - B - 1, List.mem_range.2 (by omega), by omega⟩)
    simp [hok] at this

end Risch.AlgC.M1
