import Risch.Run.Run

/-!
# The (b′) producer's checked facts (ADR 0005 P10c status 7, Appendix I v2 §4–§5)

* `unitTest_spec` (signed off): a `unit` is an inverse modulo `R`, a `split G H` is a proper monic
  rational divisor with its cofactor (checked in the body, L-3).
* `dynRem_split`, `dynGcd_split`: a split met by Euclid comes from `unitTest`.
* `rootSumsB_prod` (signed off): the leaves are monic and multiply to `R`.
* `factorsOf_spec`, `monicConstB_of_natDegree_eq_zero`, `readMonic_base` (signed off).
* `runX_exp` (signed off).
-/

namespace Risch.Run

open CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]

/-- **`unitTest` is checked** (Appendix I v2 §4, signed off). -/
theorem unitTest_spec (R : Poly ℚ) (c : Poly K) :
    (∀ inv, unitTest R c = .unit inv → eRed (toK K R) (c * inv) = 1) ∧
    (∀ G H, unitTest R c = .split G H →
      G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R) := by
  constructor
  · intro inv
    unfold unitTest
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> intro h <;> cases h <;> assumption
  · intro G H
    unfold unitTest
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> intro h <;> cases h <;> assumption

/-- A split met by `dynRem` comes from `unitTest`. -/
theorem dynRem_split (R : Poly ℚ) : ∀ (fuel : ℕ) (p q : List (Poly K)) (G H : Poly ℚ),
    dynRem R fuel p q = .split G H →
      G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, q, G, H, h => by
    unfold dynRem at h
    simp only at h
    split_ifs at h
    split at h
    · cases h
    · rename_i lq _
      cases hu : unitTest R lq with
      | unit li => rw [hu] at h; exact dynRem_split R fuel _ _ G H h
      | split G' H' =>
        rw [hu] at h; cases h; exact (unitTest_spec R lq).2 G H hu
      | fail => rw [hu] at h; cases h

/-- A split met by `dynGcd` comes from `unitTest`. -/
theorem dynGcd_split (R : Poly ℚ) : ∀ (fuel : ℕ) (p q : List (Poly K)) (G H : Poly ℚ),
    dynGcd R fuel p q = .split G H →
      G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, q, G, H, h => by
    unfold dynGcd at h
    simp only at h
    split_ifs at h
    · split at h
      · cases h
      · rename_i lp _
        cases hu : unitTest R lp with
        | unit li => rw [hu] at h; cases h
        | split G' H' => rw [hu] at h; cases h; exact (unitTest_spec R lp).2 G H hu
        | fail => rw [hu] at h; cases h
    · cases hr : dynRem R (p.length + 1) p (tTrim q) with
      | gcd r => rw [hr] at h; exact dynGcd_split R fuel _ _ G H h
      | split G' H' => rw [hr] at h; cases h; exact dynRem_split R _ _ _ G H hr
      | fail => rw [hr] at h; cases h

variable [Differential K]

/-- The root sum built from a gcd has the modulus `R`. -/
theorem rootSumOfS_R (η₀ : K) (R : Poly ℚ) (S : List (Poly K)) (r : RootSumG (Frac K))
    (h : rootSumOfS η₀ R S = some r) : r.R = R := by
  unfold rootSumOfS at h
  simp only at h
  split_ifs at h
  cases h
  rfl

/-- A monic product with a monic factor has a monic cofactor. -/
theorem leadingCoeff_cofactor {G H R : Poly ℚ} (hR : R.leadingCoeff = 1) (hG : G.leadingCoeff = 1)
    (h : G * H = R) : H.leadingCoeff = 1 := by
  have e : G.toPoly * H.toPoly = R.toPoly := by rw [← CPolynomial.toPoly_mul, h]
  rw [CPolynomial.leadingCoeff_toPoly] at hR hG ⊢
  rw [← e, Polynomial.leadingCoeff_mul, hG, one_mul] at hR
  exact hR

/-- **Invariant of the split recursion** (Appendix I v2 §4, signed off): the leaves are monic and
multiply to `R`. -/
theorem rootSumsB_prod_aux (η₀ : K) (a B d : Poly K) : ∀ (fuel : ℕ) (R : Poly ℚ),
    R.leadingCoeff = 1 → ∀ (rs : List (RootSumG (Frac K))), rootSumsB η₀ a B d fuel R = some rs →
      (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1
  | 0, _, _, _, h => by cases h
  | fuel + 1, R, hR, rs, h => by
    unfold rootSumsB at h
    split at h
    · rename_i S _
      cases hr : rootSumOfS η₀ R S with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        cases h
        have := rootSumOfS_R η₀ R S r hr
        refine ⟨by simp [this], fun r' hr' => ?_⟩
        rw [List.mem_singleton.mp hr', this]; exact hR
    · rename_i G H hsplit
      obtain ⟨hG, -, -, hGH⟩ := dynGcd_split R _ _ _ G H hsplit
      have hH := leadingCoeff_cofactor hR hG hGH
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        obtain ⟨p₁, m₁⟩ := rootSumsB_prod_aux η₀ a B d fuel G hG l₁ h₁
        obtain ⟨p₂, m₂⟩ := rootSumsB_prod_aux η₀ a B d fuel H hH l₂ h₂
        refine ⟨by rw [List.map_append, List.prod_append, p₁, p₂, hGH], fun r hr => ?_⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact m₁ r hr
        · exact m₂ r hr
      · cases h
    · cases h

/-- **The leaves are monic and multiply to `R`** (Appendix I v2, signed off; binder names as
signed off, v0.5 review L-2). -/
theorem rootSumsB_prod (η₀ : K) (a B d : Poly K) (fuel : ℕ) (R : Poly ℚ)
    (hR : R.leadingCoeff = 1) (rs : List (RootSumG (Frac K)))
    (h : rootSumsB η₀ a B d fuel R = some rs) :
    (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1 :=
  rootSumsB_prod_aux η₀ a B d fuel R hR rs h

end Generic

/-- `monicQ` of a nonzero polynomial is monic, of the same degree. -/
theorem monicQ_spec (R : Poly ℚ) (hR : R ≠ 0) :
    (monicQ R).leadingCoeff = 1 ∧ (monicQ R).natDegree = R.natDegree := by
  have hP : (monicQ R).toPoly = Polynomial.C R.leadingCoeff⁻¹ * R.toPoly := by
    rw [monicQ, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.mpr ((CPolynomial.toPoly_eq_zero_iff R).not.mpr hR)
  refine ⟨?_, ?_⟩
  · rw [CPolynomial.leadingCoeff_toPoly, hP, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← CPolynomial.leadingCoeff_toPoly, inv_mul_cancel₀ hlc]
  · rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly R, hP,
      Polynomial.natDegree_C_mul (inv_ne_zero hlc)]

/-- **The factors used** (Appendix I v2 §5, signed off). -/
theorem factorsOf_spec (rest : Poly ℚ) (hm : rest.leadingCoeff = 1) (h1 : 1 ≤ rest.natDegree)
    (Rs : List (Poly ℚ)) :
    (∀ Ri ∈ factorsOf rest Rs, Ri.leadingCoeff = 1 ∧ 1 ≤ Ri.natDegree) ∧
      (factorsOf rest Rs).prod = rest := by
  unfold factorsOf
  split_ifs with h
  · simp only [factorWitnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨-, hdeg⟩, hprod⟩ := h
    refine ⟨fun Ri hRi => ?_, hprod⟩
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hRi
    have hd := hdeg R hR
    have hR0 : R ≠ 0 := fun h0 => by
      rw [h0, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero] at hd
      omega
    obtain ⟨hl, hn⟩ := monicQ_spec R hR0
    exact ⟨hl, hn ▸ hd⟩
  · refine ⟨fun Ri hRi => ?_, List.prod_singleton⟩
    rw [List.mem_singleton.mp hRi]; exact ⟨hm, h1⟩

/-- At level 0 the reader is `some` (Appendix I v2 §5, signed off). -/
theorem readMonic_base (R : Poly ℚ) : (readMonic R).isSome := by
  unfold readMonic
  simp only
  rw [if_neg]
  · rfl
  · simp [ToRat.toRat?]

/-- **A nonzero constant passes the residue test** (Appendix I v2 §5, signed off). -/
theorem monicConstB_of_natDegree_eq_zero {K : Type} [Field K] [DecidableEq K] [Differential K]
    (R : Poly K) (hR : R ≠ 0) (h0 : R.natDegree = 0) : monicConstB R = true := by
  unfold monicConstB
  rw [h0]
  have hlc : R.leadingCoeff = R.coeff 0 := by
    rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.coeff_toPoly, Polynomial.leadingCoeff,
      ← CPolynomial.natDegree_toPoly, h0]
  have hne : R.coeff 0 ≠ 0 := by
    rw [← hlc, CPolynomial.leadingCoeff_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.mpr ((CPolynomial.toPoly_eq_zero_iff R).not.mpr hR)
  simp only [zero_add, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
    decide_eq_true_eq, hlc, div_self hne]
  exact Derivation.map_one_eq_zero _

/-- **An exp step is not yet implemented** (Appendix I v2 §8, signed off). -/
theorem runX_exp {n : ℕ} (T : Tower n) (b : Lvl n) (f : Lvl (n + 1)) :
    runX (T.snoc (.exp b)) f = .notYetImplemented := rfl

end Risch.Run
