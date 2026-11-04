import Risch.Rational.HermiteReduce

/-!
# Completeness of Yun's algorithm (task 4a, lemma-map RAT-1a)

`Risch.Poly.squarefreeFactor_eq_some`: over a field of characteristic 0, for
every `A ≠ 0`, Yun's output passes the executable validation, so
`squarefreeFactor A = some (yun A)`. With `squarefreeFactor_spec` (soundness)
this makes `squarefreeFactor` a total, correct squarefree factorization on
nonzero inputs.

The proof follows Bronstein, *Symbolic Integration I* (2nd ed.), Lemma 1.7.1
(p.28), Lemma 1.7.2 and eqs. (1.16)–(1.18) (p.30), and Yun's algorithm (p.32),
working in `K[X]` through `toPoly`:

* `exists_good`: `A / lc(A) = ∏ Qᵢ^(i+1)` for a list `Q` of monic, squarefree,
  pairwise coprime polynomials (by strong induction on the degree, splitting
  off Mathlib's `radical`).
* `ys w Q = Σᵢ (i + w)·Qᵢ′·∏_{j≠i} Qⱼ` is Bronstein's `Yₖ` (1.16);
  `derivative_E` gives `S′ = (∏ Qᵢ^i)·ys 1 Q`, `isCoprime_prod_ys` gives
  `gcd(∏Q, ys w Q) = 1` for `w ≥ 1` (this is where characteristic 0 is used),
  hence `gcd(S, S′) = ∏ Qᵢ^i` (1.17).
* `ys_one_cons_sub` is (1.18): each step of the loop splits off exactly the
  next `Qᵢ` (`yunLoop_spec`); the output is `Q` without trailing ones.
-/

namespace Risch.Yun

open Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K]

/-- `ys w [Q₀, Q₁, …] = Σᵢ (i + w)·Qᵢ′·∏_{j≠i} Qⱼ`. -/
noncomputable def ys : ℕ → List K[X] → K[X]
  | _, [] => 0
  | w, a :: R => (w : K[X]) * derivative a * R.prod + a * ys (w + 1) R

/-- `E w [Q₀, Q₁, …] = ∏ᵢ Qᵢ^(i + w)`. -/
noncomputable def E : ℕ → List K[X] → K[X]
  | _, [] => 1
  | w, a :: R => a ^ w * E (w + 1) R

lemma ys_add_derivative (w : ℕ) (Q : List K[X]) :
    ys w Q + derivative Q.prod = ys (w + 1) Q := by
  induction Q generalizing w with
  | nil => simp [ys]
  | cons a R ih =>
    simp only [ys, List.prod_cons, derivative_mul, ← ih (w + 1)]
    push_cast; ring

lemma E_succ (w : ℕ) (Q : List K[X]) : E (w + 1) Q = E w Q * Q.prod := by
  induction Q generalizing w with
  | nil => simp [E]
  | cons a R ih => simp only [E, List.prod_cons, ih (w + 1)]; ring

lemma derivative_E (v : ℕ) (Q : List K[X]) :
    derivative (E (v + 1) Q) = E v Q * ys (v + 1) Q := by
  induction Q generalizing v with
  | nil => simp [E, ys]
  | cons a R ih =>
    show derivative (a ^ (v + 1) * E (v + 1 + 1) R) =
      a ^ v * E (v + 1) R * (((v + 1 : ℕ) : K[X]) * derivative a * R.prod + a * ys (v + 1 + 1) R)
    rw [derivative_mul, ih (v + 1), E_succ (v + 1) R, derivative_pow_succ]
    simp only [map_add, map_natCast, map_one]
    push_cast; ring

lemma ys_one_cons_sub (a : K[X]) (R : List K[X]) :
    ys 1 (a :: R) - derivative (a :: R).prod = a * ys 1 R := by
  have := ys_add_derivative 1 R
  simp only [ys, List.prod_cons, derivative_mul]
  rw [← this]; push_cast; ring

/-- The hypotheses on the factor list: monic, squarefree, pairwise coprime. -/
def Good (Q : List K[X]) : Prop :=
  (∀ q ∈ Q, q.Monic ∧ Squarefree q) ∧ Q.Pairwise IsCoprime

lemma isCoprime_prod_of_forall {x : K[X]} {R : List K[X]} (h : ∀ q ∈ R, IsCoprime x q) :
    IsCoprime x R.prod := by
  induction R with
  | nil => exact isCoprime_one_right
  | cons b R ih =>
    simp only [List.prod_cons]
    exact IsCoprime.mul_right (h b (by simp)) (ih fun q hq => h q (by simp [hq]))

variable [CharZero K]

lemma isCoprime_prod_ys {w : ℕ} (hw : w ≠ 0) {Q : List K[X]} (hQ : Good Q) :
    IsCoprime Q.prod (ys w Q) := by
  induction Q generalizing w with
  | nil => exact isCoprime_one_left
  | cons a R ih =>
    obtain ⟨hm, hp⟩ := hQ
    have hR : Good R := ⟨fun q hq => hm q (by simp [hq]), (List.pairwise_cons.mp hp).2⟩
    have haR : IsCoprime a R.prod :=
      isCoprime_prod_of_forall fun q hq => (List.pairwise_cons.mp hp).1 q hq
    have hsep : IsCoprime a (derivative a) :=
      ((PerfectField.separable_iff_squarefree).mpr (hm a (by simp)).2)
    have hwu : IsUnit (w : K[X]) := by
      rw [show (w : K[X]) = C (w : K) by simp]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hw))
    simp only [List.prod_cons, ys]
    refine IsCoprime.mul_left ?_ ?_
    · -- modulo `a`, `ys` is `w·a′·∏R`
      have : IsCoprime a ((w : K[X]) * (derivative a * R.prod)) :=
        (isCoprime_mul_unit_left_right hwu _ _).mpr (hsep.mul_right haR)
      convert this.add_mul_left_right (ys (w + 1) R) using 1; ring
    · -- modulo `∏R`, `ys` is `a·ys (w+1) R`
      have : IsCoprime R.prod (a * ys (w + 1) R) :=
        haR.symm.mul_right (ih (Nat.succ_ne_zero w) hR)
      convert this.add_mul_left_right ((w : K[X]) * derivative a) using 1; ring


/-! ## Existence of the factor list -/

omit [CharZero K] in
lemma squarefree_prod {Q : List K[X]} (hQ : Good Q) : Squarefree Q.prod := by
  induction Q with
  | nil => exact isUnit_one.squarefree
  | cons a R ih =>
    obtain ⟨hm, hp⟩ := hQ
    have hR : Good R := ⟨fun q hq => hm q (by simp [hq]), (List.pairwise_cons.mp hp).2⟩
    rw [List.prod_cons, squarefree_mul_iff]
    exact ⟨(isCoprime_prod_of_forall fun q hq => (List.pairwise_cons.mp hp).1 q hq).isRelPrime,
      (hm a (by simp)).2, ih hR⟩

omit [CharZero K] in
lemma monic_E {Q : List K[X]} (hQ : ∀ q ∈ Q, q.Monic) (w : ℕ) : (E w Q).Monic := by
  induction Q generalizing w with
  | nil => exact monic_one
  | cons a R ih =>
    exact ((hQ a (by simp)).pow w).mul (ih (fun q hq => hQ q (by simp [hq])) (w + 1))

omit [CharZero K] in
lemma natDegree_pos_of_not_isUnit {p : K[X]} (hp : p ≠ 0) (hu : ¬IsUnit p) : 0 < p.natDegree := by
  by_contra h
  rw [Nat.not_lt, Nat.le_zero] at h
  rw [eq_C_of_natDegree_eq_zero h] at hp hu
  exact hu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hp (by rw [h0, map_zero])))

omit [CharZero K] in
/-- Every nonzero polynomial is associated to `∏ Qᵢ^(i+1)` for a list `Q` of
monic, squarefree, pairwise coprime polynomials, with `length Q ≤ deg + 1`.
By strong induction on the degree: `S = rad(S) · T` and `rad(S) = b · ∏ Q_T`. -/
lemma exists_good [DecidableEq K] (S : K[X]) (hS : S ≠ 0) :
    ∃ Q, Good Q ∧ Associated (E 1 Q) S ∧ Q.length ≤ S.natDegree + 1 := by
  induction h : S.natDegree using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hu : IsUnit S
  · exact ⟨[], ⟨by simp, by simp⟩, (associated_one_iff_isUnit.mpr hu).symm, by simp⟩
  obtain ⟨T, hrT⟩ := (radical_dvd_self : radical S ∣ S)
  set r := radical S
  have hT : T ≠ 0 := by rintro rfl; exact hS (by rw [hrT, mul_zero])
  have hr0 : r ≠ 0 := radical_ne_zero
  obtain ⟨p, hp, hpS⟩ := WfDvdMonoid.exists_irreducible_factor hu hS
  have hpr : p ∣ r := (dvd_radical_iff hp.squarefree.isRadical hS).mpr hpS
  have hru : ¬IsUnit r := fun h => hp.not_isUnit (isUnit_of_dvd_unit hpr h)
  have hdeg : S.natDegree = r.natDegree + T.natDegree := by
    rw [hrT, natDegree_mul hr0 hT]
  have hrpos := natDegree_pos_of_not_isUnit hr0 hru
  obtain ⟨QT, hQT, hET, hlen⟩ := ih T.natDegree (by omega) T hT rfl
  have hPsq := squarefree_prod hQT
  have hPS : QT.prod ∣ S := by
    refine Dvd.dvd.trans ?_ (Dvd.intro_left r hrT.symm)
    refine Dvd.dvd.trans ?_ hET.dvd
    rw [show E 1 QT = E (0 + 1) QT from rfl, E_succ]
    exact Dvd.intro_left _ rfl
  obtain ⟨b', hb'⟩ := (dvd_radical_iff hPsq.isRadical hS).mpr hPS
  have hb'r : r = QT.prod * b' := hb'
  have hrsq : Squarefree r := squarefree_radical
  rw [hb'r] at hrsq
  obtain ⟨hrel, -, hb'sq⟩ := squarefree_mul_iff.mp hrsq
  have hcop : IsCoprime QT.prod b' := isRelPrime_iff_isCoprime.mp hrel
  have hb'0 : b' ≠ 0 := by rintro rfl; exact hr0 (by rw [hb'r, mul_zero])
  refine ⟨normalize b' :: QT, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨monic_normalize hb'0, (normalize_associated b').squarefree_iff.mpr hb'sq⟩
    · exact hQT.1 q hq
  · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hQT.2⟩
    rw [normalize_apply, isCoprime_mul_unit_right_left (Units.isUnit _)]
    exact (hcop.symm.of_isCoprime_of_dvd_right (List.dvd_prod hq))
  · have h1 : E 1 (normalize b' :: QT) = normalize b' * (E 1 QT * QT.prod) := by
      rw [← E_succ]; simp [E]
    rw [h1]
    have h2 : b' * (T * QT.prod) = S := by rw [hrT, hb'r]; ring
    exact h2 ▸ (normalize_associated b').mul_mul (hET.mul_right _)
  · simp only [List.length_cons]; omega

/-! ## Lists of ones -/

omit [CharZero K] in
lemma ys_of_ones {R : List K[X]} (h : ∀ q ∈ R, q = 1) (w : ℕ) : ys w R = 0 := by
  induction R generalizing w with
  | nil => rfl
  | cons a R ih =>
    rw [ys, h a (by simp), ih (fun q hq => h q (by simp [hq]))]
    simp

omit [CharZero K] in
lemma E_of_ones {R : List K[X]} (h : ∀ q ∈ R, q = 1) (w : ℕ) : E w R = 1 := by
  induction R generalizing w with
  | nil => rfl
  | cons a R ih => rw [E, h a (by simp), ih (fun q hq => h q (by simp [hq]))]; simp

omit [CharZero K] in
lemma prod_of_ones {R : List K[X]} (h : ∀ q ∈ R, q = 1) : R.prod = 1 :=
  List.prod_eq_one h

omit [CharZero K] in
lemma E_append (A T : List K[X]) (w : ℕ) : E w (A ++ T) = E w A * E (w + A.length) T := by
  induction A generalizing w with
  | nil => simp [E]
  | cons a A ih =>
    simp only [List.cons_append, E, ih, List.length_cons]
    rw [show w + 1 + A.length = w + (A.length + 1) by omega]; ring

omit [CharZero K] in
lemma ones_of_monic_prod_eq_one {R : List K[X]} (hm : ∀ q ∈ R, q.Monic) (h : R.prod = 1) :
    ∀ q ∈ R, q = 1 := by
  induction R with
  | nil => simp
  | cons a R ih =>
    rw [List.prod_cons] at h
    have ha : a = 1 := ((hm a (by simp)).isUnit_iff).mp (IsUnit.of_mul_eq_one _ h)
    rw [ha, one_mul] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha
    · exact ih (fun q hq => hm q (by simp [hq])) h q hq

omit [CharZero K] in
lemma monic_list_prod {R : List K[X]} (hm : ∀ q ∈ R, q.Monic) : R.prod.Monic := by
  induction R with
  | nil => exact monic_one
  | cons a R ih =>
    rw [List.prod_cons]
    exact (hm a (by simp)).mul (ih fun q hq => hm q (by simp [hq]))

lemma ys_ne_zero {R : List K[X]} (hR : Good R) (h : ¬∀ q ∈ R, q = 1) : ys 1 R ≠ 0 := by
  intro h0
  have hu := isCoprime_prod_ys one_ne_zero hR
  rw [h0, isCoprime_zero_right] at hu
  have hprod : R.prod = 1 := (monic_list_prod fun q hq => (hR.1 q hq).1).isUnit_iff.mp hu
  exact h (ones_of_monic_prod_eq_one (fun q hq => (hR.1 q hq).1) hprod)

/-! ## The gcd step -/

omit [CharZero K] in
lemma normalize_gcd_mul [DecidableEq K] {M b c : K[X]} (hM : M.Monic) (h : IsCoprime b c) :
    normalize (EuclideanDomain.gcd (M * b) (M * c)) = M := by
  obtain ⟨u, v, huv⟩ := h
  have hM' : M = u * (M * b) + v * (M * c) := by linear_combination (-M) * huv
  have hdvd : EuclideanDomain.gcd (M * b) (M * c) ∣ M := by
    conv_rhs => rw [hM']
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  rw [normalize_eq_normalize hdvd
    (EuclideanDomain.dvd_gcd (dvd_mul_right M b) (dvd_mul_right M c)), hM.normalize_eq_self]


/-! ## Trailing ones -/

/-- `Q'` is `Q` without a tail of ones, or `[1]` when `Q` is all ones. -/
def Trim (Q Q' : List K[X]) : Prop :=
  (∃ T, Q = Q' ++ T ∧ ∀ t ∈ T, t = 1) ∨ (Q' = [1] ∧ ∀ q ∈ Q, q = 1)

omit [CharZero K] in
lemma Trim.good {Q Q' : List K[X]} (h : Trim Q Q') (hQ : Good Q) : Good Q' ∧ E 1 Q' = E 1 Q := by
  rcases h with ⟨T, rfl, hT⟩ | ⟨rfl, h1⟩
  · refine ⟨⟨fun q hq => hQ.1 q (List.mem_append_left _ hq),
      (List.pairwise_append.mp hQ.2).1⟩, ?_⟩
    rw [E_append, E_of_ones hT, mul_one]
  · refine ⟨⟨fun q hq => ?_, List.pairwise_singleton _ _⟩, ?_⟩
    · rw [List.mem_singleton.mp hq]; exact ⟨monic_one, isUnit_one.squarefree⟩
    · rw [E_of_ones h1]; simp [E]

end Risch.Yun

namespace Risch.Poly

open CompPoly CPolynomial Polynomial Risch.Yun

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K] in
lemma toPoly_eq_zero_iff {p : Poly K} : CPolynomial.toPoly p = 0 ↔ p = 0 :=
  ⟨fun h => toPoly_injective (h.trans toPoly_zero.symm), fun h => h ▸ toPoly_zero⟩

/-- **Yun's loop**, run on `s = ∏Q` and `y = ys 1 Q` with enough fuel, returns
the factors `Q` (up to trailing ones) after `acc`. -/
lemma yunLoop_spec : ∀ (n : ℕ) (s y : Poly K) (acc : List (Poly K)) (Q : List K[X]),
    Good Q → Q.length ≤ n → CPolynomial.toPoly s = Q.prod →
    CPolynomial.toPoly y = ys 1 Q →
    ∃ Q', (yunLoop n s y acc).map CPolynomial.toPoly =
      acc.map CPolynomial.toPoly ++ Q' ∧ Trim Q Q'
  | 0, s, y, acc, Q, _, hlen, hs, _ => by
    obtain rfl : Q = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    refine ⟨[1], ?_, Or.inr ⟨rfl, by simp⟩⟩
    simp [yunLoop, hs]
  | n + 1, s, y, acc, Q, hQ, hlen, hs, hy => by
    have hz : CPolynomial.toPoly (y - derivative s) = ys 1 Q - derivative Q.prod := by
      rw [toPoly_sub, derivative_toPoly, hs, hy]
    cases Q with
    | nil =>
      have h0 : y - derivative s = 0 := by
        rw [← toPoly_eq_zero_iff, hz]; simp [ys]
      refine ⟨[1], ?_, Or.inr ⟨rfl, by simp⟩⟩
      simp [yunLoop, h0, hs]
    | cons a R =>
      rw [ys_one_cons_sub] at hz
      obtain ⟨hm, hp⟩ := hQ
      have hR : Good R := ⟨fun q hq => hm q (by simp [hq]), (List.pairwise_cons.mp hp).2⟩
      have ha : a.Monic := (hm a (by simp)).1
      by_cases h1 : ∀ q ∈ R, q = 1
      · have h0 : y - derivative s = 0 := by
          rw [← toPoly_eq_zero_iff, hz, ys_of_ones h1, MulZeroClass.mul_zero]
        refine ⟨[a], ?_, Or.inl ⟨R, rfl, h1⟩⟩
        simp [yunLoop, h0, hs, prod_of_ones h1]
      · have hne : y - derivative s ≠ 0 := by
          rw [Ne, ← toPoly_eq_zero_iff, hz]
          exact _root_.mul_ne_zero ha.ne_zero (ys_ne_zero hR h1)
        have hg : CPolynomial.toPoly (gcdU s (y - derivative s)) = a := by
          rw [CPolynomial.gcdU_eq, gcdMonic_toPoly_eq_normalize_gcd, hz, hs, List.prod_cons]
          exact normalize_gcd_mul ha (isCoprime_prod_ys one_ne_zero hR)
        obtain ⟨Q', hQ', hT⟩ := yunLoop_spec n (s / gcdU s (y - derivative s))
          ((y - derivative s) / gcdU s (y - derivative s))
          (acc ++ [gcdU s (y - derivative s)]) R hR
          (by simp at hlen; omega)
          (by rw [toPoly_div', hs, hg, List.prod_cons, mul_div_cancel_left₀ _ ha.ne_zero])
          (by rw [toPoly_div', hz, hg, mul_div_cancel_left₀ _ ha.ne_zero])
        refine ⟨a :: Q', ?_, ?_⟩
        · simp only [yunLoop, hne, ↓reduceIte]
          rw [hQ']; simp [hg]
        · rcases hT with ⟨T, rfl, hT⟩ | ⟨-, hR1⟩
          · exact Or.inl ⟨T, rfl, hT⟩
          · exact absurd hR1 h1

omit [DecidableEq K] [CharZero K] in
lemma prod_mapIdx_toPoly (l : List (Poly K)) (k : ℕ) :
    (l.mapIdx fun i a => CPolynomial.toPoly a ^ (i + k + 1)).prod =
      E (k + 1) (l.map CPolynomial.toPoly) := by
  induction l generalizing k with
  | nil => simp [E]
  | cons a l ih =>
    simp only [List.mapIdx_cons, List.prod_cons, List.map_cons, E]
    have := ih (k + 1)
    simp only [show ∀ i, i + (k + 1) + 1 = i + 1 + k + 1 from fun i => by omega] at this
    rw [this, show 0 + k + 1 = k + 1 by omega]

/-- **Completeness of Yun's algorithm** (Bronstein SI-I Lemmas 1.7.1–1.7.2,
pp.28–31; algorithm p.32): over a field of characteristic 0, Yun's output
passes the validation in `squarefreeFactor` for every `A ≠ 0`. -/
theorem squarefreeFactor_eq_some {A : Poly K} (hA : A ≠ 0) :
    squarefreeFactor A = some (yun A) := by
  suffices hv : IsSquarefreeFactorization A (yun A) by
    simp [squarefreeFactor, hA, hv]
  -- the monic `S = A / lc(A)` and its factor list `Q`
  have hA' : CPolynomial.toPoly A ≠ 0 := toPoly_ne_zero hA
  have hlc : A.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.mpr hA'
  set S := CPolynomial.C A.leadingCoeff⁻¹ * A with hSdef
  have hSp : CPolynomial.toPoly S = Polynomial.C A.leadingCoeff⁻¹ * CPolynomial.toPoly A := by
    rw [hSdef, toPoly_mul, C_toPoly]
  have hSm : (CPolynomial.toPoly S).Monic := by
    rw [hSp]; exact monic_C_mul_of_mul_leadingCoeff_eq_one
      (by rw [← leadingCoeff_toPoly]; exact inv_mul_cancel₀ hlc)
  obtain ⟨Q, hQ, hEQ, hlen⟩ := exists_good _ hSm.ne_zero
  have hE : E 1 Q = CPolynomial.toPoly S :=
    eq_of_monic_of_associated (monic_E (fun q hq => (hQ.1 q hq).1) 1) hSm hEQ
  have hE0 : (E 0 Q).Monic := monic_E (fun q hq => (hQ.1 q hq).1) 0
  have hS1 : CPolynomial.toPoly S = E 0 Q * Q.prod := by rw [← hE, ← E_succ]
  have hS2 : CPolynomial.toPoly (derivative S) = E 0 Q * ys 1 Q := by
    rw [derivative_toPoly, ← hE, derivative_E]
  have hg : CPolynomial.toPoly (gcdU S (derivative S)) = E 0 Q := by
    rw [CPolynomial.gcdU_eq, gcdMonic_toPoly_eq_normalize_gcd, hS1, hS2]
    exact normalize_gcd_mul hE0 (isCoprime_prod_ys one_ne_zero hQ)
  obtain ⟨Q', hQ', hT⟩ := yunLoop_spec (S.natDegree + 1) (S / gcdU S (derivative S))
    (derivative S / gcdU S (derivative S)) [] Q hQ
    (by rw [natDegree_toPoly]; exact hlen)
    (by rw [toPoly_div', hS1, hg, mul_div_cancel_left₀ _ hE0.ne_zero])
    (by rw [toPoly_div', hS2, hg, mul_div_cancel_left₀ _ hE0.ne_zero])
  have hyun : (yun A).map CPolynomial.toPoly = Q' := by
    rw [List.map_nil, List.nil_append] at hQ'; exact hQ'
  obtain ⟨hQ'g, hEQ'⟩ := hT.good hQ
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · -- the product
    apply toPoly_injective
    have h := prod_mapIdx_toPoly (yun A) 0
    rw [hyun, hEQ', hE] at h
    simp only [add_zero] at h
    rw [toPoly_expand, h, hSp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
  · -- each factor is squarefree
    have hmem : CPolynomial.toPoly a ∈ Q' := hyun ▸ List.mem_map_of_mem ha
    have := (PerfectField.separable_iff_squarefree).mpr (hQ'g.1 _ hmem).2
    apply gcdMonic_eq_one_of_isCoprime
    rw [derivative_toPoly]; exact this
  · -- pairwise coprime
    have := hQ'g.2
    rw [← hyun, List.pairwise_map] at this
    exact this.imp gcdMonic_eq_one_of_isCoprime

end Risch.Poly
