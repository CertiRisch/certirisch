import Risch.Rational.RatFn

/-!
# Squarefree factorization

A *squarefree factorization* of `A ≠ 0` over a field is
`A = c · A₁ · A₂² ⋯ Aₘᵐ` with `c` a constant, each `Aᵢ` squarefree and the
`Aᵢ` pairwise coprime. This is Bronstein's Def. 1.7.2 (*Symbolic Integration
I*, 2nd ed., p.28) with the constant split off; Bronstein folds it into `A₁`.

* `Poly.yun` is Yun's algorithm (Bronstein §1.7, p.32). It is an untrusted
  producer: nothing is proved about it directly.
* `Poly.squarefreeFactor` runs `yun` and validates the result with executable
  checks (product, squarefree, pairwise coprime). It returns `none` if
  validation fails.
* `Poly.squarefreeFactor_spec` (soundness): every returned factorization is a
  squarefree factorization of `A`.

Completeness — `squarefreeFactor A = some (yun A)` for `A ≠ 0` in
characteristic 0, i.e. the correctness of Yun's algorithm (Bronstein
Lemmas 1.7.1–1.7.2, pp.28–30) — is `Poly.squarefreeFactor_eq_some` in
`Risch/Rational/YunComplete.lean`.
-/

namespace Risch.Poly

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Yun's loop (Bronstein p.32): while `Z = Y − S*′ ≠ 0`, set `Aₖ = gcd(S*, Z)`,
`S* ← S*/Aₖ`, `Y ← Z/Aₖ`; finally `Aₖ = S*`. `fuel` bounds the iterations. -/
def yunLoop : ℕ → Poly K → Poly K → List (Poly K) → List (Poly K)
  | 0, s, _, acc => acc ++ [s]
  | n + 1, s, y, acc =>
    let z := y - derivative s
    if z = 0 then acc ++ [s]
    else
      let a := gcdMonic s z
      yunLoop n (s / a) (z / a) (acc ++ [a])

/-- Yun's squarefree factorization (Bronstein §1.7, p.32), over a field: the
monic `[A₁, …, Aₘ]` with `A / lc(A) = A₁ · A₂² ⋯ Aₘᵐ`. Untrusted; see
`squarefreeFactor`. -/
def yun (A : Poly K) : List (Poly K) :=
  let S := C A.leadingCoeff⁻¹ * A
  let S' := derivative S
  let Sm := gcdMonic S S'
  yunLoop (S.natDegree + 1) (S / Sm) (S' / Sm) []

/-- `c · A₁ · A₂² ⋯ Aₘᵐ` for `l = [A₁, …, Aₘ]`. -/
def expand (c : K) (l : List (Poly K)) : Poly K :=
  C c * (l.mapIdx fun i a => a ^ (i + 1)).prod

/-- The executable validity check for a squarefree factorization of `A`.
It runs in compiled code, not in the kernel, so it may compute gcds. -/
def IsSquarefreeFactorization (A : Poly K) (l : List (Poly K)) : Prop :=
  expand A.leadingCoeff l = A ∧
    (∀ a ∈ l, gcdMonic a (derivative a) = 1) ∧
    l.Pairwise fun a b => gcdMonic a b = 1

instance (A : Poly K) (l : List (Poly K)) : Decidable (IsSquarefreeFactorization A l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Validated squarefree factorization: Yun's output if it passes the checks,
`none` otherwise (and for `A = 0`). -/
def squarefreeFactor (A : Poly K) : Option (List (Poly K)) :=
  if A = 0 then none
  else
    let l := yun A
    if IsSquarefreeFactorization A l then some l else none

/-! ## Soundness -/

lemma isCoprime_of_gcdMonic_eq_one {p q : Poly K} (h : gcdMonic p q = 1) :
    IsCoprime (p : Polynomial K) (q : Polynomial K) := by
  have := congrArg CPolynomial.toPoly h
  rw [gcdMonic_toPoly_eq_normalize_gcd, toPoly_one, normalize_eq_one] at this
  exact EuclideanDomain.gcd_isUnit_iff.mp this

lemma toPoly_list_prod (l : List (Poly K)) :
    CPolynomial.toPoly l.prod = (l.map CPolynomial.toPoly).prod := by
  induction l with
  | nil => simp [toPoly_one]
  | cons a l ih => simp [toPoly_mul, ih]

lemma toPoly_prod_mapIdx_pow (l : List (Poly K)) (k : ℕ) :
    CPolynomial.toPoly (l.mapIdx fun i a => a ^ (i + k + 1)).prod =
      (l.mapIdx fun i a => CPolynomial.toPoly a ^ (i + k + 1)).prod := by
  induction l generalizing k with
  | nil => simp [toPoly_one]
  | cons a l ih =>
    simp only [List.mapIdx_cons, List.prod_cons, toPoly_mul, toPoly_pow]
    have := ih (k + 1)
    simp only [show ∀ i, i + (k + 1) + 1 = i + 1 + k + 1 from fun i => by omega] at this
    rw [this]

lemma toPoly_expand (c : K) (l : List (Poly K)) :
    CPolynomial.toPoly (expand c l) =
      Polynomial.C c * (l.mapIdx fun i a => CPolynomial.toPoly a ^ (i + 1)).prod := by
  rw [expand, toPoly_mul, C_toPoly]
  congr 1
  simpa using toPoly_prod_mapIdx_pow l 0

/-- **Soundness.** A returned factorization is a squarefree factorization
(Bronstein Def. 1.7.2): `A = lc(A) · ∏ Aᵢ^(i+1)` (0-indexed), every `Aᵢ`
squarefree, the `Aᵢ` pairwise coprime. -/
theorem squarefreeFactor_spec {A : Poly K} {l : List (Poly K)}
    (h : squarefreeFactor A = some l) :
    CPolynomial.toPoly A = Polynomial.C (CPolynomial.toPoly A).leadingCoeff *
        (l.mapIdx fun i a => CPolynomial.toPoly a ^ (i + 1)).prod ∧
      (∀ a ∈ l, Squarefree (CPolynomial.toPoly a)) ∧
      l.Pairwise fun a b => IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b) := by
  unfold squarefreeFactor at h
  by_cases hA : A = 0
  · simp [hA] at h
  simp only [hA, ↓reduceIte] at h
  split_ifs at h with hv
  cases h
  obtain ⟨hprod, hsq, hcop⟩ := hv
  refine ⟨?_, fun a ha => ?_, hcop.imp isCoprime_of_gcdMonic_eq_one⟩
  · rw [← leadingCoeff_toPoly, ← toPoly_expand, hprod]
  · have := isCoprime_of_gcdMonic_eq_one (hsq a ha)
    rw [derivative_toPoly] at this
    exact ((Polynomial.separable_def _).mpr this).squarefree

/-- A Bézout certificate `u·D + v·D′ = 1` proves `D` squarefree. Checking the
certificate needs only multiplication (ADR 0003 §6). -/
lemma squarefree_of_bezout {D u v : Poly K} (h : u * D + v * derivative D = 1) :
    Squarefree (CPolynomial.toPoly D) := by
  have := congrArg CPolynomial.toPoly h
  rw [toPoly_add, toPoly_mul, toPoly_mul, derivative_toPoly, toPoly_one] at this
  exact ((Polynomial.separable_def _).mpr ⟨_, _, this⟩).squarefree

end Risch.Poly
