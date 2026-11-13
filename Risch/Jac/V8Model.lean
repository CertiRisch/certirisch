import Risch.Jac.DivFacts
import Risch.Jac.Disc.Integral
import Risch.Jac.RatCantor

/-!
# V8's integral models (ADR 0023 J5h)

From the checker's reductions (`redQF`, `redCoeffs`, `evalList`) to polynomials over `ℤ_p`:
* `polyOfList`: the polynomial of a coefficient list; `evalList` is its evaluation;
* `redCoeffs_spec`: `redCoeffs` reads `redQF` coefficient by coefficient;
* `exists_sqrt_d`: `√d ∈ ℤ_p` lifting `s` (Hensel; `p ∤ 2d`, `s² ≡ d`), and the embedding
  `ℚ(√d) → ℚ_p`, compatible with `redQF`;
* `model_poly`: a polynomial over `ℚ_p` whose coefficients reduce as a list says is the image of
  one over `ℤ_p` with that reduction.
-/

open Polynomial

namespace Risch.Jac

open Risch Risch.Tor Risch.Jac.Padic

section Lists

variable {k : Type} [CommRing k]

/-- The polynomial of a coefficient list (lowest degree first). -/
noncomputable def polyOfList (l : List k) : k[X] := l.foldr (fun c acc => C c + X * acc) 0

lemma evalList_eq (l : List k) (a : k) : evalList l a = (polyOfList l).eval a := by
  induction l with
  | nil => simp [evalList, polyOfList]
  | cons c l ih =>
    simp only [evalList, polyOfList, List.foldr_cons] at ih ⊢
    rw [eval_add, eval_mul, eval_C, eval_X, ih]

lemma coeff_polyOfList [Nontrivial k] (l : List k) (i : ℕ) : (polyOfList l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [polyOfList]
  | cons c l ih =>
    simp only [polyOfList, List.foldr_cons] at ih ⊢
    rcases i with _ | i
    · simp
    · rw [coeff_add, coeff_C, ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero i)), zero_add,
        coeff_X_mul, ih]; rfl

end Lists

section MapM

lemma mapM_some {α : Type*} [Zero α] : ∀ (L : List (Option α)) (l : List α), L.mapM id = some l →
    l.length = L.length ∧ ∀ i (hi : i < L.length), L[i] = some (l.getD i 0)
  | [], l, h => by
    simp only [List.mapM_nil] at h
    cases h; simp
  | a :: L, l, h => by
    rw [List.mapM_cons] at h
    cases a with
    | none => simp at h
    | some b =>
      cases hL : L.mapM id with
      | none => simp [hL] at h
      | some bs =>
        simp only [id, hL] at h
        cases h
        obtain ⟨h1, h2⟩ := mapM_some L bs hL
        refine ⟨by simp [h1], fun i hi => ?_⟩
        rcases i with _ | i
        · simp
        · simp only [List.getElem_cons_succ, List.getD_cons_succ]
          exact h2 i (by simpa using hi)

end MapM


section Red

variable {d : ℚ} [Fact (¬ IsSquare d)]

omit [Fact (¬ IsSquare d)] in
lemma redCoeffs_spec {p s : ℕ} {f : Poly (QF d)} {l : List (ZMod p)} (h : redCoeffs p s f = some l) :
    l.length = f.natDegree + 1 ∧ ∀ i ≤ f.natDegree, redQF p s (f.coeff i) = some (l.getD i 0) := by
  obtain ⟨h1, h2⟩ := mapM_some _ l h
  simp only [List.length_map, List.length_range] at h1 h2
  refine ⟨h1, fun i hi => ?_⟩
  have := h2 i (by omega)
  simpa using this

end Red

section Embed

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

omit hp in
lemma pInt_iff (q : ℚ) : pInt p q = true ↔ ¬ p ∣ q.den := by
  simp [pInt, Nat.dvd_iff_mod_eq_zero]

lemma exists_ratInt' {q : ℚ} (hq : pInt p q = true) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = q ∧ red z = modP p q :=
  exists_ratInt ((pInt_iff q).1 hq)

lemma modP_zero : modP p 0 = 0 := by simp [modP]

/-- **`√d ∈ ℤ_p`** lifting `s` (Hensel). -/
lemma exists_sqrt_d (hp2 : p ≠ 2) {d : ℚ} (hdi : pInt p d = true) (hd0 : modP p d ≠ 0) {s : ℕ}
    (hs : (s : ZMod p) ^ 2 = modP p d) : ∃ ρ : ℤ_[p], (ρ : ℚ_[p]) ^ 2 = d ∧ red ρ = s := by
  obtain ⟨dz, hdz, hrd⟩ := exists_ratInt' hdi
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  have hs0 : (s : ZMod p) ≠ 0 := by intro h0; apply hd0; rw [← hs, h0]; ring
  have hev : ((X ^ 2 - C dz : ℤ_[p][X]).map red).eval (s : ZMod p) = 0 := by simp [hrd, hs]
  have hder : (derivative ((X ^ 2 - C dz : ℤ_[p][X]).map red)).eval (s : ZMod p) ≠ 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, derivative_sub,
      derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero (by exact_mod_cast h2) (by simpa using hs0)
  obtain ⟨ρ, hρ, hρs⟩ := lift_root hev hder
  refine ⟨ρ, ?_, hρs⟩
  rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hρ
  rw [← hdz, ← hρ]; simp

/-- The embedding `ℚ(√d) → ℚ_p`, `√d ↦ ρ`. -/
noncomputable def embQF {d : ℚ} (ρ : ℤ_[p]) (hρ : (ρ : ℚ_[p]) ^ 2 = d) : QF d →+* ℚ_[p] :=
  (QuadraticAlgebra.lift ⟨(ρ : ℚ_[p]), by rw [← sq, hρ, zero_smul, add_zero, Algebra.smul_def,
    mul_one, eq_ratCast]⟩).toRingHom

lemma embQF_apply {d : ℚ} (ρ : ℤ_[p]) (hρ : (ρ : ℚ_[p]) ^ 2 = d) (z : QF d) :
    embQF ρ hρ z = (z.re : ℚ_[p]) + (z.im : ℚ_[p]) * ρ := by
  simp [embQF, Algebra.smul_def, eq_ratCast]

lemma redQF_embQF {d : ℚ} {ρ : ℤ_[p]} (hρ : (ρ : ℚ_[p]) ^ 2 = d) {s : ℕ} (hρs : red ρ = s)
    {z : QF d} {r : ZMod p} (h : redQF p s z = some r) :
    ∃ w : ℤ_[p], (w : ℚ_[p]) = embQF ρ hρ z ∧ red w = r := by
  simp only [redQF, Bool.and_eq_true] at h
  split_ifs at h with hi
  cases h
  obtain ⟨wr, hwr, hrr⟩ := exists_ratInt' hi.1
  obtain ⟨wi, hwi, hri⟩ := exists_ratInt' hi.2
  refine ⟨wr + wi * ρ, ?_, ?_⟩
  · rw [embQF_apply]; push_cast; rw [hwr, hwi]
  · rw [map_add, map_mul, hrr, hri, hρs]

lemma redQF_rat {d : ℚ} {s : ℕ} {z : QF d} (hz : z.im = 0) {r : ZMod p}
    (h : redQF p s z = some r) : ∃ w : ℤ_[p], (w : ℚ_[p]) = (z.re : ℚ_[p]) ∧ red w = r := by
  simp only [redQF, Bool.and_eq_true] at h
  split_ifs at h with hi
  cases h
  obtain ⟨wr, hwr, hrr⟩ := exists_ratInt' hi.1
  refine ⟨wr, hwr, ?_⟩
  rw [hrr, hz, modP_zero, zero_mul, add_zero]

/-- **The `ℤ_p`-model** of a polynomial over `ℚ_p` whose coefficients reduce as `l` says. -/
lemma model_poly (P : ℚ_[p][X]) (l : List (ZMod p))
    (h : ∀ i, ∃ w : ℤ_[p], (w : ℚ_[p]) = P.coeff i ∧ red w = l.getD i 0) :
    ∃ Pz : ℤ_[p][X], Pz.map PadicInt.Coe.ringHom = P ∧ Pz.map red = polyOfList l := by
  choose w hw hwr using h
  obtain ⟨Pz, hPz⟩ := exists_lift_poly (P := P) fun i => by
    rw [← hw i]; exact PadicInt.norm_le_one _
  refine ⟨Pz, hPz, Polynomial.ext fun i => ?_⟩
  have : Pz.coeff i = w i := coe_injective (by
    have := congrArg (fun Q => Q.coeff i) hPz
    simp only [coeff_map] at this
    rw [this]; exact (hw i).symm)
  rw [coeff_map, this, hwr, coeff_polyOfList]

end Embed


section Data

open CompPoly

variable {p : ℕ} [hp : Fact p.Prime] {d : ℚ} [Fact (¬ IsSquare d)]
variable {𝕂 : Type} [Field 𝕂] [IsAlgClosed 𝕂] [CharZero 𝕂] [Algebra ℚ_[p] 𝕂]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "tp" => CompPoly.CPolynomial.toPoly

/-- A polynomial over `ℚ(√d)` read in `ℚ_p` (through `emb`) and in `𝕂` (through `σ′`), with its
checked reduction. -/
def Good (s : ℕ) (σ' : QF d →+* 𝕂) (emb : Poly (QF d) → ℚ_[p][X]) (X : Poly (QF d)) : Prop :=
  (tp X).map σ' = (emb X).map (algebraMap ℚ_[p] 𝕂) ∧
  ∀ l, redCoeffs p s X = some l →
    ∀ i, ∃ w : ℤ_[p], (w : ℚ_[p]) = (emb X).coeff i ∧ red w = l.getD i 0

omit hp in
/-- The rational polynomial of a rational `X`. -/
noncomputable def ratPoly (X : Poly (QF d)) : ℚ[X] :=
  Classical.epsilon fun p₀ : ℚ[X] => tp X = p₀.map (algebraMap ℚ (QF d))

omit hp in
lemma ratPoly_spec {X : Poly (QF d)} (h : IsRatP X) :
    tp X = (ratPoly X).map (algebraMap ℚ (QF d)) :=
  Classical.epsilon_spec (p := fun p₀ : ℚ[X] => tp X = p₀.map (algebraMap ℚ (QF d))) h

lemma getD_eq_zero_of_len {l : List (ZMod p)} {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_default _ _ h]

/-- **The embedding data** for both cases of `checkJacPrime`: rational residue data (`rat`), or
`p ∤ d` with `s² ≡ d`. -/
lemma embedding_data (hp2 : p ≠ 2) (rat : Bool) {s : ℕ}
    (hcase : rat = true ∨ (pInt p d = true ∧ modP p d ≠ 0 ∧ (s : ZMod p) ^ 2 = modP p d)) :
    ∃ (σ' : QF d →+* 𝕂) (emb : Poly (QF d) → ℚ_[p][X]),
      ∀ X : Poly (QF d), (rat = true → IsRatP X) → Good s σ' emb X := by
  classical
  by_cases hr : rat = true
  · -- rational: any `σ′`, `emb` through `ℚ`
    obtain ⟨r, hr2⟩ := IsAlgClosed.exists_pow_nat_eq ((d : ℚ) : 𝕂) two_pos
    let σ' : QF d →+* 𝕂 := (QuadraticAlgebra.lift ⟨r, by rw [← sq, hr2, zero_smul, add_zero,
      Algebra.smul_def, mul_one, eq_ratCast]⟩).toRingHom
    refine ⟨σ', fun X => (ratPoly X).map (Rat.castHom ℚ_[p]), fun X hX => ?_⟩
    have hspec := ratPoly_spec (hX hr)
    set X₀ := ratPoly X
    refine ⟨?_, fun l hl i => ?_⟩
    · rw [hspec, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    · obtain ⟨hlen, hcoef⟩ := redCoeffs_spec hl
      have hc : X.coeff i = algebraMap ℚ (QF d) (X₀.coeff i) := by
        rw [CPolynomial.coeff_toPoly, hspec, Polynomial.coeff_map]
      by_cases hi : i ≤ X.natDegree
      · obtain ⟨w, hw, hwr⟩ := redQF_rat (by rw [hc]; rfl) (hcoef i hi)
        refine ⟨w, ?_, hwr⟩
        rw [hw, hc, Polynomial.coeff_map]; rfl
      · have h0 : X₀.coeff i = 0 := by
          have : X.coeff i = 0 := by
            rw [CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (by
              rw [← CPolynomial.natDegree_toPoly]; omega)]
          rw [hc] at this
          exact (algebraMap ℚ (QF d)).injective (this.trans (map_zero _).symm)
        refine ⟨0, by rw [Polynomial.coeff_map, h0]; simp, ?_⟩
        rw [map_zero, getD_eq_zero_of_len (by omega)]
  · -- irrational: `√d ∈ ℤ_p`
    obtain ⟨hdi, hd0, hs⟩ := hcase.resolve_left hr
    obtain ⟨ρ, hρ, hρs⟩ := exists_sqrt_d hp2 hdi hd0 hs
    refine ⟨(algebraMap ℚ_[p] 𝕂).comp (embQF ρ hρ), fun X => (tp X).map (embQF ρ hρ),
      fun X _ => ⟨by rw [Polynomial.map_map], fun l hl i => ?_⟩⟩
    obtain ⟨hlen, hcoef⟩ := redCoeffs_spec hl
    by_cases hi : i ≤ X.natDegree
    · obtain ⟨w, hw, hwr⟩ := redQF_embQF hρ hρs (hcoef i hi)
      exact ⟨w, by rw [hw, Polynomial.coeff_map, ← CPolynomial.coeff_toPoly], hwr⟩
    · refine ⟨0, ?_, ?_⟩
      · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [← CPolynomial.natDegree_toPoly]; omega)]; simp
      · rw [map_zero, getD_eq_zero_of_len (by omega)]

end Data

end Risch.Jac
