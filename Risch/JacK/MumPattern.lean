import Risch.JacK.MumF8
import Risch.JacK.MumZero

/-!
# ADR 0027 K6 (F8, over `k`): from the reduced function's orders to the pattern

If `R₁ + R₂·y` has finite orders `Dm + E` and `F + G·y` has finite orders `div n + Dm` (F6's
function), then `ρ := (R₁ + R₂·y)·n·(F − G·y)/N(F, G)` is a function `A + B·y` (F3′) with finite
orders `E`; with `#E ≤ g`, F3 + F4 (`pattern_of_card_le`) make `E` symmetric and even at the
Weierstrass points.
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type} [Field k]

lemma nrm_ne_zero {P A B : k[X]} (hP : Odd P.natDegree) (h : A ≠ 0 ∨ B ≠ 0) : nrm P A B ≠ 0 := by
  intro h0
  have hP0 : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hP; exact (Nat.not_odd_zero hP)
  rw [nrm, sub_eq_zero] at h0
  by_cases hB : B = 0
  · rw [hB, zero_pow two_ne_zero, zero_mul] at h0
    exact (h.resolve_right (fun h => h hB)) (pow_eq_zero_iff two_ne_zero |>.1 h0)
  · have := congrArg natDegree h0
    rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hB) hP0, natDegree_pow] at this
    obtain ⟨j, hj⟩ := hP; omega

lemma ordAt_zero_zero (P : k[X]) (a b : k) : ordAt P 0 0 a b = ⊤ := by
  unfold ordAt
  split_ifs <;> simp [nrm, sh]

lemma ordAt_neg_B (h2 : (2 : k) ≠ 0) (P A B : k[X]) {a b : k} (hab : b ^ 2 = P.eval a) :
    ordAt P A (-B) a b = ordAt P A B a (-b) := by
  by_cases hb : b = 0
  · subst hb; simp [ordAt, nrm]
  · simp only [ordAt, hb, neg_eq_zero, ↓reduceIte, br_neg h2 P hb hab]
    congr 1
    simp only [sh, neg_comp, Polynomial.coe_neg]; ring

lemma ordAt_nrm (h2 : (2 : k) ≠ 0) (P A B : k[X]) {a b : k} (hab : b ^ 2 = P.eval a) :
    ordAt P (nrm P A B) 0 a b = ordAt P A B a b + ordAt P A (-B) a b := by
  rw [← ordAt_mul h2 P A B A (-B) a b (fun _ => hab)]
  congr 1 <;> simp only [nrm, mulA, mulB] <;> ring

/-- **F3′ + F3 + F4 over `k`.** If `ord(R) + ord(n) = ord(F) + E` at every finite point (so
`R·n/F` has finite orders `E`) and `#E ≤ g`, then `E` is symmetric and even at the Weierstrass
points. -/
theorem pattern_of_rel [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {g : ℕ} {P : k[X]}
    (hPdeg : P.natDegree = 2 * g + 1) (hsq : Squarefree P) {R₁ R₂ F G n : k[X]}
    (hFG : F ≠ 0 ∨ G ≠ 0) {E : Multiset (k × k)} (hE : ∀ s ∈ E, s.2 ^ 2 = P.eval s.1)
    (hcard : E.card ≤ g)
    (hRF : ∀ a b : k, b ^ 2 = P.eval a →
      ordAt P R₁ R₂ a b + ordAt P n 0 a b = ordAt P F G a b + (E.count (a, b) : ℕ∞)) :
    (∀ a b : k, b ^ 2 = P.eval a → E.count (a, b) = E.count (a, -b)) ∧
      (∀ a : k, P.eval a = 0 → Even (E.count (a, 0))) := by
  have hodd : Odd P.natDegree := by rw [hPdeg]; exact odd_two_mul_add_one g
  set M := nrm P F G
  have hM : M ≠ 0 := nrm_ne_zero hodd hFG
  -- `Ψ := (R₁ + R₂·y)·n·(F − G·y)`
  set S₁ := mulA P R₁ R₂ n 0
  set S₂ := mulB R₁ R₂ n 0
  set Ψ₁ := mulA P S₁ S₂ F (-G)
  set Ψ₂ := mulB S₁ S₂ F (-G)
  have hΨ : ∀ a b : k, b ^ 2 = P.eval a →
      ordAt P Ψ₁ Ψ₂ a b = ordAt P M 0 a b + (E.count (a, b) : ℕ∞) := by
    intro a b hab
    rw [ordAt_mul h2 P S₁ S₂ F (-G) a b (fun _ => hab), ordAt_mul h2 P R₁ R₂ n 0 a b (fun _ => hab),
      ordAt_nrm h2 P F G hab, hRF a b hab]
    ring
  have hdvd := dvd_of_ordAt_le h2 hsq hM fun a b hab => by
    rw [hΨ a b hab]; exact le_self_add
  obtain ⟨⟨ρ₁, hρ₁⟩, ⟨ρ₂, hρ₂⟩⟩ := hdvd
  have hρ : ∀ a b : k, b ^ 2 = P.eval a → ordAt P ρ₁ ρ₂ a b = (E.count (a, b) : ℕ∞) := by
    intro a b hab
    have e := hΨ a b hab
    have e2 : ordAt P Ψ₁ Ψ₂ a b = ordAt P M 0 a b + ordAt P ρ₁ ρ₂ a b := by
      rw [← ordAt_mul h2 P M 0 ρ₁ ρ₂ a b (fun _ => hab)]
      congr 1
      · rw [hρ₁]; simp [mulA]
      · rw [hρ₂]; simp [mulB]
    rw [e2] at e
    exact WithTop.add_left_cancel (ordAt_x_ne_top hM) e
  have hρ0 : ρ₁ ≠ 0 ∨ ρ₂ ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (P.eval 0) two_pos
    have := hρ 0 b hb
    rw [h0.1, h0.2, ordAt_zero_zero] at this
    exact ENat.coe_ne_top _ this.symm
  obtain ⟨-, hsym, hev⟩ := pattern_of_card_le h2 hPdeg (nrm_ne_zero hodd hρ0) hE hρ hcard
  exact ⟨hsym, hev⟩

/-- **F8 over `k`.** -/
theorem pattern_of_spec [IsAlgClosed k] [DecidableEq k] (h2 : (2 : k) ≠ 0) {g : ℕ} {P : k[X]}
    (hPdeg : P.natDegree = 2 * g + 1) (hsq : Squarefree P) {R₁ R₂ F G n : k[X]} (hn : n ≠ 0)
    {Dm E : Multiset (k × k)} (hE : ∀ s ∈ E, s.2 ^ 2 = P.eval s.1) (hcard : E.card ≤ g)
    (hR : ∀ a b : k, b ^ 2 = P.eval a →
      ordAt P R₁ R₂ a b = ((Dm.count (a, b) + E.count (a, b) : ℕ) : ℕ∞))
    (hF : ∀ a b : k, b ^ 2 = P.eval a →
      ordAt P F G a b = ordAt P n 0 a b + (Dm.count (a, b) : ℕ∞)) :
    (∀ a b : k, b ^ 2 = P.eval a → E.count (a, b) = E.count (a, -b)) ∧
      (∀ a : k, P.eval a = 0 → Even (E.count (a, 0))) := by
  have hFG : F ≠ 0 ∨ G ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (P.eval 0) two_pos
    have := hF 0 b hb
    rw [h0.1, h0.2, ordAt_zero_zero] at this
    exact (WithTop.add_ne_top.2 ⟨ordAt_x_ne_top hn, ENat.coe_ne_top _⟩) this.symm
  refine pattern_of_rel (R₁ := R₁) (R₂ := R₂) (n := n) h2 hPdeg hsq hFG hE hcard fun a b hab => ?_
  rw [hR a b hab, hF a b hab]
  push_cast
  ring

end Risch.JacK.Mum
