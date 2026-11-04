import Risch.Exp.AnsOk
import Risch.Rde.Basic

/-! # P11a: the CancelExp stage (p.213): `cancelExpStage_spec`, `cancelExpStage_ne_reject`

Statements as in draft v5 (Appendix J), signed off with the stage definitions. -/

namespace Risch.Exp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Polynomial Risch Risch.Rde
open scoped Differential

section Model

open Classical

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η



set_option linter.unusedSectionVars false

/-! ### Helpers (group A) -/

theorem ne_zero_of_not_isExp {η₀ b : k} (hb : ¬ IsExpLogDerivElt η₀ b) {w : k} (hw : w ≠ 0)
    (d : ℕ) : w′ + (b + (d : k) * η₀) * w ≠ 0 := by
  intro h
  apply hb
  refine ⟨-(d : ℤ), w⁻¹, inv_ne_zero hw, ?_⟩
  have h1 : (w⁻¹ * w)′ = 0 := by
    rw [inv_mul_cancel₀ hw]; exact Derivation.map_one_eq_zero _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hz : (w⁻¹)′ = (b + (d : k) * η₀) * w⁻¹ := by
    have hw' : w′ = -((b + (d : k) * η₀) * w) := by linear_combination h
    rw [hw'] at h1
    have : w * (w⁻¹)′ = w * ((b + (d : k) * η₀) * w⁻¹) := by
      rw [mul_comm w (w⁻¹)′]
      field_simp at h1 ⊢
      linear_combination h1
    exact mul_left_cancel₀ hw this
  rw [hz]
  push_cast
  field_simp
  ring

theorem coeff_D_add (η₀ b : k) (q : k[X]) (i : ℕ) :
    ((𝒟 (C η₀ * X)) q + C b * q).coeff i = (q.coeff i)′ + (b + (i : k) * η₀) * q.coeff i := by
  rw [coeff_add, Risch.coeff_implicitDeriv_C_mul_X, coeff_C_mul]; ring

theorem deg_eq_of_not_isExp {η₀ b : k} (hb : ¬ IsExpLogDerivElt η₀ b) {r c : k[X]} (hr : r ≠ 0)
    (h : (𝒟 (C η₀ * X)) r + C b * r = c) :
    c.natDegree = r.natDegree ∧
      c.leadingCoeff = r.leadingCoeff′ + (b + (r.natDegree : k) * η₀) * r.leadingCoeff := by
  have hd : c.coeff r.natDegree =
      r.leadingCoeff′ + (b + (r.natDegree : k) * η₀) * r.leadingCoeff := by
    rw [← h, coeff_D_add]; rfl
  have hne : c.coeff r.natDegree ≠ 0 :=
    hd ▸ ne_zero_of_not_isExp hb (leadingCoeff_ne_zero.2 hr) _
  have hle : c.natDegree ≤ r.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [← h, coeff_D_add, coeff_eq_zero_of_natDegree_lt hN]; simp
  have heq := natDegree_eq_of_le_of_coeff_ne_zero hle hne
  refine ⟨heq, ?_⟩
  rw [leadingCoeff, heq, hd]

theorem eraseLead_step (η₀ b : k) (c : k[X]) (s : k)
    (hs : s′ + (b + (c.natDegree : k) * η₀) * s = c.leadingCoeff) :
    c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀ * X)) (C s * X ^ c.natDegree) = c.eraseLead := by
  rw [implicitDeriv_C_mul_X_pow, ← self_sub_C_mul_X_pow, ← hs]
  simp only [map_add, map_mul]
  ring

theorem ne_zero_of_sol {η₀ b : k} {r c : k[X]} (hc : c ≠ 0)
    (h : (𝒟 (C η₀ * X)) r + C b * r = c) : r ≠ 0 := by
  rintro rfl; simp at h; exact hc h.symm

theorem exists_lc_of_solvable {η₀ b : k} (hb : ¬ IsExpLogDerivElt η₀ b) {c : k[X]} (hc : c ≠ 0)
    {n : ℤ} (hsol : PolyRdeSolvable (C η₀ * X) 1 (C b) c n) :
    ∃ s : k, s′ + (b + (c.natDegree : k) * η₀) * s = c.leadingCoeff := by
  obtain ⟨r, -, h⟩ := hsol
  rw [one_mul] at h
  obtain ⟨hdeg, hlc⟩ := deg_eq_of_not_isExp hb (ne_zero_of_sol hc h) h
  exact ⟨r.leadingCoeff, by rw [hdeg, hlc]⟩

theorem solvable_step {η₀ b : k} (hb : ¬ IsExpLogDerivElt η₀ b) {c : k[X]} (hc : c ≠ 0)
    {n : ℤ} {s : k} (hs : s′ + (b + (c.natDegree : k) * η₀) * s = c.leadingCoeff)
    (hsol : PolyRdeSolvable (C η₀ * X) 1 (C b) c n) :
    PolyRdeSolvable (C η₀ * X) 1 (C b) c.eraseLead ((c.natDegree : ℤ) - 1) := by
  obtain ⟨r, -, h⟩ := hsol
  rw [one_mul] at h
  have r0 := ne_zero_of_sol hc h
  obtain ⟨hdeg, hlc⟩ := deg_eq_of_not_isExp hb r0 h
  have hsr : s = r.leadingCoeff := by
    by_contra hne
    apply ne_zero_of_not_isExp hb (sub_ne_zero.2 hne) r.natDegree
    rw [hdeg] at hs
    rw [map_sub]
    linear_combination hs + hlc
  refine ⟨r.eraseLead, ?_, ?_⟩
  · rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero r with h' | h'
    · right; rw [hdeg]; omega
    · left; exact h'
  · rw [one_mul, ← eraseLead_step η₀ b c s hs, hdeg, hsr, ← self_sub_C_mul_X_pow r, ← h, map_sub]
    ring

/-- What the loop's output means (with accumulator `acc`). -/
def LoopOk {Q : Type*} (Holds : Q → Prop) (η₀ b : k) (c : k[X]) (n : ℤ) (acc : k[X]) :
    SolOutU k[X] Q → Prop
  | .sol q => ∃ r, q = acc + r ∧ (r = 0 ∨ (r.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) r + C b * r = c
  | .no => ¬ IsExpLogDerivElt η₀ b → ¬ PolyRdeSolvable (C η₀ * X) 1 (C b) c n
  | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ IsExpLogDerivElt η₀ b →
      ¬ PolyRdeSolvable (C η₀ * X) 1 (C b) c n)
  | .reject => True

theorem cancelExpLoop_ok {Q : Type*} (Holds : Q → Prop) (η₀ b : k) (rde : k → k → Ans3 k Q)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ)) :
    ∀ (fuel : ℕ) (c : k[X]) (n : ℤ) (acc : k[X]),
      LoopOk Holds η₀ b c n acc (cancelExpLoop η₀ b rde fuel c n acc)
  | 0, _, _, _ => trivial
  | fuel + 1, c, n, acc => by
    rw [cancelExpLoop]
    split_ifs with h1 h2
    · exact ⟨0, by simp, Or.inl rfl, by simp [h1]⟩
    · rintro hb ⟨r, hr, h⟩
      rw [one_mul] at h
      have r0 := ne_zero_of_sol h1 h
      obtain ⟨hdeg, -⟩ := deg_eq_of_not_isExp hb r0 h
      rcases hr with hr | hr
      · exact r0 hr
      · omega
    · have hspec := hrde (b + (c.natDegree : k) * η₀) c.leadingCoeff
      cases hr : rde (b + (c.natDegree : k) * η₀) c.leadingCoeff with
      | some s =>
        rw [hr] at hspec
        dsimp only
        split_ifs with h3
        · have ih := cancelExpLoop_ok Holds η₀ b rde hrde fuel
            (c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀ * X)) (C s * X ^ c.natDegree))
            ((c.natDegree : ℤ) - 1) (acc + C s * X ^ c.natDegree)
          generalize cancelExpLoop η₀ b rde fuel _ _ _ = o at ih
          rw [eraseLead_step η₀ b c s h3] at ih
          cases o with
          | sol q =>
            obtain ⟨r, rfl, hr', h⟩ := ih
            refine ⟨C s * X ^ c.natDegree + r, by ring, Or.inr ?_, ?_⟩
            · have h4 := natDegree_add_le (C s * X ^ c.natDegree) r
              have h5 := natDegree_C_mul_X_pow_le s c.natDegree
              rcases hr' with hr' | hr'
              · subst hr'; simp only [natDegree_zero] at h4; omega
              · omega
            · rw [← eraseLead_step η₀ b c s h3] at h
              rw [map_add]
              linear_combination h
          | no => exact fun hb hsol => ih hb (solvable_step hb h1 h3 hsol)
          | undecided qs => exact ⟨ih.1, fun hq hb hsol => ih.2 hq hb (solvable_step hb h1 h3 hsol)⟩
          | reject => trivial
        · trivial
      | none =>
        rw [hr] at hspec
        exact fun hb hsol => hspec (exists_lc_of_solvable hb h1 hsol)
      | undecided qs =>
        rw [hr] at hspec
        exact ⟨hspec.1, fun hq hb hsol => hspec.2 hq (exists_lc_of_solvable hb h1 hsol)⟩

theorem cancelExpLoop_ne_reject {Q : Type*} (Holds : Q → Prop) (η₀ b : k)
    (rde : k → k → Ans3 k Q)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ)) :
    ∀ (fuel : ℕ) (c : k[X]) (n : ℤ) (acc : k[X]), 1 ≤ fuel → (c ≠ 0 → c.natDegree + 2 ≤ fuel) →
      cancelExpLoop η₀ b rde fuel c n acc ≠ .reject
  | 0, _, _, _, h, _ => absurd h (by omega)
  | fuel + 1, c, n, acc, _, hf => by
    rw [cancelExpLoop]
    split_ifs with h1 h2
    · simp
    · simp
    · have hspec := hrde (b + (c.natDegree : k) * η₀) c.leadingCoeff
      cases hr : rde (b + (c.natDegree : k) * η₀) c.leadingCoeff with
      | some s =>
        rw [hr] at hspec
        dsimp only
        have hspec' : s′ + (b + (c.natDegree : k) * η₀) * s = c.leadingCoeff := hspec
        simp only [hspec', ↓reduceIte]
        have hd := hf h1
        apply cancelExpLoop_ne_reject Holds η₀ b rde hrde fuel _ _ _ (by omega)
        rw [eraseLead_step η₀ b c s hspec']
        intro he
        rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero c with h' | h'
        · omega
        · exact absurd h' he
      | none => simp
      | undecided qs => simp


/-- **CancelExp is correct.** `Holds (ask b) ↔ IsExpLogDerivElt η₀ b`; the oracles satisfy their
`Ans3.Spec`. In the "no" branch the inner RDE's solution is unique (Lemma 5.9.1, p.160), because
`¬ IsExpLogDerivElt η₀ b` is in hand there: either a decided no, or the corollary's hypothesis. -/
theorem cancelExpStage_spec {Q : Type*} (Holds : Q → Prop) (ask : k → Q) (η₀ : k)
    (hask : ∀ b, Holds (ask b) ↔ IsExpLogDerivElt η₀ b) (hη : ¬ IsLogDerivRadical η₀)
    (b : k) (hb0 : b ≠ 0) (ansb : ExpLogDerivAns k)
    (hans : ansb = .no → ¬ IsExpLogDerivElt η₀ b)
    (intAns : Ans3 k[X] Q) (rde : k → k → Ans3 k Q) (c : k[X]) (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hint : ∀ m z, ansb = .yes m z → intAns.Spec Holds
      (fun q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)
      (∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)) :
    match cancelExpStage ask η₀ b ansb intAns rde c n with
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c
    | .no => ¬ PolyRdeSolvable (C η₀ * X) 1 (C b) c n
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ PolyRdeSolvable (C η₀ * X) 1 (C b) c n)
    | .reject => True := by
  cases ansb with
  | yes m z =>
    simp only [cancelExpStage]
    split_ifs with hy
    · trivial
    · have hi := hint m z rfl
      cases intAns with
      | some q =>
        dsimp only
        split_ifs with hq
        · exact hq
        · trivial
      | none => simpa [PolyRdeSolvable, Ans3.Spec] using hi
      | undecided qs => simpa [PolyRdeSolvable, Ans3.Spec] using hi
  | no =>
    have hb := hans rfl
    have hl := cancelExpLoop_ok Holds η₀ b rde hrde (c.natDegree + 2) c n 0
    simp only [cancelExpStage]
    generalize cancelExpLoop η₀ b rde (c.natDegree + 2) c n 0 = o at hl ⊢
    cases o with
    | sol q => obtain ⟨r, rfl, h⟩ := hl; simpa using h
    | no => exact hl hb
    | undecided qs => exact ⟨hl.1, fun hq => hl.2 hq hb⟩
    | reject => trivial
  | undecided =>
    have hl := cancelExpLoop_ok Holds η₀ b rde hrde (c.natDegree + 2) c n 0
    simp only [cancelExpStage]
    generalize cancelExpLoop η₀ b rde (c.natDegree + 2) c n 0 = o at hl ⊢
    cases o with
    | sol q => obtain ⟨r, rfl, h⟩ := hl; simpa using h
    | no =>
      exact ⟨by simp, fun hq => hl fun h => hq (ask b) List.mem_cons_self ((hask b).2 h)⟩
    | undecided qs =>
      exact ⟨by simp, fun hq => hl.2 (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))
        (fun h => hq (ask b) List.mem_cons_self ((hask b).2 h))⟩
    | reject => trivial

/-- **No `reject` on honest inputs** (v3; failure-site row 5): with oracles meeting their `Spec`, a
correct `yes`, and an integration answer meeting its `Spec`, every check passes, and `deg c + 2`
steps suffice for the loop (each lowers `deg c`). -/
theorem cancelExpStage_ne_reject {Q : Type*} (Holds : Q → Prop) (ask : k → Q) (η₀ : k)
    (b : k) (ansb : ExpLogDerivAns k)
    (hyes : ∀ m z, ansb = .yes m z → z ≠ 0 ∧ b = (m : k) * η₀ + z′ / z)
    (intAns : Ans3 k[X] Q) (rde : k → k → Ans3 k Q) (c : k[X]) (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hint : ∀ m z, ansb = .yes m z → intAns.Spec Holds
      (fun q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)
      (∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)) :
    cancelExpStage ask η₀ b ansb intAns rde c n ≠ .reject := by
  have hl := cancelExpLoop_ne_reject Holds η₀ b rde hrde (c.natDegree + 2) c n 0 (by omega)
    (fun _ => le_refl _)
  cases ansb with
  | yes m z =>
    obtain ⟨hz, hbz⟩ := hyes m z rfl
    have hi := hint m z rfl
    have hy : (ExpLogDerivAns.yes m z).yesOk η₀ b = true := by
      simp [ExpLogDerivAns.yesOk, hz, hbz]
    simp only [cancelExpStage, hy, Bool.true_eq_false, ↓reduceIte]
    cases intAns with
    | some q =>
      simp only [Ans3.Spec] at hi
      simp [hi]
    | none => simp
    | undecided qs => simp
  | no => exact hl
  | undecided =>
    simp only [cancelExpStage]
    generalize cancelExpLoop η₀ b rde (c.natDegree + 2) c n 0 = o at hl ⊢
    cases o <;> simp_all

end Model

end Risch.Exp

