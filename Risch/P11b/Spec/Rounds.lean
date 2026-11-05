import Risch.Rde.Liouvillian
import Risch.Exp.Spec.IntExpSpec

/-!
# P11b: the exp round (7.23) is exact (the model statement for `expRounds`)

At an exp level `Dt = η₀·t`, with `b ∈ k`:
`D(qⱼtʲ) + b·qⱼtʲ = (Dqⱼ + (b + j·η₀)·qⱼ)·tʲ`. The `tʲ` coefficient therefore decouples, and one
answer for the parametric RDE `Dy + (b + j·η₀)·y = Σ eₗ·coeff(Qₗ, j)` over `k` turns the solutions
of budget `j + 1` into those of the next state with budget `j`. This is P9's `liouRound` with the
exp derivation, `b ≠ 0`, and no coupling to `tʲ⁻¹`.
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Exp
open scoped Differential

local notation "𝒟" η => Differential.implicitDeriv η

set_option linter.unusedSectionVars false

variable {k : Type*} [Field k] [Differential k]

/-- The solutions of a state with budget `j`, for `Dp + b·p = Σ cᵢ·qᵢ` at an exp level. -/
def RelE (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (c : Fin m → k) (p : k[X]) : Prop :=
  ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧ RowsSat S.rows e ∧
    ∃ p' : k[X], p'.degree < j ∧ (𝒟 (C η₀ * X)) p' + C b * p' = ∑ l, C (e l) * S.Q l ∧
      p = ∑ l, C (e l) * S.P l + p'

/-- The next state of the exp round (the model of `nextExp`). -/
noncomputable def nextE {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M) : LState k m where
  M := S.M + ans.r
  emb := fun i => Fin.castAdd ans.r (S.emb i)
  P := Fin.append S.P fun x => C (ans.f x) * X ^ j
  Q := Fin.append (fun l => S.Q l - C ((S.Q l).coeff j) * X ^ j) fun _ => 0
  rows := S.rows.map (fun v => Fin.append v 0) ++ List.ofFn ans.A

/-- `D(a·tʲ) + b·a·tʲ = (Da + (b + j·η₀)·a)·tʲ` at an exp level. -/
theorem implicitDeriv_exp_monomial (η₀ b a : k) (j : ℕ) :
    (𝒟 (C η₀ * X)) (C a * X ^ j) + C b * (C a * X ^ j) =
      C (a′ + (b + (j : k) * η₀) * a) * X ^ j := by
  ext i
  rw [coeff_add, coeff_implicitDeriv_exp, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
    coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; ring
  · simp



/-- **One exp round is exact.** -/
theorem expRound (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M)
    (hQ : ∀ l, (S.Q l).degree < (j + 1 : ℕ))
    (hchk : ans.Check (b + (j : k) * η₀) (S.query j))
    (hsp : ans.Spans (b + (j : k) * η₀) (S.query j)) :
    (∀ c p, RelE η₀ b S (j + 1) c p ↔ RelE η₀ b (nextE S j ans) j c p) ∧
      ∀ l, ((nextE S j ans).Q l).degree < j := by
  have hQsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (nextE S j ans).Q l =
        ∑ l, C (e l) * S.Q l - C (∑ l, e l * S.query j l) * X ^ j := by
    intro e d
    simp only [nextE, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_sub,
      Finset.sum_sub_distrib, mul_zero, Finset.sum_const_zero, add_zero, LState.query]
    rw [sum_C_mul_C_mul_X_pow]
  have hPsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (nextE S j ans).P l =
        ∑ l, C (e l) * S.P l + C (∑ x, d x * ans.f x) * X ^ j := by
    intro e d
    simp only [nextE, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [sum_C_mul_C_mul_X_pow]
  refine ⟨fun c p => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, he, hemb, hrows, p', hp'd, hD, rfl⟩
    set a := p'.coeff j
    have hcoef : a′ + (b + (j : k) * η₀) * a = ∑ l, e l * S.query j l := by
      have := congrArg (fun x => x.coeff j) hD
      simp only [coeff_add, coeff_implicitDeriv_exp, coeff_C_mul, coeff_sum_C_mul] at this
      simp only [LState.query]; rw [← this]; ring
    obtain ⟨d, hd, hA, ha⟩ := hsp e a he hcoef
    refine ⟨Fin.append e d, (isConstVec_append e d).mpr ⟨he, hd⟩, fun i => by
      simp [nextE, hemb i], (rowsSat_next S.rows ans.A e d).mpr ⟨hrows, hA⟩,
      p' - C a * X ^ j, degree_sub_C_coeff_lt hp'd, ?_, ?_⟩
    · erw [hQsum]
      rw [map_sub, mul_sub, ← hD, ← hcoef]
      have := implicitDeriv_exp_monomial η₀ b a j
      linear_combination -this
    · erw [hPsum]; rw [← ha]; ring
  · rintro ⟨e', he', hemb, hrows, p'', hp''d, hD, rfl⟩
    obtain ⟨e, d, rfl⟩ : ∃ e d, e' = Fin.append e d := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨he, hd⟩ := (isConstVec_append e d).mp he'
    obtain ⟨hrows', hA⟩ := (rowsSat_next S.rows ans.A e d).mp hrows
    set y := ∑ x, d x * ans.f x
    have hy := ParamRdeAns.sound (b + (j : k) * η₀) (S.query j) ans hchk e d he hd hA
    refine ⟨e, he, fun i => by simpa [nextE] using hemb i, hrows', C y * X ^ j + p'', ?_, ?_, ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_) ?_)
      · exact_mod_cast Nat.lt_succ_self j
      · exact hp''d.trans (by exact_mod_cast Nat.lt_succ_self j)
    · have hm := implicitDeriv_exp_monomial η₀ b y j
      erw [hQsum] at hD
      rw [map_add, mul_add]
      rw [hy] at hm
      linear_combination hm + hD
    · erw [hPsum]; ring
  · intro l
    refine Fin.addCases (fun l => ?_) (fun x => ?_) l
    · simp only [nextE, Fin.append_left]
      exact degree_sub_C_coeff_lt (hQ l)
    · simp only [nextE, Fin.append_right, degree_zero]
      exact WithBot.bot_lt_coe j

/-! ## The primitive round (7.22) with `b ∈ k` -/

/-- The solutions of a state with budget `j`, for `Dp + b·p = Σ cᵢ·qᵢ` at a primitive level. -/
def RelP (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (c : Fin m → k) (p : k[X]) : Prop :=
  ∃ e : Fin S.M → k, IsConstVec e ∧ (∀ i, e (S.emb i) = c i) ∧ RowsSat S.rows e ∧
    ∃ p' : k[X], p'.degree < j ∧ (𝒟 (C η₀)) p' + C b * p' = ∑ l, C (e l) * S.Q l ∧
      p = ∑ l, C (e l) * S.P l + p'

/-- **One primitive round is exact** for any `b ∈ k` (P9's `liouRound` is `b = 0`). The state is
P9's `LState.next`: the coupling `j·η₀·a·tʲ⁻¹` of `D(a·tʲ)` goes to the next round. -/
theorem primRound (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M)
    (hQ : ∀ l, (S.Q l).degree < (j + 1 : ℕ)) (hchk : ans.Check b (S.query j))
    (hsp : ans.Spans b (S.query j)) :
    (∀ c p, RelP η₀ b S (j + 1) c p ↔ RelP η₀ b (S.next η₀ j ans) j c p) ∧
      ∀ l, ((S.next η₀ j ans).Q l).degree < j := by
  have hQsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (S.next η₀ j ans).Q l =
        ∑ l, C (e l) * S.Q l - C (∑ l, e l * S.query j l) * X ^ j -
          C (η₀ * j * ∑ x, d x * ans.f x) * X ^ (j - 1) := by
    intro e d
    simp only [LState.next, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_sub,
      Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, LState.query]
    rw [sum_C_mul_C_mul_X_pow, Finset.mul_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    have : ∀ x, C (d x) * (C (η₀ * ↑j * ans.f x) * X ^ (j - 1)) =
        C (η₀ * ↑j * (d x * ans.f x)) * X ^ (j - 1) := fun x => by
      rw [← mul_assoc, ← map_mul]; ring_nf
    simp only [this]
    ring
  have hPsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (S.next η₀ j ans).P l =
        ∑ l, C (e l) * S.P l + C (∑ x, d x * ans.f x) * X ^ j := by
    intro e d
    simp only [LState.next, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [sum_C_mul_C_mul_X_pow]
  have hmono : ∀ a : k, (𝒟 (C η₀)) (C a * X ^ j) + C b * (C a * X ^ j) =
      C (a′ + b * a) * X ^ j + C (η₀ * j * a) * X ^ (j - 1) := fun a => by
    rw [Rde.implicitDeriv_C_mul_X_pow]; simp only [map_add, map_mul]; ring
  refine ⟨fun c p => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, he, hemb, hrows, p', hp'd, hD, rfl⟩
    set a := p'.coeff j
    have hcoef : a′ + b * a = ∑ l, e l * S.query j l := by
      have := congrArg (fun x => x.coeff j) hD
      simp only [coeff_add, coeff_implicitDeriv_C, coeff_C_mul, coeff_sum_C_mul] at this
      rw [coeff_eq_zero_of_degree_lt (hp'd.trans_le (by exact_mod_cast le_rfl) :
        p'.degree < (j + 1 : ℕ)), zero_mul, mul_zero, add_zero] at this
      simp only [LState.query]; rw [← this]
    obtain ⟨d, hd, hA, ha⟩ := hsp e a he hcoef
    refine ⟨Fin.append e d, (isConstVec_append e d).mpr ⟨he, hd⟩, fun i => by
      simp [LState.next, hemb i], (rowsSat_next S.rows ans.A e d).mpr ⟨hrows, hA⟩,
      p' - C a * X ^ j, degree_sub_C_coeff_lt hp'd, ?_, ?_⟩
    · erw [hQsum]
      rw [map_sub, mul_sub, ← ha, ← hcoef, ← hD]
      linear_combination -(hmono a)
    · erw [hPsum]; rw [← ha]; ring
  · rintro ⟨e', he', hemb, hrows, p'', hp''d, hD, rfl⟩
    obtain ⟨e, d, rfl⟩ : ∃ e d, e' = Fin.append e d := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨he, hd⟩ := (isConstVec_append e d).mp he'
    obtain ⟨hrows', hA⟩ := (rowsSat_next S.rows ans.A e d).mp hrows
    set y := ∑ x, d x * ans.f x
    have hy := ParamRdeAns.sound b (S.query j) ans hchk e d he hd hA
    refine ⟨e, he, fun i => by simpa [LState.next] using hemb i, hrows', C y * X ^ j + p'', ?_, ?_,
      ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_) ?_)
      · exact_mod_cast Nat.lt_succ_self j
      · exact hp''d.trans (by exact_mod_cast Nat.lt_succ_self j)
    · have hm := hmono y
      erw [hQsum] at hD
      rw [map_add, mul_add]
      rw [hy] at hm
      linear_combination hm + hD
    · erw [hPsum]; ring
  · intro l
    refine Fin.addCases (fun l => ?_) (fun x => ?_) l
    · simp only [LState.next, Fin.append_left]
      exact degree_sub_C_coeff_lt (hQ l)
    · simp only [LState.next, Fin.append_right, degree_neg]
      rcases j with _ | j
      · simp
      · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self j)

/-! ## The backward directions (only the answer's check; for S2) -/

/-- The degrees after an exp round, without the spanning hypothesis. -/
theorem nextE_Q_deg {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M)
    (hQ : ∀ l, (S.Q l).degree < (j + 1 : ℕ)) : ∀ l, ((nextE S j ans).Q l).degree < j := by
  intro l
  refine Fin.addCases (fun l => ?_) (fun x => ?_) l
  · simp only [nextE, Fin.append_left]
    exact degree_sub_C_coeff_lt (hQ l)
  · simp only [nextE, Fin.append_right, degree_zero]
    exact WithBot.bot_lt_coe j

/-- **One exp round, backward**: a checked answer turns solutions of the next state into
solutions of this one. -/
theorem expRound_bwd (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M)
    (hchk : ans.Check (b + (j : k) * η₀) (S.query j)) (c : Fin m → k) (p : k[X]) :
    RelE η₀ b (nextE S j ans) j c p → RelE η₀ b S (j + 1) c p := by
  have hQsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (nextE S j ans).Q l =
        ∑ l, C (e l) * S.Q l - C (∑ l, e l * S.query j l) * X ^ j := by
    intro e d
    simp only [nextE, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_sub,
      Finset.sum_sub_distrib, mul_zero, Finset.sum_const_zero, add_zero, LState.query]
    rw [sum_C_mul_C_mul_X_pow]
  have hPsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (nextE S j ans).P l =
        ∑ l, C (e l) * S.P l + C (∑ x, d x * ans.f x) * X ^ j := by
    intro e d
    simp only [nextE, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [sum_C_mul_C_mul_X_pow]
  rintro ⟨e', he', hemb, hrows, p'', hp''d, hD, rfl⟩
  obtain ⟨e, d, rfl⟩ : ∃ e d, e' = Fin.append e d := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨he, hd⟩ := (isConstVec_append e d).mp he'
  obtain ⟨hrows', hA⟩ := (rowsSat_next S.rows ans.A e d).mp hrows
  set y := ∑ x, d x * ans.f x
  have hy := ParamRdeAns.sound (b + (j : k) * η₀) (S.query j) ans hchk e d he hd hA
  refine ⟨e, he, fun i => by simpa [nextE] using hemb i, hrows', C y * X ^ j + p'', ?_, ?_, ?_⟩
  · refine (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_) ?_)
    · exact_mod_cast Nat.lt_succ_self j
    · exact hp''d.trans (by exact_mod_cast Nat.lt_succ_self j)
  · have hm := implicitDeriv_exp_monomial η₀ b y j
    erw [hQsum] at hD
    rw [map_add, mul_add]
    rw [hy] at hm
    linear_combination hm + hD
  · erw [hPsum]; ring

/-- The degrees after a primitive round, without the spanning hypothesis. -/
theorem next_Q_deg (η₀ : k) {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M)
    (hQ : ∀ l, (S.Q l).degree < (j + 1 : ℕ)) : ∀ l, ((S.next η₀ j ans).Q l).degree < j := by
  intro l
  refine Fin.addCases (fun l => ?_) (fun x => ?_) l
  · simp only [LState.next, Fin.append_left]
    exact degree_sub_C_coeff_lt (hQ l)
  · simp only [LState.next, Fin.append_right, degree_neg]
    rcases j with _ | j
    · simp
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self j)

/-- **One primitive round, backward.** -/
theorem primRound_bwd (η₀ b : k) {m : ℕ} (S : LState k m) (j : ℕ) (ans : ParamRdeAns k S.M)
    (hchk : ans.Check b (S.query j)) (c : Fin m → k) (p : k[X]) :
    RelP η₀ b (S.next η₀ j ans) j c p → RelP η₀ b S (j + 1) c p := by
  have hQsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (S.next η₀ j ans).Q l =
        ∑ l, C (e l) * S.Q l - C (∑ l, e l * S.query j l) * X ^ j -
          C (η₀ * j * ∑ x, d x * ans.f x) * X ^ (j - 1) := by
    intro e d
    simp only [LState.next, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_sub,
      Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, LState.query]
    rw [sum_C_mul_C_mul_X_pow, Finset.mul_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    have : ∀ x, C (d x) * (C (η₀ * ↑j * ans.f x) * X ^ (j - 1)) =
        C (η₀ * ↑j * (d x * ans.f x)) * X ^ (j - 1) := fun x => by
      rw [← mul_assoc, ← map_mul]; congr 2; ring
    rw [Finset.sum_congr rfl fun x _ => this x]
    ring
  have hPsum : ∀ (e : Fin S.M → k) (d : Fin ans.r → k),
      ∑ l, C (Fin.append e d l) * (S.next η₀ j ans).P l =
        ∑ l, C (e l) * S.P l + C (∑ x, d x * ans.f x) * X ^ j := by
    intro e d
    simp only [LState.next, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [sum_C_mul_C_mul_X_pow]
  have hmono : ∀ a : k, (𝒟 (C η₀)) (C a * X ^ j) + C b * (C a * X ^ j) =
      C (a′ + b * a) * X ^ j + C (η₀ * j * a) * X ^ (j - 1) := fun a => by
    rw [Rde.implicitDeriv_C_mul_X_pow]; simp only [map_add, map_mul]; ring
  rintro ⟨e', he', hemb, hrows, p'', hp''d, hD, rfl⟩
  obtain ⟨e, d, rfl⟩ : ∃ e d, e' = Fin.append e d := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨he, hd⟩ := (isConstVec_append e d).mp he'
  obtain ⟨hrows', hA⟩ := (rowsSat_next S.rows ans.A e d).mp hrows
  set y := ∑ x, d x * ans.f x
  have hy := ParamRdeAns.sound b (S.query j) ans hchk e d he hd hA
  refine ⟨e, he, fun i => by simpa [LState.next] using hemb i, hrows', C y * X ^ j + p'', ?_, ?_,
    ?_⟩
  · refine (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt ?_) ?_)
    · exact_mod_cast Nat.lt_succ_self j
    · exact hp''d.trans (by exact_mod_cast Nat.lt_succ_self j)
  · have hm := hmono y
    erw [hQsum] at hD
    rw [map_add, mul_add]
    rw [hy] at hm
    linear_combination hm + hD
  · erw [hPsum]; ring

end Risch.P11b
