import Risch.Exp.AnsOk
import Risch.Rde.Basic

/-! # P11a: the yes-branch integration and `b = 0` (p.213, §5.12): `intExp_spec`, `cancelExpZero_spec`, `cancelExpZero_ne_reject`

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



theorem Ans3.spec_congr {A Q : Type*} {Holds : Q → Prop} {P P' : A → Prop} {E E' : Prop}
    (hP : ∀ a, P a ↔ P' a) (hE : E ↔ E') {x : Ans3 A Q} (h : x.Spec Holds P E) :
    x.Spec Holds P' E' := by
  cases x with
  | some a => exact (hP a).1 h
  | none => exact fun h' => h (hE.2 h')
  | undecided qs => exact ⟨h.1, fun h' => fun h'' => h.2 h' (hE.2 h'')⟩

theorem Ans3.all_some {A Q : Type*} (d : A) :
    ∀ {l : List (Ans3 A Q)} {vs : List A}, Ans3.all l = .some vs →
      ∀ i (hi : i < l.length), l[i] = .some (vs.getD i d)
  | [], _, _, i, hi => by simp at hi
  | a :: l, vs, h, i, hi => by
    cases a with
    | some x =>
      cases h' : Ans3.all l with
      | some xs =>
        simp only [Ans3.all, h'] at h
        cases h
        rcases i with _ | i
        · simp
        · simpa using Ans3.all_some d h' i (by simpa using hi)
      | none => simp [Ans3.all, h'] at h
      | undecided q => simp [Ans3.all, h'] at h
    | none => simp [Ans3.all] at h
    | undecided q =>
      cases h' : Ans3.all l <;> simp [Ans3.all, h'] at h

theorem Ans3.all_none {A Q : Type*} :
    ∀ {l : List (Ans3 A Q)}, Ans3.all l = .none → Ans3.none ∈ l
  | [], h => by simp [Ans3.all] at h
  | a :: l, h => by
    cases a with
    | none => simp
    | some x =>
      cases h' : Ans3.all l with
      | none => exact List.mem_cons_of_mem _ (Ans3.all_none h')
      | some xs => simp [Ans3.all, h'] at h
      | undecided q => simp [Ans3.all, h'] at h
    | undecided q =>
      cases h' : Ans3.all l with
      | none => exact List.mem_cons_of_mem _ (Ans3.all_none h')
      | some xs => simp [Ans3.all, h'] at h
      | undecided q => simp [Ans3.all, h'] at h

theorem Ans3.all_undecided {A Q : Type*} :
    ∀ {l : List (Ans3 A Q)} {qs : List Q}, Ans3.all l = .undecided qs →
      ∃ qs', Ans3.undecided qs' ∈ l ∧ ∀ x ∈ qs', x ∈ qs
  | [], _, h => by simp [Ans3.all] at h
  | a :: l, qs, h => by
    cases a with
    | none => simp [Ans3.all] at h
    | some x =>
      cases h' : Ans3.all l with
      | none => simp [Ans3.all, h'] at h
      | some xs => simp [Ans3.all, h'] at h
      | undecided q =>
        simp only [Ans3.all, h', Ans3.undecided.injEq] at h
        subst h
        obtain ⟨qs', h1, h2⟩ := Ans3.all_undecided h'
        exact ⟨qs', List.mem_cons_of_mem _ h1, h2⟩
    | undecided q₁ =>
      cases h' : Ans3.all l with
      | none => simp [Ans3.all, h'] at h
      | some xs =>
        simp only [Ans3.all, h', Ans3.undecided.injEq] at h
        subst h
        exact ⟨q₁, List.mem_cons_self, fun x hx => hx⟩
      | undecided q₂ =>
        simp only [Ans3.all, h', Ans3.undecided.injEq] at h
        subst h
        exact ⟨q₁, List.mem_cons_self, fun x hx => List.mem_append_left _ hx⟩

/-- The three outcomes of `Ans3.all` over `range N`, for answers meeting their specs. -/
theorem Ans3.all_range_some {A Q : Type*} (d : A) {N : ℕ} {f : ℕ → Ans3 A Q} {vs : List A}
    (h : Ans3.all ((List.range N).map f) = .some vs) : ∀ i < N, f i = .some (vs.getD i d) := by
  intro i hi
  have := Ans3.all_some d h i (by simpa using hi)
  simpa using this

theorem Ans3.all_range_none {A Q : Type*} {Holds : Q → Prop} {N : ℕ} {f : ℕ → Ans3 A Q}
    {P : ℕ → A → Prop} {E : ℕ → Prop} (hf : ∀ i, (f i).Spec Holds (P i) (E i))
    (h : Ans3.all ((List.range N).map f) = .none) : ∃ i < N, ¬ E i := by
  obtain ⟨i, hi, he⟩ := List.mem_map.1 (Ans3.all_none h)
  have := hf i
  rw [he] at this
  exact ⟨i, List.mem_range.1 hi, this⟩

theorem Ans3.all_range_undecided {A Q : Type*} {Holds : Q → Prop} {N : ℕ} {f : ℕ → Ans3 A Q}
    {P : ℕ → A → Prop} {E : ℕ → Prop} (hf : ∀ i, (f i).Spec Holds (P i) (E i)) {qs : List Q}
    (h : Ans3.all ((List.range N).map f) = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ∃ i < N, ¬ E i) := by
  obtain ⟨qs', hm, hsub⟩ := Ans3.all_undecided h
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
  have := hf i
  rw [he] at this
  refine ⟨fun h0 => this.1 ?_, fun hq => ⟨i, List.mem_range.1 hi, this.2 fun q hq' => hq q (hsub q hq')⟩⟩
  rcases qs' with _ | ⟨x, _⟩
  · rfl
  · simpa [h0] using hsub x List.mem_cons_self

omit [CharZero k] [Differential k] in
theorem coeff_sum_range_C_mul_X_pow (N : ℕ) (g : ℕ → k) (j : ℕ) :
    (∑ i ∈ Finset.range N, C (g i) * X ^ i).coeff j = if j < N then g j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

omit [CharZero k] in
/-- `z·x` turns `x′ + i·η₀·x + b·x` into `(zx)′ + (i + m)·η₀·(zx)`, for `b = z′/z + m·η₀`. -/
theorem key_twist (η₀ b z : k) (m : ℤ) (hz : z ≠ 0) (hb : b = z′ / z + (m : k) * η₀) (i : ℕ)
    (x : k) : (z * x)′ + (((i : ℤ) + m : ℤ) : k) * η₀ * (z * x) =
      z * (x′ + η₀ * i * x + b * x) := by
  rw [Derivation.leibniz, hb, smul_eq_mul, smul_eq_mul]
  push_cast
  field_simp
  ring


omit [CharZero k] in
theorem coeff_implicitDeriv_exp (η₀ : k) (q : k[X]) (i : ℕ) :
    ((𝒟 (C η₀ * X)) q).coeff i = (q.coeff i)′ + (i : k) * η₀ * q.coeff i := by
  rw [Risch.coeff_implicitDeriv_C_mul_X]
  ring

omit [CharZero k] in
/-- The coefficient answers of `cancelExpZero` meet a uniform spec. -/
theorem cancelExpZero_coef_spec {Q : Type*} (Holds : Q → Prop) (η₀ : k)
    (rde : k → k → Ans3 k Q) (deriv : k → Ans3 k Q) (c : k[X])
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hder : ∀ γ, (deriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ)) (i : ℕ) :
    (if c.coeff i = 0 then (Ans3.some 0 : Ans3 k Q) else
      if i = 0 then deriv (c.coeff 0) else rde ((i : k) * η₀) (c.coeff i)).Spec Holds
      (fun v => v′ + (i : k) * η₀ * v = c.coeff i)
      (∃ v : k, v′ + (i : k) * η₀ * v = c.coeff i) := by
  split_ifs with h0 h1
  · simp [Ans3.Spec, h0]
  · subst h1
    exact Ans3.spec_congr (fun v => by simp) (by simp) (hder _)
  · exact hrde _ _

omit [CharZero k] in
/-- From checked coefficient solutions, the assembled `q` solves `Dq = c`. -/
theorem cancelExpZero_eq_of (η₀ : k) (c : k[X]) (vs : List k)
    (hP : ∀ i < c.natDegree + 1, (vs.getD i 0)′ + (i : k) * η₀ * vs.getD i 0 = c.coeff i) :
    (𝒟 (C η₀ * X)) (∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0) * X ^ i) = c := by
  ext j
  rw [coeff_implicitDeriv_exp, coeff_sum_range_C_mul_X_pow]
  split_ifs with hj
  · exact hP j hj
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

omit [CharZero k] in
theorem cancelExpZero_sol_of (η₀ : k) (c : k[X]) (q : k[X]) (hq : (𝒟 (C η₀ * X)) q = c) (i : ℕ) :
    ∃ v : k, v′ + (i : k) * η₀ * v = c.coeff i :=
  ⟨q.coeff i, by rw [← hq, coeff_implicitDeriv_exp]⟩

theorem intExp_spec {Q : Type*} (Holds : Q → Prop) (η₀ : k) (hη : ¬ IsLogDerivRadical η₀)
    (b : k) (m : ℤ) (z : k) (hz : z ≠ 0) (hb : b = z′ / z + (m : k) * η₀)
    (rde : k → k → Ans3 k Q) (deriv : k → Ans3 k Q)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hder : ∀ γ, (deriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ)) (c : k[X]) (n : ℤ) :
    (intExp η₀ b m z rde deriv c n).Spec Holds
      (fun q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)
      (∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c) := by
  have hcoef : ∀ i : ℕ, (if c.coeff i = 0 then (Ans3.some 0 : Ans3 k Q) else
      if (i : ℤ) + m = 0 then deriv (z * c.coeff i)
      else rde ((((i : ℤ) + m : ℤ) : k) * η₀) (z * c.coeff i)).Spec Holds
      (fun v => v′ + (((i : ℤ) + m : ℤ) : k) * η₀ * v = z * c.coeff i)
      (∃ v : k, v′ + (((i : ℤ) + m : ℤ) : k) * η₀ * v = z * c.coeff i) := by
    intro i
    split_ifs with h0 h1
    · simp [Ans3.Spec, h0]
    · refine Ans3.spec_congr (fun v => ?_) ?_ (hder _)
      · rw [h1]; simp
      · rw [h1]; simp
    · exact hrde _ _
  have hcoeffEq : ∀ q : k[X], ∀ i : ℕ, ((𝒟 (C η₀ * X)) q + C b * q).coeff i =
      (q.coeff i)′ + η₀ * i * q.coeff i + b * q.coeff i := by
    intro q i
    rw [coeff_add, Risch.coeff_implicitDeriv_C_mul_X, coeff_C_mul]
  have hsol : ∀ q : k[X], (𝒟 (C η₀ * X)) q + C b * q = c → ∀ i : ℕ,
      ∃ v : k, v′ + (((i : ℤ) + m : ℤ) : k) * η₀ * v = z * c.coeff i := by
    intro q hq i
    refine ⟨z * q.coeff i, ?_⟩
    rw [key_twist η₀ b z m hz hb, ← hcoeffEq, hq]
  unfold intExp
  dsimp only
  split
  next vs hvs =>
    have hv := Ans3.all_range_some 0 hvs
    beta_reduce at hv
    have hP : ∀ i < c.natDegree + 1,
        (vs.getD i 0)′ + (((i : ℤ) + m : ℤ) : k) * η₀ * vs.getD i 0 = z * c.coeff i := by
      intro i hi
      have := hcoef i
      rw [hv i hi] at this
      exact this
    have heq : (𝒟 (C η₀ * X)) (∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0 / z) * X ^ i)
        + C b * (∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0 / z) * X ^ i) = c := by
      ext j
      rw [hcoeffEq, coeff_sum_range_C_mul_X_pow]
      split_ifs with hj
      · apply mul_left_cancel₀ hz
        rw [← key_twist η₀ b z m hz hb, mul_div_cancel₀ _ hz]
        exact hP j hj
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    split_ifs with hdeg
    · exact ⟨hdeg, heq⟩
    · rintro ⟨q', hq'deg, hq'⟩
      obtain ⟨hq0, hqn⟩ := not_or.1 hdeg
      have hqn := lt_of_not_ge hqn
      set q := ∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0 / z) * X ^ i with hqdef
      have hlc : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hq0
      have hq'd : q'.coeff q.natDegree = 0 := by
        rcases hq'deg with h | h
        · rw [h, coeff_zero]
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hcd : c.coeff q.natDegree = 0 := by
        have := hcoeffEq q' q.natDegree
        rw [hq', hq'd] at this
        simpa using this
      rw [hqdef, coeff_sum_range_C_mul_X_pow] at hlc
      split_ifs at hlc with hN
      · have := hv _ hN
        rw [if_pos hcd] at this
        injection this with h0
        rw [← h0, zero_div] at hlc
        exact hlc rfl
      · exact hlc rfl
  next hn =>
    obtain ⟨i, _, hi⟩ := Ans3.all_range_none hcoef hn
    rintro ⟨q', _, hq'⟩
    exact hi (hsol q' hq' i)
  next qs hqs =>
    obtain ⟨h1, h2⟩ := Ans3.all_range_undecided hcoef hqs
    refine ⟨h1, fun h => ?_⟩
    obtain ⟨i, _, hi⟩ := h2 h
    rintro ⟨q', _, hq'⟩
    exact hi (hsol q' hq' i)

theorem cancelExpZero_spec {Q : Type*} (Holds : Q → Prop) (η₀ : k)
    (hη : ¬ IsLogDerivRadical η₀) (rde : k → k → Ans3 k Q) (deriv : k → Ans3 k Q) (c : k[X])
    (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hder : ∀ γ, (deriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ)) :
    match cancelExpZero η₀ rde deriv c n with
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q = c
    | .no => ¬ PolyRdeSolvable (C η₀ * X) 1 0 c n
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ PolyRdeSolvable (C η₀ * X) 1 0 c n)
    | .reject => True := by
  have hcoef := cancelExpZero_coef_spec Holds η₀ rde deriv c hrde hder
  have hsolP : PolyRdeSolvable (C η₀ * X) 1 0 c n → ∀ i : ℕ,
      ∃ v : k, v′ + (i : k) * η₀ * v = c.coeff i := by
    rintro ⟨q, _, hq⟩ i
    rw [one_mul, zero_mul, add_zero] at hq
    exact cancelExpZero_sol_of η₀ c q hq i
  unfold cancelExpZero
  split_ifs with hc hn
  · subst hc
    simp
  · rintro ⟨q, hqd, hq⟩
    rw [one_mul, zero_mul, add_zero] at hq
    have hq0 : q.coeff c.natDegree = 0 := by
      rcases hqd with h | h
      · rw [h, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have := coeff_implicitDeriv_exp η₀ q c.natDegree
    rw [hq, hq0] at this
    simp only [Derivation.map_zero, mul_zero, add_zero] at this
    exact leadingCoeff_ne_zero.2 hc this
  · dsimp only
    generalize hA : Ans3.all _ = A
    cases A with
    | some vs =>
      have hv := Ans3.all_range_some 0 hA
      beta_reduce at hv
      have hP : ∀ i < c.natDegree + 1,
          (vs.getD i 0)′ + (i : k) * η₀ * vs.getD i 0 = c.coeff i := by
        intro i hi
        have := hcoef i
        rw [hv i hi] at this
        exact this
      have heq := cancelExpZero_eq_of η₀ c vs hP
      simp only [heq, ↓reduceIte]
      refine ⟨Or.inr ?_, trivial⟩
      have : (∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0) * X ^ i).natDegree ≤
          c.natDegree := by
        refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
        rw [coeff_sum_range_C_mul_X_pow, ite_eq_right_iff.2 (fun h => absurd h (by omega))]
      omega
    | none =>
      obtain ⟨i, _, hi⟩ := Ans3.all_range_none hcoef hA
      exact fun h => hi (hsolP h i)
    | undecided qs =>
      obtain ⟨h1, h2⟩ := Ans3.all_range_undecided hcoef hA
      refine ⟨h1, fun h hs => ?_⟩
      obtain ⟨i, _, hi⟩ := h2 h
      exact hi (hsolP hs i)

/-- **No `reject` on honest inputs** (v3; failure-site row 5). -/
theorem cancelExpZero_ne_reject {Q : Type*} (Holds : Q → Prop) (η₀ : k)
    (rde : k → k → Ans3 k Q) (deriv : k → Ans3 k Q) (c : k[X]) (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hder : ∀ γ, (deriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ)) :
    cancelExpZero η₀ rde deriv c n ≠ .reject := by
  have hcoef := cancelExpZero_coef_spec Holds η₀ rde deriv c hrde hder
  unfold cancelExpZero
  split_ifs with hc hn
  · exact nofun
  · exact nofun
  · dsimp only
    generalize hA : Ans3.all _ = A
    cases A with
    | some vs =>
      have hv := Ans3.all_range_some 0 hA
      beta_reduce at hv
      have hP : ∀ i < c.natDegree + 1,
          (vs.getD i 0)′ + (i : k) * η₀ * vs.getD i 0 = c.coeff i := by
        intro i hi
        have := hcoef i
        rw [hv i hi] at this
        exact this
      have heq := cancelExpZero_eq_of η₀ c vs hP
      simp only [heq, ↓reduceIte]
      exact nofun
    | none => exact nofun
    | undecided qs => exact nofun

end Model

end Risch.Exp
