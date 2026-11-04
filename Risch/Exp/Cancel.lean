import Risch.Exp.Stages

/-!
# P11a: PolyRischDECancelExp (Bronstein p.213), model and executable

* `Ans3` (an oracle answer: a checked value, a correct "no", or `undecided` with a **nonempty**
  list of questions), `Ans3.Spec`, `Ans3.all`; `SolOutU` (a terminal stage's output).
* **Model** (`k[X]`, `Dt = η₀·t`): `cancelExpLoop` (p.213's "no" branch) and `cancelExpStage`
  (draft v4's bodies).
* **Executable** (`Poly K`): `cancelExpLoopX`, `cancelExpStageX`.
* **Agreement**: `implicitDeriv_C_mul_X_pow`, `cancelExpLoopX_agree`, `cancelExpStageX_agree`.
-/

namespace Risch.Exp

open Polynomial Risch
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## Answer types -/

/-- An oracle answer: a checked value, a "no" that must be correct, or **undecided** with the
element-form questions that a "no" depends on. -/
inductive Ans3 (A Q : Type*) where
  | some (a : A)
  | none
  | undecided (qs : List Q)

/-- Its spec: an `undecided qs` is a correct "no" when every question in `qs` is unsolvable, and
`qs` is nonempty (review 2 L-1). -/
def Ans3.Spec {A Q : Type*} (Holds : Q → Prop) (P : A → Prop) (Exists : Prop) : Ans3 A Q → Prop
  | .some a => P a
  | .none => ¬ Exists
  | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ Exists)

/-- Map the value. -/
def Ans3.map {A B Q : Type*} (f : A → B) : Ans3 A Q → Ans3 B Q
  | .some a => .some (f a)
  | .none => .none
  | .undecided qs => .undecided qs

/-- Combine a list of answers: a `none` wins, then `undecided` (questions concatenated). -/
def Ans3.all {A Q : Type*} : List (Ans3 A Q) → Ans3 (List A) Q
  | [] => .some []
  | a :: l =>
    match a, Ans3.all l with
    | .none, _ => .none
    | _, .none => .none
    | .undecided q₁, .undecided q₂ => .undecided (q₁ ++ q₂)
    | .undecided q₁, .some _ => .undecided q₁
    | .some _, .undecided q₂ => .undecided q₂
    | .some x, .some xs => .some (x :: xs)

/-- A terminal stage's output. -/
inductive SolOutU (A Q : Type*) where
  | sol (q : A)
  | no
  | undecided (qs : List Q)
  | reject

/-- Map the solution. -/
def SolOutU.map {A B Q : Type*} (f : A → B) : SolOutU A Q → SolOutU B Q
  | .sol q => .sol (f q)
  | .no => .no
  | .undecided qs => .undecided qs
  | .reject => .reject

/-! ## The model -/

section Model

open Classical

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- `D(s·tᵐ) = (Ds + m·η₀·s)·tᵐ` when `Dt = η₀·t`. -/
theorem implicitDeriv_C_mul_X_pow (η₀ s : k) (m : ℕ) :
    (𝒟 (C η₀ * X)) (C s * X ^ m) = C (s′ + (m : k) * η₀ * s) * X ^ m := by
  rw [Differential.implicitDeriv, Derivation.add_apply]
  rcases m with _ | m
  · simp
  · simp
    ring

/-- **p.213's "no" branch**: `Dq + b·q = c`, `deg q ≤ n`, from the top coefficient; each step
solves `Ds + (b + m·η₀)s = lc c` one level down (`rde`; a `some s` is **checked**). -/
noncomputable def cancelExpLoop {Q : Type*} (η₀ b : k) (rde : k → k → Ans3 k Q) :
    ℕ → k[X] → ℤ → k[X] → SolOutU k[X] Q
  | 0, _, _, _ => .reject
  | fuel + 1, c, n, acc =>
    if c = 0 then .sol acc else
    if n < (c.natDegree : ℤ) then .no else
    match rde (b + (c.natDegree : k) * η₀) c.leadingCoeff with
    | .some s =>
      if s′ + (b + (c.natDegree : k) * η₀) * s = c.leadingCoeff then
        cancelExpLoop η₀ b rde fuel
          (c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀ * X)) (C s * X ^ c.natDegree))
          ((c.natDegree : ℤ) - 1) (acc + C s * X ^ c.natDegree)
      else .reject
    | .none => .no
    | .undecided qs => .undecided qs

/-- **PolyRischDECancelExp (p.213)**, `b ∈ k*`. A `yes` is checked, and so is the integration
answer (by substitution). On `undecided` the "no" branch runs; its "no" becomes
`undecided (ask b :: …)`. -/
noncomputable def cancelExpStage {Q : Type*} (ask : k → Q) (η₀ b : k) (ansb : ExpLogDerivAns k)
    (intAns : Ans3 k[X] Q) (rde : k → k → Ans3 k Q) (c : k[X]) (n : ℤ) : SolOutU k[X] Q :=
  match ansb with
  | .yes m z =>
    if (ExpLogDerivAns.yes m z).yesOk η₀ b = false then .reject else
    match intAns with
    | .some q =>
      if (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c then .sol q
      else .reject
    | .none => .no
    | .undecided qs => .undecided qs
  | .no => cancelExpLoop η₀ b rde (c.natDegree + 2) c n 0
  | .undecided =>
    match cancelExpLoop η₀ b rde (c.natDegree + 2) c n 0 with
    | .no => .undecided [ask b]
    | .undecided qs => .undecided (ask b :: qs)
    | o => o

set_option linter.unusedVariables false in
/-- **CancelExp's yes-branch integration** (U4): for `b = Dz/z + m·η₀`, `D(z·tᵐ·q) = z·tᵐ·c`,
integrated coefficientwise (`rde` for exponent `i + m ≠ 0`, `deriv` for `i + m = 0`); the free
constant is `0`; then `deg q ≤ n` is tested (a failure is a correct "no", review 2 I-4). -/
noncomputable def intExp {Q : Type*} (η₀ b : k) (m : ℤ) (z : k) (rde : k → k → Ans3 k Q)
    (deriv : k → Ans3 k Q) (c : k[X]) (n : ℤ) : Ans3 k[X] Q :=
  let coef (i : ℕ) : Ans3 k Q :=
    if c.coeff i = 0 then .some 0 else
    if (i : ℤ) + m = 0 then deriv (z * c.coeff i)
    else rde ((((i : ℤ) + m : ℤ) : k) * η₀) (z * c.coeff i)
  match Ans3.all ((List.range (c.natDegree + 1)).map coef) with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0 / z) * X ^ i
    if q = 0 ∨ (q.natDegree : ℤ) ≤ n then .some q else .none
  | .none => .none
  | .undecided qs => .undecided qs

/-- **`b = 0`: `Dq = c` in `k[t]`** (§5.12, p.175). -/
noncomputable def cancelExpZero {Q : Type*} (η₀ : k) (rde : k → k → Ans3 k Q)
    (deriv : k → Ans3 k Q) (c : k[X]) (n : ℤ) : SolOutU k[X] Q :=
  if c = 0 then .sol 0 else
  if n < (c.natDegree : ℤ) then .no else
  let coef (i : ℕ) : Ans3 k Q :=
    if c.coeff i = 0 then .some 0 else
    if i = 0 then deriv (c.coeff 0) else rde ((i : k) * η₀) (c.coeff i)
  match Ans3.all ((List.range (c.natDegree + 1)).map coef) with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0) * X ^ i
    if (𝒟 (C η₀ * X)) q = c then .sol q else .reject
  | .none => .no
  | .undecided qs => .undecided qs

end Model

/-! ## Executable -/

section Exec

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

/-- `D(s·tᵐ)` with `Dt = η₀·t`, executable. -/
def dMonoX (η₀ s : K) (m : ℕ) : Poly K := CompPoly.CPolynomial.C (s′ + (m : K) * η₀ * s) *
  CompPoly.CPolynomial.X ^ m

/-- The model's `D q` for `Dt = η₀·t`, executable (P4's `polyDM` with `η = η₀·t`). -/
def dPolyX (η₀ : K) (q : Poly K) : Poly K :=
  Poly.polyDM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) q

/-- **The "no" branch, executable.** -/
def cancelExpLoopX {Q : Type*} (η₀ b : K) (rde : K → K → Ans3 K Q) :
    ℕ → Poly K → ℤ → Poly K → SolOutU (Poly K) Q
  | 0, _, _, _ => .reject
  | fuel + 1, c, n, acc =>
    if c = 0 then .sol acc else
    if n < (c.natDegree : ℤ) then .no else
    match rde (b + (c.natDegree : K) * η₀) c.leadingCoeff with
    | .some s =>
      if s′ + (b + (c.natDegree : K) * η₀) * s = c.leadingCoeff then
        cancelExpLoopX η₀ b rde fuel
          (c - CompPoly.CPolynomial.C b * (CompPoly.CPolynomial.C s * CompPoly.CPolynomial.X ^
            c.natDegree) - dMonoX η₀ s c.natDegree)
          ((c.natDegree : ℤ) - 1)
          (acc + CompPoly.CPolynomial.C s * CompPoly.CPolynomial.X ^ c.natDegree)
      else .reject
    | .none => .no
    | .undecided qs => .undecided qs

/-- **PolyRischDECancelExp (p.213), executable.** -/
def cancelExpStageX {Q : Type*} (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    (intAns : Ans3 (Poly K) Q) (rde : K → K → Ans3 K Q) (c : Poly K) (n : ℤ) :
    SolOutU (Poly K) Q :=
  match ansb with
  | .yes m z =>
    if yesOkX η₀ b (.yes m z) = false then .reject else
    match intAns with
    | .some q =>
      if (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ dPolyX η₀ q + CompPoly.CPolynomial.C b * q = c then
        .sol q
      else .reject
    | .none => .no
    | .undecided qs => .undecided qs
  | .no => cancelExpLoopX η₀ b rde (c.natDegree + 2) c n 0
  | .undecided =>
    match cancelExpLoopX η₀ b rde (c.natDegree + 2) c n 0 with
    | .no => .undecided [ask b]
    | .undecided qs => .undecided (ask b :: qs)
    | o => o

set_option linter.unusedVariables false in
/-- `intExp`, executable. -/
def intExpX {Q : Type*} (η₀ b : K) (m : ℤ) (z : K) (rde : K → K → Ans3 K Q)
    (deriv : K → Ans3 K Q) (c : Poly K) (n : ℤ) : Ans3 (Poly K) Q :=
  let coef (i : ℕ) : Ans3 K Q :=
    if c.coeff i = 0 then .some 0 else
    if (i : ℤ) + m = 0 then deriv (z * c.coeff i)
    else rde ((((i : ℤ) + m : ℤ) : K) * η₀) (z * c.coeff i)
  match Ans3.all ((List.range (c.natDegree + 1)).map coef) with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1),
      CompPoly.CPolynomial.C (vs.getD i 0 / z) * CompPoly.CPolynomial.X ^ i
    if q = 0 ∨ (q.natDegree : ℤ) ≤ n then .some q else .none
  | .none => .none
  | .undecided qs => .undecided qs

/-- `cancelExpZero`, executable. -/
def cancelExpZeroX {Q : Type*} (η₀ : K) (rde : K → K → Ans3 K Q)
    (deriv : K → Ans3 K Q) (c : Poly K) (n : ℤ) : SolOutU (Poly K) Q :=
  if c = 0 then .sol 0 else
  if n < (c.natDegree : ℤ) then .no else
  let coef (i : ℕ) : Ans3 K Q :=
    if c.coeff i = 0 then .some 0 else
    if i = 0 then deriv (c.coeff 0) else rde ((i : K) * η₀) (c.coeff i)
  match Ans3.all ((List.range (c.natDegree + 1)).map coef) with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1),
      CompPoly.CPolynomial.C (vs.getD i 0) * CompPoly.CPolynomial.X ^ i
    if dPolyX η₀ q = c then .sol q else .reject
  | .none => .no
  | .undecided qs => .undecided qs

end Exec

/-! ## Agreement -/

section Agree

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

theorem toPoly_dMonoX (η₀ s : K) (m : ℕ) :
    τ (dMonoX η₀ s m) = (𝒟 (C η₀ * X)) (C s * X ^ m) := by
  rw [implicitDeriv_C_mul_X_pow, dMonoX, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]

theorem toPoly_dPolyX (η₀ : K) (q : Poly K) : τ (dPolyX η₀ q) = (𝒟 (C η₀ * X)) (τ q) := by
  rw [dPolyX, Poly.toPoly_polyDM, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
    CompPoly.CPolynomial.X_toPoly]

/-- **The executable loop computes the model loop.** -/
theorem cancelExpLoopX_agree {Q : Type*} (η₀ b : K) (rde : K → K → Ans3 K Q) :
    ∀ (fuel : ℕ) (c : Poly K) (n : ℤ) (acc : Poly K),
      (cancelExpLoopX η₀ b rde fuel c n acc).map τ = cancelExpLoop η₀ b rde fuel (τ c) n (τ acc)
  | 0, _, _, _ => rfl
  | fuel + 1, c, n, acc => by
    have hc : (τ c = 0) ↔ c = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff c
    rw [cancelExpLoopX, cancelExpLoop]
    simp only [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly,
      hc]
    split_ifs with h1 h2
    · rfl
    · rfl
    · generalize rde _ _ = r
      cases r with
      | some s =>
        dsimp only
        split_ifs with h3
        · rw [cancelExpLoopX_agree η₀ b rde fuel]
          congr 1
          · rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_sub,
              CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_mul,
              CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly,
              CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, toPoly_dMonoX]
          · rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
              CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
              CompPoly.CPolynomial.X_toPoly]
        · rfl
      | none => rfl
      | undecided qs => rfl

/-- **The executable stage computes the model stage** (the integration answer through `toPoly`). -/
theorem cancelExpStageX_agree {Q : Type*} (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    (intAns : Ans3 (Poly K) Q) (rde : K → K → Ans3 K Q) (c : Poly K) (n : ℤ) :
    (cancelExpStageX ask η₀ b ansb intAns rde c n).map τ =
      cancelExpStage ask η₀ b ansb (intAns.map τ) rde (τ c) n := by
  have hloop : (cancelExpLoopX η₀ b rde (c.natDegree + 2) c n 0).map τ =
      cancelExpLoop η₀ b rde ((τ c).natDegree + 2) (τ c) n 0 := by
    have := cancelExpLoopX_agree η₀ b rde (c.natDegree + 2) c n 0
    rw [CompPoly.CPolynomial.toPoly_zero] at this
    rw [this, CompPoly.CPolynomial.natDegree_toPoly]
  cases ansb with
  | yes m z =>
    simp only [cancelExpStageX, cancelExpStage, yesOkX_eq]
    split_ifs with h
    · rfl
    · cases intAns with
      | some q =>
        simp only [Ans3.map]
        have hq0 : (τ q = 0) ↔ q = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff q
        have he : (dPolyX η₀ q + CompPoly.CPolynomial.C b * q = c) ↔
            ((𝒟 (C η₀ * X)) (τ q) + C b * τ q = τ c) := by
          rw [← toPoly_dPolyX, ← CompPoly.CPolynomial.C_toPoly, ← CompPoly.CPolynomial.toPoly_mul,
            ← CompPoly.CPolynomial.toPoly_add]
          exact (CompPoly.CPolynomial.toPoly_inj).symm
        simp only [← CompPoly.CPolynomial.natDegree_toPoly, hq0, he]
        split_ifs <;> rfl
      | none => rfl
      | undecided qs => rfl
  | no => exact hloop
  | undecided =>
    simp only [cancelExpStageX, cancelExpStage]
    rw [← hloop]
    generalize cancelExpLoopX η₀ b rde (c.natDegree + 2) c n 0 = r
    cases r <;> rfl

lemma toPoly_sum_C_mul_X_pow (N : ℕ) (g : ℕ → K) :
    τ (∑ i ∈ Finset.range N, CompPoly.CPolynomial.C (g i) * CompPoly.CPolynomial.X ^ i) =
      ∑ i ∈ Finset.range N, C (g i) * X ^ i := by
  rw [← CompPoly.CPolynomial.toPolyRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, CompPoly.CPolynomial.toPolyRingHom_apply,
    CompPoly.CPolynomial.toPolyRingHom_apply, CompPoly.CPolynomial.C_toPoly,
    CompPoly.CPolynomial.X_toPoly]

/-- **`intExpX` computes `intExp`.** -/
theorem intExpX_agree {Q : Type*} (η₀ b : K) (m : ℤ) (z : K) (rde : K → K → Ans3 K Q)
    (deriv : K → Ans3 K Q) (c : Poly K) (n : ℤ) :
    (intExpX η₀ b m z rde deriv c n).map τ = intExp η₀ b m z rde deriv (τ c) n := by
  unfold intExpX intExp
  simp only [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.coeff_toPoly]
  generalize Ans3.all _ = r
  cases r with
  | some vs =>
    dsimp only
    rw [← toPoly_sum_C_mul_X_pow]
    have h0 := CompPoly.CPolynomial.toPoly_eq_zero_iff
      (∑ i ∈ Finset.range (c.natDegree + 1),
        CompPoly.CPolynomial.C (vs.getD i 0 / z) * CompPoly.CPolynomial.X ^ i)
    simp only [← CompPoly.CPolynomial.natDegree_toPoly, h0]
    split_ifs <;> rfl
  | none => rfl
  | undecided qs => rfl

/-- **`cancelExpZeroX` computes `cancelExpZero`.** -/
theorem cancelExpZeroX_agree {Q : Type*} (η₀ : K) (rde : K → K → Ans3 K Q)
    (deriv : K → Ans3 K Q) (c : Poly K) (n : ℤ) :
    (cancelExpZeroX η₀ rde deriv c n).map τ = cancelExpZero η₀ rde deriv (τ c) n := by
  have hc : (τ c = 0) ↔ c = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff c
  unfold cancelExpZeroX cancelExpZero
  simp only [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.coeff_toPoly, hc]
  split_ifs
  · rfl
  · rfl
  · generalize Ans3.all _ = r
    cases r with
    | some vs =>
      dsimp only
      rw [← toPoly_sum_C_mul_X_pow, ← toPoly_dPolyX]
      have he := (CompPoly.CPolynomial.toPoly_inj (p := dPolyX η₀ (∑ i ∈ Finset.range
        (c.natDegree + 1), CompPoly.CPolynomial.C (vs.getD i 0) * CompPoly.CPolynomial.X ^ i))
        (q := c))
      simp only [he]
      split_ifs <;> rfl
    | none => rfl
    | undecided qs => rfl

end Agree

end Risch.Exp
