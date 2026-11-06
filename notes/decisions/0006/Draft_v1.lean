import Risch

/-!
# ADR 0006 draft v1: the tower-regularity check (Bronstein Ch. 9 by tower descent)

Scratch draft for sign-off. Definitions are executable and tested below. Statements end in
`sorry`. Nothing here is on `main`.

* **D1** `Tower.theta`, `Tower.rad`, `Tower.w`: per step `i`, `θᵢ` (`tᵢ` for `log u`, `b` for
  `exp b`), `ρᵢ` (`u` for `log u`, `tᵢ` for `exp b`) and `wᵢ = Dθᵢ = Dρᵢ/ρᵢ`, all lifted to the
  top level (Bronstein (9.6)–(9.7), p.282).
* **D2** `flatQ`, `spanQ`: exact ℚ-span membership in `Lvl k` (no derivation; any tower).
* **D3** `TowerCheck`, `checkTower`: bottom-up; at the first step where `u′/u` (log) or `b′` (exp)
  lies in the ℚ-span of the `wᵢ` below, a new constant built from the span witness.
* **D4** `rischV`: `invalidTower` from `checkTower`, else `risch`.
* **S1** `structure_radical` (Thm 9.3.1, constants ℚ, radical form); **S2/S3** Cor. 9.3.1 (i)/(ii)
  on towers; **S4–S7** the specs of D2–D3; **H1–H6** the headlines without `IsRegularTower`.
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

universe u

namespace Risch

/-! ## D1: the step data -/

/-- **D1.** `θᵢ` at the top level: `tᵢ` for a log step, `b` for an exp step `exp b`. -/
def Tower.theta : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.theta i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up b) fun i => Lvl.up (T.theta i)

/-- **D1.** `ρᵢ` at the top level: `u` for a log step `log u`, `tᵢ` for an exp step. Then
`wᵢ = Dρᵢ/ρᵢ`. -/
def Tower.rad : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up u) fun i => Lvl.up (T.rad i)
  | _, .snoc T (.exp _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.rad i)

/-- **D1.** `wᵢ` at the top level: `u′/u` for `log u`, `b′` for `exp b` (each computed at its own
level, then lifted). -/
def Tower.w : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up (T.D u / u)) fun i => Lvl.up (T.w i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up (T.D b)) fun i => Lvl.up (T.w i)

/-! ## D2: ℚ-span membership -/

/-- **D2.** ℚ-rows of a family: `Σ rⱼ vⱼ = 0` iff `r` is orthogonal to every row (S4). Level 0
clears denominators in `ℚ(x)`; level `k+1` clears them in `Lvl k` and recurses on the rows. -/
def flatQ : (k : ℕ) → {m : ℕ} → (Fin m → Lvl k) → List (Fin m → ℚ)
  | 0, _, v => (coeffRows fun j => (ofL0 (v j)).1).2
  | k + 1, _, v => ((coeffRows fun j => (ofL (v j)).1).2).flatMap (flatQ k)

/-- **D2.** Is `f` in the ℚ-span of `g`? `some r` with `Σ rⱼ gⱼ = f`, or `none` (an inconsistency
of the ℚ-system, S5). Exact on every level; no derivation is used. -/
def spanQ {k m : ℕ} (g : Fin m → Lvl k) (f : Lvl k) : Option (Fin m → ℚ) :=
  let rows := flatQ k (Fin.snoc g f)
  let A : Array (Array ℚ) := (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray
  let b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray
  match Linear.solveArr rows.length m A b with
  | .inl x => some (Linear.Arr.toVec m x)
  | .inr _ => none

/-- `Σ rⱼ gⱼ` with rational coefficients. -/
def combQ {k m : ℕ} (r : Fin m → ℚ) (g : Fin m → Lvl k) : Lvl k := ∑ j, (r j : Lvl k) * g j

/-! ## D3: the tower check -/

/-- **D3.** The tower check's answer: regular, a witnessed new constant, or a failed internal
check (proved impossible, S7). -/
inductive TowerCheck {n : ℕ} (T : Tower n) where
  | regular
  | relation (w : TowerRelation T)
  | failed

/-- A new constant stays a new constant one level up. -/
def TowerRelation.up {n : ℕ} {T : Tower n} (s : Step n) (w : TowerRelation T) :
    TowerRelation (T.snoc s) where
  a := Lvl.up w.a
  deriv_eq := by rw [Tower.D_up, w.deriv_eq, map_zero]
  not_rat q h := w.not_rat q (Lvl.up_injective (by rw [h, map_ratCast]))

/-- The common denominator of a rational vector. -/
def denL {m : ℕ} (r : Fin m → ℚ) : ℕ := (List.finRange m).foldr (fun j acc => Nat.lcm (r j).den acc) 1

theorem denL_pos {m : ℕ} (r : Fin m → ℚ) : 0 < denL r := by
  unfold denL
  induction (List.finRange m) with
  | nil => exact Nat.one_pos
  | cons j l ih => exact Nat.lcm_pos (r j).den_pos ih

/-- `∏ ρⱼ^{eⱼ}` with integer exponents. -/
def radProd {k m : ℕ} (e : Fin m → ℤ) (ρ : Fin m → Lvl k) : Lvl k := ∏ j, ρ j ^ e j

/-- **D3, one step**, on a tower already known to be regular: is `T.snoc s` regular? -/
def stepCheck {k : ℕ} (T : Tower k) : (s : Step k) → TowerCheck (T.snoc s)
  | .log u hu =>
    match spanQ T.w (T.D u / u) with
    | none => .regular
    | some r =>
      let v := combQ r T.theta
      if h : T.D v = T.D u / u then
        .relation
          { a := Lvl.t k - Lvl.up v
            deriv_eq := by rw [map_sub, Tower.D_log_t, Tower.D_up, h, sub_self]
            not_rat := fun q hq => Lvl.t_ne_up (v + (q : Lvl k))
              (by rw [map_add, map_ratCast, ← hq]; ring) }
      else .failed
  | .exp b =>
    match spanQ T.w (T.D b) with
    | none => .regular
    | some r =>
      let N : ℕ := denL r
      let z := radProd (fun j => ((N : ℚ) * r j).num) T.rad
      if hz : z ≠ 0 then
        let a := Lvl.t k ^ N / Lvl.up z
        if h : (T.snoc (.exp b)).D a = 0 then
          .relation
            { a := a
              deriv_eq := h
              -- `tᴺ = up (q·z)` is impossible for `N ≠ 0` (transcendence of `t`)
              not_rat := sorry }
        else .failed
      else .failed

/-- **D3.** The tower check, bottom-up: the first irregular step gives the witness. -/
def checkTower : {n : ℕ} → (T : Tower n) → TowerCheck T
  | 0, .base => .regular
  | _, .snoc T s =>
    match checkTower T with
    | .relation w => .relation (w.up s)
    | .failed => .failed
    | .regular => stepCheck T s

/-- **D4.** `risch` with the tower check: `invalidTower` on an irregular tower, else the P11b run. -/
def rischV {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match checkTower T with
  | .relation w => .invalidTower w
  | .failed => .unknown .internalError
  | .regular => risch T f

/-! ## Statements for sign-off -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S0a.** `wᵢ` is the derivative of `θᵢ`. -/
theorem Tower.D_theta {n : ℕ} (T : Tower n) (i : Fin n) : T.D (T.theta i) = T.w i := sorry

/-- **S0b.** `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0`. -/
theorem Tower.rad_spec {n : ℕ} (T : Tower n) (i : Fin n) :
    T.rad i ≠ 0 ∧ T.D (T.rad i) = T.w i * T.rad i := sorry

/-- **S1 (Thm 9.3.1, p.283, radical form, constants ℚ; by tower descent).** On a regular tower,
if `N·Dv = Du/u` with `N ≠ 0`, then `v + Σ rᵢθᵢ ∈ ℚ` for some `r ∈ ℚⁿ`. -/
theorem structure_radical {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (N : ℤ) (hN : N ≠ 0)
    (v u : Lvl n) (hu : u ≠ 0) (h : (N : Lvl n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (q : ℚ), v + combQ r T.theta = (q : Lvl n) := sorry

/-- **S2 (Cor. 9.3.1 (i), p.284, on towers).** On a regular tower, `u′/u` is a derivative iff it is
a ℚ-combination of the `wᵢ`. -/
theorem logDeriv_isDeriv_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (u : Lvl n)
    (hu : u ≠ 0) :
    (∃ v : Lvl n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQ r T.w := sorry

/-- **S3 (Cor. 9.3.1 (ii), p.284, on towers).** On a regular tower, `b′` is the logarithmic
derivative of a radical iff it is a ℚ-combination of the `wᵢ`. -/
theorem deriv_isLogDerivRadical_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (b : Lvl n) :
    (letI : Differential (Lvl n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQ r T.w := sorry

/-- **S4.** The rows of `flatQ` are exactly the ℚ-relations of the family. -/
theorem flatQ_spec (k : ℕ) {m : ℕ} (v : Fin m → Lvl k) (r : Fin m → ℚ) :
    combQ r v = 0 ↔ ∀ row ∈ flatQ k v, ∑ j, r j * row j = 0 := sorry

/-- **S5.** `spanQ` is exact, on every level. -/
theorem spanQ_spec {k m : ℕ} (g : Fin m → Lvl k) (f : Lvl k) :
    (∀ r, spanQ g f = some r → combQ r g = f) ∧
    (spanQ g f = none → ∀ r : Fin m → ℚ, combQ r g ≠ f) := sorry

/-- **S6a.** One step, over a regular tower: `regular` iff the extended tower is regular, and never
`failed`. (Over an irregular tower the answer says nothing; `checkTower` never asks then.) -/
theorem stepCheck_spec {k : ℕ} (T : Tower k) (hT : IsRegularTower T) (s : Step k) :
    (stepCheck T s = .regular ↔ IsRegularTower (T.snoc s)) ∧ stepCheck T s ≠ .failed := sorry

/-- **S6.** The check answers `regular` exactly on regular towers. -/
theorem checkTower_regular_iff {n : ℕ} (T : Tower n) :
    checkTower T = .regular ↔ IsRegularTower T := sorry

/-- **S7.** The check never fails. -/
theorem checkTower_ne_failed {n : ℕ} (T : Tower n) : checkTower T ≠ .failed := sorry

/-- **H1 (`risch_sound` without `IsRegularTower`).** Every answer holds in every realization. -/
theorem rischV_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischV T f).Holds ρ := sorry

/-- **H2.** `invalidTower` exactly on irregular towers. -/
theorem rischV_invalidTower_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ w, rischV T f = .invalidTower w) ↔ ¬ IsRegularTower T := sorry

/-- **H3 (`risch_ne_internal` without `IsRegularTower`).** -/
theorem rischV_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischV T f ≠ .unknown .notYetImplemented ∧ rischV T f ≠ .unknown .internalError := sorry

/-- **H4 (`risch_ne_unknown_of_logTower` without `IsRegularTower`).** -/
theorem rischV_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n)
    (r : UnknownReason T) : rischV T f ≠ .unknown r := sorry

/-- **H5 (`risch_unknown_sound` without `IsRegularTower`).** -/
theorem rischV_unknown_sound {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-- **H6 (`risch_unknown_iff` without `IsRegularTower`).** -/
theorem rischV_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := sorry

/-- **H7.** On a regular tower `rischV` is `risch` (so every v1 headline carries over). -/
theorem rischV_eq_risch {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (f : Lvl n) :
    rischV T f = risch T f := sorry

end Risch

/-! ## Controls (pre-sign-off checklist items 2–3, 5) -/

namespace Risch.Adr6Test

open Risch

def kindC {n : ℕ} {T : Tower n} : TowerCheck T → String
  | .regular => "regular"
  | .relation _ => "relation"
  | .failed => "failed"

/-- The witness, as the new constant itself. -/
def relA {n : ℕ} {T : Tower n} : TowerCheck T → Option (Lvl n)
  | .relation w => some w.a
  | _ => none

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def B : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
theorem hx : x ≠ 0 := Lvl.x_ne_zero 0
def X : Lvl 1 := Lvl.up x
def t1 : Lvl 1 := Lvl.t 0
theorem X_ne : X ≠ 0 := (map_ne_zero _).mpr hx

/-! ### D1 and D2 on small cases -/

def TL : Tower 1 := B.snoc (.log x hx)          -- ℚ(x)(log x)
def TE : Tower 1 := B.snoc (.exp x)             -- ℚ(x)(eˣ)
#guard TL.w 0 == 1 / X
#guard TE.w 0 == 1
#guard TL.theta 0 == t1
#guard TE.theta 0 == X
#guard decide (TL.D (TL.theta 0) = TL.w 0)
#guard decide (TE.D (TE.rad 0) = TE.w 0 * TE.rad 0)
-- spanQ: honest yes, honest no, zero target, empty family
#guard (spanQ TL.w (2 / X)).map (fun r => r 0) == some 2
#guard (spanQ TL.w (1 / (X + 1))) == none
#guard (spanQ TE.w (2 * X)).isNone
#guard (spanQ TL.w 0).map (fun r => r 0) == some 0
#guard (spanQ (k := 0) (Fin.elim0) (0 : Lvl 0)).isSome
#guard (spanQ (k := 0) (Fin.elim0) (1 : Lvl 0)).isNone
-- negative control: 1 = x·(1/x), a non-rational multiple of w₀
#guard (spanQ TL.w (1 : Lvl 1)).isNone

/-! ### D3: negative controls (irregular), each with its new constant checked -/

-- exp 0: t′ = 0
def T_exp0 : Tower 1 := B.snoc (.exp 0)
#guard kindC (checkTower T_exp0) == "relation"
-- log 1: t′ = 0
def T_log1 : Tower 1 := B.snoc (.log 1 one_ne_zero)
#guard kindC (checkTower T_log1) == "relation"
-- exp c, c ∈ ℚ: t′ = 0
def T_expc : Tower 1 := B.snoc (.exp 3)
#guard kindC (checkTower T_expc) == "relation"
-- log x, log x²: κ = t₂ − 2t₁ (Test/IrregularTower.lean)
def T_logx2 : Tower 2 := TL.snoc (.log (X ^ 2) (pow_ne_zero _ X_ne))
#guard kindC (checkTower T_logx2) == "relation"
#guard relA (checkTower T_logx2) == some (Lvl.t 1 - Lvl.up (2 * t1))
-- log x, log x (a repeated step)
def T_logxx : Tower 2 := TL.snoc (.log X X_ne)
#guard kindC (checkTower T_logxx) == "relation"
-- exp x, exp(x/2): t₂²/t₁
def T_exphalf : Tower 2 := TE.snoc (.exp (X / 2))
#guard kindC (checkTower T_exphalf) == "relation"
#guard relA (checkTower T_exphalf) == some (Lvl.t 1 ^ 2 / Lvl.up t1)
-- exp x, exp(−x): t₂·t₁ (a negative exponent)
def T_expneg : Tower 2 := TE.snoc (.exp (-X))
#guard relA (checkTower T_expneg) == some (Lvl.t 1 ^ 1 / Lvl.up (t1 ^ (-1 : ℤ)))
-- log x, exp(log x): t₂/x
def T_explog : Tower 2 := TL.snoc (.exp t1)
#guard relA (checkTower T_explog) == some (Lvl.t 1 / Lvl.up X)
-- log x, exp(log(x)/2): t₂²/x (the review's example)
def T_explog2 : Tower 2 := TL.snoc (.exp (t1 / 2))
#guard relA (checkTower T_explog2) == some (Lvl.t 1 ^ 2 / Lvl.up X)
-- exp x, log(eˣ): t₂ − x
def T_logexp : Tower 2 := TE.snoc (.log t1 (Lvl.t_ne_zero 0))
#guard relA (checkTower T_logexp) == some (Lvl.t 1 - Lvl.up X)
-- an irregular step below a regular one: the witness is lifted
def T_lift : Tower 3 := T_logx2.snoc (.exp (Lvl.up (Lvl.up x)))
#guard kindC (checkTower T_lift) == "relation"
-- every witness is a constant (D a = 0) and not rational
#guard [relA (checkTower T_logx2), relA (checkTower T_exphalf)].all Option.isSome

/-! ### D3: honest controls (regular) -/

#guard kindC (checkTower B) == "regular"
#guard kindC (checkTower TL) == "regular"
#guard kindC (checkTower TE) == "regular"
-- log x, log(x+1)
def T_logx1 : Tower 2 := TL.snoc (.log (X + 1) (by decide +kernel))
#guard kindC (checkTower T_logx1) == "regular"
-- exp x, exp(x²)
def T_expx2 : Tower 2 := TE.snoc (.exp (X ^ 2))
#guard kindC (checkTower T_expx2) == "regular"
-- exp x, log(eˣ + 1) (log over exp)
def T_logexp1 : Tower 2 := TE.snoc (.log (t1 + 1) (by decide +kernel))
#guard kindC (checkTower T_logexp1) == "regular"
-- log x, xˣ = exp(x·log x)
def T_xx : Tower 2 := TL.snoc (.exp (X * t1))
#guard kindC (checkTower T_xx) == "regular"

/-! ### Item 2, outside the call-site shape: `stepCheck` over an irregular tower

`stepCheck_spec` assumes the tower below is regular. Over `T_logx2` (irregular) the step
`exp x` alone looks regular, although the extended tower is not: the hypothesis is needed, and
`checkTower` never asks `stepCheck` above an irregular level. -/
#guard kindC (stepCheck T_logx2 (.exp (Lvl.up X))) == "regular"
#guard kindC (checkTower (T_logx2.snoc (.exp (Lvl.up X)))) == "relation"

/-! ### Path test (checklist item 5): `rischV` on the irregular tower of `Test/IrregularTower.lean`
answers `invalidTower`; on a regular tower it is `risch`. -/

def κ : Lvl 2 := Lvl.t 1 - 2 * Lvl.up t1
#guard kind (risch T_logx2 (κ / (Lvl.up X + 1))) == "notElementary"     -- v1's wrong answer
#guard kind (rischV T_logx2 (κ / (Lvl.up X + 1))) == "invalidTower"     -- fixed
#guard kind (rischV TL t1) == "integral"                                -- ∫ log x
#guard kind (rischV TE (Lvl.t 0 / X)) == "notElementary"                 -- ∫ eˣ/x

end Risch.Adr6Test
