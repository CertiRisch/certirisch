import Risch.P11b.Switch

/-!
# The tower-regularity check (ADR 0006, D1–D4; signed off 2026-11-06)

Moved from the signed-off ADR 0006 draft v4 (`notes/decisions/0006-structure-theorems.md`,
Appendix A) unchanged, on branch `structure-descent`.

* **D1** `Tower.theta`, `Tower.rad`, `Tower.w`: per step `i`, `θᵢ` (`tᵢ` for `log u`, `b` for
  `exp b`), `ρᵢ` (`u` for `log u`, `tᵢ` for `exp b`) and `wᵢ = Dθᵢ = Dρᵢ/ρᵢ`, all lifted to the
  top level (Bronstein (9.6)–(9.7), p.282).
* **D2** `flatQ`, `spanQ`, `combQ`: exact ℚ-span membership in `Lvl k`.
* **D3** `TowerCheck`, `stepTarget`, `stepFrom`, `stepCheck`, `checkTower`: bottom-up, with
  witnesses; the obligations S0c, S0d, S0e and `RatFn.ofPoly_isReduced` are proved here.
* **D4** `rischV`: `invalidTower` from `checkTower`, else the unchecked run `risch'` (signed-off
  text change at the switch, 2026-11-06: the branch named `risch`, which was `risch'` by `rfl`).
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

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

/-- A polynomial over denominator `1` is reduced (obligation; `sorry` in the draft). -/
theorem RatFn.ofPoly_isReduced {K : Type} [Field K] [DecidableEq K] (p : Poly K) :
    (RatFn.ofPoly p).IsReduced := by
  refine ⟨?_, ?_⟩
  · show (1 : Poly K).monic = true
    rw [CompPoly.CPolynomial.monic_toPoly_iff, CompPoly.CPolynomial.toPoly_one]
    exact Polynomial.monic_one
  · show CompPoly.CPolynomial.gcdMonic p 1 = 1
    exact Poly.gcdMonic_eq_one_of_bezout (u := 0) (v := 1) (by simp)

/-- **The exp witness `tᴺ/z`, built as the polynomial `z⁻¹·Xᴺ`** (review L-2: `Frac` powers
normalize at every product; building `t¹⁵` at level 3 that way took 229 s, this takes about 6 s). -/
def expWitness {k : ℕ} (N : ℕ) (z : Lvl k) : Lvl (k + 1) :=
  toL (⟨RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹), RatFn.ofPoly_isReduced _⟩ :
    Frac (Lvl k))

/-- **S0d.** The witness is `tᴺ/z`. (v3: no `z ≠ 0`. At `z = 0` both sides are `0`: `0⁻¹ = 0`,
`monomial N 0 = 0`, and `tᴺ/0 = 0`; `#guard`ed below.) -/
theorem expWitness_eq {k : ℕ} (N : ℕ) (z : Lvl k) :
    expWitness N z = Lvl.t k ^ N / Lvl.up z := by
  apply Frac.toRF_injective
  show (RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹)).toRatFunc =
    Frac.toRF ((Frac.X : Frac (Lvl k)) ^ N / Frac.C z)
  rw [Frac.toRF_div, Frac.toRF_npow, Frac.toRF_X, Frac.toRF_C, RatFn.toRatFunc_def]
  show algebraMap _ (RatFunc (Lvl k)) (CompPoly.CPolynomial.monomial N z⁻¹).toPoly /
      algebraMap _ (RatFunc (Lvl k)) (1 : Poly (Lvl k)).toPoly = _
  rw [CompPoly.CPolynomial.monomial_toPoly, CompPoly.CPolynomial.toPoly_one, map_one, div_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, map_inv₀, div_eq_mul_inv, mul_comm]

/-- **S0c.** If `N·b′ = z′/z` one level down, then `tᴺ/z` is a constant of `T.snoc (exp b)`.
(Used inside `stepFrom`; review L-2. v3: no `z ≠ 0`; at `z = 0` the witness is `0` by S0d.) -/
theorem D_expWitness_eq_zero {k : ℕ} (T : Tower k) (b : Lvl k) (N : ℕ) (z : Lvl k)
    (h : ((N : ℤ) : Lvl k) * T.D b = T.D z / z) :
    (T.snoc (.exp b)).D (expWitness N z) = 0 := by
  rw [expWitness_eq]
  by_cases hz : z = 0
  · rw [hz, map_zero, div_zero, map_zero]
  · have hz' : Lvl.up z ≠ 0 := (map_ne_zero _).mpr hz
    have hpow : (T.snoc (.exp b)).D (Lvl.t k ^ N) =
        Lvl.up ((N : Lvl k) * T.D b) * Lvl.t k ^ N := by
      rw [Derivation.leibniz_pow, Tower.D_exp_t, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
      rcases N with _ | N
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h' : (N : Lvl k) * T.D b * z = T.D z := by
      rw [Int.cast_natCast] at h
      rw [h, div_mul_cancel₀ _ hz]
    rw [Derivation.leibniz_div, hpow, Tower.D_up, smul_eq_mul, smul_eq_mul, ← h', map_mul,
      map_mul]
    field_simp
    simp only [map_mul]
    ring

/-- **S0e.** The exp witness is not rational: `tᴺ = up(q·z)` is impossible for `N ≠ 0`
(transcendence of `t`; `t_zpow_ne_up`, now `private` in `Risch/Tower/RegularIff.lean`, made
public), and `tᴺ/z ≠ 0` for `z ≠ 0`. This is `stepFrom`'s exp-branch `not_rat` obligation (v3). -/
theorem expWitness_not_rat {k : ℕ} (N : ℕ) (hN : N ≠ 0) (z : Lvl k) (hz : z ≠ 0) (q : ℚ) :
    expWitness N z ≠ (q : Lvl (k + 1)) := by
  rw [expWitness_eq]
  intro h
  have hz' : Lvl.up z ≠ 0 := (map_ne_zero _).mpr hz
  apply t_zpow_ne_up (m := (N : ℤ)) (by exact_mod_cast hN) ((q : Lvl k) * z)
  rw [zpow_natCast, map_mul, map_ratCast, ← h, div_mul_cancel₀ _ hz']

/-- **D3.** What a step asks the span: `u′/u` for `log u`, `b′` for `exp b`. -/
def stepTarget {k : ℕ} (T : Tower k) : Step k → Lvl k
  | .log u _ => T.D u / u
  | .exp b => T.D b

/-- **D3, the step logic**, given the span result `r?` for `stepTarget T s` (v3: an argument, so a
forged span answer can be fed in, rule 9b). `none` means "not in the span": `regular`. A `some r`
is re-checked: the identity is decided before any `relation` is built, and a wrong `r` gives
`failed` (S6c). -/
def stepFrom {k : ℕ} (T : Tower k) : (s : Step k) → Option (Fin k → ℚ) → TowerCheck (T.snoc s)
  | _, none => .regular
  | .log u _, some r =>
      let v := combQ r T.theta
      if h : T.D v = T.D u / u then
        .relation
          { a := Lvl.t k - Lvl.up v
            deriv_eq := by rw [map_sub, Tower.D_log_t, Tower.D_up, h, sub_self]
            not_rat := fun q hq => Lvl.t_ne_up (v + (q : Lvl k))
              (by rw [map_add, map_ratCast, ← hq]; ring) }
      else .failed
  | .exp b, some r =>
      let N : ℕ := denL r
      let z := radProd (fun j => ((N : ℚ) * r j).num) T.rad
      if hz : z ≠ 0 then
        -- the identity `N·b′ = z′/z` is decided one level down (review L-2: deciding
        -- `D(tᴺ/z) = 0` at the top level took 304 s on a 3-level control); S0c turns it into
        -- `D(tᴺ/z) = 0`
        if h : ((N : ℤ) : Lvl k) * T.D b = T.D z / z then
          .relation
            { a := expWitness N z
              deriv_eq := D_expWitness_eq_zero T b N z h
              not_rat := expWitness_not_rat N (denL_pos r).ne' z hz }
        else .failed
      else .failed

/-- **D3, one step**, on a tower already known to be regular: is `T.snoc s` regular? -/
def stepCheck {k : ℕ} (T : Tower k) (s : Step k) : TowerCheck (T.snoc s) :=
  stepFrom T s (spanQ T.w (stepTarget T s))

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
  | .regular => risch' T f

end Risch
