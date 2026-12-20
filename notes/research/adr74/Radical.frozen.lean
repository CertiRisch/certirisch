import Risch.Display.Core

/-!
# ADR 0074 part 2: the radical encoding `ℚ(x)[y]/(yⁿ − p)` (frozen draft, for sign-off)

`y` is the display's radical `p^(1/n)`, read as `rpow` (defined for `p > 0`, ADR 0072's F1-E2: the status says
"where p(x) > 0"). An element is its coefficients `c₀, …, c_{n−1} ∈ ℚ(x)`; products reduce by `yⁿ = p`. Inverses of
elements involving `y` are **witnesses** (`wit`), checked by multiplying (rule 9c: any witness that passes is
correct; no gcd in the check). The witnesses' denominators are denominators the encoding introduces (decision 2): the
reading theorem asks them to be nonzero (`witConds`), and the status line names them.

Definitions for sign-off: D-4 `RElt` and its operations, `encQ`, `radOf`, `encR`, `witConds`, D-5R `checkR`, and the
evaluations `evalQ`, `evalR`. Statements: D-S2R `encR_sound`, D-S3R `checkR_antiderivOn`.
-/

namespace Risch.Display

open Risch Risch.Printed

/-- **D-4.** An element of `ℚ(x)[y]/(yⁿ − p)`: coefficients of `1, y, …` (missing ones are `0`). -/
abbrev RElt := List (Lvl 0)

namespace RElt

def coef (v : RElt) (i : ℕ) : Lvl 0 := v.getD i 0

def add (v w : RElt) : RElt := (List.range (max v.length w.length)).map fun i => v.coef i + w.coef i

def neg (v : RElt) : RElt := v.map (- ·)

/-- The product, reduced by `yⁿ = p`: `yⁱ·yʲ = p·y^{i+j−n}` when `i + j ≥ n` (`i, j < n`). -/
def mul (n : ℕ) (p : Lvl 0) (v w : RElt) : RElt :=
  (List.range n).map fun k =>
    ((List.range n).map fun i => ((List.range n).map fun j =>
      if (i + j) % n = k then v.coef i * w.coef j * (if n ≤ i + j then p else 1) else 0).sum).sum

def pow (n : ℕ) (p : Lvl 0) (v : RElt) : ℕ → RElt
  | 0 => [1]
  | m + 1 => mul n p (pow n p v m) v

/-- Equality in the quotient: the first `n` coefficients agree (`n ≥ 1`). -/
def eqR (n : ℕ) (v w : RElt) : Bool := (List.range n).all fun i => v.coef i == w.coef i

/-- `y`-free: only `c₀` may be nonzero. -/
def yFree (n : ℕ) (v : RElt) : Bool := (List.range n).all fun i => i == 0 || v.coef i == 0

end RElt

/-- **D-4.** A rational function of `x` (no radical): `x`, constants, `+ · − ⁻¹`, integer powers. -/
def encQ : DExpr → Option (Lvl 0)
  | .x => some (Lvl.x 0)
  | .rat c => some (c : Lvl 0)
  | .add a b => do pure ((← encQ a) + (← encQ b))
  | .mul a b => do pure ((← encQ a) * (← encQ b))
  | .neg a => (- ·) <$> encQ a
  | .inv a => (·⁻¹) <$> encQ a
  | .zpow a k => (· ^ k) <$> encQ a
  | _ => none

/-- **D-4.** The radical of a formula: the first `rpow a q` with `a` rational in `x` and `q ∉ ℤ`, as `(p, n)` with
`n = q`'s denominator. -/
def radOf : DExpr → Option (Lvl 0 × ℕ)
  | .rpow a q => if q.den ≠ 1 then (encQ a).map (·, q.den) else radOf a
  | .add a b | .mul a b => (radOf a).orElse fun _ => radOf b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .abs a | .arctan a | .arcsin a => radOf a
  | _ => none

/-- **D-4.** The encoding into `ℚ(x)[y]/(yⁿ − p)`: rational functions of `x`, `+ · −`, integer powers, `p^(m/n)` as
`p^⌊m/n⌋·y^(m mod n)`, and inverses (of a `y`-free element in `ℚ(x)`; of any other through a witness in `wit` whose
product with it is `1`); `none` otherwise. -/
def encR (n : ℕ) (p : Lvl 0) (wit : List RElt) : DExpr → Option RElt
  | .x => some [Lvl.x 0]
  | .rat c => some [(c : Lvl 0)]
  | .add a b => do pure (RElt.add (← encR n p wit a) (← encR n p wit b))
  | .mul a b => do pure (RElt.mul n p (← encR n p wit a) (← encR n p wit b))
  | .neg a => RElt.neg <$> encR n p wit a
  | .inv a => do
      let u ← encR n p wit a
      if RElt.yFree n u then pure [(u.coef 0)⁻¹]
      else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]
  | .zpow a k => do
      let u ← encR n p wit a
      if 0 ≤ k then pure (RElt.pow n p u k.toNat)
      else
        let v ← if RElt.yFree n u then some [(u.coef 0)⁻¹] else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]
        pure (RElt.pow n p v (-k).toNat)
  | .rpow a q => do
      let c ← encQ a
      if c = p ∧ (q * n).den = 1 then
        let m := (q * n).num
        pure ((List.range (m % n).toNat).map (fun _ => (0 : Lvl 0)) ++ [p ^ (m / n)])
      else if q.den = 1 then pure [c ^ q.num] else none
  | _ => none

/-- **D-4.** The denominators the witnesses introduce: each coefficient's reduced denominator must not vanish
(decision 2; for Chebyshev's answer the witness is the conjugate unit, whose coefficients are polynomials). -/
def witConds (wit : List RElt) : List Cond := wit.flatMap fun v => v.map Cond.denNe0

/-- **D-5R.** The radical check: no root sums, a radical `p^(1/n)` (`n ≥ 2`, `p ≠ 0`) from the display or the
integrand, and the display's derivative and the integrand with the same encoding. -/
def checkR (d : DForm) (fD : DExpr) (wit : List RElt) : Bool :=
  d.sums.isEmpty &&
    match (radOf (derivD d.main)).orElse fun _ => radOf fD with
    | none => false
    | some (p, n) =>
      decide (2 ≤ n) && decide (p ≠ 0) &&
      match encR n p wit (derivD d.main), encR n p wit fD with
      | some u, some v => RElt.eqR n u v
      | _, _ => false

/-- The value of `c ∈ ℚ(x)` at `t`: reduced numerator over reduced denominator. -/
noncomputable def evalQ (c : Lvl 0) (t : ℝ) : ℝ :=
  ((show Frac ℚ from c).1.num : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t /
    ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t

/-- The value of `v` at `t`, with `y = p(t)^(1/n)`. -/
noncomputable def evalR (n : ℕ) (p : Lvl 0) (t : ℝ) (v : RElt) : ℝ :=
  ((List.range n).map fun i => evalQ (v.coef i) t * Real.rpow (evalQ p t) ((1 : ℝ) / n) ^ i).sum

/-- **D-S2R.** Where every condition of `a` and of the witnesses holds and `p(t) > 0`, the encoding's value is `a`'s. -/
theorem encR_sound (env : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) {p : Lvl 0} {wit : List RElt} {a : DExpr} {v : RElt}
    (h : encR n p wit a = some v) (t : ℝ) (hd : CondsAt env t (defCond a)) (hw : CondsAt env t (witConds wit))
    (hp : 0 < evalQ p t) (hpd : Cond.Holds env t (.denNe0 p)) : evalR n p t v = a.val env t := by
  sorry

/-- **D-S3R, the reading.** If the radical check passes, the display is an antiderivative of the integrand on every set
where the conditions of the display, of the integrand and of the witnesses hold. -/
theorem checkR_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {wit : List RElt} (h : checkR d fD wit = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD) ∧
      CondsAt env t (witConds wit)) :
    d.AntiderivOn env (fun t => fD.val env t) I := by
  sorry

end Risch.Display
