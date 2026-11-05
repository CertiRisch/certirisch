import Risch

/-!
# P10c totality: current behaviour and the tests the part-2 statements need

- **`notYetImplemented`** (Q2 until P11a; `risch_ne_unknown_of_logTower` needs `T.IsLogTower`):
  since P11a's switch only a log step above an exp step (`ℚ(x)(eˣ)(log x)`, U2) answers
  `unknown .notYetImplemented`; `ℚ(x)(eˣ)` now answers `integral` (ADR 0005 "P11a status 6").
  **Control:** the log tower `ℚ(x)(log x)` answers `integral` on the same kind of input.
- **The rational reader on rationals** (`lvlToRat_ratCast`, part 2 item 1) at levels 0–2,
  with negative controls (`x`, `t` and `x + 1/2` are not read as rationals).
- **(b′) targets** (found by the P10c fuzz batch, ADR 0005 "P10c status 6"): three integrands
  whose non-rational residues have gcds of different degrees at the roots of one squarefree
  factor. The current producer meets a zero divisor modulo the reducible `R` and answers
  `unknown .internalError` before the (b′) producer; with it they answer `integral` (the
  certificate is checked by `risch`).
-/

namespace Risch.Test.P10cTotality

open Risch Risch.Run

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x

-- exp towers (`notYetImplemented` before P11a's switch)
def Texp : Tower 1 := T0.snoc (.exp x)

section L3
open scoped Differential Risch

/-- `x′ = 1` is not the logarithmic derivative of a radical of `ℚ(x)` (Bronstein SI-I Def. 3.4.3,
p.97; via `not_isLogDerivRadical_algebraMap_polynomial`). -/
theorem not_isLogDerivRadical_D_x :
    letI : Differential (Lvl 0) := ⟨T0.D⟩
    ¬ IsLogDerivRadical (T0.D x) := by
  let _ : Differential (Lvl 0) := ⟨T0.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ w : Lvl 0, Frac.toRF (T0.D w) = (Frac.toRF w)′ := fun w => by
    have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
        (Frac.toRF w) := Frac.toRF_derivation _ w
    rw [Frac.tpRF_C, map_one] at h1
    refine h1.trans ?_
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have hx : Frac.toRF (T0.D x) = 1 := by
    rw [hD]; erw [Frac.toRF_X]; exact deriv_X
  have h' : Frac.toRF ((n : Lvl 0) * T0.D x) = Frac.toRF (T0.D v / v) := congrArg Frac.toRF h
  have hmul : ∀ a b : Lvl 0, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hdiv : ∀ a b : Lvl 0, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hint : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n
  have e1 : Frac.toRF ((n : Lvl 0) * T0.D x) = (n : RatFunc ℚ) := by
    rw [hmul, hint, hx, mul_one]
  have e2 : Frac.toRF (T0.D v / v) = (Frac.toRF v)′ / Frac.toRF v := by
    rw [hdiv, hD]
  rw [map_one, mul_one]
  exact e1.symm.trans (h'.trans e2)

/-- **`Texp` is regular** (v0.5 review L-3), so the `notYetImplemented` controls below show that
`hT : T.IsLogTower` is needed *given* `hreg` (`IsRegularTower.snoc_exp`). -/
theorem isRegularTower_Texp : IsRegularTower Texp :=
  IsRegularTower.base.snoc_exp not_isLogDerivRadical_D_x

end L3

def θ : Lvl 1 := Lvl.t 0
-- before P11a's switch both were `notYetImplemented` (an exp step, Q2). Now (ADR 0005 "P11a
-- status 6", switch table): `∫ eˣ = eˣ` and `∫ e^{−x} = −e^{−x}`, `integral` with certificates that
-- pass `checkTowerIntegral`. Log-above-exp towers (`Tel` below) were `notYetImplemented` until
-- P11b's switch (ADR 0005 "P11b status 4", switch table); now `risch_ne_internal` holds on every
-- regular tower
#guard kind (risch Texp θ) == "integral"
#guard match risch Texp θ with | .integral c _ => decide (c.v = θ) | _ => false
#guard kind (risch Texp (1 / θ)) == "integral"
#guard match risch Texp (1 / θ) with | .integral c _ => decide (c.v = -1 / θ) | _ => false
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
#guard kind (risch Tel (Lvl.t 1)) == "integral"
#guard match risch Tel (Lvl.t 1) with
  | .integral c _ => decide (c.v = Lvl.up (Lvl.up x) * Lvl.t 1 - Lvl.up (Lvl.up x)) | _ => false
-- control: the log tower is not `unknown`
#guard kind (risch T1 t) == "integral"
#guard kind (risch T1 (1 / t)) == "notElementary"

-- the rational reader on rationals, and on non-rationals
#guard [0, 1, -3, 2 / 7].all fun q : ℚ => lvlToRat 0 (q : Lvl 0) == some q
#guard [0, 1, -3, 2 / 7].all fun q : ℚ => lvlToRat 1 (q : Lvl 1) == some q
#guard [0, 1, -3, 2 / 7].all fun q : ℚ => lvlToRat 2 (q : Lvl 2) == some q
#guard lvlToRat 0 x == none
#guard lvlToRat 1 t == none
#guard lvlToRat 1 (X + 1 / 2) == none
#guard lvlToRat 0 (x / x) == some 1

-- (b′) targets: `internalError` before the (b′) producer; now `integral` (merge condition)
#guard kind (risch T0 (1 / (x ^ 2 - 2) + 1 / ((x - 1) ^ 2 - 2) + 1 / (x ^ 2 - 3))) ==
  "integral"
#guard kind (risch T0 (1 / (x ^ 2 - 2) + 1 / ((x - 1) ^ 2 - 2) + 1 / (x ^ 2 - 8))) ==
  "integral"
#guard kind (risch T1 ((1 / X) * (1 / (t ^ 2 - 2) + 1 / ((t - 1) ^ 2 - 2) + 1 / (t ^ 2 - 3)))) ==
  "integral"
-- controls: the same shapes without the mismatch answer `integral`
#guard kind (risch T0 (1 / (x ^ 2 - 2) + 1 / ((x - 1) ^ 2 - 2))) == "integral"
#guard kind (risch T1 ((1 / X) * (1 / (t ^ 2 - 2) + 1 / ((t - 1) ^ 2 - 2)))) == "integral"

end Risch.Test.P10cTotality
