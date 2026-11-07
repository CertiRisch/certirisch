import Risch

/-!
# The (b′) producer: tests T-1, T-2, T-3 (ADR 0005 P10c status 7; merge conditions)

- **T-1 (review H-2).** The counterexample to v1's `logPartB_isSome_iff`: over `BadQ` (`ℚ` with a
  reader that rejects `−1/8`), on F1 the trivial factor source meets the split `z² − 1/8`, whose
  read fails, so `logPartB` is `none`; the witness `[z² − 1/8, z² − 1/12]` needs no split and gives
  `some`. **Controls:** over `ℚ` (the correct reader) both give `some`, and the trivial run's split
  is exactly `z² − 1/8 | z² − 1/12`. This is why `logPartB_isSome` is stated on `Lvl n` (whose
  reader reads every rational, `lvlToRat_ratCast`).
- **T-2 (review L-1).** The split fuel: residues `1, 2, 2, 3, 3, 3` give gcds of degrees 1, 2, 3 at
  `z = 1, 2, 3`, so `rootSumsB` on `R = (z−1)(z−2)(z−3)` splits twice in a chain: fuel `deg R = 3`
  gives three leaves, fuel `2` gives `none` (negative control), fuel `4` three leaves. The same
  chain with **irrational** residues (nested quadratics, `z² = 1/8, 1/12, 1/20` with gcd degrees
  1, 2, 3) goes through `logPartB` with the trivial source: three root sums.
- **T-3 (review Q2).** Leaf-verifier forgeries, rejected by `rootOkG`: a leaf with the other
  leaf's `S`, and one leaf's `S` and evidence on the whole `rest`. **Control:** the honest leaves
  pass.
- **The `dynGcd` fuel counterexample (ADR 0005 P10c status 9).** `dynGcd_ne_fail` and
  `rootSumsB_isSome` as first signed off (arbitrary `a`, `B`) are false: `R = z − 1`, `d = t² + 1`,
  `a = t³`, `B = 0` gives `fail` at fuel `deg d + 2 = 4` (the remainder sequence needs one more
  step when `deg a > deg d`), and `rootSumsB` is `none`. **Controls:** fuel 5 succeeds;
  call-shaped inputs (`deg a, deg B < deg d`) succeed at fuel 4. The statements now assume
  `deg a < deg d`, `deg B < deg d`.
- **The `logPartB_rem_poly` counterexample (status 9, second revision).** On the irregular step
  `log 1` (`Dt = 0`, so `t` is special), `f = 1/t`: `logPartB` succeeds with no logs and the
  remainder `1/t` is not entered (`ippEntryX` is `none`). **Control:** on the regular step
  `log x`, `f = 1/(x·t)` is entered. The statement now assumes regularity of the new step.
- **Factor witnesses (rule 9b; ADR 0005 Appendix I v2 §10).** Honest and non-monic (L-2)
  witnesses are accepted; empty, zero, unit, constant, repeated, extra and wrong-product ones are
  rejected and fall back to `[rest]`.
-/

namespace Risch.Test.P10cProducer

open Risch Risch.Run CompPoly
open scoped Differential

def zQ : Poly ℚ := CPolynomial.X
def p₁ : Poly ℚ := zQ ^ 2 - CPolynomial.C (1 / 8)
def p₂ : Poly ℚ := zQ ^ 2 - CPolynomial.C (1 / 12)
def rest₁ : Poly ℚ := p₁ * p₂

/-! ## T-1 -/

/-- `ℚ` with a reader that rejects `−1/8` (and reads every other rational). -/
def BadQ : Type := ℚ
instance : Field BadQ := inferInstanceAs (Field ℚ)
instance : DecidableEq BadQ := inferInstanceAs (DecidableEq ℚ)
instance : CharZero BadQ := inferInstanceAs (CharZero ℚ)
instance : ToRat BadQ := ⟨fun x => if (x : ℚ) = -1 / 8 then none else some x⟩
instance : FastResultant BadQ := ⟨Poly.resultantMN, fun _ _ _ _ _ _ => rfl⟩

/-- F1 of the review: `1/(x²−2) + 1/((x−1)²−2) + 1/(x²−3)` over `K`. -/
def F1 (K : Type) [Field K] [DecidableEq K] : Frac K :=
  let x : Frac K := Frac.X
  1 / (x ^ 2 - 2) + 1 / ((x - 1) ^ 2 - 2) + 1 / (x ^ 2 - 3)

def run (K : Type) [Field K] [DecidableEq K] [CharZero K] [ToRat K] [FastResultant K]
    (Rs : Poly ℚ → List (Poly ℚ)) : Bool :=
  letI : Differential K := ⟨0⟩
  let I := logInputs (1 : K) (F1 K)
  (logPartB (1 : K) Rs I.1 I.2.1 I.2.2.1 I.2.2.2).isSome

-- the counterexample: a reader failure on a split makes the trivial source fail
#guard !run BadQ (fun R => [R])
#guard run BadQ (fun _ => [p₁, p₂])
-- controls: the correct reader
#guard run ℚ (fun R => [R])
#guard run ℚ (fun _ => [p₁, p₂])

/-- The trivial run's first split (over `ℚ`). -/
def firstSplit : Option (Poly ℚ × Poly ℚ) :=
  letI : Differential ℚ := ⟨0⟩
  let I := logInputs (1 : ℚ) (F1 ℚ)
  (readMonic I.2.2.2).bind fun Rm =>
    let rest := restQ (sqfreeQ Rm)
    match dynGcd (K := ℚ) rest (I.2.2.1.natDegree + 2) (tConst I.2.2.1)
        (tRT (toK ℚ rest) I.1 I.2.1) with
    | .split G H => some (G, H)
    | _ => none
#guard firstSplit == some (p₁, p₂)

/-! ## T-2 -/

def lin (c : ℚ) : Poly ℚ := zQ - CPolynomial.C c

/-- Residues `1, 2, 2, 3, 3, 3`. -/
def Fchain : Frac ℚ :=
  let x : Frac ℚ := Frac.X
  1 / x + 2 / (x - 1) + 2 / (x - 2) + 3 / (x - 3) + 3 / (x - 4) + 3 / (x - 5)

def chain (fuel : ℕ) : Option ℕ :=
  letI : Differential ℚ := ⟨0⟩
  let I := logInputs (1 : ℚ) Fchain
  (rootSumsB (1 : ℚ) I.1 I.2.1 I.2.2.1 fuel (lin 1 * lin 2 * lin 3)).map List.length

#guard chain 3 == some 3
#guard chain 2 == none
#guard chain 4 == some 3

/-- Nested quadratics with irrational residues and gcd degrees 1, 2, 3. -/
def Fnest : Frac ℚ :=
  let x : Frac ℚ := Frac.X
  1 / (x ^ 2 - 2) + 1 / ((x - 7) ^ 2 - 3) + 1 / ((x - 8) ^ 2 - 3) +
    1 / ((x - 15) ^ 2 - 5) + 1 / ((x - 16) ^ 2 - 5) + 1 / ((x - 17) ^ 2 - 5)

def nest : Option ℕ :=
  letI : Differential ℚ := ⟨0⟩
  let I := logInputs (1 : ℚ) Fnest
  (logPartB (1 : ℚ) (fun R => [R]) I.1 I.2.1 I.2.2.1 I.2.2.2).map fun r => r.2.length
#guard nest == some 3

/-! ## T-3 -/

def leaves : List (RootSumG (Frac ℚ)) :=
  letI : Differential ℚ := ⟨0⟩
  let I := logInputs (1 : ℚ) (F1 ℚ)
  match logPartB (1 : ℚ) (fun _ => [p₁, p₂]) I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | some (_, rs) => rs
  | none => []

def okAll (rs : List (RootSumG (Frac ℚ))) : List Bool :=
  letI : Differential ℚ := ⟨0⟩
  letI : Differential (Frac ℚ) := ⟨Frac.derivation (CPolynomial.C 1)⟩
  rs.map rootOkG

-- control: the honest leaves pass
#guard okAll leaves == [true, true]
-- forgeries: rejected
#guard (match leaves with
  | [r₁, r₂] => okAll [{ r₁ with S := r₂.S }, { r₂ with S := r₁.S }, { r₁ with R := rest₁ },
      { r₂ with R := rest₁ }]
  | _ => [true]) == [false, false, false, false]

/-! ## Factor witnesses (rule 9b) -/

#guard factorWitnessOk rest₁ [p₁, p₂]
#guard factorWitnessOk rest₁ [p₂, p₁]
#guard factorWitnessOk rest₁ [rest₁]
#guard factorWitnessOk rest₁ [CPolynomial.C 2 * p₁, CPolynomial.C (1 / 2) * p₂]
#guard factorsOf rest₁ [CPolynomial.C 2 * p₁, CPolynomial.C (1 / 2) * p₂] = [p₁, p₂]
#guard !factorWitnessOk rest₁ []
#guard !factorWitnessOk rest₁ [0]
#guard !factorWitnessOk rest₁ [0, p₁, p₂]
#guard !factorWitnessOk rest₁ [1, p₁, p₂]
#guard !factorWitnessOk rest₁ [CPolynomial.C 3, p₁, p₂]
#guard !factorWitnessOk rest₁ [p₁]
#guard !factorWitnessOk rest₁ [p₁, p₁]
#guard !factorWitnessOk rest₁ [p₁, p₂, p₂]
#guard !factorWitnessOk rest₁ [p₁ * p₂ * p₂, CPolynomial.C 1 * zQ]
#guard factorsOf rest₁ [] = [rest₁]
#guard factorsOf rest₁ [0] = [rest₁]
#guard factorsOf rest₁ [p₁] = [rest₁]
#guard monicQ 0 = 0
#guard monicQ (CPolynomial.C 2 * p₁) = p₁
#guard restQ ((zQ - CPolynomial.C 1) * (zQ - CPolynomial.C 2)) = 1
#guard restQ (rest₁ * (zQ - CPolynomial.C 3)) = rest₁
#guard readMonic (K := ℚ) (CPolynomial.C 2 * rest₁) = some rest₁
#guard readMonic (K := ℚ) (CPolynomial.C 5) = some 1

/-! ## The `dynGcd` fuel counterexample (status 9) -/

def tP : Poly ℚ := CPolynomial.X
def dF : Poly (Lvl 0) := CPolynomial.X ^ 2 + 1
def aF : Poly (Lvl 0) := CPolynomial.X ^ 3
def RF : Poly ℚ := tP - CPolynomial.C 1

def isFail (r : DynGcd (Lvl 0)) : Bool := match r with | .fail => true | _ => false

-- the counterexample: all hypotheses of the first statements hold, the run fails
#guard RF.leadingCoeff == 1 && RF.natDegree == 1 && dF.natDegree == 2 && aF.natDegree == 3
#guard isFail (dynGcd (K := Lvl 0) RF (dF.natDegree + 2) (tConst dF) (tRT (toK (Lvl 0) RF) aF 0))
#guard (letI : Differential (Lvl 0) := ⟨(Tower.base).D⟩
  (rootSumsB (1 : Lvl 0) aF 0 dF RF.natDegree RF).isNone)
-- controls: one more fuel succeeds; call-shaped inputs (`deg a, deg B < deg d`) succeed at fuel 4
#guard !isFail (dynGcd (K := Lvl 0) RF (dF.natDegree + 3) (tConst dF) (tRT (toK (Lvl 0) RF) aF 0))
#guard !isFail (dynGcd (K := Lvl 0) RF (dF.natDegree + 2) (tConst dF)
  (tRT (toK (Lvl 0) RF) CPolynomial.X (CPolynomial.C 2 * CPolynomial.X)))

/-! ## The `logPartB_rem_poly` counterexample (status 9, second revision) -/

def entered (u : Lvl 0) (f : Lvl 1) : Option Bool :=
  letI : Differential (Lvl 0) := ⟨(Tower.base).D⟩
  let η₀ : Lvl 0 := (Tower.base).D u / u
  let I := logInputs η₀ f
  (logPartB η₀ (fun R => [R]) I.1 I.2.1 I.2.2.1 I.2.2.2).map fun r =>
    (ippEntryX (logRem η₀ f r.1 r.2).1).isSome

def tt : Lvl 1 := Lvl.t 0
def xx : Lvl 1 := Lvl.up (Lvl.x 0)

-- `log 1`: `Dt = 0`, the log part succeeds, the remainder `1/t` is not a polynomial
#guard (Tower.base).D (1 : Lvl 0) / 1 == 0
#guard entered 1 (1 / tt) == some false
-- control: the regular step `log x`
#guard entered (Lvl.x 0) (1 / (xx * tt)) == some true

/-! ## The run-level face (v0.5 review L-4): the unchecked run needs `hreg`

On the log tower `ℚ(x)(log 1)` (a log tower, irregular: `Dt = 0` and `t` is not read as a
rational, so by `lvlToRat_ratCast` it is not one) the **unchecked run** `risch'` answers
`unknown .internalError` on `1/t` and `1/(t² − 2)`, so `risch'_ne_unknown_of_logTower` needs
`hreg`. **Controls:** on the same tower `t` and `1/x` answer `integral`; on the regular
`ℚ(x)(log x)`, `1/t` answers `notElementary`.

**Since ADR 0006's switch (2026-11-06)** `risch` runs the tower check first and answers
`invalidTower` on all four inputs on `Tc` (H2), so `risch_ne_internal` and
`risch_ne_unknown_of_logTower` hold on every tower (H3, H4). Until the switch these guards were on
`risch`; the four changed expectations are recorded in ADR 0006 (rule 14). -/

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def Tc : Tower 1 := Tower.base.snoc (.log 1 one_ne_zero)
def Tl : Tower 1 := Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0))

example : Tc.IsLogTower := trivial
#guard Tc.D tt == 0
#guard lvlToRat 1 tt == none
#guard kind (Risch.P11b.risch' Tc (1 / tt)) == "internalError"
#guard kind (Risch.P11b.risch' Tc (1 / (tt ^ 2 - 2))) == "internalError"
-- controls
#guard kind (Risch.P11b.risch' Tc tt) == "integral"
#guard kind (Risch.P11b.risch' Tc (Lvl.up (1 / Lvl.x 0))) == "integral"
#guard kind (risch Tl (1 / tt)) == "notElementary"
-- since the switch: `risch` refuses the irregular `Tc` (`invalidTower`), on every input
#guard kind (risch Tc (1 / tt)) == "invalidTower"
#guard kind (risch Tc (1 / (tt ^ 2 - 2))) == "invalidTower"
#guard kind (risch Tc tt) == "invalidTower"
#guard kind (risch Tc (Lvl.up (1 / Lvl.x 0))) == "invalidTower"

end Risch.Test.P10cProducer
