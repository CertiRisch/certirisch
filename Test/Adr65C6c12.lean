import Risch.GC.C6c.Defs
import Risch.GC.R2Decide

/-!
# ADR 0065 C6c-1+2: probes (checklist items 2, 3, 5; rule 9b)

The probe sections of the signed draft v4's `Probes.lean` (`~/scratch/adr65/c6c/d12/frozen-v4/`, sha256
`0e37ae5248c4…`, 33 `#guard`s), unchanged, on the built definitions (`Risch/GC/C6c/Defs.lean`, with `integrateMC0`'s
`checkAccept` test, D-C6c12-8, §28.14):
- (1) the end-to-end path test, `y² = x`, `dx/(x² + 1)` (§28.5): the `Kᵢ` branch, one block over `z² + 1/4`;
- (2) the residue-free branch (C4b); (3) a node (singular, genus 0); (4) a conic with no rational point;
- (5) genus 1 refused (temporary; C6c-7's run replaces it);
- (6) degenerate inputs (`R = 0`, `den = 1`, a linear residue factor, a zero denominator, an invalid curve);
- (7) `prinOfC` directly: precision and the lift, non-principal divisors, degrees;
- (8) forged principal certificates, each rejected by G4a's `checkPrinRest`;
- (9) R-C6c-2 on the examples;
- v3-1 (**permanent**, D-C6c12-5): the counterexample to S9's ℚ conjunct without `resRatC`;
- v3-2: `ResThmC`'s sums vanish on three inputs, not vacuously;
- v4-1 (**permanent**, D-C6c12-7): a padded `mc.one` passes `checkAccept` and `precC` while `prinOfC` answers `none`
  (S6 without `hone` is false).

Each value guard compares with `some …` or a specific value, so none passes vacuously. Negative control: flipping
v3-1's and v4-1's expected values gives two errors (`ProbesNeg.lean`'s flips, re-run on this file).
-/

set_option autoImplicit false

namespace C6c12Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c

def pq (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff
abbrev AD := List (List (List ℚ)) × List (List ℚ)
def ae (e : AElt) : AD := (e.num.map (·.map pq), e.den.map pq)

/-- An `integral` answer as data: `v`, and per block `(μ, [(c, u)])`; `none` for any other answer. -/
def outOf (inp : AlgInput) : Option (AD × List (List ℚ × List (List ℚ × AD))) :=
  match integrateMC0 inp with
  | .integral a => some (ae a.v, a.blocks.map fun b => (pq b.1, b.2.map fun cu => (pq cu.1, ae cu.2)))
  | _ => none

def refusedOOS (inp : AlgInput) : Bool :=
  match integrateMC0 inp with
  | .refused .outOfScope => true
  | _ => false

/-- The refusal reason, if any (D-C6c12-4: invalid inputs are refused with their specific reasons). -/
def refusedWhy (inp : AlgInput) : Option AlgRefuse :=
  match integrateMC0 inp with
  | .refused why => some why
  | _ => none

def X : PQ := CPolynomial.X
/-- `y² = x`. -/
def Cy : Curve := ⟨2, [-X, 0]⟩
/-- The node `y² + x²(1 + x) = 0` (C6a-4's probe 4). -/
def Cn : Curve := ⟨2, [X ^ 2 + X ^ 3, 0]⟩
/-- `y² = −x² − 1`: a conic with no rational point (§20.2, D-CG-2's motivating case). -/
def Cc : Curve := ⟨2, [X ^ 2 + 1, 0]⟩
/-- `y² = x³ + 1` (genus 1). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩

/-! ## (1) End-to-end path test: `y² = x`, `dx/(x² + 1)` (§28.5) -/

def I1 : AlgInput := ⟨Cy, [1], X ^ 2 + 1⟩
#guard genusMC I1 == 0
-- `integral`: `v = 0`, one block over `μ = z² + 1/4` (C6a-4's factor), entries `(0, 1)` (coordinate 0's divisor is 0)
-- and `(z/2, (x + 2z)/(x − 2z))`: `Σ_{ρ = ±i/2} (ρ/2)·log((x + 2ρ)/(x − 2ρ)) = (i/2)·log((x + i)/(x − i))`, two logs
-- over `ℚ(i)`, derivative `1/(x² + 1)`.
#guard outOf I1 == some (([[[0]], [[0]]], [[1]]),
  [([1/4, 0, 1], [([0], ([[[1]], [[0]]], [[1]])), ([0, 1/2], ([[[0, 2], [1]], [[0]]], [[0, -2], [1]]))])])

/-! ## (2) Residue-free (C4b): `d(y)/dx = y/(2x)` on `y² = x` -/

#guard outOf ⟨Cy, [0, 1], 2 * X⟩ == some (([[[0]], [[0], [1]]], [[0], [1]]), [])   -- `v = x·y/x = y`

/-! ## (3) The node `y² + x²(1 + x) = 0`, `y/x²·dx` (singular, genus 0) -/

#guard genusMC ⟨Cn, [0, 1], X ^ 2⟩ == 0
-- `v = 2y/x` (as `2y·x²(1+x)²/(x³(1+x)²)`), one block over `z² + 1`: `Σ_{ρ = ±i} (ρ/2)·log((y − ρx − ρx²/2)/x²)`
-- (checked numerically in NOTES).
#guard outOf ⟨Cn, [0, 1], X ^ 2⟩ == some (([[[0]], [[0], [0], [2], [4], [2]]], [[0], [0], [0], [1], [2], [1]]),
  [([1, 0, 1], [([0], ([[[0], [1]], [[0]]], [[0], [1]])), ([0, 1/2], ([[[0], [0, -1], [0, -1/2]], [[1]]], [[0], [0], [1]]))])])

/-! ## (4) No rational point: `y² = −x² − 1`, `y/(x² + 1)·dx = −dx/y` -/

-- `Σ_{ρ = ±i} (ρ/2)·log(y + ρx) = i·log(x + √(x² + 1))`.
#guard genusMC ⟨Cc, [0, 1], X ^ 2 + 1⟩ == 0
#guard outOf ⟨Cc, [0, 1], X ^ 2 + 1⟩ == some (([[[0]], [[0]]], [[1]]),
  [([1, 0, 1], [([0], ([[[1]], [[0]]], [[1]])), ([0, 1/2], ([[[0], [0, 1]], [[1]]], [[1]]))])])

/-! ## (5) Genus 1: refused (temporary; C6c-7's run replaces this) -/

#guard genusMC ⟨Ce, [0, 1], X⟩ == 1
#guard refusedOOS ⟨Ce, [0, 1], X⟩

/-! ## (6) Degenerate inputs -/

#guard outOf ⟨Cy, [], 1⟩ == some (([[[0]], [[0]]], [[1]]), [])          -- `R = 0` (empty numerator)
#guard outOf ⟨Cy, [0], 1⟩ == some (([[[0]], [[0]]], [[1]]), [])         -- `R = 0` (zero numerator)
#guard outOf ⟨Cy, [1], 1⟩ == some (([[[0], [1]], [[0]]], [[1]]), [])    -- `den = 1`: `∫ 1 = x`
#guard outOf ⟨Cy, [0, 1], 1⟩ == some (([[[0]], [[0], [2/3]]], [[1]]), [])  -- `den = 1`: `∫ y = (2/3)·x·y`
-- a linear residue factor only (`dx/x`, residues `±2`): ℚ's branch, the block `(z, [(2, y)])`: `2·log y = log x`
#guard outOf ⟨Cy, [1], X⟩ == some (([[[0]], [[0]]], [[1]]), [([0, 1], [([2], ([[[0]], [[1]]], [[1]]))])])
-- a zero denominator and an invalid curve are refused, with their specific reasons (D-C6c12-4)
#guard refusedWhy ⟨Cy, [1], 0⟩ == some .zeroDenominator
#guard refusedWhy ⟨⟨2, [-X]⟩, [1], 1⟩ == some .invalidCurve

/-! ## (7) `prinOfC` directly: precision, non-principal divisors, degrees (rule 9b, D-C6c-3) -/

/-- On `inp`'s ℚ residue divisor scaled by `k`: `(precC before lifting, after, prinOfC before, after, degWK)`. -/
def prinQ (inp : AlgInput) (k : ℤ) : Option (Bool × Bool × Bool × Bool × ℤ) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m1 := M1.Mults.smul k (divMults (scaleOf Δ) Δ)
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m1)
      some (precC inp.C B Bi δ s m1, precC inp.C B Bi δ s' m1, (prinOfC inp.C B mc Bi δ s m1).isSome,
        (prinOfC inp.C B mc Bi δ s' m1).isSome, degWK s Δ)
    | none => none
  | _ => none

/-- `prinOfC` on given multiplicities on `inp`'s ℚ residue support (lifted to `precNC`). -/
def prinM (inp : AlgInput) (m : Mults) : Option Bool :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, _) => some (prinOfC inp.C B mc Bi δ (liftSuppC inp.C s (precNC inp.C B Bi δ s m)) m).isSome
    | none => none
  | _ => none

-- precision matters, and the lift supplies it: on `y² = x`, `5·(P₀ − ∞)` fails unlifted, passes lifted
#guard prinQ ⟨Cy, [1], X⟩ 1 == some (true, true, true, true, 0)
#guard prinQ ⟨Cy, [1], X⟩ 5 == some (false, true, false, true, 0)
-- genus 1, `y² = x³ + 1`, `y/x·dx`: residue divisor `P − P′`, `P = (0, 1)` of order 3:
-- `P − P′` and `2(P − P′)` are not principal (`none` with `precC` already true, so not a precision failure),
-- `3(P − P′)` is (positive control; it needs the lift)
#guard prinQ ⟨Ce, [0, 1], X⟩ 1 == some (true, true, false, false, 0)
#guard prinQ ⟨Ce, [0, 1], X⟩ 2 == some (true, true, false, false, 0)
#guard prinQ ⟨Ce, [0, 1], X⟩ 3 == some (false, true, false, true, 0)
-- degrees on `y² = x`'s support (`P₀`, `∞`): degree 1 and degree −1 are not principal (degree −1: the kernel holds
-- the constants, whose order is not exact; the self-check refuses them); `0` and `2P₀ − 2∞ = div x` are
#guard prinM ⟨Cy, [1], X⟩ ⟨[[1]], [0]⟩ == some false
#guard prinM ⟨Cy, [1], X⟩ ⟨[[-1]], [0]⟩ == some false
#guard prinM ⟨Cy, [1], X⟩ ⟨[[0]], [0]⟩ == some true
#guard prinM ⟨Cy, [1], X⟩ ⟨[[2]], [-2]⟩ == some true

/-! ## (8) Forged certificates (rule 9b): G4a's `checkPrinRest` rejects each -/

/-- `[honest, u·x (wrong a), against −m (wrong divisor), u = u′ = 0 (degenerate a), aexp + 1 (wrong δ)]`. -/
def forge (inp : AlgInput) : Option (List Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m1 := divMults (scaleOf Δ) Δ
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m1)
      match prinOfC inp.C B mc Bi δ s' m1 with
      | some pc =>
        let chk (m : Mults) (p : PCert) := Risch.GC.K.checkPrinRest inp.C B mc s' m (M2.zeroOnK s') p
        some [chk m1 pc, chk m1 { pc with u := pc.u.map (· * X) }, chk (M1.negM m1) pc,
          chk m1 { pc with u := pc.u.map fun _ => 0, u' := pc.u'.map fun _ => 0 },
          chk m1 { pc with aexp := pc.aexp.map (· + 1) }]
      | none => none
    | none => none
  | _ => none

#guard forge ⟨Cy, [1], X⟩ == some [true, false, false, false, false]

/-! ## (9) R-C6c-2 on the examples: every residue divisor the run builds has degree 0 -/

#guard (prinQ ⟨Cn, [0, 1], X ^ 2⟩ 1).map (·.2.2.2.2) == some 0

end C6c12Probes

/-! ## v3 probes: D-C6c12-5's counterexample, and `ResThmC`'s sums -/
namespace C6c12v3
open CompPoly Risch Risch.GC Risch.GCInt Risch.GC.C6c

def Cyx : Curve := ⟨2, [-(CPolynomial.X), 0]⟩
/-- (finite trace sum, infinite trace sum) of the readings over `resSuppC`, as in `ResThmC`. -/
def rtSums (C : Curve) (g : BElt) : Option (ℚ × ℚ) :=
  match R2.absIrrDecide C with
  | .accept B mc _ _ _ => do
    let r := (C3.hermC C B g).r
    let s ← C4.resSuppC C B mc r
    let qs ← s.fins.mapM (fun fw => fw.places.mapM fun w => C4.readFinC C B r (C4.ofK w))
    let qi ← s.inf.places.mapM (fun w => C4.readInfC C B r (C4.ofK w))
    pure (((s.fins.zip qs).map fun fv => ((fv.1.places.zip fv.2).map fun wv =>
        Risch.AlgC.M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum).sum,
      ((s.inf.places.zip qi).map fun wv => Risch.AlgC.M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum)
  | _ => none
/-- `(resRatC, degWK of resDivC)` (D-C6c12-5's counterexample shape). -/
def ratDeg (C : Curve) (g : BElt) : Option (Bool × ℤ) :=
  match R2.absIrrDecide C with
  | .accept B mc _ _ _ => do
    let r := (C3.hermC C B g).r
    let (_, s, Δ) ← C4.resDivC C B mc r
    pure (C4.resRatC C B mc r, Risch.GC.K.degWK s Δ)
  | _ => none

-- (v3-1) PERMANENT counterexample to S9's unamended ℚ conjunct (D-C6c12-5): `y² = x`, `1/(x² + x − 1)`: the curve
-- is accepted, `resDivC` answers, its divisor has degree 4 ≠ 0, and `resRatC` is false (so the amended conjunct holds).
#guard ratDeg Cyx ⟨[1, 0], CPolynomial.X ^ 2 + CPolynomial.X - 1⟩ == some (false, 4)
-- its rational-residue control: degree 0, `resRatC` true.
#guard (ratDeg Cyx ⟨[1, 0], CPolynomial.X⟩).map (·.2) == some 0
-- (v3-2) `ResThmC`'s sum is 0 on these inputs, and not vacuously: the finite and infinite parts are nonzero.
#guard (rtSums Cyx ⟨[1, 0], CPolynomial.X ^ 2 + CPolynomial.X - 1⟩).map (fun p => p.1 + p.2) == some 0
#guard (rtSums Cyx ⟨[1, 0], CPolynomial.X⟩).map (fun p => (p.1 + p.2, p.1 != 0)) == some (0, true)
#guard (rtSums Cyx ⟨[1, 0], CPolynomial.X ^ 2 + 1⟩).map (fun p => p.1 + p.2) == some 0

end C6c12v3

/-! ## v4 probe: D-C6c12-7's permanent counterexample (`mc.one` padded) -/
namespace C6c12v4
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c

def Cy4 : Curve := ⟨2, [-(CPolynomial.X), 0]⟩
/-- `(checkAccept with mc.one padded, precC, prinOfC honest, prinOfC padded, mc.one.length, n)` on the zero divisor. -/
def prinPad (inp : AlgInput) (m : Mults) : Option (Bool × Bool × Bool × Bool × ℕ × ℕ) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    let mc' : MaxCert := { mc with one := mc.one ++ [0] }
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, _) =>
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m)
      some (AC.checkAccept inp.C B mc' Bi mci δ, precC inp.C B Bi δ s' m,
        (prinOfC inp.C B mc Bi δ s' m).isSome, (prinOfC inp.C B mc' Bi δ s' m).isSome, mc.one.length, inp.C.n)
    | none => none
  | _ => none
-- PERMANENT: the padded certificate passes `checkAccept` and `precC`, yet `prinOfC` answers `none` (S6 without `hone` is
-- false); the honest certificate answers `some` and has `mc.one.length ≤ n` (`absIrrDecide_one_length`).
#guard prinPad ⟨Cy4, [1], CPolynomial.X⟩ ⟨[[0]], [0]⟩ == some (true, true, true, false, 2, 2)

end C6c12v4

/-! ## (A78) Retroactive item 8 (ADR 0065 §28.27): the branches' `notElementary` exits, called directly

At genus 0 neither exit below is reached by `integrateMC0` on these examples, so the branch functions are called
directly, on their own (accepted) certificates: each maps a failed principal search to `notElementary`, never to a
refusal. -/
namespace C6c12A78
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c

def X : PQ := CPolynomial.X
def Cy : Curve := ⟨2, [-X, 0]⟩
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
def ansCode {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2
def withAcc (C : Curve) (f : OrderBasis → MaxCert → OrderBasis → List ℤ → ℕ) : ℕ :=
  match R2.absIrrDecide C with
  | .accept B mc Bi _ δ => f B mc Bi δ
  | _ => 99

-- `ratBranchC0`'s `prinOfC = none` exit: genus 1, `y/x·dx` on `y² = x³ + 1`, residue divisor `P − P′` with
-- `P = (0, 1)` of order 3 (C6c12Probes' `prinQ … 1` shows `prinOfC = none` with enough precision): `notElementary`.
#guard withAcc Ce (fun B mc Bi δ => ansCode (ratBranchC0 ⟨Ce, [0, 1], X⟩ B mc Bi δ)) == 1
-- `rbBranchC0`'s `notPrin` exit: `dx/(x² + 1)` on `y² = x` answers `integral` with the accepted `δ = [0, 1]`; with
-- `δ = [10, 10]` the unknown space of `prinOfC` is empty (`deg uⱼ ≤ M − 10 < 0`), so `rbFactorC0` gives `notPrin`
-- and the branch answers `notElementary` (a forged run parameter: only the exit's mapping is tested).
#guard withAcc Cy (fun B mc Bi δ => ansCode (rbBranchC0 ⟨Cy, [1], X ^ 2 + 1⟩ B mc Bi δ)) == 0
#guard withAcc Cy (fun B mc Bi _ => ansCode (rbBranchC0 ⟨Cy, [1], X ^ 2 + 1⟩ B mc Bi [10, 10])) == 1

end C6c12A78
