import Risch.GC.C6c.SoundRun
import Risch.GC.C6c.CompRun
import Risch.GC.C6c.CompPrin
import Risch.GC.C6c.CompOne
import Risch.GC.C6c.PrinPrec
import Risch.AlgC.M4.P8.TorsionPK
import Risch.AlgC.M2.RB.DescKOver
import Risch.AlgC.M2.RB.RemTailNE
import Risch.GC.C6a.BCSigned
import Risch.GC.C5c.Genus0
import Risch.GC.R2Decide

/-!
# ADR 0065 C6c-6: probes (checklist items 2, 3, 5; rules 9, 9b)

The probe sections of the signed draft v1's `Probes.lean` (`~/scratch/adr65/c6c/d6/frozen-v1/`, sha256 `8d551403…`),
unchanged, on the built definitions, plus (P7), the **permanent** test of §28.20 (the lead, 2026-12-18): S12 without
`hnl` is false. On `y² = x`, `g = 1/x`, every residue factor is linear, the run's `ψ` answers, every factor's outcome
is `.ok 1 1 [] []` and the log blocks are empty, so S12 without `hnl` would claim zero residues everywhere; but the
residue at the place over `x = 0` (ramified, `e = 2`) is `2`, C4's reading there (C4-S3, S1).

Negative control: flipping two of (P7)'s expected values gives two errors (scratch, `~/scratch/adr65/c6c/b6D/`).
-/

set_option autoImplicit false

/-! # Probes (C6c-6 draft v1): checklist items 2, 3, 5; rules 9, 9b

All are computable checks around the statements (a `DPlace` cannot be `#guard`ed):
- (P1) C6-4's coverage on `y² = x`, `dx/(x² + 1)` and on the node `y² + x²(1 + x) = 0`, `y/x²·dx`: the run's residue
  support has one fibre per factor of the remainder's denominator, each with `Σ e·deg μ = n·deg π`, and the fibre at
  infinity with `Σ e·deg μ = n`; the places' `(e, deg μ)`;
- (P2) C6-4's readings agree with the residues computed by hand (`1/(2α)` at `x² + 1`, `±i` at the node, `±2` for
  `dx/x`);
- (P3) C6-6's input: a residue-free input with no algebraic antiderivative (genus 1, `dx/y` on `y² = x³ + 1`: C4b is
  inconsistent, `notElementary`), with two controls answering `integral` (an exact differential at genus 1, and a
  residue-free genus-0 input: CG-5 says genus 0 has no such input);
- (P4) the degree gate: D-C6c12-5's permanent counterexample has `degWK = 4` on `resDivC` with `resRatC = false`, and
  the run routes it to the `Kᵢ` branch, whose coordinate divisors have degree 0; it answers `integral`;
- (P5) S11/S12's content, computably: after the log blocks are subtracted, the tail's remainder is residue-free in
  C4's readings (`resZeroC` true), on five inputs whose own remainder is not;
- (P6) forged supports (rule 9b): `checkSuppK` rejects a deleted place, a wrong `e` at infinity, a fibre listed twice,
  a wrong `π` at infinity, a wrong `α`, a duplicated place, an empty fibre at infinity (honest supports pass).
-/

namespace C6c6Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.NumField

def X : PQ := CPolynomial.X
/-- `y² = x`. -/
def Cy : Curve := ⟨2, [-X, 0]⟩
/-- The node `y² + x²(1 + x) = 0` (conjugate tangents at `(0, 0)`). -/
def Cn : Curve := ⟨2, [X ^ 2 + X ^ 3, 0]⟩
/-- `y² = −x² − 1` (no rational point). -/
def Cc : Curve := ⟨2, [X ^ 2 + 1, 0]⟩
/-- `y² = x³ + 1` (genus 1). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
def pq (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- The run's residue support: per finite fibre `(π, [(e, deg μ)])`, and the places at infinity `[(e, deg μ)]`. -/
def suppShape (inp : AlgInput) : Option (List (List ℚ × List (ℕ × ℕ)) × List (ℕ × ℕ)) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ => (C4.resSuppC inp.C B mc (remC inp B mc)).map fun s =>
      (s.fins.map fun fw => (pq fw.π, fw.places.map fun w => (w.e, w.μ.natDegree)),
       s.inf.places.map fun w => (w.e, w.μ.natDegree))
  | _ => none

/-- Coverage (the computable side of `listed_of_mem` and fibre completeness): the fibres are exactly over the factors
of the remainder's denominator; each finite fibre has `Σ e·deg μ = n·deg π`; infinity has `Σ e·deg μ = n`. -/
def coverage (inp : AlgInput) : Option (Bool × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    let r := remC inp B mc
    (C4.resSuppC inp.C B mc r).map fun s =>
      ((factorQ r.d).map (fun qe => pq qe.1) == s.fins.map (fun fw => pq fw.π),
       s.fins.all (fun fw => (fw.places.map fun w => w.e * w.μ.natDegree).sum == inp.C.n * fw.π.natDegree),
       (s.inf.places.map fun w => w.e * w.μ.natDegree).sum == inp.C.n)
  | _ => none

/-- The readings at the listed places: finite `(reading, μ, α)` per fibre and place; the readings at infinity. -/
def readings (inp : AlgInput) :
    Option (List (List (Option (List ℚ) × List ℚ × List ℚ)) × List (Option (List ℚ))) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    let r := remC inp B mc
    (C4.resSuppC inp.C B mc r).map fun s =>
      (s.fins.map fun fw => fw.places.map fun w => ((C4.readFinC inp.C B r (C4.ofK w)).map pq, pq w.μ, pq w.α),
       s.inf.places.map fun w => (C4.readInfC inp.C B r (C4.ofK w)).map pq)
  | _ => none

/-- A hand identity at every listed finite place: `f(v, α) mod μ` for the reading `v`. -/
def handFin (inp : AlgInput) (f : PQ → PQ → PQ) : Option (List (List (Option (List ℚ)))) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    let r := remC inp B mc
    (C4.resSuppC inp.C B mc r).map fun s =>
      s.fins.map fun fw => fw.places.map fun w =>
        (C4.readFinC inp.C B r (C4.ofK w)).map fun v => pq (nred w.μ (f v w.α))
  | _ => none

def ansCode {inp : AlgInput} : AlgResult2 inp → ℕ
  | .integral _ => 0
  | .notElementary => 1
  | .refused _ => 2

/-- `(genus, resZeroC, residueFreeC's answer)` on the accepted certificate (any genus; `0` integral, `1` notElementary). -/
def rfAns (inp : AlgInput) : Option (ℕ × Bool × ℕ) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ δ => some (C5c.genusC δ, C4.resZeroC inp.C B mc (remC inp B mc), ansCode (residueFreeC inp B mc δ))
  | _ => none

/-- The run's routing: `(resZeroC, resRatC, degWK of resDivC, integrateMC0's answer)`. -/
def route (inp : AlgInput) : Option (Bool × Bool × Option ℤ × ℕ) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    let r := remC inp B mc
    some (C4.resZeroC inp.C B mc r, C4.resRatC inp.C B mc r,
      (C4.resDivC inp.C B mc r).map (fun x => degWK x.2.1 x.2.2), ansCode (integrateMC0 inp))
  | _ => none

/-- Per residue factor: `(deg Rᵢ, the degWK of each resDivCK coordinate)` (the `Kᵢ` gate's input). -/
def kDegs (inp : AlgInput) : Option (List (ℕ × Option (List ℤ))) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    let r := remC inp B mc
    let Rs := C6a.resFactorsC inp.C B mc r
    some ((List.range Rs.length).map fun i =>
      if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
        haveI := factResFieldC inp.C B mc r i hc.1 hc.2
        ((Rs.getD i 0).natDegree, (C6a.resDivCK inp.C B mc r i).map fun x => x.2.2.map fun Δ => degWK x.2.1 Δ)
      else ((Rs.getD i 0).natDegree, none))
  | _ => none

/-- `resZeroC` on the input, and on the ℚ branch's tail (as `ratBranchC0` builds it). -/
def ratTailZero (inp : AlgInput) : Option (Bool × Option Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | none => none
    | some (m, s, Δ) =>
      let g := scaleOf Δ
      let m₁ := divMults g Δ
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m₁)
      some (C4.resZeroC inp.C B mc (remC inp B mc), (prinOfC inp.C B mc Bi δ s' m₁).map fun pc =>
        let bs : List (PQ × List (PQ × AElt)) :=
          [(pX, [(pC ((g : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
        let J := M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))
        C4.resZeroC J.C B mc (remC J B mc))
  | _ => none

/-- `resZeroC` on the input, and on the `Kᵢ` branch's tail (as `rbBranchC0` builds it). -/
def rbTailZero (inp : AlgInput) : Option (Bool × Option Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
    some (C4.resZeroC inp.C B mc (remC inp B mc), (psiOf C4.F Rs).map fun cs =>
      let outs := (List.range Rs.length).map (rbAtC0 inp B mc Bi δ)
      let lb := logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)
      let J := M1.remIn inp (bReduce (M4.P8.remBlocksP inp lb))
      C4.resZeroC J.C B mc (remC J B mc))
  | _ => none

/-- `checkSuppK` on the run's residue support and on seven forgeries of it (rule 9b). -/
def forgeSupp (inp : AlgInput) : Option (List Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    match R2.finite inp.C.atInf with
    | some (Bi, mci) => (C4.resSuppC inp.C B mc (remC inp B mc)).map fun s =>
      let chk := Risch.GC.K.checkSuppK C4.S inp.C B mc Bi mci
      [chk s,
       chk { s with fins := s.fins.map fun fw => { fw with places := [] } },                         -- places deleted
       chk { s with inf := { s.inf with places := s.inf.places.map fun w => { w with e := w.e + 1 } } }, -- wrong e at ∞
       chk { s with fins := s.fins ++ s.fins },                                                       -- fibres twice
       chk { s with inf := { s.inf with π := X + 1 } },                                               -- ∞'s π not x
       chk { s with fins := s.fins.map fun fw =>
         { fw with places := fw.places.map fun w => { w with α := w.α + 1 } } },                     -- wrong α
       chk { s with fins := s.fins.map fun fw => { fw with places := fw.places ++ fw.places } },     -- place twice
       chk { s with inf := { s.inf with places := [] } }]                                             -- ∞ unlisted
    | none => none
  | _ => none

/-! ## (P1) C6-4 coverage: the listed places -/

-- `y² = x`, `dx/(x² + 1)`: fibres over `x` (one place, `e = 2`) and `x² + 1` (one place of degree 4, `e = 1`);
-- infinity: one place, `e = 2`
#guard suppShape ⟨Cy, [1], X ^ 2 + 1⟩ == some ([([0, 1], [(2, 1)]), ([1, 0, 1], [(1, 4)])], [(2, 1)])
#guard coverage ⟨Cy, [1], X ^ 2 + 1⟩ == some (true, true, true)
-- the node, `y/x²·dx`: over `x` one place of degree 2 (the conjugate tangents, `e = 1`); over `x + 1` one place with
-- `e = 2`; infinity one place with `e = 2`
#guard suppShape ⟨Cn, [0, 1], X ^ 2⟩ == some ([([0, 1], [(1, 2)]), ([1, 1], [(2, 1)])], [(2, 1)])
#guard coverage ⟨Cn, [0, 1], X ^ 2⟩ == some (true, true, true)

/-! ## (P2) C6-4 readings against hand residues -/

-- `y² = x`, `dx/(x² + 1)`: at the degree-4 place (`μ = θ⁴ + 1`, `α = θ²`) the reading is `−θ²/2 = 1/(2θ²) = 1/(2α)`,
-- the residue of `dx/(x² + 1)` at `x = α` (`e = 1`); `0` over `x` and at infinity
#guard readings ⟨Cy, [1], X ^ 2 + 1⟩ ==
  some ([[(some [0], [0, 1], [0, 1])], [(some [0, 0, -1 / 2], [1, 0, 0, 0, 1], [0, 0, 1])]], [some [0]])
#guard handFin ⟨Cy, [1], X ^ 2 + 1⟩ (fun v α => v * 2 * α) == some [[some [0]], [some [1]]]
-- the node, `y/x²·dx`: at the conjugate-tangent place (`μ = θ² + 1`, branch `y = θx√(1 + x)`) the residue is `θ`
-- (`y/x² = θ/x + θ/2 + …`), so `v² ≡ −1`; `0` at the branch point `x = −1` and at infinity
#guard readings ⟨Cn, [0, 1], X ^ 2⟩ == some ([[(some [0, 1], [1, 0, 1], [0])], [(some [0], [1, 1], [0, 1])]], [some [0]])
#guard (handFin ⟨Cn, [0, 1], X ^ 2⟩ (fun v _ => v * v)).map (·.head?) == some (some [some [-1]])
-- `y² = x`, `dx/x = 2·dy/y`: `+2` at `(0, 0)` (`e = 2`), `−2` at infinity
#guard readings ⟨Cy, [1], X⟩ == some ([[(some [2], [0, 1], [0, 1])]], [some [-2]])

/-! ## (P3) C6-6's input: residue-free without an algebraic antiderivative -/

-- genus 1, `dx/y = y/(x³ + 1)·dx` on `y² = x³ + 1`: residue-free, C4b inconsistent, `notElementary`
#guard rfAns ⟨Ce, [0, 1], X ^ 3 + 1⟩ == some (1, true, 1)
-- control (genus 1): `d(y) = 3x²y/(2(x³ + 1))·dx` is residue-free and gets `integral`
#guard rfAns ⟨Ce, [0, 3 * X ^ 2], 2 * X ^ 3 + 2⟩ == some (1, true, 0)
-- control (genus 0): `y/x²·dx` on `y² = x` is residue-free and gets `integral` (`−2/y`); CG-5: at genus 0 every
-- residue-free input does, so C4b's `notElementary` needs genus `≥ 1` to be reached
#guard rfAns ⟨Cy, [0, 1], X ^ 2⟩ == some (0, true, 0)

/-! ## (P4) The degree gate -/

-- D-C6c12-5's permanent counterexample: `resDivC` has `degWK = 4` while `resRatC` is false; the run takes the `Kᵢ`
-- branch, where every coordinate divisor has degree 0, and answers `integral` (the ℚ gate is never reached)
#guard route ⟨Cy, [1], X ^ 2 + X - 1⟩ == some (false, false, some 4, 0)
#guard kDegs ⟨Cy, [1], X ^ 2 + X - 1⟩ == some [(2, some [0, 0]), (1, none)]
-- control: `dx/(x² + 1)`, the same route with a degree-0 ℚ divisor
#guard route ⟨Cy, [1], X ^ 2 + 1⟩ == some (false, false, some 0, 0)
#guard kDegs ⟨Cy, [1], X ^ 2 + 1⟩ == some [(2, some [0, 0]), (1, none)]

/-! ## (P5) S11/S12 computably: the tails are residue-free in C4's readings -/

#guard ratTailZero ⟨Cy, [1], X⟩ == some (false, some true)
#guard rbTailZero ⟨Cy, [1], X ^ 2 + 1⟩ == some (false, some true)
#guard rbTailZero ⟨Cn, [0, 1], X ^ 2⟩ == some (false, some true)
#guard rbTailZero ⟨Cc, [0, 1], X ^ 2 + 1⟩ == some (false, some true)
#guard rbTailZero ⟨Cy, [1], X ^ 2 + X - 1⟩ == some (false, some true)

/-! ## (P6) Forged supports (rule 9b) -/

#guard forgeSupp ⟨Cy, [1], X ^ 2 + 1⟩ == some [true, false, false, false, false, false, false, false]
#guard forgeSupp ⟨Cn, [0, 1], X ^ 2⟩ == some [true, false, false, false, false, false, false, false]


/-! ## (P7) Permanent (§28.20): S12 without `hnl` is false, on `y² = x`, `dx/x` -/

def I7 : AlgInput := ⟨Cy, [1], X⟩

/-- The residue factors' degrees, `psiOf`'s answer, whether every outcome is `.ok 1 1 [] []`, and whether the log
blocks are empty. -/
def s12gap (inp : AlgInput) : Option (List ℕ × Bool × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
    let outs := (List.range Rs.length).map (rbAtC0 inp B mc Bi δ)
    let ok11 : RBOut → Bool := fun o => match o with
      | .ok 1 1 [] [] => true
      | _ => false
    match psiOf C4.F Rs with
    | none => some (Rs.map (·.natDegree), false, outs.all ok11, false)
    | some cs => some (Rs.map (·.natDegree), true, outs.all ok11,
        (logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)).isEmpty)
  | _ => none

-- two linear factors, `ψ` answers, every outcome `.ok 1 1 [] []`, no log block
#guard s12gap I7 == some ([1, 1], true, true, true)
-- the place over `x = 0`: `μ = z`, ramified (`e = 2`); the reading (= the residue of `dx/x`) is `2`
#guard suppShape I7 == some ([([0, 1], [(2, 1)])], [(2, 1)])
#guard readings I7 == some ([[(some [2], [0, 1], [0, 1])]], [some [-2]])

/-! ## (P8) Permanent (§28.21, fix (a1)): high-order poles at infinity answer `integral`

On `y² = x`, `x³ + 1/x` (`= x⁴/4 + log x` integrated) has a pole of order 8 at the place at infinity; before the fix
`readInfC` read too few terms there, `resInfC = none`, and the run answered `notElementary`. Now `readInfC` lifts its
witness first, `resInfC` answers, and the run answers `integral`. Also the generated genus-0 batch's 11 former wrong
answers (`~/scratch/adr65/c6c/batch/`, all poles at infinity), and (P9) high-order finite poles. -/

/-- The conic `y² = x² + 1`, the node `y² = x²(x + 1)`, the cusp `y² = x³`. -/
def Cq : Curve := ⟨2, [-(X ^ 2 + 1), 0]⟩
def Cnd : Curve := ⟨2, [-(X ^ 2 + X ^ 3), 0]⟩
def Ccu : Curve := ⟨2, [-(X ^ 3), 0]⟩

def I8 : AlgInput := ⟨Cy, [X ^ 4 + 1], X⟩

/-- `(resInfC answers, integrateMC0's answer code)`. -/
def infAns (inp : AlgInput) : Option (Bool × ℕ) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ => some ((C4.resInfC inp.C B (remC inp B mc)).isSome, ansCode (integrateMC0 inp))
  | _ => none

#guard infAns I8 == some (true, 0)
-- the batch's 11 inputs: `(x⁴ + 1)/x` on `y² = x`, the node and the cusp
#guard ansCode (integrateMC0 ⟨Cy, [X ^ 4 + 1], X⟩) == 0
#guard ansCode (integrateMC0 ⟨Cnd, [X ^ 4 + 1], X⟩) == 0
#guard ansCode (integrateMC0 ⟨Ccu, [X ^ 4 + 1], X⟩) == 0
-- `(x³y + 1)/(x − 1)ᵏ`, `k ≤ 2` (`k ≤ 3` on the cusp)
#guard ansCode (integrateMC0 ⟨Cy, [1, X ^ 3], X - 1⟩) == 0
#guard ansCode (integrateMC0 ⟨Cy, [1, X ^ 3], (X - 1) ^ 2⟩) == 0
#guard ansCode (integrateMC0 ⟨Cnd, [1, X ^ 3], X - 1⟩) == 0
#guard ansCode (integrateMC0 ⟨Cnd, [1, X ^ 3], (X - 1) ^ 2⟩) == 0
#guard ansCode (integrateMC0 ⟨Ccu, [1, X ^ 3], X - 1⟩) == 0
#guard ansCode (integrateMC0 ⟨Ccu, [1, X ^ 3], (X - 1) ^ 2⟩) == 0
#guard ansCode (integrateMC0 ⟨Ccu, [1, X ^ 3], (X - 1) ^ 3⟩) == 0
-- `x⁴·y` on the conic
#guard ansCode (integrateMC0 ⟨Cq, [0, X ^ 4], 1⟩) == 0

/-! ## (P9) Permanent (§28.21, the lead's item (1)): high-order finite poles answer `integral` -/

#guard ansCode (integrateMC0 ⟨Cy, [0, 1], X ^ 4⟩) == 0
#guard ansCode (integrateMC0 ⟨Cy, [1], (X ^ 2 + 1) ^ 4⟩) == 0

end C6c6Probes
