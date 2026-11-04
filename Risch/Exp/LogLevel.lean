import Risch.Exp.ElemForm0
import Risch.Exp.Cancel
import Risch.Rde.Param

/-!
# P11a (1): the RDE stages at a log level below an exp step (P9's off-path stages)

At a log level `K(t)`, `Dt = η₀ ∈ K` (primitive), the RDE `Dy + f·y = g` needs (Bronstein Ch. 6):
* `boundPrim` (RdeBoundDegreePrim, p.198; P9's signed-off body, Appendix G), with the oracles
  "integer limited integration" (`IntLimAns`) and "logarithmic derivative" (`LogDerivAns`, P9b)
  one level down;
* `cancelPrimStage` (PolyRischDECancelPrim, p.212; P9's signed-off signature, body written here),
  with a level-below RDE oracle and the integration answer of its first branch.

**Model** (`k[X]`): `boundPrim`, `cancelPrimLoop`, `cancelPrimStage`. **Executable**:
`boundPrimX`, `cancelPrimLoopX`, `cancelPrimStageX`, with agreement `boundPrimX_agree`,
`cancelPrimStageX_agree`. **Oracles at `ℚ(x)`**: `logDeriv0` (`α = Dz/z`), and integer limited
integration through P10's `limitedIntegrateX` (`intLimOf`).
-/

namespace Risch.Exp

open Polynomial Risch Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## The model (P9's signed-off off-path stages) -/

section Model

open Classical

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- **RdeBoundDegreePrim (p.198)**, P9's signed-off body (Appendix G). -/
noncomputable def boundPrim (a b : k[X]) (dc : ℕ) (ans1 : IntLimAns k) (ansL : LogDerivAns k)
    (ans2 : IntLimAns k) : ℤ :=
  let da : ℤ := a.natDegree
  let db : ℤ := b.natDegree
  let n : ℤ := if b ≠ 0 ∧ db > da then max 0 (dc - db) else max 0 (dc - da + 1)
  if b ≠ 0 ∧ db = da - 1 then
    match ans1 with
    | .yes m _ => max n m
    | .no => n
  else if b ≠ 0 ∧ db = da then
    match ansL, ans2 with
    | .yes _, .yes m _ => max n m
    | _, _ => n
  else n

-- The terminal output is P9's `Risch.Rde.SolOut` (Appendix G).

/-- **p.212's loop** (`b` not a logarithmic derivative): the top coefficient `s` solves
`Ds + b·s = lc c` one level down (`rde`, checked), then `c ← c − b·s·tᵐ − D(s·tᵐ)`. -/
noncomputable def cancelPrimLoop (η₀ b : k) (rde : k → Option k) :
    ℕ → k[X] → ℤ → k[X] → SolOut k[X]
  | 0, _, _, _ => .reject
  | fuel + 1, c, n, acc =>
    if c = 0 then .sol acc else
    if n < (c.natDegree : ℤ) then .no else
    match rde c.leadingCoeff with
    | some s =>
      if s′ + b * s = c.leadingCoeff then
        cancelPrimLoop η₀ b rde fuel
          (c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀)) (C s * X ^ c.natDegree))
          ((c.natDegree : ℤ) - 1) (acc + C s * X ^ c.natDegree)
      else .reject
    | none => .no

/-- **PolyRischDECancelPrim (p.212)**, P9's signed-off signature (Appendix G). `ansb` answers
"`b = Dz/z`?" (a `yes z` is checked); in that branch `intAns` is `p` with `Dp = z·c`, `deg p ≤ n`
(checked), and `q = p/z`; otherwise the loop. -/
noncomputable def cancelPrimStage (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ) : SolOut k[X] :=
  match ansb with
  | .yes z =>
    if ¬ (z ≠ 0 ∧ b = z′ / z) then .reject else
    match intAns with
    | some p =>
      if (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c then .sol (C z⁻¹ * p)
      else .reject
    | none => .no
  | .no => cancelPrimLoop η₀ b rde (c.natDegree + 2) c n 0

end Model

/-! ## Executable -/

section Exec

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

/-- `boundPrim`, executable. -/
def boundPrimX (a b : Poly K) (dc : ℕ) (ans1 : IntLimAns K) (ansL : LogDerivAns K)
    (ans2 : IntLimAns K) : ℤ :=
  let da : ℤ := a.natDegree
  let db : ℤ := b.natDegree
  let n : ℤ := if b ≠ 0 ∧ db > da then max 0 (dc - db) else max 0 (dc - da + 1)
  if b ≠ 0 ∧ db = da - 1 then
    match ans1 with
    | .yes m _ => max n m
    | .no => n
  else if b ≠ 0 ∧ db = da then
    match ansL, ans2 with
    | .yes _, .yes m _ => max n m
    | _, _ => n
  else n

/-- `D(s·tᵐ)` with `Dt = η₀` (primitive), executable. -/
def dMonoPX (η₀ s : K) (m : ℕ) : Poly K :=
  Poly.polyDM (CompPoly.CPolynomial.C η₀) (CompPoly.CPolynomial.C s * CompPoly.CPolynomial.X ^ m)

/-- p.212's loop, executable. -/
def cancelPrimLoopX (η₀ b : K) (rde : K → Option K) :
    ℕ → Poly K → ℤ → Poly K → SolOut (Poly K)
  | 0, _, _, _ => .reject
  | fuel + 1, c, n, acc =>
    if c = 0 then .sol acc else
    if n < (c.natDegree : ℤ) then .no else
    match rde c.leadingCoeff with
    | some s =>
      if s′ + b * s = c.leadingCoeff then
        cancelPrimLoopX η₀ b rde fuel
          (c - CompPoly.CPolynomial.C b * (CompPoly.CPolynomial.C s * CompPoly.CPolynomial.X ^
            c.natDegree) - dMonoPX η₀ s c.natDegree)
          ((c.natDegree : ℤ) - 1)
          (acc + CompPoly.CPolynomial.C s * CompPoly.CPolynomial.X ^ c.natDegree)
      else .reject
    | none => .no

/-- PolyRischDECancelPrim (p.212), executable. -/
def cancelPrimStageX (η₀ b : K) (ansb : LogDerivAns K) (intAns : Option (Poly K))
    (rde : K → Option K) (c : Poly K) (n : ℤ) : SolOut (Poly K) :=
  match ansb with
  | .yes z =>
    if ¬ (z ≠ 0 ∧ b = z′ / z) then .reject else
    match intAns with
    | some p =>
      if (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧
          Poly.polyDM (CompPoly.CPolynomial.C η₀) p = CompPoly.CPolynomial.C z * c then
        .sol (CompPoly.CPolynomial.C z⁻¹ * p)
      else .reject
    | none => .no
  | .no => cancelPrimLoopX η₀ b rde (c.natDegree + 2) c n 0

end Exec

/-! ## The oracles at `ℚ(x)` -/

/-- The derivation of `ℚ(x)`. -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- **`α = Dz/z` in `ℚ(x)`?** (P9b at level 0): no polynomial and no non-simple part, integer
residues; `z = ∏ gcd(d, a − n·d′)ⁿ` is built and **checked**. Returns `none` only if an internal
check fails (never a wrong `no`: the residues are found by the complete root finder when the fast
one misses any). -/
def logDeriv0 (α : Lvl 0) : Option (LogDerivAns (Lvl 0)) :=
  let p := parts0 α
  if p.1 ≠ 0 ∨ p.2.1 ≠ 0 then some .no else
  let a := p.2.2.1
  let d := p.2.2.2
  if d.natDegree = 0 then (if α = 0 then some (.yes 1) else some .no) else
  let R := rtResultantF a (CompPoly.CPolynomial.derivative d) d
  let Rq := CompPoly.CPolynomial.divR R (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R))
  let fast := Poly.fastRationalRoots Rq
  let rts := if fast.length = Rq.natDegree then fast else Poly.rationalRoots Rq
  if rts.length ≠ Rq.natDegree ∨ rts.any (fun n => n.den ≠ 1) then some .no else
  let fac (n : ℚ) : Lvl 0 :=
    Run.ofP (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C n * CompPoly.CPolynomial.derivative d))
  let z : Lvl 0 := rts.foldl (fun (acc : Lvl 0) (n : ℚ) => acc * fac n ^ n.num) 1
  if z ≠ 0 ∧ α = Tower.base.D z / z then some (.yes z) else none

/-- **Integer limited integration** `α = m·β + Dz`, `m ∈ ℤ` (`IntLimAns`), through P10's
`limitedIntegrateX` (`α = Dz + c·β`; `c` is unique when `β` is not a derivative, so a non-integer
`c` is a "no"). `none` when the limited integration fails internally. -/
def intLimOf {n : ℕ} (T : Tower n) (α β : Lvl n) : Option (IntLimAns (Lvl n)) :=
  match limitedIntegrateX T α β with
  | .sol z c =>
    match lvlToRat n c with
    | some q => if q.den = 1 then some (.yes q.num z) else some .no
    | none => some .no
  | .no => some .no
  | .fail => none

end Risch.Exp
