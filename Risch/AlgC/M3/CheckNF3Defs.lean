import Risch.AlgC.M2.RB.ChainDefs

/-!
# ADR 0060 stage S5a: the run's direct check with the places at infinity (§11r; signed off 2026-12-05)

`HintInfK` (M3-D36b) asks the witness data at infinity that `ordRedK3` reads (`μ`, `cinv`, `ys[r']`) to be
`R`-integral. Milestone 2's `polysNF`/`checkNF`/`boundNF` read the finite fibres only, so the run's prime
search did not supply it (§11r, call-site check). M3-D25c `polysNF3` adds those three polynomials at each
place at infinity; M3-D25d `checkNF3` and M3-D24′ `boundNF3` are milestone 2's over it. `primeOKRBS3` and
`primeOKRBAS3` (M3-D25b) read `checkNF3`.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.NumField

/-- The infinity data of `yⁿ = f`: `(g, e, β, r')`, `g = gcd(n, d)`, `e = n/g`, `β = d/g`, `E = ⌈d/n⌉`,
`r' = (n·E − d)/g`. -/
def infArith (n d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let g := Nat.gcd n d
  let E := (d + n - 1) / n
  (g, n / g, d / g, (n * E - d) / g)

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- The witness data at infinity that `ordRedK3` reads: each place's `μ`, `cinv`, `ys[r']`. -/
def polysInf3 (n : ℕ) (s : Risch.GC.K.WSuppK K W) (f : Poly K) : List (Poly K) :=
  s.inf.places.flatMap fun w => [w.μ, w.cinv, lget w.ys (infArith n f.natDegree).2.2.2]

/-- **M3-D25c (§11r). The polynomials the run's check makes integral:** milestone 2's `polysNF` and
`polysInf3`. -/
def polysNF3 (n : ℕ) (s : Risch.GC.K.WSuppK K W) (f : Poly K) : List (Poly K) :=
  M2.polysNF s f ++ polysInf3 n s f

/-- The precision read at infinity (§11s (b)): every place at infinity carries `ys[r']`, i.e. `r' < #ys`. -/
def lenInf3 (n : ℕ) (s : Risch.GC.K.WSuppK K W) (f : Poly K) : Bool :=
  s.inf.places.all fun w => decide ((infArith n f.natDegree).2.2.2 < w.ys.length)

/-- **M3-D25d (§11r; §11s (b), signed off 2026-12-05). The direct check at a degree-1 prime `R`** over `polysNF3`,
and the precision at infinity `lenInf3` (independent of `R`). -/
def checkNF3 (R : Risch.GC.K.DegOnePrime K) (n : ℕ) (s : Risch.GC.K.WSuppK K W) (f : Poly K) : Bool :=
  (polysNF3 n s f).all (Risch.GC.K.polyIntK R) && lenInf3 n s f

/-- **M3-D24′ (§11r). The run's bound** over `polysNF3` (milestone 2's `boundNF` over the longer list). -/
def boundNF3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (n : ℕ) (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P)) : ℕ :=
  let crds : NF P → List ℚ := fun x => (List.range P.d).map fun k =>
    if h : k < P.d then x.coord ⟨k, h⟩ else 0
  ratBound ((List.range P.d).map (fun k => P.lowerCoeffNat k) ++
    (polysNF3 n s f).flatMap fun a => (List.range (a.natDegree + 1)).flatMap fun k => crds (a.coeff k))

end Risch.AlgC.M3
