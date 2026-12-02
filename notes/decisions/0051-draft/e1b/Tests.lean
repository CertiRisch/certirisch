import Risch.Roots.FQ.Complete

/-!
# S2b-E1b-i draft: guards (appended to `Draft.lean` by `assemble.sh`)

B1 over `K₀` run on small questions `α = m·η + Dz/z` at level `0` (the base `K₀(x)`, `Dx = 1`), over
`ℚ` with `ℚ`'s finder and over `ℚ(c₀)` with `FQ 0`'s, through `b1FamK`'s computable body (the
statements are `sorry`, whose proofs are erased). Degenerate settings (§ the ADR's rows).
-/

namespace Risch.S2b.E1b.T
open CompPoly Risch Risch.Exp Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots Risch.FF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : Risch.TB.FQRep := fun x => repTO x

def ans {K : Type} : ExpLogDerivAns K → String
  | .yes m _ => s!"yes {m}"
  | .no => "no"
  | .undecided => "undecided"

-- over `ℚ`
def TQ : TowerK ℚ 0 := .base
def xQ : LvlK ℚ 0 := LvlK.x 0
def BQ (η α : LvlK ℚ 0) : String := ans (b1FamK (K₀ := ℚ) rootFinderQ TQ η α)
-- degenerate: α = 0 answers `yes 0` (z = 1)
#guard BQ 1 0 == "yes 0"
-- α = 2·η
#guard BQ 1 2 == "yes 2"
-- α = Dx/x (z = x, m = 0)
#guard BQ 1 (1 / xQ) == "yes 0"
-- α = 3·η + Dx/x
#guard BQ 1 (3 + 1 / xQ) == "yes 3"
-- m ∉ ℤ: α = η/2
#guard BQ 1 (1 / 2) == "no"
-- a rational log coefficient that is not an integer: α = (1/2)·Dx/x (z would be √x)
#guard BQ 1 (1 / (2 * xQ)) == "no"

-- over `ℚ(c₀)` with `FQ 0`'s finder (decision 2)
abbrev F0 := FQ 0
def c0 : F0 := FQ.fvar 0 0
def TF : TowerK F0 0 := .base
def xF : LvlK F0 0 := LvlK.x 0
def cF (c : F0) : LvlK F0 0 := LvlK.cst 0 c
def BF (η α : LvlK F0 0) : String := ans (b1FamK (rootFinderFQ repT) TF η α)
-- the `K₀` log coefficient: α = c₀·Dx/x is not `m + Dz/z` (its log's coefficient is not rational)
#guard BF 1 (cF c0 / xF) == "no"
-- an honest twin: α = Dx/x + 2
#guard BF 1 (1 / xF + 2) == "yes 2"
-- η with a `K₀` coefficient: η = c₀, α = 2·c₀ (m = 2)
#guard BF (cF c0) (cF (2 * c0)) == "yes 2"
-- η = c₀, α = c₀/2 (m = 1/2): no
#guard BF (cF c0) (cF (c0 / 2)) == "no"

end Risch.S2b.E1b.T
