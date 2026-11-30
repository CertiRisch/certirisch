import Risch.GC.Places.Defs

/-!
# General curves: the computable data of the divisor layer (ADR 0029 G3b/G4; moved, debt 21 S1)

Moved verbatim from `Risch/GC/Div/Defs.lean` (known debt 21, stage S1, 2026-11-26: import surgery):
the field-generic executable definitions the generic chain (`Risch.GC.Generic`, `Risch.GC.K.*`) uses
— `Mults`, `piPow`, `colN`, `iget`, `resCoords`, `powB`/`powBK` (with `powBK_rat`), `leftInv`, `LCert`,
`PCert`, `prodCoords`, `Mults.subA` — so that the generic chain no longer imports the ℚ divisor
proofs. `Risch/GC/Div/Defs.lean` imports this file, so every importer still sees them; names,
statements and bodies are unchanged.
-/

namespace Risch.GC

open CompPoly IsDedekindDomain

structure Mults where
  fin : List (List ℤ)
  inf : List ℤ
deriving Inhabited

/-- `π^k` products over the listed fibres. -/
def piPow {K : Type} [Field K] [DecidableEq K] (ps : List (Poly K)) (ex : List ℕ) : Poly K := ((ps.zip ex).map fun pk => pk.1 ^ pk.2).prod

/-- Column `j` of a polynomial matrix (rows `k < n`). -/
def colN {K : Type} [Field K] [DecidableEq K] (N : Mat K) (n j : ℕ) : List (Poly K) := (List.range n).map fun k => mget N k j

/-- A truncated series' coefficient at an integer index (`0` below `0`). -/
def iget {K : Type} [Field K] [DecidableEq K] (s : List (Poly K)) (k : ℤ) : Poly K := if k < 0 then 0 else lget s k.toNat

/-- The `θ`-coordinates (length `deg μ`) of a residue. -/
def resCoords {K : Type} [Field K] [DecidableEq K] (μ a : Poly K) : List K := (List.range μ.natDegree).map fun i => (nred μ a).coeff i

/-- The power basis `1, y, …, y^{n-1}` as an order basis (a computation device only). -/
def powB (n : ℕ) : OrderBasis :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : PQ) else 0,
   List.replicate n 1⟩

/-- `powB` over `K` (ADR 0057 K0-2a; `powB` stays ℚ-only, as `pX`/`pC`/`ofList` do, since no argument
fixes `K`). -/
def powBK {K : Type} [Field K] [DecidableEq K] (n : ℕ) : OrderBasis K :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : Poly K) else 0,
   List.replicate n 1⟩

theorem powBK_rat (n : ℕ) : powBK (K := ℚ) n = powB n := rfl

/-- `L·Ψ = I` for `Ψ` given by its columns (`L` by rows): the band map is injective. -/
def leftInv {K : Type} [Field K] [DecidableEq K] (L : List (List K)) (cols : List (List K)) : Bool :=
  let c := cols.length
  L.length == c &&
  (List.range c).all fun a => (List.range c).all fun b =>
    (((L.getD a []).zip (cols.getD b [])).map fun p => p.1 * p.2).sum == if a = b then 1 else 0

/-- **G3-D10.** An `L(D)` certificate (witnesses only, rule 9c): `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ` with
`δ = Π πᵢ^dexpᵢ`; integers `dⱼ`; `N S = h δ I` with `h = Π πᵢ^hexpᵢ`; `g = Π πᵢ^gexpᵢ` covering
`D`'s positive part; left inverses `L` (one per fibre) and `Linf` of the band matrices. -/
structure LCert (K : Type := ℚ) [Zero K] where
  N : Mat K
  d : List ℤ
  S : Mat K
  dexp : List ℕ
  hexp : List ℕ
  gexp : List ℕ
  L : List (List (List K))
  Linf : List (List K)
deriving Inhabited

/-- **G4-D12.** A principal-divisor certificate: `a = δₐ⁻¹ Σ uₖ bₖ` and its inverse
`a⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` (both denominators over the listed fibres). -/
structure PCert (K : Type := ℚ) [Zero K] where
  u : List (Poly K)
  aexp : List ℕ
  u' : List (Poly K)
  aexp' : List ℕ
deriving Inhabited

/-- Coordinates of a product (structure constants of the checked basis, G1's `MaxCert.m`). -/
def prodCoords {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) (u v : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 mc i j k).sum

/-- Lower the multiplicity of one listed place by 1 (`A = (isInf, fibre, place)`). -/
def Mults.subA (m : Mults) (A : Bool × ℕ × ℕ) : Mults :=
  if A.1 then { m with inf := m.inf.modify A.2.2 (· - 1) }
  else { m with fin := m.fin.modify A.2.1 (·.modify A.2.2 (· - 1)) }

end Risch.GC
