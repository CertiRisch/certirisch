import Risch

/-!
# ADR 0065 field-generic class C, group 1 (GK-1): the stage 1 draft tests (checklist items 2, 3, 8; rules 9, 9b)

The signed draft v1's tests (`~/scratch/adr65/s1/Tests.v1.lean`, the `#guard`s unchanged) of the computable parts of
D-K0 and D-K1, run against the library (`Risch/GK/Defs.lean`), and the draft's definitional checks (its `example`s,
`~/scratch/adr65/s1/Draft.v1.lean`): the ℚ texts are the generic ones at `ℚ` field by field.
-/

set_option autoImplicit false

namespace Risch.AlgCK.T
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Risch.NumField

def pq (l : List ℚ) : PQ := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
/-- `y² = x³ − 2` with integrand `(1 + 2y)/(x − 3)` -/
def inp0 : AlgInput := ⟨⟨2, [pq [2, 0, 0, -1], 0]⟩, [pq [1], pq [2]], pq [-3, 1]⟩
-- toK keeps every field (honest)
#guard (toK inp0).C.n == 2 && (toK inp0).C.low == inp0.C.low
#guard (toK inp0).num == inp0.num
#guard (toK inp0).den == inp0.den
-- degenerate: empty numerator, zero denominator, n < 2 pass through unchanged (Valid reads them)
def inpD : AlgInput := ⟨⟨1, [pq [1]]⟩, [], 0⟩
#guard (toK inpD).num == [] && (toK inpD).den == 0 && (toK inpD).C.n == 1
-- answers: an element, a block answer
def e1 : AEltK ℚ := ⟨[[pq [1], pq [0, 1]], []], [pq [1, 1]]⟩
def e2 : AEltK ℚ := ⟨[[pq [5]]], [pq [2]]⟩
#guard (ofKE e1).num == e1.num && (ofKE e1).den == e1.den
def a1 : AlgAntider2K ℚ := ⟨e1, [(pq [-2, 0, 1], [(pq [0, 1], e2), (pq [1], e1)])]⟩
#guard (ofKA a1).v.num == e1.num && (ofKA a1).v.den == e1.den
#guard (ofKA a1).blocks.length == 1
#guard ((ofKA a1).blocks.map (·.1)) == [pq [-2, 0, 1]]
#guard ((ofKA a1).blocks.map fun b => b.2.map (·.1)) == [[pq [0, 1], pq [1]]]
#guard ((ofKA a1).blocks.map fun b => b.2.map (·.2.num)) == [[e2.num, e1.num]]
def tag {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}" | .notElementary => "notElementary" | .refused w => s!"refused {repr w}"
#guard tag (ofK (inp := inp0) (.integral a1)) == "integral 1"
#guard tag (ofK (inp := inp0) .notElementary) == "notElementary"
#guard tag (ofK (inp := inp0) (.refused .reducible)) == "refused Risch.AlgC.AlgRefuse.reducible"
#guard tag (ofK (inp := inp0) (.refused .outOfScope)) == "refused Risch.AlgC.AlgRefuse.outOfScope"
-- D-K1a instances: ℚ has one coordinate; NF P's coordinates are its power-basis coordinates
#guard ClassCBase.d ℚ == 1 && ClassCBase.coordQ (1 / 2 : ℚ) 0 == 1 / 2
#guard ClassCBase.d (NF Risch.GC.C6c.D5.Qi) == 2
-- D-K1's factor system over ℚ: x² − 1 = (x − 1)(x + 1)
#guard ((ClassCBase.fs (K₀ := ℚ)).factor (pq [-1, 0, 1])).length == 2
#guard ((ClassCBase.fs (K₀ := ℚ)).factor (pq [1, 0, 1])).length == 1


/-! ## The draft's definitional checks (`Draft.v1.lean`, "(1) definitional checks") -/

universe u
open scoped Differential

example (inp : AlgInput) : (toK inp).Valid = inp.Valid := rfl
example (inp : AlgInput) : SCK (toK inp) = Risch.GC.C6c.SC inp := rfl
example (inp : AlgInput) (S : AlgInput → Prop) (w : AlgRefuse) :
    meaningK (fun i => S ⟨i.C, i.num, i.den⟩) (toK inp) w = w.Meaning S inp := by cases w <;> rfl
example {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) : (toKR R).gVal = R.gVal := rfl

end Risch.AlgCK.T

/-! ## D-K1 amendment A (ADR 0065 §28.52): the draft tests, honest and forged presentation witnesses (ℚ, ℚ(√2)) -/
namespace Risch.AlgCK.TA
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK
def pq (l : List ℚ) : PQ := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
def zsq1 : Poly ℚ := pq [1, 0, 1]      -- z² + 1
def zcb2 : Poly ℚ := pq [-2, 0, 0, 1]  -- z³ − 2
-- honest: the producer's presentations pass
#guard checkPres zsq1 (ClassCBase.pres zsq1)
#guard checkPres zcb2 (ClassCBase.pres zcb2)
#guard (presOf zsq1).isSome && (presOf zcb2).isSome
-- forged θ: w + 1 is not a root of z² + 1
#guard !checkPres zsq1 { ClassCBase.pres zsq1 with θ := pq [1, 1] }
-- forged M: z² + 1's presentation claimed for z³ − 2 (degree mismatch)
#guard !checkPres zcb2 (ClassCBase.pres zsq1)
-- forged M: reducible modulus z² − 1
#guard !checkPres (pq [-1, 0, 1]) (ClassCBase.pres (pq [-1, 0, 1]))
-- forged ι: 1 ↦ 2 (not a ring hom)
#guard !checkPres zsq1 { ClassCBase.pres zsq1 with ιb := [pq [2]] }
-- forged ι: 1 ↦ 2 with the back matrix halved, so only ι(1) = 1 catches it (θ is still a root, the map still spans)
#guard !checkPres zsq1 { ClassCBase.pres zsq1 with ιb := [pq [2]], back := [[1/2, 0], [0, 1/2]] }
-- forged back matrix: one entry changed
#guard !checkPres zcb2 { ClassCBase.pres zcb2 with back := [[1, 0, 0], [0, 1, 0], [0, 0, 2]] }
-- forged: π reducible, (z² + 1)(z² + 2), presented by z² + 1's field (θ a root of one factor; spans, but deg M < deg π)
def zred : Poly ℚ := zsq1 * pq [2, 0, 1]
#guard !checkPres zred { ClassCBase.pres zsq1 with back := [[1, 0], [0, 1], [0, 0], [0, 0]] }
-- linear π over ℚ: no NF of degree 1, rejected (the run keeps ℚ-linear factors on its ℚ path)
#guard !checkPres (pq [-3, 1]) (ClassCBase.pres (pq [-3, 1]))
-- the other root −w of z² + 1 is legitimate (conjugation): passes
#guard checkPres zsq1 { ClassCBase.pres zsq1 with θ := pq [0, -1], back := [[1, 0], [0, -1]] }
end Risch.AlgCK.TA

namespace Risch.AlgCK.TA2
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK
def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2
def r2 : K2 := NF.gen
def pK (l : List K2) : Poly K2 := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
def z3 : Poly K2 := pK [-3, 0, 1]      -- z² − 3, irreducible over ℚ(√2)
def zr : Poly K2 := pK [-r2, 1]        -- z − √2, linear over ℚ(√2) (residue field ℚ(√2) itself)
def z1 : Poly K2 := pK [1, 0, 1]       -- z² + 1
#guard checkPres z3 (ClassCBase.pres z3)
#guard checkPres zr (ClassCBase.pres zr)
#guard checkPres z1 (ClassCBase.pres z1)
-- forged: z² − 3's presentation claimed for z² + 1 (θ not a root)
#guard !checkPres z1 (ClassCBase.pres z3)
-- forged: back matrix dropped
#guard !checkPres z3 { ClassCBase.pres z3 with back := [] }
-- forged ι: β ↦ 2β (not multiplicative: (2β)² = 8 ≠ 2)
#guard !checkPres z3 { ClassCBase.pres z3 with ιb := (ClassCBase.pres z3).ιb.zipIdx.map fun (p : PQ × ℕ) => if p.2 = 1 then 2 * p.1 else p.1 }
-- forged ι: √2 ↦ 2√2 (ι(1) = 1 but not multiplicative), with the back matrix recomputed for these basis images, so
-- only multiplicativity catches it
def forgeNF (π : Poly K2) (ιb : List PQ) : PresW :=
  let w := ClassCBase.pres π
  let dM := (presField w).d
  let n := π.natDegree
  let colv (c : ℕ) : NF (presField w) := NF.ofCPoly (ιb.getD (c % 2) 0) * (NF.ofCPoly w.θ) ^ (c / 2)
  let A : Array (Array ℚ) := (Array.range dM).map fun r => (Array.range (n * 2)).map fun c =>
    if h : r < dM then NF.coord (colv c) ⟨r, h⟩ else 0
  { w with ιb := ιb, back := (invQ A).getD [] }
#guard checkPres z3 (forgeNF z3 (ClassCBase.pres z3).ιb)
#guard !checkPres z3 (forgeNF z3 ((ClassCBase.pres z3).ιb.zipIdx.map fun (p : PQ × ℕ) => if p.2 = 1 then 2 * p.1 else p.1))
end Risch.AlgCK.TA2
