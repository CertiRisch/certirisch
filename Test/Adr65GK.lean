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
-- D-K1 instances: ℚ embeds by the cast into ℚ(i); NF P by the identity
#guard (ClassCBase.emb (1 / 2 : ℚ) : NF (ClassCBase.B ℚ)) == ((1 / 2 : ℚ) : NF Risch.GC.C6c.D5.Qi)
#guard (ClassCBase.emb (3 : ℚ) : NF (ClassCBase.B ℚ)) != 0
#guard (ClassCBase.emb (NF.gen : NF Risch.GC.C6c.D5.Qi)) == (NF.gen : NF Risch.GC.C6c.D5.Qi)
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
