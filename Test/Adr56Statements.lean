import Risch.AlgC.F2.Deliver

/-!
# ADR 0056's signed-off statements and definitions (F2), machine-checked against the repository

ADR 0056 (F2: factorization over a number field `ℚ(α) = NF P` by Trager's norm method; signed off
by the lead 2026-11-22 as v2, Appendix A). Each theorem copy is the signed-off text, proved by the
repository's theorem of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo`. The definitions are pinned by copies of their bodies equal to the
repository's (`rfl`); the structurally recursive `findShiftFrom` by its two defining equations. If a
repository statement or definition drifts from its signed-off text, this file stops compiling.
Rule R2: the deliverable `factorSystemNF` and its irreducibility half `irrCertNF` are `#guard`ed
through the interface on real inputs over `ℚ(3^{1/4})`, `ℚ(i)` and `ℚ(√2)`. Negative control:
`scripts/test_adr56_statements.py`. Docstrings are not compared.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Theorems -/

namespace Adr56Check.T
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial
open Risch.AlgC.F2
local notation "tp" => CPolynomial.toPoly
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

-- toPoly_normQ: text of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
theorem toPoly_normQ (b : Poly (NF P)) :
    tp (normQ b) = Polynomial.resultant (P.poly.map Polynomial.C) (bivar b) := by
  first | (apply _root_.Risch.AlgC.F2.toPoly_normQ <;> assumption) | exact _root_.Risch.AlgC.F2.toPoly_normQ
example : type_of% @Adr56Check.T.toPoly_normQ = type_of% @_root_.Risch.AlgC.F2.toPoly_normQ := rfl
#same_binders Adr56Check.T.toPoly_normQ _root_.Risch.AlgC.F2.toPoly_normQ

-- exists_good_shift: text of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
theorem exists_good_shift (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a)) :
    ∃ s ≤ shiftBound a, M1.sqfreeQ (normQ (shiftNF (s : ℚ) a)) = true := by
  first | (apply _root_.Risch.AlgC.F2.exists_good_shift <;> assumption) | exact _root_.Risch.AlgC.F2.exists_good_shift
example : type_of% @Adr56Check.T.exists_good_shift = type_of% @_root_.Risch.AlgC.F2.exists_good_shift := rfl
#same_binders Adr56Check.T.exists_good_shift _root_.Risch.AlgC.F2.exists_good_shift

-- findShift_spec: text of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
theorem findShift_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a)) :
    M1.sqfreeQ (normQ (shiftNF (findShift a (shiftBound a) : ℚ) a)) = true := by
  first | (apply _root_.Risch.AlgC.F2.findShift_spec <;> assumption) | exact _root_.Risch.AlgC.F2.findShift_spec
example : type_of% @Adr56Check.T.findShift_spec = type_of% @_root_.Risch.AlgC.F2.findShift_spec := rfl
#same_binders Adr56Check.T.findShift_spec _root_.Risch.AlgC.F2.findShift_spec

-- factorSqfNF_spec: text of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
theorem factorSqfNF_spec (a : Poly (NF P)) (ha : a.leadingCoeff = 1) (hsq : Squarefree (tp a))
    (hd : 1 ≤ a.natDegree) :
    (factorSqfNF a).prod = a ∧ (factorSqfNF a).Nodup ∧
      ∀ q ∈ factorSqfNF a, q.leadingCoeff = 1 ∧ Irreducible (tp q) := by
  first | (apply _root_.Risch.AlgC.F2.factorSqfNF_spec <;> assumption) | exact _root_.Risch.AlgC.F2.factorSqfNF_spec
example : type_of% @Adr56Check.T.factorSqfNF_spec = type_of% @_root_.Risch.AlgC.F2.factorSqfNF_spec := rfl
#same_binders Adr56Check.T.factorSqfNF_spec _root_.Risch.AlgC.F2.factorSqfNF_spec

-- factorNF_spec: text of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
theorem factorNF_spec (g : Poly (NF P)) (hg : g ≠ 0) :
    CPolynomial.C g.leadingCoeff * ((factorNF g).map fun qe => qe.1 ^ qe.2).prod = g ∧
      ((factorNF g).map (·.1)).Nodup ∧
      ∀ qe ∈ factorNF g, qe.1.leadingCoeff = 1 ∧ Irreducible (tp qe.1) ∧ 1 ≤ qe.2 := by
  first | (apply _root_.Risch.AlgC.F2.factorNF_spec <;> assumption) | exact _root_.Risch.AlgC.F2.factorNF_spec
example : type_of% @Adr56Check.T.factorNF_spec = type_of% @_root_.Risch.AlgC.F2.factorNF_spec := rfl
#same_binders Adr56Check.T.factorNF_spec _root_.Risch.AlgC.F2.factorNF_spec

end Adr56Check.T

namespace Adr56Check.T5
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial
open Risch.AlgC.F2

-- factorSystemNF_factor: text of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
theorem factorSystemNF_factor (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] :
    (factorSystemNF P).factor = factorNF := by
  first | (apply _root_.Risch.AlgC.F2.factorSystemNF_factor <;> assumption) | exact _root_.Risch.AlgC.F2.factorSystemNF_factor
example : type_of% @Adr56Check.T5.factorSystemNF_factor = type_of% @_root_.Risch.AlgC.F2.factorSystemNF_factor := rfl
#same_binders Adr56Check.T5.factorSystemNF_factor _root_.Risch.AlgC.F2.factorSystemNF_factor

end Adr56Check.T5

/-! ## Definitions -/

namespace Adr56Check.D
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial
open Risch.AlgC.F2
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

-- atZ: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def atZ_C (b : Poly (NF P)) (c : ℚ) : PQ :=
  ((List.range (b.natDegree + 1)).map fun k => pC (c ^ k) * (b.coeff k).toCPoly).sum
example : @atZ_C = @_root_.Risch.AlgC.F2.atZ := rfl

-- normAt: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def normAt_C (b : Poly (NF P)) (c : ℚ) : ℚ := Risch.Poly.resultant (modulusC P) (atZ b c)
example : @normAt_C = @_root_.Risch.AlgC.F2.normAt := rfl

-- normQ: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def normQ_C (b : Poly (NF P)) : PQ :=
  CPolynomial.CLagrange.interpolate (Finset.range (P.d * b.natDegree + 1)) (fun j : ℕ => (j : ℚ))
    fun j => normAt b j
example : @normQ_C = @_root_.Risch.AlgC.F2.normQ := rfl

-- bivar: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
noncomputable def bivar_C (b : Poly (NF P)) : ℚ[X][X] :=
  ∑ k ∈ Finset.range (b.natDegree + 1), ∑ i : Fin P.d,
    Polynomial.C (Polynomial.C ((b.coeff k).coord i) * Polynomial.X ^ k) * Polynomial.X ^ (i : ℕ)
example : @bivar_C = @_root_.Risch.AlgC.F2.bivar := rfl

-- shiftNF: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def shiftNF_C (s : ℚ) (b : Poly (NF P)) : Poly (NF P) :=
  ((List.range (b.natDegree + 1)).map fun k =>
    CPolynomial.C (b.coeff k) * (CPolynomial.X - CPolynomial.C (NF.ofRat s * NF.gen)) ^ k).sum
example : @shiftNF_C = @_root_.Risch.AlgC.F2.shiftNF := rfl

-- shiftBound: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def shiftBound_C (a : Poly (NF P)) : ℕ := P.d ^ 2 * (P.d * a.natDegree) ^ 2
example : @shiftBound_C = @_root_.Risch.AlgC.F2.shiftBound := rfl

-- goodShift: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def goodShift_C (a : Poly (NF P)) (s : ℕ) : Bool := M1.sqfreeQ (normQ (shiftNF (s : ℚ) a))
example : @goodShift_C = @_root_.Risch.AlgC.F2.goodShift := rfl

-- findShift: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def findShift_C (a : Poly (NF P)) (fuel : ℕ) : ℕ := (findShiftFrom a fuel 0).getD 0
example : @findShift_C = @_root_.Risch.AlgC.F2.findShift := rfl

-- liftQ: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def liftQ_C (p : PQ) : Poly (NF P) :=
  ((List.range (p.natDegree + 1)).map fun i => CPolynomial.C (NF.ofRat (p.coeff i)) * CPolynomial.X ^ i).sum
example : @liftQ_C = @_root_.Risch.AlgC.F2.liftQ := rfl

-- monicNF: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def monicNF_C (g : Poly (NF P)) : Poly (NF P) := CPolynomial.C g.leadingCoeff⁻¹ * g
example : @monicNF_C = @_root_.Risch.AlgC.F2.monicNF := rfl

-- factorSqfNF: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def factorSqfNF_C (a : Poly (NF P)) : List (Poly (NF P)) :=
  if a.natDegree ≤ 1 then [a] else
  let s := findShift a (shiftBound a)
  let b := shiftNF (s : ℚ) a
  let ps := factorQ (normQ b)
  if ps.length ≤ 1 then [a] else
  ps.map fun pe => shiftNF (-(s : ℚ)) (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1)
example : @factorSqfNF_C = @_root_.Risch.AlgC.F2.factorSqfNF := rfl

-- factorNF: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def factorNF_C (g : Poly (NF P)) : List (Poly (NF P) × ℕ) :=
  if g = 0 then [] else
  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>
    if ae.1.natDegree = 0 then [] else (factorSqfNF ae.1).map fun q => (q, ae.2)
example : @factorNF_C = @_root_.Risch.AlgC.F2.factorNF := rfl

end Adr56Check.D

namespace Adr56Check.D7
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial
open Risch.AlgC.F2

-- factorSystemNF: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def factorSystemNF_C : FactorDeliverable := fun _ _ => ⟨factorNF, factorNF_spec⟩
example : @factorSystemNF_C = @_root_.Risch.AlgC.F2.factorSystemNF := rfl

-- irrCertNF: body of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
def irrCertNF_C : IrrCertDeliverable (fun _ => Unit) := fun P _ => (factorSystemNF P).toIrrCert
example : @irrCertNF_C = @_root_.Risch.AlgC.F2.irrCertNF := rfl

end Adr56Check.D7

namespace Adr56Check.DRec
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial
open Risch.AlgC.F2
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

-- findShiftFrom: defining equations of ADR 0056 Appendix A (signed off 2026-11-22, v2; as on main)
example (a : Poly (NF P)) (s : ℕ) : findShiftFrom a 0 s = if goodShift a s then some s else none := rfl
example (a : Poly (NF P)) (fuel s : ℕ) :
    findShiftFrom a (fuel + 1) s = if goodShift a s then some s else findShiftFrom a fuel (s + 1) := rfl

end Adr56Check.DRec

namespace Adr56Check.R2
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2

/-! ## Rule R2: the deliverable and its irreducibility half, through the interface

The fields' `Fact` instances come from F1's `ZCert` producer, checked by `native_decide` (CompPoly's
arithmetic is well-founded recursion, which the kernel does not reduce; this file only). -/

def q (cs : List ℚ) : PQ := ofList cs
def m4 : PQ := q [-3, 0, 0, 0, 1]
lemma m4d : 2 ≤ m4.natDegree := by native_decide
abbrev P4 : CompPoly.Extension.ExtensionParams ℚ := nfParams m4 m4d
instance : Fact (Irreducible P4.poly) := fact_irreducible_of_checkIrrZ m4 m4d (zcertOf m4) (by native_decide)
def mi : PQ := q [1, 0, 1]
lemma mid : 2 ≤ mi.natDegree := by native_decide
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid (zcertOf mi) (by native_decide)
def m2 : PQ := q [-2, 0, 1]
lemma m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)

section
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
def Z : Poly (NF P) := CPolynomial.X
def cz (c : NF P) : Poly (NF P) := CPolynomial.C c
end

def α4 : NF P4 := NF.gen
-- GCL Example 8.21 (pp. 383–384): two quadratics over ℚ(3^{1/4}), one of them the book's
def fα : Poly (NF P4) := Z ^ 4 + Z ^ 3 + cz (2 + α4 - α4 ^ 2) * Z ^ 2 + cz (1 + α4 ^ 2 - 2 * α4 ^ 3) * Z - cz 2
def g1 : Poly (NF P4) := Z ^ 2 + cz (1 - α4) * Z + cz (1 - α4 ^ 2)
#guard ((factorSystemNF P4).factor fα).length == 2 && ((factorSystemNF P4).factor fα).any (·.1 == g1)
#guard ((factorSystemNF P4).factor (Z ^ 2 - cz 3)).length == 2     -- needs the shift s = 1
#guard ((factorSystemNF Pi).factor (Z ^ 2 + 1)).length == 2 && ((factorSystemNF Pi).factor (Z ^ 2 - cz 2)).length == 1
#guard ((factorSystemNF P2).factor (Z ^ 4 + 1)).length == 2 && ((factorSystemNF P2).factor (Z ^ 2 - cz 3)).length == 1
#guard (irrCertNF P4).check g1 () && !(irrCertNF P4).check fα ()
#guard (irrCertNF Pi).check (Z ^ 2 - cz 2) () && !(irrCertNF Pi).check (Z ^ 2 + 1) ()
#guard (irrCertNF P2).check (Z ^ 2 - cz 3) () && !(irrCertNF P2).check (Z ^ 4 + 1) ()

end Adr56Check.R2
