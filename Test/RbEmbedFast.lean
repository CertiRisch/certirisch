import Risch.GK.C6c5.RBK1

/-!
# The root-block speed-up: the modulus built once, and `presHom` with its basis images computed once

`Risch/NumField/ModFast.lean` (`modulusC_eq_F`, `NF.ofCPoly_eq_F`) and `Risch/GK/M2/PresFast.lean`
(`presHom_eq_F`) are proved `@[csimp]` equalities. This file checks:
- agreement on values: `modulusCF`/`modulusC`, `NF.ofCPolyF`/`NF.ofCPoly` (degrees 2 and 4), and
  `ιOfImgs (presImgs K w)`/`ιOf w` on an accepted witness over `ℚ(√2)` (a constant field other than `ℚ`), on basis
  elements, a general element and `0`;
- that the generic run's compiled callers use the fast version: `baseOKK` (`GK/C6c5/BaseSearchK`) and `rbFactorC1K`
  (`GK/C6c5/RBK1`) call `presHomF` and not `presHom`, read from the compiled IR as `Test/Adr65GKCsimpCalls.lean` does.
Controls: a wrong modulus and a wrong image list disagree; a false claim about the library's IR is rejected.
-/

set_option autoImplicit false

namespace RbEmbedFast

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgCK Risch.NumField Risch.GK.C6c Risch.GK.M2

def q (cs : List ℚ) : PQ := ofList cs
def pqQ (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by decide +kernel
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (Risch.AlgC.zcertOf m2) (by decide +kernel)
abbrev K2 := NF P2

def m4 : PQ := q [1196170940416/299072265625, 0, -2187608/546875, 0, 1]
theorem m4d : 2 ≤ m4.natDegree := by decide +kernel
abbrev P4 : CompPoly.Extension.ExtensionParams ℚ := nfParams m4 m4d

/-! ### The modulus and `NF.ofCPoly` -/

#guard pqQ (modulusCF P2) == pqQ (modulusC P2)
#guard pqQ (modulusCF P2) == [-2, 0, 1]
#guard pqQ (modulusCF P4) == pqQ (modulusC P4)
#guard pqQ (modulusCF P4) == [1196170940416/299072265625, 0, -2187608/546875, 0, 1]
#guard (NF.ofCPolyF (q [3, 1, 5, 0, 7]) : NF P2) == NF.ofCPoly (q [3, 1, 5, 0, 7])
#guard (NF.ofCPolyF (q [3, 1, 5, 0, 7, -1, 2/3]) : NF P4) == NF.ofCPoly (q [3, 1, 5, 0, 7, -1, 2/3])
#guard (NF.ofCPolyF 0 : NF P4) == NF.ofCPoly 0
-- control: reducing mod a different modulus disagrees
#guard (NF.ofCPolyMod (q [-3, 0, 1]) (q [3, 1, 5]) : NF P2) != NF.ofCPoly (q [3, 1, 5])

/-! ### `presHom`'s function from precomputed images, over `ℚ(√2)` -/

def pK (l : List K2) : Poly K2 := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum
/-- `y² = x³ − 2` over `ℚ(√2)`; its fibre factor at `x = 0` and the producer's presentation of it. -/
def Cm : Curve K2 := ⟨2, [pK [2, 0, 0, -1], 0]⟩
def ρ0 : Poly K2 := fibFacK Cm ((0 : ℕ) : K2)
def w0 : PresW := ClassCBase.pres ρ0

#guard checkPres ρ0 w0
#guard (presField w0).d == 4
def r2 : K2 := NF.gen
def xs : List K2 := [1, r2, 0, NF.ofRat 3 + NF.ofRat (2/7) * r2, NF.ofRat (-5) * r2]
#guard xs.all fun x => ιOfImgs (presImgs K2 w0) x == ιOf w0 x
-- control: a wrong image list (the images swapped) disagrees on `√2`
#guard ιOfImgs (presImgs K2 w0).reverse r2 != ιOf w0 r2

/-! ### The compiled callers use `presHomF` -/

open Lean IR

/-- The functions an IR body calls (full and partial applications). -/
partial def bodyCalls : FnBody → Array Name
  | .vdecl _ _ e b =>
    let here := match e with
      | .fap c _ => #[c]
      | .pap c _ => #[c]
      | _ => #[]
    here ++ bodyCalls b
  | .jdecl _ _ v b => bodyCalls v ++ bodyCalls b
  | .case _ _ _ alts => alts.foldl (fun acc a => acc ++ bodyCalls a.body) #[]
  | b => if b.isTerminal then #[] else bodyCalls b.body

/-- The functions `caller`'s compiled code calls, following its own helpers (`_redArg`, `_lam_`, specializations
and shared helpers in the same module). -/
partial def callsIn (env : Environment) (caller : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := [caller]
  let mut out : Array Name := #[]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      match IR.findEnvDecl env c with
      | some (.fdecl _ _ _ b _) =>
        for d in bodyCalls b do
          out := out.push d
          if caller.isPrefixOf d || (d.toString.splitOn "._at_.").length > 1 || (d.toString.splitOn "._lam_").length > 1
              || (d.toString.splitOn "._redArg").length > 1 || (d.toString.splitOn "._closed_").length > 1 then
            todo := d :: todo
      | _ => pure ()
  return out

/-- A compiled name's base declaration: `f._redArg`, `f._boxed`, `f._lam_0`, ... are `f`. -/
def baseOf (n : Name) : String := (n.toString.splitOn "._").headD n.toString

def callsOk (caller : Name) (yes no : List Name) : CoreM Bool := do
  let cs := (callsIn (← getEnv) caller).map baseOf
  return !cs.isEmpty && yes.all (cs.contains ·.toString) && !no.any (cs.contains ·.toString)

def fastN : Name := `Risch.GK.M2.presHomF
def slowN : Name := `Risch.GK.M2.presHom

#guard_msgs in #eval do
  for c in [`Risch.GK.C6c.baseOKK, `Risch.GK.C6c.rbFactorC1K] do
    unless ← callsOk c [fastN] [slowN] do throwError m!"{c}"

-- control: the check rejects a false claim (that `baseOKK` calls the slow `presHom`)
#guard_msgs in #eval do
  if ← callsOk `Risch.GK.C6c.baseOKK [slowN] [] then throwError "control accepted a false claim"

end RbEmbedFast
