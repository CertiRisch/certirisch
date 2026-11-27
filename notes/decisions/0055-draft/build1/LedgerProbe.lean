import Risch.TB.Interface

namespace Risch.TB.LedgerProbe
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
abbrev E := ExprK K0
def X : E := .x
def q (r : ℚ) : E := .cst (r : K0)
def pn : E := .cst (FQ.fvar 0 0)

/-- Per input: the outcome, the ledger's length, and whether every ledger datum lifts from K₀. -/
def row (e : E) : String :=
  let cf := cfFQ repT 0 (nEL e)
  match buildFQ repT 0 e with
  | .error w => s!"refused {match w with | .undefined => "undefined" | .rootOverLog => "rootOverLog" | .outOfScope m => s!"outOfScope {m}" | .internal m => s!"internal {m}"}"
  | .ok c =>
    let data : List (FQ (0 + nEL e)) := c.ledger.flatMap fun ent => match ent with
      | .logK _ cc bb => [cc, bb] | .expK _ a => [a]
    let free := data.all fun d => (cf.ops.back d).isSome
    s!"ok descent={c.descent.isSome} ledger={c.ledger.length} symbolFree={free}"

def inputs : List (String × E) :=
  [("exp(e^{1/2})·exp(-e^{1/2})·x", .mul (.mul (.exp (.exp (q (1/2)))) (.exp (.neg (.exp (q (1/2)))))) X),
   ("x·exp(x)·exp(e^{1/2})/exp(e^{1/2})", .mul (.mul X (.exp X)) (.mul (.exp (.exp (q (1/2)))) (.inv (.exp (.exp (q (1/2))))))),
   ("log(log 2)·x − log(log 2)·x + x", .add (.add (.mul (.log (.log (q 2))) X) (.neg (.mul (.log (.log (q 2))) X))) X),
   ("exp(x + exp(1/2)) · exp(-exp(1/2))", .mul (.exp (.add X (.exp (q (1/2))))) (.exp (.neg (.exp (q (1/2)))))),
   ("exp(x·e^{1/2})", .exp (.mul X (.exp (q (1/2)))))]

#eval inputs.forM fun (nm, e) => IO.println s!"{nm}: {row e}"
end Risch.TB.LedgerProbe
