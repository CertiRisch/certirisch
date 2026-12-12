import Risch.S2b.CompleteOn
import Risch.FF.Canon
namespace Risch.S2b.ProbeDen
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b
def repT : FQRep := fun x => Risch.FF.repCanon x
abbrev E0 := ExprK (FQ 0)
def q (a : ℤ) (b : ℕ) : E0 := .cst (((a : ℚ) / b : ℚ) : FQ 0)
def ex2 : E0 := .exp (.mul .x .x)
def s2 : E0 := .exp (.mul (q 1 2) (.log (q 2 1)))
-- e^{x²}/(x − √2) and e^{x²}/(1 + √2)
def d1 : E0 := .mul ex2 (.zpow (.add .x (.neg s2)) (-1))
def d2 : E0 := .mul ex2 (.zpow (.add (q 1 1) s2) (-1))
def info (e₀ : E0) : String :=
  let cf := cfFQ repT 0 (nEL e₀)
  match (towerBuilderFQ 0).build repT e₀ with
  | .error _ => "builder refused"
  | .ok c =>
    match repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
    | .error _ => "unchecked"
    | .ok o =>
      let J := nEL e₀
      let symFree := fun (x : FQ (0 + nEL e₀)) => (List.range J).all fun j => freeOfVar repT (symVar 0 j) x
      let symDenFree := fun (x : FQ (0 + nEL e₀)) => (List.range J).all fun j => denFreeOfVar repT (symVar 0 j) x
      s!"sfIn={sfIn e₀} hasW={c.hasW} desc={o.descent.isSome} L={o.ledger.length} " ++
      s!"towerDen free of symbols={(denCoeffs o.n o.top).all symFree} " ++
      s!"coeff dens free of symbols={(coeffsF o.n o.top).all symDenFree} | run: " ++
      match runE (towerBuilderFQ 0) repT true e₀ with
      | .ranRel .. => "rel" | .ranGen .. => "gen" | .refused .notFree => "refused notFree"
      | .refused _ => "refused other" | _ => "other"
#eval [("e^{x²}/(x − √2)", info d1), ("e^{x²}/(1 + √2)", info d2)]
end Risch.S2b.ProbeDen
