import Risch.S2b.CompleteOn
import Risch.S2b.RadDyn
import Risch.FF.Canon

/-!
# ADR 0064 N1.2: the radical proposer's steps `splitLedger` and `gensOf` on real ledgers

Each input is built by the run's builder and checked (`repOfC`). `splitLedger` splits the ledger,
`gensOf` (the Smith-form step) gives monomial generators and derived symbols, and the run's own
check `RadCert.check` (N1-D2) accepts the result. The orders are the group's (§9's related-radicals
table: `2^{1/4}·√2` has one generator of order 4, `√2·2^{3/2}` one of order 2, `2^{1/6}·2^{1/3}` one
of order 6). Negative controls: each certificate with an order or a derived symbol's exponent changed
is refused.
-/

namespace Risch.S2b.TestsRadDyn

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.S2b.RadDyn

def repT : FQRep := fun x => Risch.FF.repCanon x
abbrev E0 := ExprK (FQ 0)
def q (a : ℤ) (b : ℕ := 1) : E0 := .cst (((a : ℚ) / b : ℚ) : FQ 0)
def ex2 : E0 := .exp (.mul .x .x)
/-- `c^{a/b} = exp((a/b)·log c)` -/
def rt (a : ℤ) (b : ℕ) (c : ℤ) : E0 := .exp (.mul (q a b) (.log (q c)))

/-- The generators' orders, and the run's check of the certificate after `f` perturbs it. -/
def gensChk (e₀ : E0) (f : RadCert → RadCert := id) : Option (List ℕ × Bool) :=
  let cf := cfFQ repT 0 (nEL e₀)
  match (towerBuilderFQ 0).build repT e₀ with
  | .error _ => none
  | .ok c =>
    match repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
    | .error _ => none
    | .ok o =>
      let (free, deps) := splitLedger cf.σ o.ledger
      match gensOf o.ledger free deps with
      | none => none
      | some (gens, ders) =>
        let rc := f ⟨gens, ders⟩
        some (rc.gens.map (·.n), rc.check repT 0 cf.σ o.ledger)

def e1 : E0 := .mul (rt 1 2 2) ex2
def e2 : E0 := .mul (.mul (rt 1 4 2) (rt 1 2 2)) ex2
def e3 : E0 := .mul (.mul (rt 1 2 2) (rt 1 4 2)) ex2
def e4 : E0 := .mul (.mul (rt 1 2 2) (rt 3 2 2)) ex2
def e5 : E0 := .mul (.mul (rt 1 6 2) (rt 1 3 2)) ex2
def e6 : E0 := .mul (.mul (rt 1 2 2) (rt 1 2 3)) ex2
/-- `6^{1/2}·2^{1/4}`: the classes of `(¼, ½)` and `(¼, 0)` (`G ≅ ℤ/2 × ℤ/4`, no basis of ledger
classes; §9) -/
def e7 : E0 := .mul (.mul (.exp (.add (.mul (q 1 4) (.log (q 2))) (.mul (q 1 2) (.log (q 3)))))
  (rt 1 4 2)) ex2

-- one radical: one generator, `θ = σ`
#guard gensChk e1 == some ([2], true)
-- §9's related radicals: one generator each, of the group's order
#guard gensChk e2 == some ([4], true)
#guard gensChk e3 == some ([4], true)
#guard gensChk e4 == some ([2], true)
#guard gensChk e5 == some ([6], true)
-- independent radicals: two generators
#guard gensChk e6 == some ([2, 2], true)
-- `ℤ/2 × ℤ/4`: two generators, orders `2` and `4` in some order
#guard (gensChk e7).map (fun r => (r.1.mergeSort (· ≤ ·), r.2)) == some ([2, 4], true)

/-! ## Negative controls: the run's check refuses perturbed certificates -/

-- an order doubled
#guard gensChk e2 (fun rc => ⟨rc.gens.map fun g => { g with n := 2 * g.n }, rc.ders⟩) ==
  some ([8], false)
-- an order halved (`2^{1/4}` claimed of order 2)
#guard gensChk e2 (fun rc => ⟨rc.gens.map fun g => { g with n := g.n / 2 }, rc.ders⟩) ==
  some ([2], false)
-- a derived symbol's exponent changed
#guard gensChk e4 (fun rc => ⟨rc.gens, rc.ders.map fun d => { d with cs := d.cs.map (· + 1) }⟩) ==
  some ([2], false)
-- a derived symbol's free factor dropped (`√8 = 2·√2` claimed as `√2`)
#guard gensChk e4 (fun rc => ⟨rc.gens, rc.ders.map fun d => { d with ms := d.ms.map fun _ => 0 }⟩) ==
  some ([2], false)
-- a dependent symbol left underived
#guard gensChk e2 (fun rc => ⟨rc.gens, rc.ders.drop 1⟩) == some ([4], false)

end Risch.S2b.TestsRadDyn
