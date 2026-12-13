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

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.S2b.RadDyn Risch.Roots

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

/-! ## `reduceTop` and the whole proposer `radDyn`, through the run

`integrateE` with the headline's run parameters and `radDyn` as the proposer (the headline's `runE`
still has `relDyn`, until C-D13's body is wired in). Each answer is the mathematically right one;
the soundness theorem `radRoute_sound` covers any proposer. -/

def kind {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

/-- The run with `radDyn` as its proposer. -/
def runR (e : E0) : String :=
  match integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)) radDyn zrDyn ptDyn true
      (towerBuilderFQ 0) repT e with
  | .viaP _ _ _ r => "viaP " ++ kind r
  | .ranAbs _ _ _ _ _ _ r => "abs " ++ kind r
  | .ranGen _ _ _ _ r => "gen " ++ kind r
  | .ranRel _ _ _ _ _ _ parts => "rel " ++ toString (parts.map fun p => kind p.2)
  | .refused .notFree => "refused notFree" | .refused _ => "refused other" | _ => "other"

def X : E0 := .x
def s2 : E0 := rt 1 2 2

-- one radical, `d = 1`: `√2·e^{x²}` (the part at `θ¹` is `e^{x²}`)
#guard runR e1 == "rel [integral, notElementary]"
-- `∫ √2·2x·e^{x²} = √2·e^{x²}`
#guard runR (.mul s2 (.mul (.mul (q 2) X) ex2)) == "rel [integral, integral]"
-- §12's inputs, answered by F4's multiplier (`d` from `1/Dn`'s coordinates, `N₀ = 1`)
#guard runR (.mul ex2 (.inv (.add X (.neg s2)))) == "rel [notElementary, notElementary]"
#guard runR (.mul ex2 (.inv (.add (q 1) s2))) == "rel [notElementary, notElementary]"
-- `∫ 2x·e^{x²}/(1 + √2) = e^{x²}/(1 + √2)`, and `∫ 1/(x − √2) = log(x − √2)`
#guard runR (.mul (.mul (.mul (q 2) X) ex2) (.inv (.add (q 1) s2))) == "rel [integral, integral]"
#guard runR (.inv (.add X (.neg s2))) == "rel [integral, integral]"
-- §9's related radicals: the part at the right power of the generator
#guard runR e2 == "rel [integral, integral, integral, notElementary]"
#guard runR e4 == "rel [notElementary, integral]"
#guard runR e5 == "rel [integral, integral, integral, notElementary, integral, integral]"
#guard runR e6 == "rel [integral, integral, integral, notElementary]"

/-! ## Negative controls on `reduceTop`'s certificate -/

/-- `radDyn`'s candidate, perturbed by `g`, through the run's two checks. -/
def splitChk (e₀ : E0) (g : ∀ {m n : ℕ}, SplitCertR m n → SplitCertR m n := id) : Option Bool :=
  let cf := cfFQ repT 0 (nEL e₀)
  match (towerBuilderFQ 0).build repT e₀ with
  | .error _ => none
  | .ok c =>
    match repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
    | .error _ => none
    | .ok o =>
      match radDyn (e₀.mapC cf.ι).subterms c.visit cf.σ o.ledger o.top with
      | [(rc, sc)] => some (rc.check repT 0 cf.σ o.ledger &&
          (g sc).check 0 cf.σ o.ledger rc o.top)
      | _ => none

def eD : E0 := .mul ex2 (.inv (.add X (.neg s2)))
#guard splitChk eD == some true
-- the multiplier dropped (`d = 1`, `hs′ = ks′ = 0`, `N₀ = 1`): the split identity fails
#guard splitChk eD (fun sc => { sc with d := [(sc.D.map (fun _ => 0), 1)], n0 := 1, hs' := sc.hs'.map (fun _ => []), ks' := sc.ks'.map (fun _ => []) }) == some false
-- the multiplier's cofactors dropped: `d = N₀ + rels(hs′, ks′)` fails
#guard splitChk eD (fun sc => { sc with hs' := sc.hs'.map (fun _ => []) }) == some false
-- a part changed
#guard splitChk eD (fun sc => { sc with fs := sc.fs.map (· + 1) }) == some false
#guard splitChk e2 == some true
#guard splitChk e2 (fun sc => { sc with hs := sc.hs.map (· ++ [(sc.D.map (fun _ => 0), 1)]) }) == some false

end Risch.S2b.TestsRadDyn
