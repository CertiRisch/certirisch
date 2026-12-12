import Risch.S2b.CompleteOn
import Risch.S2b.RadFree

/-!
# ADR 0064 §16.6: N1-S4's amended texts, K and W, for sign-off

Compiles against `main` (`lake env lean -DautoImplicit=false` from a worktree of `main`). The names
carry a `K`/`W` suffix here; on the branch they replace `S2bInN1`, `SplitCertR` and its definitions,
`RelProp` and `radRoute`.

- **K (the lead, 2026-12-12): the scope clause "the radical algebra is a field"** (`KummerRun`),
  added to N1-D7.
- **W (the lead, 2026-12-12, after the spike `N1S4Spike.lean`): structured witnesses.** The split's
  witnesses are given over the free tower (`LvlK` over `subD`, the constants without the dependent
  symbols). The run includes them in the full tower (`RDE.emb`), so their freeness holds by type and
  the check reads no canonical form.
-/

namespace Risch.S2b.N1S4Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b

variable {k : ℕ}

/-! ## K -/

/-- **N1-D7′ (signed off 2026-12-12, §14.3; verbatim from `N1G1Draft.lean`). The radicals stay out of the tower and out of the radicands**, on every
pass of pass 1 from every reached choice (as `NoWitRun`). The pass's ledger is split as the run
splits it (`splitLedger`, C-D13's signed body), and then:
- (i) the tower's generators are free of every dependent symbol (`radRoute`'s own check);
- (ii) every log entry on which a dependent entry has a nonzero coordinate has an argument free of
  every dependent symbol (so the radicands `w_g` and the free factors `w′_j` are free). -/
def RadFlatRun (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let deps := (RadDyn.splitLedger cf.σ st.L).2
    let dep := deps.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    (∀ j ∈ dep, towerFreeOfVar rep (symVar k j) st.s.T = true) ∧
    ∀ d ∈ deps, ∀ ir ∈ d.2, ir.2 ≠ 0 → ∀ j ∈ dep,
      freeOfVar rep (symVar k j) ((st.L.getD ir.1 (.expK 0 0)).b cf.σ) = true


/-- **N1-D7″ (new, K). The radical algebra is a field**, on every pass of pass 1 from every reached
choice (as `RadFlatRun`). The pass's ledger is split as the run splits it (`splitLedger`), with the
run's Smith-form generators (`gensOf`, C-D13's signed body). The algebra
`F[T_g] / (T_g^{n_g} − w_g)` over the free field `F` (N1-D6's `freeField`) is a field, where the
`w_g` are the generators' radicands. -/
def KummerRun (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let sp := RadDyn.splitLedger cf.σ st.L
    let dep := sp.2.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    ∀ gens ders, RadDyn.gensOf st.L sp.1 sp.2 = some (gens, ders) →
      ∃ w : Fin gens.length → freeField rep k (nEL e₀) dep,
        (∀ g, (w g : FQ (k + nEL e₀)) = freeMono cf.σ st.L (gens.get g).ns) ∧
        IsField (MvPolynomial (Fin gens.length) (freeField rep k (nEL e₀) dep) ⧸
          Ideal.span (Set.range fun g : Fin gens.length =>
            MvPolynomial.X (R := freeField rep k (nEL e₀) dep) g ^ (gens.get g).n -
              MvPolynomial.C (σ := Fin gens.length) (w g)))

/-- **N1-D7 (C-D14‴; amended, (G1) and K). N1's scope**: as signed at §14.3, plus `KummerRun`.
Perfect-power radicands with a zero-divisor denominator (`e^{x²}/(√4 + 2)`) are outside. The
perfect-power reduction (PP, ADR 0064 §16.2) is known debt. -/
def S2bInN1K (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ RadFlatRun rep e₀ ∧ KummerRun rep e₀

/-! ## W -/

section W

variable {m : ℕ}

/-- **N1-D3a (new, W). `FQ.otherSubD` with a computable structure** (the same carrier; `subD_eq`).
`FQ.otherSubD` is a `Subfield.closure`, so the field instance on its subtype does not compile. -/
def subD (m : ℕ) (D : List ℕ) : Subfield (FQ m) where
  carrier := {y | y ∈ FQ.otherSubD m D}
  mul_mem' := fun ha hb => (FQ.otherSubD m D).mul_mem ha hb
  one_mem' := (FQ.otherSubD m D).one_mem
  add_mem' := fun ha hb => (FQ.otherSubD m D).add_mem ha hb
  zero_mem' := (FQ.otherSubD m D).zero_mem
  neg_mem' := fun ha => (FQ.otherSubD m D).neg_mem ha
  inv_mem' := fun _ ha => (FQ.otherSubD m D).inv_mem ha

theorem subD_eq (m : ℕ) (D : List ℕ) : subD m D = FQ.otherSubD m D := by ext; rfl

/-- **N1-D3b (new, W). An element of `R_D`, structured**: monomials in the dependent symbols `D`
(exponent vectors) with coefficients in the free tower. -/
abbrev RDE (m : ℕ) (D : List ℕ) (n : ℕ) := List (List ℕ × LvlK ↥(subD m D) n)

/-- **N1-D3b (W).** Its value in the full tower: `Σ_e (Π_v σ_v^{e_v})·ι(c_e)` (computed by the
run). -/
def RDE.emb {D : List ℕ} {n : ℕ} (p : RDE m D n) : LvlK (FQ m) n :=
  (p.map fun t => LvlK.cst n (((D.zip t.1).map fun ve =>
      (if h : ve.1 < m + 1 then FQ.fvar m ⟨ve.1, h⟩ else 0) ^ ve.2).prod) *
    LvlK.mapF (subD m D).subtype n t.2).sum

/-- Every exponent vector has `D`'s length. -/
def RDE.wf {D : List ℕ} {n : ℕ} (p : RDE m D n) : Bool := p.all fun t => t.1.length == D.length

/-- **N1-D3 (amended, F4 and W). A split certificate** (witnesses only):
- the dependent symbols' variables `D`;
- the parts' numerators `fs` and `N₀`, in the free tower;
- the relation cofactors `hs`, `ks`, the multiplier `d` and its cofactors `hs'`, `ks'`, structured
  over `D`. -/
structure SplitCertW (m n : ℕ) where
  D : List ℕ
  fs : List (LvlK ↥(subD m D) n)
  hs : List (RDE m D n)
  ks : List (RDE m D n)
  d : RDE m D n
  n0 : LvlK ↥(subD m D) n
  hs' : List (RDE m D n)
  ks' : List (RDE m D n)

/-- **N1-D3 (W). The parts the run decides**: `f_e / N₀`, included in the full tower. -/
def SplitCertW.parts {n : ℕ} (sc : SplitCertW m n) : List (LvlK (FQ m) n) :=
  sc.fs.map fun f => LvlK.mapF (subD m sc.D).subtype n (f / sc.n0)

/-- **N1-D3 (amended, A1, F4 and W). The run's check of a split** (`top`, the `θ_g`, the `w_g`, the
`w′_j` and the relation combinations `rels` computed by the run). `D` must be the dependent symbols'
variables. The free tower types the parts, `N₀` and the cofactors' coefficients, so no freeness
clause reads a canonical form. The identities are F4's:
`d = N₀ + rels hs' ks'` and `d·top = Σ_e θ^e·f_e + rels hs ks`. -/
def SplitCertW.check (k : ℕ) {n : ℕ} (σ : List (FQ m)) (Lg : List (LedgerE (FQ m)))
    (rc : RadCert) (top : LvlK (FQ m) n) (sc : SplitCertW m n) : Bool :=
  let θ := fun (g : RadGen) => LvlK.cst n (g.mono σ Lg)
  let mono := fun (e : List ℕ) => ((rc.gens.zip e).map fun ge => θ ge.1 ^ ge.2).prod
  let box := boxIdx (rc.gens.map (·.n))
  let ι := LvlK.mapF (subD m sc.D).subtype n
  sc.D == rc.dep.map (symVar k) &&
  sc.fs.length == box.length && sc.hs.length == rc.gens.length && sc.ks.length == rc.ders.length &&
  sc.hs'.length == rc.gens.length && sc.ks'.length == rc.ders.length &&
  sc.hs.all RDE.wf && sc.ks.all RDE.wf && sc.d.wf && sc.hs'.all RDE.wf && sc.ks'.all RDE.wf &&
  decide (sc.n0 ≠ 0) &&
  decide (sc.d.emb = ι sc.n0 + rels σ Lg rc (sc.hs'.map RDE.emb) (sc.ks'.map RDE.emb)) &&
  decide (sc.d.emb * top = ((box.zip sc.fs).map fun ef => mono ef.1 * ι ef.2).sum +
    rels σ Lg rc (sc.hs.map RDE.emb) (sc.ks.map RDE.emb))

/-- **C-D12 (amended, W). The radical proposer** (untrusted): candidates, each re-checked by N1-D2
and N1-D3; the run takes the first that passes. -/
abbrev RelPropW := ∀ {m n : ℕ}, List (FQ m) → List (LedgerE (FQ m)) → LvlK (FQ m) n →
  List (RadCert × SplitCertW m n)

end W

/-- **ADR 0064 N1-D5 (amended, W). The radical route**: as signed, with the W check and parts. The
split check no longer takes `rep`. -/
def radRouteW (P : (m : ℕ) → RunParamsE (FQ m)) (rad : RelPropW) (pp : PtProp) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (o : RepOutC (FQ k) (FQ (k + nEL e₀))) :
    Option (RadCert × SplitCertW (k + nEL e₀) o.n ×
      List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)) :=
  let cf := cfFQ rep k (nEL e₀)
  let ok := fun (cand : RadCert × SplitCertW (k + nEL e₀) o.n) =>
    cand.1.check rep k cf.σ o.ledger && cand.2.check k cf.σ o.ledger cand.1 o.top &&
      cand.1.dep.all (fun j => towerFreeOfVar rep (symVar k j) o.T) &&
      freeE rep pp k (nEL e₀) (o.ledger.filter fun ent => !cand.1.dep.contains ent.idx)
  match (rad cf.σ o.ledger o.top).find? ok with
  | none => none
  | some (rc, sc) => some (rc, sc, sc.parts.map fun fi =>
      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)

/-- **N1-S4 (C-S2 amended in place; scope amended, (G1) and K).** The statement text as signed at
§14.3, with the scope through `S2bInN1K`. The run is `runE` with W's `radRoute` and the proposer
`radDyn` ported to W. -/
theorem integrateE_completeOn_N1K (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1K rep e₀) (runE (towerBuilderFQ k) rep) := by
  sorry

/-! ## Sanity tests (W): §13.2's honest example and forgeries -/

section Tests

open RadDyn

def repT : FQRep := fun x => Risch.FF.repCanon x
abbrev E0 := ExprK (FQ 0)
def q (a : ℤ) (b : ℕ := 1) : E0 := .cst (((a : ℚ) / b : ℚ) : FQ 0)
def ex2 : E0 := .exp (.mul .x .x)
def rt (a : ℤ) (b : ℕ) (c : ℤ) : E0 := .exp (.mul (q a b) (.log (q c)))
/-- `e^{x²}/(x − √2)` -/
def eD : E0 := .mul ex2 (.inv (.add .x (.neg (rt 1 2 2))))

/-- The run's output and radical certificate for `eD`, and a split built by `mk` from the dependent
variables `D`, checked by W's check. -/
def chkW (mk : (D : List ℕ) → SplitCertW (0 + nEL eD) 1) : Option Bool :=
  let cf := cfFQ repT 0 (nEL eD)
  match (towerBuilderFQ 0).build repT eD with
  | .error _ => none
  | .ok c =>
    match repOfC cf.ι (nEL eD) cf.σ (eD.mapC cf.ι) c with
    | .error _ => none
    | .ok o =>
      if h : o.n = 1 then
        let sp := splitLedger cf.σ o.ledger
        match gensOf o.ledger sp.1 sp.2 with
        | none => none
        | some (gens, ders) =>
          let rc : RadCert := ⟨gens, ders⟩
          some ((mk (rc.dep.map (symVar 0))).check 0 cf.σ o.ledger rc (h ▸ o.top))
      else none

/-- §13.2's honest split: `d = x² − σ²`, `d·top = x·t + σ·t`, `N₀ = x² − 2`, `hs' = [−1]`. The
perturbations are forgeries. -/
def splitD (variant : ℕ) (D₀ : List ℕ) : SplitCertW (0 + nEL eD) 1 :=
  let D := if variant = 4 then [] else D₀
  let c := fun (a : ℚ) => LvlK.cst 1 (⟨(a : FQ (0 + nEL eD)), SubfieldClass.ratCast_mem (subD _ D) a⟩ : ↥(subD _ D))
  let x : LvlK ↥(subD (0 + nEL eD) D) 1 := LvlK.x 1
  let t : LvlK ↥(subD (0 + nEL eD) D) 1 := LvlK.t 0
  let e0 := D.map fun _ => 0
  let e2 := D.map fun _ => 2
  { D := D
    fs := if variant = 3 then [x * t] else [x * t, t]
    hs := [[]]
    ks := [[]]
    d := [(e0, x * x), (e2, c (-1))]
    n0 := if variant = 1 then 0 else if variant = 2 then x * x - c 3 else x * x - c 2
    hs' := [[(e0, c (-1))]]
    ks' := [[]] }

#guard chkW (splitD 0) == some true    -- honest
#guard chkW (splitD 1) == some false   -- `N₀ = 0`
#guard chkW (splitD 2) == some false   -- `N₀` off by a free constant: the multiplier identity fails
#guard chkW (splitD 3) == some false   -- a part missing (length)
#guard chkW (splitD 4) == some false   -- `D` not the dependent symbols

end Tests

end Risch.S2b.N1S4Draft
