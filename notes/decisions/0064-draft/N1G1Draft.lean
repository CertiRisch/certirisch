import Risch.S2b.CompleteOn

/-!
# ADR 0064 §14.3: (G1), the amended N1-D7 and N1-S4 texts, for sign-off

Compiles against branch `adr64-n12p` (`lake env lean` from its worktree). The names carry a `G`
suffix here; on the branch they replace `S2bInN1` and `integrateE_completeOn_N1`.
-/

namespace Risch.S2b.N1G1Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.S2b

variable {k : ℕ}

/-- **N1-D7′ (new, (G1)). The radicals stay out of the tower and out of the radicands**, on every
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

/-- **N1-D7 (C-D14‴; amended, (G1)). N1's scope**: `S2bIn` inputs (`sfIn`, in class) whose pass 1
pushes no witness generator (witness certificates are N2–N3's), and whose radicals stay out of the
tower and the radicands (`RadFlatRun`). Unlike `S2bInR`, an exp's argument may mention a log
(`e^{½·log 2}`). Nested radicals (`√(1+√2)`) are outside: they belong to the algebraic-constants
item. -/
def S2bInN1G (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ RadFlatRun rep e₀

/-- **N1-S4 (C-S2 amended in place: `S2bInW₂ rep` → `S2bInW₂ rep ∨ S2bInN1 rep`; scope amended,
(G1)).** The headline: `runE`, whose proposer C-D13 is `radDyn` (untrusted), is complete on the
widened scope, for every lawful representative. Its proof obligations on `S2bInN1`: the builder
builds (TB-S8 on `sfIn`); the certificate has no witness generator (S4-S4); a descent gives `ranAbs`;
a free ledger gives `ranGen`; otherwise `radDyn` proposes a certificate that passes (the relations by
`spanQS`, the generators by the Smith form, the split by reduction with F4's multiplier, the tower
and the radicands free by `RadFlatRun`, the free entries free (`freeE_complete`)), and the parts are
decided (`rischK₀E` on a symbol-free tower). -/
theorem integrateE_completeOn_N1G (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1G rep e₀) (runE (towerBuilderFQ k) rep) := by
  sorry

end Risch.S2b.N1G1Draft
