import Risch.S2b.CompleteOn
namespace Risch.S2b
open Risch Risch.S2 Risch.FF Risch.TB Risch.TB.FQOps Risch.M2I Risch.Roots
/-- unmarked copy of `ptDyn` -/
def ptDynC : PtProp := fun rep _ bs =>
  (List.range bs.length).filterMap fun i =>
    if h : ∀ b ∈ bs.take i ++ [bs.getD i 0], b ≠ 0 ∧ (FQOps.rep? rep b).isSome then
      some (ptEnum (Nat.find (exists_decPt rep (bs.take i) (bs.getD i 0) h)))
    else none
/-- unmarked copy of `runE` (using the unmarked `ptDynC`) -/
abbrev runEC {k : ℕ} (B : TowerBuilderFQ k) (rep : FQRep) (kummer : Bool := true) :
    (e₀ : ExprK (FQ k)) → ResultE rep e₀ :=
  integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn ptDynC kummer B rep
example : ptDynC = ptDyn := rfl
example {k : ℕ} : @runEC k = @runE k := rfl
end Risch.S2b
