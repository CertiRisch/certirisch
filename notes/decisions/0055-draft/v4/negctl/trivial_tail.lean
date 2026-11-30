
/-! # Negative control (v4, re-review H-A; permanent): a builder that refuses every input is not a
`TowerBuilderFQ`. This file must FAIL to elaborate, at `complete`. The re-review's probe (v3) refused
everything at the exponent bound and was accepted; v4's `complete` has no run-decided escape. -/

namespace Risch.TB.NegCtl
open Risch.TB

def trivialTB (k : ℕ) : TowerBuilderFQ k where
  build := fun _ _ => .error (.outOfScope "fuel")
  checked := fun _ _ _ h => by cases h
  complete := fun _ _ _ _ _ _ _ _ => ⟨⟨[], [], none⟩, rfl⟩
  refused_meaning := fun _ _ _ h => by cases h; trivial
  ledger_free := fun _ _ _ h => by cases h

end Risch.TB.NegCtl
