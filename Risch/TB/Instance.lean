import Risch.TB.S8L
import Risch.TB.Free
import Risch.TB.Run1

/-!
# ADR 0055: TB-S9, the interface instance

The builder over `FQ k` is a `TowerBuilderFQ` (ADR 0052 decision 5): its certificates pass the
checker (TB-S5), it builds every input in class (TB-S8), its refusals mean what they say (TB-S6), and
a ledger it certifies free is free (TB-S10). The body is the signed-off draft's text (v3).
-/

namespace Risch.TB

/-- **TB-S9 (v3). The interface (ADR 0052 decision 5):** the builder over `FQ k` is a
`TowerBuilderFQ`. -/
def towerBuilderFQ (k : ℕ) : TowerBuilderFQ k where
  build := fun rep => buildFQ rep k
  checked := fun rep e₀ c h => buildC_checked (cfFQ rep k (nEL e₀)) e₀ c h
  complete := fun rep e₀ κ r hκ hdef hch hsf => buildFQ_complete rep k e₀ κ r hκ hdef hch hsf
  refused_meaning := fun rep e₀ why h => buildFQ_refused_meaning rep k e₀ why h
  ledger_free := fun rep e₀ _ _ hf => ledgerFreeB_sound rep k (nEL e₀) _ hf

end Risch.TB
