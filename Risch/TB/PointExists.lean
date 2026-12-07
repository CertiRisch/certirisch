import Risch.TB.Point
import Risch.TB.PtEnum
import Risch.TB.DecEntryGood
import Risch.TB.PointBase
import Risch.TB.GoodPoint1
import Risch.TB.GoodPoint2
import Risch.TB.GoodPoint3
import Risch.TB.ExpVecsComplete

/-!
# ADR 0055 amendment S′: the search terminates (ADR 0051's C-S9c)

`searchPt`'s second stage is `Nat.find` over this existence statement, so its proof must sit below
`Risch/TB/Interface.lean`. **Its proof is ADR 0051's stage S2b-P** (P4–P6, Schur); amendment S′
lands on `main` only with it (no `sorry` on `main`).
-/

namespace Risch.TB.FQOps

open Risch Risch.FF

/-- **C-S9c (ADR 0051 v3.3, R-2: per entry; S2b-P's goal). The search terminates**: for every `bs`
and `κ` whose entries are nonzero with checked representatives, some enumerated integer point
decides `κ` against `bs` (`decEntry`), whatever `bs`'s own dependence. Proof plan (ADR 0051 v3.8,
v3.10): the subgroup that `bs ++ [κ]` generates in `FQ k^× / ±1` is free of finite rank; at a point
where the specialization is defined and injective on it, and with `expVecs`' fuel from the size
(amendment F), either `κ`'s vector is outside the span of `bs`'s, or any span coefficients at the
point are a generic relation, which `relAt`'s exact check accepts. -/
theorem exists_decPt (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) :
    ∃ n, decEntry rep (ptEnum n) bs κ = true := by
  sorry

end Risch.TB.FQOps
