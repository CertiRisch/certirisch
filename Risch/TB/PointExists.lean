import Risch.TB.Point
import Risch.TB.PtEnum
import Risch.TB.DecEntryGood
import Risch.TB.PointBase
import Risch.TB.GoodPoint1
import Risch.TB.GoodPoint2
import Risch.TB.GoodPoint3
import Risch.TB.ExpVecsComplete
import Risch.TB.DecPtAssembly

/-!
# ADR 0055 amendment S′: the search terminates (ADR 0051's C-S9c)

`searchPt`'s second stage is `Nat.find` over this existence statement, so its proof must sit below
`Risch/TB/Interface.lean`. **Its proof is ADR 0051's stage S2b-P1** (P2–P6, Schur; the lead's
fiber argument for several variables): a good integer point exists (`exists_goodPt`), `ptEnum`
reaches it (`exists_ptEnum`), and there `decEntry` holds (`decEntry_of_good`).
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
  obtain ⟨t, qs, hg⟩ := exists_goodPt rep bs κ h
  obtain ⟨n, hn⟩ := exists_ptEnum (fun i => if hi : i < k + 1 then t ⟨i, hi⟩ else 0) (k + 1)
    (fun i hi => by simp [show ¬ i < k + 1 by omega])
  refine ⟨n, ?_⟩
  have hpt : ptEnum n = ptOf t := funext fun i => by
    rw [hn]; unfold ptOf; split_ifs <;> simp
  rw [hpt]
  exact decEntry_of_good rep _ bs κ qs hg

end Risch.TB.FQOps
