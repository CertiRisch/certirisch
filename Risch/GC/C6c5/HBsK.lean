import Risch.GC.C4.HBs
import Risch.GC.C6a.BCBridge
import Risch.GC.R2Total

/-!
# ADR 0065 C6c-5 (part 2): `hBs_runK`, the `Kᵢ` analogue of `hBs_of_run` (lead-approved, 2026-12-19)

`ordAtC`'s first guard over `Kᵢ = NF P` in `rbFactorC1` is `checkMaxAt (C.baseChange (NF P)).atInf (bc Bs) (bc mcs)`
for the run's pair `R2.finite C.atInf = some (Bs, mcs)`. Over ℚ Round 2 at infinity is total and checked
(`round2_total` on `C.atInf`, as `resDivCK_spec` uses it), so `checkMaxAt C.atInf Bs mcs`; `checkMaxAt` is unchanged
by the injective change of coefficients `ℚ → K` (`checkMaxAt_map`), and `atInf` commutes with it (`atInf_map`;
`mapC_rat`: the map at `Rat.castHom K` is `baseChange`/`bc` by definition).
-/

set_option autoImplicit false

open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2

namespace Risch.GC.C6c.D5

/-- **`hBs_runK`** (the `Kᵢ` analogue of C4's `hBs_of_run`, same conclusion shape; approved by the lead). On every
curve the run reaches (irreducible, `n ≥ 2`, `low` of length `n`), the run's support pair at infinity
`R2.finite C.atInf = some (Bs, mcs)` exists and, base-changed to any `K ⊇ ℚ` (the run takes `K = NF P`), satisfies
`checkMaxAt` on `(C.baseChange K).atInf`: `ordAtC`'s guard `hBs` in `rbFactorC1` never fails. -/
theorem hBs_runK (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (K : Type) [Field K] [DecidableEq K] [CharZero K] :
    ∃ Bs mcs, Risch.GC.R2.finite C.atInf = some (Bs, mcs) ∧
      checkMaxAt (C.baseChange K).atInf (OrderBasis.bc (K := K) Bs) (MaxCert.bc (K := K) mcs) = true := by
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  obtain ⟨Bs, mcs, hfin, hB⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  refine ⟨Bs, mcs, hfin, ?_⟩
  rw [← Risch.GC.C6a.mapC_rat, ← Risch.GC.C6a.mapB_rat, ← Risch.GC.C6a.mapMC_rat, CM.atInf_map, CM.checkMaxAt_map]
  exact Risch.GC.K.checkMaxAt_of_checkMax hB

/-- `hBs_runK` read at the run's own `hf : R2.finite C.atInf = some (Bs, mcs)` (the form `rbFactorC1`'s guard takes). -/
theorem hBs_runK_of (C : Curve) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (K : Type) [Field K] [DecidableEq K] [CharZero K] {Bs : OrderBasis} {mcs : MaxCert}
    (hf : Risch.GC.R2.finite C.atInf = some (Bs, mcs)) :
    checkMaxAt (C.baseChange K).atInf (OrderBasis.bc (K := K) Bs) (MaxCert.bc (K := K) mcs) = true := by
  obtain ⟨Bs', mcs', hf', h⟩ := hBs_runK C hn hl K
  rw [hf] at hf'
  cases hf'
  exact h

end Risch.GC.C6c.D5
