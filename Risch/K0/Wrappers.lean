import Risch.K0.DivToK
import Risch.K0.Compat
import Risch.GC.Div.G4c
import Risch.G5.PrinComplete

/-!
# K0-2b: the signed-off ℚ statements as instances of the generic ones (ADR 0057 decision (1) on v1)

The theorem below has the text of a pinned ℚ statement (ADR 0038 C4-S1) and is proved from the
generic statement of `Risch.GC.K` at `K = ℚ`, `S = irrQZ`, through `Risch.K0.Compat`'s conversions.
`Test/K0Wrappers.lean` checks its type against the pinned theorem's (`type_of% … = type_of% …`).

Debt 21 S3 (2026-11-27): the other 21 wrappers here (ADR 0025 S3–S9, ADR 0029 D-S0–D-S10) are
folded in: the pinned ℚ theorems themselves are now proved from the generic ones in place (S2: the
divisor layer; S3: the places layer), with the same proofs, and `Test/K0WrapperDeps.lean`'s
`#check_div_wrappers` checks them there. `G5.checkPrin_complete` keeps its ℚ proof until G5 is done.
-/

namespace Risch.K0.Wrap

open Risch.GC CompPoly IsDedekindDomain

section S

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-! ### ADR 0038 C4-S1 -/

theorem checkPrin_complete (B : OrderBasis)
    (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n) (mD mE : Mults)
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ N₀ : ℕ, ∀ r : G5.SRep, checkSupp C B mc Bi mci (G5.repS s r) = true →
      G5.precAtLeast (G5.repS s r) N₀ = true →
        ∃ pc : PCert, checkPrin C B mc Bi mci (G5.repS s r) mD mE pc = true := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  rw [← Risch.GC.K.checkMults_toK] at hmD hmE
  obtain ⟨N₀, hN⟩ := Risch.GC.K.checkPrin_complete Risch.GC.K.irrQZ (C := C) B mc Bi mci _ hs hone mD mE hmD hmE
    D E (hD.trans (wdivFun_eq C s mD).symm) (hE.trans (wdivFun_eq C s mE).symm) a
    ((PrincipalRel_iff C D E a).2 ha)
  refine ⟨N₀, fun r hr hp => ?_⟩
  rw [Risch.GC.K.checkSupp_toK, ← Risch.GC.K.repS_toK] at hr
  rw [← Risch.GC.K.precAtLeast_toK, ← Risch.GC.K.repS_toK] at hp
  obtain ⟨pc, hpc⟩ := hN (Risch.GC.K.SRep.toK r) hr hp
  refine ⟨pc, ?_⟩
  rw [Risch.GC.K.checkPrin_toK, ← Risch.GC.K.repS_toK]
  exact hpc

end S

end Risch.K0.Wrap
