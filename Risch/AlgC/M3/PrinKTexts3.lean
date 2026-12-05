import Risch.AlgC.M3.PrinKSpec3

/-!
# ADR 0060 stage S5a: the restated `prinOfK_spec3` (§11q, signed off 2026-12-05; `precPK3` as repaired in §11w)

Soundness: `prinOfK3`'s self-check (`checkPrinRest` in `powBK`, `prin_sound_mixed`), as milestone 2's. Completeness:
`prinOfK_complete3`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

lemma prinOfK3_check (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K)
    (h : prinOfK3 C s m = some pc) :
    Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowK C) s m (zeroOnK s) pc = true := by
  unfold prinOfK3 at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split_ifs at h with hc
  rw [Option.some_inj] at h
  subst h
  exact hc

/-- `prinOfK3`'s certificates give `a` with divisor `D`. -/
theorem prinOfK3_sound {S : IrrCertSystem K W} (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (hB' : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C)) (m : Mults) (pc : PCert K)
    (h : prinOfK3 C s m = some pc) :
    ∃ a : FF C, a ≠ 0 ∧ ∀ Q, Risch.GC.K.Place.val C Q a = WithZero.exp (-(Risch.GC.K.wdivFun C s m Q)) := by
  obtain ⟨D, E, hD, hE, ha0, hval⟩ := Risch.GC.K.prin_sound_mixed C B mc Bi mci s m (zeroOnK s) pc hs
    (powBK C.n) (mcPowK C) hB' (prinOfK3_check C s m pc h)
  refine ⟨_, ha0, fun Q => ?_⟩
  rw [hval Q, congrFun hD Q, congrFun hE Q, wdivFun_zeroOnK]
  simp

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open CompPoly Risch Risch.GC Risch.Linear Polynomial IsDedekindDomain Matrix
open Risch.AlgC.M3
set_option linter.unusedVariables false in
/-- **M3-K1-prinOfK_spec v2 (S5).** On `prinOfK3`, with `precPK3` for `precPK`. -/
theorem prinOfK_spec3 {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : kumSqf C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hp : Risch.AlgC.M3.precPK3 C s m = true) :
    (∀ pc, Risch.AlgC.M3.prinOfK3 C s m = some pc → ∃ a : FF C, a ≠ 0 ∧
      ∀ Q, Risch.GC.K.Place.val C Q a = WithZero.exp (-(Risch.GC.K.wdivFun C s m Q))) ∧
    ((∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
        Risch.GC.K.PrincipalRel C E 0 a) → (Risch.AlgC.M3.prinOfK3 C s m).isSome) := by
  subst hC
  have : Fact (Irreducible C₀.toPolyK) := ⟨Risch.AlgC.M1.irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  have hc := PowCtx3.of_bc (K := K) C₀ hS
  exact ⟨fun pc h => prinOfK3_sound _ B mc Bi mci s hs hc.hmax m pc h, prinOfK_complete3 hs hc m hm hp⟩
end Risch.AlgC.M2
end
