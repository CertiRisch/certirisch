import Risch.M2I.Run
import Risch.BuildK.Rep
import Risch.BuildK.Model
import Risch.BuildK.Order
import Risch.DifferentialAlgebra.Elementary

/-!
# ADR 0018, K17–K20: soundness and non-vacuity of the `integral` run over `K` (S3)

The statements are ADR 0018's Appendix A (`R.lean`, signed off 2026-11-11, draft v2), verbatim.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- A subterm read back by position: `e ∈ e.subterms`. -/
theorem ExprK.self_mem_subterms (e : ExprK K) : e ∈ e.subterms := by
  rw [mem_subterms]; cases e <;> simp [allSub]

/-- `RepOutK.get` returns an entry of `vals`. -/
theorem RepOutK.get_mem {o : RepOutK K} {p : ℕ} {v : LvlK K o.n} (h : o.get p = some v) :
    (p, v) ∈ o.vals := by
  unfold RepOutK.get at h
  obtain ⟨pv, hpv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hpv
  have hp := List.find?_some hpv
  simp only [decide_eq_true_eq] at hp
  rw [← hp]; exact hm

variable {L : Type u} [Field L] [Differential L]

/-! ## Statements: the run -/

/-- **K17 (soundness of the run).** In every structure (characteristic 0, `X′ = 1`) where `e` and
`G` are defined, the answer holds. *Plan: `integral`: K11 on `e + G` gives `φ` with
`φ(value) = eval` at every subterm, so `(G.eval)′ = φ(D vG) = φ(ve) = e.eval`; refusals:
`True`.* -/
theorem integrateK_sound [CharZero L] [Algebra.IsAlgebraic ℚ K] (e G : ExprK K) (σ : K →+* L)
    (S : ExpLog L) (X : L) (hX : X′ = 1) (he : e.Defined σ S X) (hG : G.Defined σ S X) :
    (integrateK e G).Holds σ S X := by
  generalize hr : integrateK e G = r
  cases r with
  | refused _ => trivial
  | integral c o hrep hid =>
    obtain ⟨ve, vG, hve, hvG, hD⟩ := hid
    have hdef : (ExprK.add e G).Defined σ S X := ⟨he, hG⟩
    obtain ⟨-, -, hsem⟩ := repOfK_sound (L := L) _ c o hrep
    obtain ⟨φ, ⟨hφD, -, -, hφv⟩, -⟩ := hsem σ S X hX hdef
    have key : ∀ s ∈ (ExprK.add e G).subterms, ∀ v,
        o.get ((ExprK.add e G).subterms.idxOf s) = some v → φ v = s.eval σ S X := by
      intro s hs v hv
      rw [hφv _ (RepOutK.get_mem hv)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
    have heS : e ∈ (ExprK.add e G).subterms :=
      ExprK.mem_subterms_add.mpr (Or.inr (Or.inl (ExprK.self_mem_subterms e)))
    have hGS : G ∈ (ExprK.add e G).subterms :=
      ExprK.mem_subterms_add.mpr (Or.inr (Or.inr (ExprK.self_mem_subterms G)))
    show e.eval σ S X = (G.eval σ S X)′
    rw [← key e heS ve hve, ← key G hGS vG hvG, ← hφD, hD]

/-- **K18 (the trivial corollary; review L-2).** An `integral` answer gives an elementary integral:
`e` is a derivative in `L`, and `L` is its own elementary extension. It adds nothing to K17's
identity; the Liouville-sense statement (over the field of `e`'s own tower) is a follow-up (F5).
*Plan: K17 and `hasElementaryIntegral_of_eq_deriv`.* -/
theorem integrateK_elementary [CharZero L] [Algebra.IsAlgebraic ℚ K] (e G : ExprK K)
    (σ : K →+* L) (S : ExpLog L) (X : L) (hX : X′ = 1) (he : e.Defined σ S X)
    (hG : G.Defined σ S X) {c : RepCertK} {o : RepOutK K} {hrep hid}
    (hint : integrateK e G = .integral c o hrep hid) :
    HasElementaryIntegral L (e.eval σ S X) := by
  have h := integrateK_sound e G σ S X hX he hG
  rw [hint] at h
  exact hasElementaryIntegral_of_eq_deriv h.symm

/-- **K19 (rule 9c: the run's tower is the builder's).** *Plan: unfold `integrateK`.* -/
theorem integrateK_build (e G : ExprK K) {c : RepCertK} {o : RepOutK K} {hrep hid}
    (hint : integrateK e G = .integral c o hrep hid) : buildK (ExprK.add e G) = .rep c := by
  unfold integrateK at hint
  dsimp only at hint
  split at hint
  · rename_i c' hb
    split at hint
    · split at hint
      · split at hint
        · cases hint; exact hb
        · cases hint
      · cases hint
    · cases hint
  · cases hint
  · cases hint

set_option linter.unusedVariables false in
/-- **K20 (non-vacuity of `integral`).** An `integral` answer has a model: the formal model of
K14, where `e` and `G` are defined (the identity `e = G′` there is K17's, with `σ = LvlK.cst`).
*Plan: K14 on `e + G`, `Defined` of `add`.* -/
theorem integrateK_nonvacuous (e G : ExprK K) {c : RepCertK} {o : RepOutK K} {hrep hid}
    (hint : integrateK e G = .integral c o hrep hid) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      G.Defined (LvlK.cst o.n) S (LvlK.x o.n) := by
  obtain ⟨S, hS, -⟩ := towerModelK (ExprK.add e G) c o hrep
  exact ⟨S, hS.1, hS.2⟩

end Risch.M2I
