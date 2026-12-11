import Risch.TB.Interface
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Analysis.Real.Cardinality

/-!
# ADR 0055: the germ-model guard and the non-vacuity controls (proved): `cS_div`, `cS_real`, `exists_algIndep_reals`, `exists_realK`, `x_in_class`, `builder_builds_x`

Moved verbatim from the signed-off draft `notes/decisions/0055-draft/signed/Draft.lean` (lines 1850–1935).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## The germ-model guard (v3, H1; proved): ADR 0040's `Ac` meets `CertInA`'s division clause
and contains the real constants -/

section Guard

open Risch.Analytic

/-- **Guard (v3, H1; proved).** `cS r`'s domain is closed under division by a positive integer:
the imaginary part's anchor `u 0 ∈ ℚ` stays rational. So `CertInA`'s division clause holds in
ADR 0040's model for every certificate. (Its negative control is ADR 0040's `piI_not_mem`: `iπ` is
not in the domain, so v2's `QDiv` fails there; the review's `not_qdiv_cS`.) -/
theorem cS_div (r : ℝ) (d : ℕ) (hd : 0 < d) : ∀ a ∈ (cS r).A, a / (d : M (r : ℂ)) ∈ (cS r).A := by
  rintro _ ⟨f, hf, u, hu, hfu, rfl⟩
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨hua, β, hβ⟩ := hu
  refine ⟨fun z => f z / d, hf.div analyticAt_const hd', fun t => u t / d,
    ⟨hua.div analyticOnNhd_const (fun _ _ => hdR), β / d, by simp [hβ]⟩, ?_, ?_⟩
  · filter_upwards [hfu] with t h
    simp only [Complex.div_natCast_im, h]
  · have hc : (d : M (r : ℂ)) = mk (r : ℂ) (fun _ => (d : ℂ)) (MeromorphicAt.const _ _) :=
      (map_natCast (algebraMap ℂ (M (r : ℂ))) d).symm
    rw [div_eq_mul_inv, hc, mk_inv (r : ℂ) (f := fun _ => (d : ℂ)) analyticAt_const hd', mk_mul]
    rfl

/-- **Guard (v3, H1; proved).** The real constants lie in `cS r`'s domain (anchor `0`): at real
parameter values the ledger's exponents and the shifts (logs of positive reals, divided by
nonzero reals) meet `CertInA`'s membership clause (TB-S7's plan). -/
theorem cS_real (r x : ℝ) : algebraMap ℂ (M (r : ℂ)) (x : ℂ) ∈ (cS r).A :=
  ⟨fun _ => (x : ℂ), analyticAt_const, fun _ => ((0 : ℚ) : ℝ), ImAdm.const 0,
    Filter.Eventually.of_forall fun _ => by simp, rfl⟩

/-- **(v5, review of v4 L-1; proved)** `n` algebraically independent reals exist: a transcendence
basis of `ℝ` over `ℚ` is infinite (were it finite, `ℝ` would be algebraic over a countable ring,
hence countable: `Algebra.IsAlgebraic.cardinalMk_le_max`, `Algebra.cardinalMk_adjoin_le`). -/
theorem exists_algIndep_reals (n : ℕ) : ∃ γ : Fin n → ℝ, AlgebraicIndependent ℚ γ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : s.Infinite := by
    intro hfin
    have := hs.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
    have h2 := Algebra.cardinalMk_adjoin_le ℚ (Set.range ((↑) : s → ℝ))
    have hs' : Cardinal.mk (Set.range ((↑) : s → ℝ)) ≤ Cardinal.aleph0 :=
      (Set.Finite.subset hfin (by rintro _ ⟨y, rfl⟩; exact y.2)).countable.le_aleph0
    have hq : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0 (α := ℚ)
    have h3 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ≤ Cardinal.aleph0 :=
      h2.trans (max_le (max_le hq hs') le_rfl)
    have h4 : Cardinal.mk ℝ ≤ Cardinal.aleph0 := h1.trans (max_le h3 le_rfl)
    rw [Cardinal.mk_real] at h4
    exact absurd h4 (not_le.mpr Cardinal.aleph0_lt_continuum)
  let f : Fin n ↪ s := (Fin.valEmbedding).trans hinf.natEmbedding
  exact ⟨fun i => (f i : ℝ), hs.1.comp f f.injective⟩

/-- **(v5, review of v4 L-1; proved) The class's parameter readings exist:** a real `κ` on `FQ k`
(`FQ.evalFQ_exists` at `k + 1` algebraically independent reals, composed with `ℝ → ℂ`). -/
theorem exists_realK (k : ℕ) : ∃ κ : FQ k →+* ℂ, RealK κ := by
  obtain ⟨γ, hγ⟩ := exists_algIndep_reals (k + 1)
  obtain ⟨κR, -⟩ := Risch.FF.evalFQ_exists k γ hγ
  exact ⟨Complex.ofRealHom.comp κR, fun c => by simp⟩

/-- **(v5, review of v4 L-1; proved) An instance of `complete`'s hypotheses:** `e₀ = x` is defined
in every `cS r`, its chain is transcendental (vacuously: no exp or log subterm), and it is `sfIn`. -/
theorem x_in_class (k : ℕ) (κ : FQ k →+* ℂ) (r : ℝ) :
    (ExprK.x : ExprK (FQ k)).Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) (ExprK.x : ExprK (FQ k)) ∧
    sfIn (ExprK.x : ExprK (FQ k)) = true := by
  refine ⟨trivial, ?_, rfl⟩
  have hs : (ExprK.x : ExprK (FQ k)).subterms = [.x] := rfl
  intro p hp hm
  rw [hs] at hp hm
  have hp0 : p = 0 := by simpa using hp
  subst hp0
  exact absurd hm (by simp)

/-- **(signed off 2026-11-25, review of v5 N-1; proved) The refuse-everything control, reason-free:**
every `TowerBuilderFQ` builds `x`, for every representative (`complete` on `e₀ = x`, with
`exists_realK` and `x_in_class`). So no builder refuses every input, for any refusal pattern. It
replaces v5's `refuseAll_not_builder` (one fixed reason), which follows from it, and v4's
script-only control (`v4/negctl/`). -/
theorem builder_builds_x (k : ℕ) (T : TowerBuilderFQ k) (rep : FQRep) :
    ∃ c, T.build rep .x = .ok c := by
  obtain ⟨κ, hκ⟩ := exists_realK k
  obtain ⟨hd, hc, hs⟩ := x_in_class k κ 0
  exact T.complete rep .x κ 0 hκ hd hc (Or.inl hs)

end Guard

end Risch.TB
