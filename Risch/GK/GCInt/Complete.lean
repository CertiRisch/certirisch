import Risch.GK.GCInt.ResInf
import Risch.Algebraic.Generic.GCInt.Complete
import Risch.Algebraic.Generic.Hyp.Units

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI3: "no zeros or poles at the family ⇒ constant", the generic algebra

Ported from `Risch/GCInt/Complete.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

`coeff_minpoly_mem` (generic): `n = [L : Kc]` distinct embeddings `σᵢ : L → F` agreeing on `Kc` (as
`τ`) make `τ(minpoly_K w)` split, with roots among the `σᵢ(w)`. So a subring of `F` containing every
`σᵢ(w)` contains every `τ`-coefficient of `minpoly_K w`. (The `σᵢ` with one value at `w` agree on
`Kc⟮w⟯`, so there are at most `[L : Kc⟮w⟯]` of them: `w` takes at least `deg minpoly` values.)
-/

set_option linter.unusedSectionVars false

open Polynomial Module

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (NN NN_lsub_iff NNsub coeff_minpoly_mem lsub)

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## Substitutions `t ↦ λ s^k` of Laurent series -/

section Subst

variable {Kc : Type*} [Field Kc]

end Subst

/-! ## The closing step: embeddings at every `α` and at `∞` ⇒ `w ∈ Ck` -/

section Closing

open Risch.Hyp
open scoped Differential

variable {Ck : Type*} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

universe u

variable {inp : Risch.AlgCK.AlgInputK K} {L : Type u} {Ck' : Type u} [Field Ck'] [IsAlgClosed Ck'] [CharZero Ck']
  [Field L] [Differential L] [Algebra K L] [Algebra Ck' L] [CharZero L] [Algebra K Ck'] [IsScalarTower K Ck' L]
  (R : GReal inp Ck' L)

/-- `τ_α : Ck(x) → Ck((s))`, `x ↦ α + sᵏ` (`lsub 1 k ∘ (x ↦ α + t)`). -/
noncomputable def GReal.τfin (α : Ck') (k : ℕ) (hk : 0 < k) : R.Kx →+* LaurentSeries Ck' :=
  (lsub 1 one_ne_zero k hk).comp ((expand _ (isTransc_shift α)).comp R.eψ.symm.toRingHom)

/-- `τ_∞ : Ck(x) → Ck((s))`, `x ↦ s⁻ᵏ` (`lsub 1 k ∘ (x ↦ t⁻¹)`). -/
noncomputable def GReal.τinf (k : ℕ) (hk : 0 < k) : R.Kx →+* LaurentSeries Ck' :=
  (lsub 1 one_ne_zero k hk).comp ((expand T⁻¹ isTransc_inv).comp R.eψ.symm.toRingHom)

/-- `n` distinct embeddings over a given `τ`, pole-free at `w`. -/
def GReal.EmbOver (τ : R.Kx →+* LaurentSeries Ck') (w : L) : Prop :=
  ∃ σ : Fin inp.C.n → (L →+* LaurentSeries Ck'), Function.Injective σ ∧
    (∀ i, (σ i).comp (algebraMap R.Kx L) = τ) ∧ ∀ i, NN (σ i w)

/-- **The closing step.** Embeddings over every `τ_α` and over `τ_∞`, pole-free at `w`, put `w` in
`Ck`. -/
theorem GReal.mem_range_of_embeddings (w : L)
    (hfin : ∀ α : Ck', ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α k hk) w)
    (hinf : ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τinf k hk) w) :
    w ∈ (algebraMap Ck' L).range := by
  have hfd : FiniteDimensional R.Kx L := by
    refine Module.finite_of_finrank_pos ?_
    rw [R.deg]; exact Nat.pos_of_ne_zero fun h0 => by
      have := R.minpoly_y; have h1 := R.fK_natDegree
      rw [h0] at h1
      have h2 := minpoly.natDegree_pos R.y_isIntegral
      rw [this, h1] at h2; omega
  -- every coefficient of `minpoly w` is a constant
  have hcoef : ∀ j, ∃ c : Ck', (minpoly R.Kx w).coeff j = R.eψ (RatFunc.C c) := by
    intro j
    set a := (minpoly R.Kx w).coeff j
    set r := R.eψ.symm a
    obtain ⟨c, hc⟩ := ratFunc_const r
      (fun α hr => by
        obtain ⟨k, hk, σ, hσ, hτ, hw⟩ := hfin α
        have h := coeff_minpoly_mem (R.τfin α k hk) (fun i => σ (Fin.cast R.deg i))
          (hσ.comp (Fin.cast_injective R.deg)) (fun i => hτ _) NNsub w (fun i => hw _) j
        have h' : NN (lsub 1 one_ne_zero k hk (expand _ (isTransc_shift α) r)) := h
        rw [NN_lsub_iff] at h'
        exact h'.resolve_left ((_root_.map_ne_zero _).2 hr))
      (fun hr => by
        obtain ⟨k, hk, σ, hσ, hτ, hw⟩ := hinf
        have h := coeff_minpoly_mem (R.τinf k hk) (fun i => σ (Fin.cast R.deg i))
          (hσ.comp (Fin.cast_injective R.deg)) (fun i => hτ _) NNsub w (fun i => hw _) j
        have h' : NN (lsub 1 one_ne_zero k hk (expand T⁻¹ isTransc_inv r)) := h
        rw [NN_lsub_iff] at h'
        exact h'.resolve_left ((_root_.map_ne_zero _).2 hr))
    exact ⟨c, by rw [← hc, RingEquiv.apply_symm_apply]⟩
  -- so `minpoly w` comes from `Ck[X]`, which splits
  have hint : IsIntegral R.Kx w := .of_finite R.Kx w
  set m := minpoly R.Kx w
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  have hι : ∀ c : Ck', R.eψ (RatFunc.C c) = algebraMap Ck' R.Kx c := fun c =>
    Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl)
  have hlift : m ∈ Polynomial.lifts (algebraMap Ck' R.Kx) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := hcoef n
    exact ⟨c, by rw [hc, hι]⟩
  obtain ⟨m₀, hm₀⟩ := (Polynomial.mem_lifts m).mp hlift
  have hm₀0 : m₀ ≠ 0 := by rintro rfl; rw [Polynomial.map_zero] at hm₀; exact hm0 hm₀.symm
  apply (IsAlgClosed.splits m₀).mem_range_of_isRoot hm₀0
  rw [Polynomial.IsRoot, show algebraMap Ck' L = (algebraMap R.Kx L).comp (algebraMap Ck' R.Kx) from
    (IsScalarTower.algebraMap_eq _ _ _), ← Polynomial.map_map, hm₀, Polynomial.eval_map_algebraMap]
  exact minpoly.aeval R.Kx w

end Closing

end Risch.GK.GCInt
