import Risch.G0.Answer

/-!
# G0-Q: non-vacuity and log towers (ADR 0009, stage S4: G5, G10)

* **G5** `exists_origRealization`: from v1's realization `ρ′` of the stored tower in `L′`
  (`exists_realization`, which needs `hreg`), the realization in `L := Scaled L′ W⁻¹`,
  `W = ρ′(X′(t))`, with `x := ρ′(X(t))`, `y := ρ′(Y(t))` and `ev := ρ′ ∘ (x ↦ X)`. `W ≠ 0` since
  `X` is not constant (`degX X = n ≥ 1`) and the tower is regular. `x′ = W⁻¹·W = 1`; `rad` and
  `coord` from `checkParam`; `steps` from `steps_of_deriv`, `checkSrc` and `toT_eval`.
* **G10** `rischG0_correct_logTower`: G5, G3 and G6.
-/

universe u

namespace Risch.G0

open Risch.Run
open scoped Differential

/-- `x ↦ X` on level 0, as a ring hom, for a non-constant `X`: `subst X`, which is Mathlib's
substitution there (`toR0_subst`). -/
noncomputable def substHom (X : Lvl 0) (hX : 1 ≤ degX X) : Lvl 0 →+* Lvl 0 where
  toFun := subst X
  map_one' := toR0_injective (by rw [toR0_subst X _ hX, map_one, map_one])
  map_mul' a b := toR0_injective (by simp only [toR0_subst X _ hX, map_mul])
  map_zero' := toR0_injective (by rw [toR0_subst X _ hX, map_zero, map_zero])
  map_add' a b := toR0_injective (by simp only [toR0_subst X _ hX, map_add])

lemma substHom_apply (X : Lvl 0) (hX : 1 ≤ degX X) (g : Lvl 0) :
    substHom X hX g = subst X g := rfl

lemma subst_x (X : Lvl 0) (hX : 1 ≤ degX X) : subst X (Lvl.x 0) = X := by
  apply toR0_injective
  rw [toR0_subst X _ hX, toR0_x, substRF_X]

/-- A rational number has `degX = 0`. -/
lemma degX_ratCast_ne (q : ℚ) {n : ℕ} (hn : 1 ≤ n) : degX (q : Lvl 0) ≠ n := by
  intro h
  apply not_const_of_degX (q : Lvl 0) (h ▸ hn)
  exact ⟨q, by rw [map_ratCast, ← map_ratCast (RatFunc.C (K := ℚ)) q, Rat.cast_id]⟩

/-- With a checked certificate, `X′(t) ≠ 0` on a regular tower. -/
lemma D_X_ne_zero {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hreg : IsRegularTower inp.T) : from0 inp.m (Tower.base.D c.X) ≠ 0 := by
  simp only [checkParam, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hn, -⟩, -⟩, hdeg⟩ := hc
  intro h0
  rw [← D_from0] at h0
  obtain ⟨q, hq⟩ := hreg _ h0
  rw [← map_ratCast (from0 inp.m) q] at hq
  exact degX_ratCast_ne q hn (from0_injective _ hq ▸ hdeg)

/-- `checkSrc`, step by step, without a realization. -/
lemma checkSrc_steps {inp : G0Input} {c : ParamCert} (hs : checkSrc inp c = true) (i : ℕ)
    (s : SrcStep) (hi : inp.src.steps[i]? = some s) :
    ∃ p, (argsTop inp.T)[i]? = some p ∧ p.1 = s.kind ∧ toT c inp.m s.arg = some p.2 := by
  simp only [checkSrc, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hlen, hsteps⟩, -⟩ := hs
  obtain ⟨p, hp⟩ : ∃ p, (argsTop inp.T)[i]? = some p := by
    apply Option.isSome_iff_exists.1
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp [argsTop_length, ← hlen, this]
  have h := all_zip_zipIdx (P := fun q => decide (q.1.kind = q.2.1) &&
    decide (toT c inp.m q.1.arg = some q.2.2)) hsteps hi hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨p, hp, h.1.symm, h.2⟩

/-- **G5** (ADR 0009, signed off; non-vacuity). -/
theorem exists_origRealization {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L) := by
  obtain ⟨L', _, _, _, ⟨ρ'⟩⟩ := exists_realization inp.T hreg C
  have hW : ρ'.ρ (from0 inp.m (Tower.base.D c.X)) ≠ 0 :=
    (map_ne_zero _).2 (D_X_ne_zero hc hreg)
  set W := ρ'.ρ (from0 inp.m (Tower.base.D c.X))
  have hc' := hc
  simp only [checkParam, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨hn, hrad⟩, hcoord⟩, hdeg⟩ := hc'
  have hX : 1 ≤ degX c.X := hdeg ▸ hn
  let φ : Lvl 0 →+* Scaled L' W⁻¹ := (Scaled.toS W⁻¹).comp (ρ'.ρ.comp (from0 inp.m))
  let ρL : Lvl inp.m →+* Scaled L' W⁻¹ := (Scaled.toS W⁻¹).comp ρ'.ρ
  let ev : Lvl 0 →+* Scaled L' W⁻¹ := φ.comp (substHom c.X hX)
  have hev : ∀ g, ev g = φ (subst c.X g) := fun g => by
    simp only [ev, RingHom.comp_apply, substHom_apply]
  have hevx : ev (Lvl.x 0) = ρL (from0 inp.m c.X) := by
    rw [hev, subst_x _ hX]; rfl
  refine ⟨Scaled L' W⁻¹, inferInstance, inferInstance, inferInstance, ⟨
    { ρ := ρL
      ev := ev
      y := φ c.Y
      x_deriv := ?_
      rad := ?_
      coord := ?_
      steps := ?_
      const := Scaled.const_of _ ρ'.const
      constants := Scaled.constants_of (inv_ne_zero hW) ρ'.constants
      gen := Scaled.gen_of _ ρ'.gen }⟩⟩
  · rw [hevx]
    apply Scaled.val_injective
    change W⁻¹ * (ρ'.ρ (from0 inp.m c.X))′ = 1
    rw [← ρ'.deriv, D_from0, inv_mul_cancel₀ hW]
  · rw [← map_pow, hev, hrad]
  · have h := congrArg φ hcoord
    rw [evalCoord, map_list_sum, List.map_map] at h
    change ρL (from0 inp.m (Lvl.x 0)) = _
    rw [show ρL (from0 inp.m (Lvl.x 0)) = φ (Lvl.x 0) from rfl, ← h]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, map_mul, map_pow, hev]
  · intro i s hi
    obtain ⟨p, hp, hk, hv⟩ := checkSrc_steps hs i s hi
    have hst : StepHolds ρL i p := (steps_of_deriv inp.T ρ'.ρ ρ'.deriv i p hp).scale _
    have hval := toT_eval ρL hevx rfl hv
    unfold StepHolds at hst
    rw [hk, hval] at hst
    exact hst

set_option linter.unusedVariables false in
/-- **G10** (ADR 0009, signed off; log towers, the combined headline). `hp` is part of the
signed-off statement; the proof does not need it. -/
theorem rischG0_correct_logTower (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (hp : prod inp = some c) (hT : inp.T.IsLogTower) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealization inp C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (R : OrigRealization inp C L),
      (rischG0With prod inp).Holds R) ∧
    ∀ r, rischG0With prod inp ≠ .answer c hc hs (.unknown r) := by
  refine ⟨exists_origRealization hc hs hreg C, fun L _ _ _ R => rischG0_sound prod inp R,
    fun r h => ?_⟩
  exact (rischG0_ne_internal prod inp c hc hs _ h).2.2 hT r rfl

end Risch.G0
