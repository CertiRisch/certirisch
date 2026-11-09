import Risch.G0.Sub.Answer

/-!
# G0-Q through the substitution: non-vacuity and log towers (ADR 0010, stage S3: J5, J10)

* **J5** `exists_subRealization`: from v1's realization `ρ′` of the stored tower in `L′`
  (`exists_realization`, which needs `hreg`), the realization in `L := Scaled L′ W⁻¹`,
  `W = ρ′(w)`, with `x := ρ′(xImg)`, `y := ρ′(Y(t))` and `ev := ρ′ ∘ from0 ∘ (u ↦ X)`.
  - `W ≠ 0`: `X′ ≠ 0` (regular tower, `degX X = n ≥ 1`), and `q·X ≠ 0` or `z ≠ 0`.
  - `x′ = W⁻¹·(ρ′ xImg)′ = 1`: `(ρ′ xImg)′ = W` from the stored step 0 (`steps_of_deriv`):
    `(ρ′ z)′ = X′/X` (exp case, `xImg = z/q`) or `(ρ′ z)′ = X′·z` (log case, `xImg = z`).
  - `θ₀`'s equation from the stored step 0 again; `rad`, `coord` from `checkParam`; steps
    `i ≥ 1` by `steps_of_deriv`, `checkSrcS` and `toTS_eval`, as in ADR 0009's G5.
* **J10** `rischSub_correct_logTower`: J5, J3s and J6.
-/

universe u

namespace Risch.G0.Sub

open Risch Risch.Run Risch.G0
open scoped Differential

/-- With both checks, `w ≠ 0` in the stored level, on a regular tower. -/
lemma wS_ne_zero {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (hreg : IsRegularTower inp.T) : wS inp c ≠ 0 := by
  obtain ⟨hok, hm, -, -, -⟩ := checkSrcS_iff.mp hs
  have hDX : from0 inp.m (Tower.base.D c.X) ≠ 0 := D_X_ne_zero (inp := inp.toG0) hc hreg
  have hX : from0 inp.m c.X ≠ 0 :=
    (map_ne_zero_iff _ (from0_injective _)).2 (X_ne_zero_of_checkParamS hc)
  unfold wS
  refine mul_ne_zero hDX ?_
  revert hok
  cases inp.kind with
  | exp q =>
    intro hok
    have hq : (q : Lvl inp.m) ≠ 0 := Rat.cast_ne_zero.mpr (by simpa [SubKind.ok] using hok)
    exact inv_ne_zero (mul_ne_zero hq hX)
  | log => intro _; exact zTop_ne_zero hm

/-- **J5** (ADR 0010, signed off; non-vacuity). Both checks and a regular tower give
realizations over every algebraically closed `C` of characteristic 0. -/
theorem exists_subRealization {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SubRealization inp C L) := by
  obtain ⟨L', _, _, _, ⟨ρ'⟩⟩ := exists_realization inp.T hreg C
  have hW : ρ'.ρ (wS inp c) ≠ 0 := (map_ne_zero _).2 (wS_ne_zero hc hs hreg)
  set W := ρ'.ρ (wS inp c) with hWdef
  have hc' := hc
  obtain ⟨hn, hrad, hcoord, hdeg⟩ := checkParam_iff.mp hc'
  have hX : 1 ≤ degX c.X := hdeg ▸ hn
  obtain ⟨hok, hm, -, -, -⟩ := checkSrcS_iff.mp hs
  obtain ⟨s0, hs0, hk0, ha0, hp0⟩ := checkSrcS_step0 hs
  -- the stored step 0 in `L′`
  have hst' : StepHolds ρ'.ρ 0 (inp.kind.storedKind, from0 inp.m c.X) :=
    steps_of_deriv inp.T ρ'.ρ ρ'.deriv 0 _ hp0
  rw [StepHolds, ← map_zTop hm] at hst'
  have hDX : (ρ'.ρ (from0 inp.m c.X))′ = ρ'.ρ (from0 inp.m (Tower.base.D c.X)) := by
    rw [← ρ'.deriv, D_from0]
  -- `(ρ′ xImg)′ = W`
  have hxW : (ρ'.ρ (xImg inp.kind inp.m))′ = W := by
    have : CharZero L' := charZero_of_injective_algebraMap (R := C) (algebraMap C L').injective
    rw [hWdef]
    unfold wS
    revert hst' hok
    cases inp.kind with
    | exp q =>
      intro hok hst'
      have hq : (q : L') ≠ 0 := Rat.cast_ne_zero.mpr (by simpa [SubKind.ok] using hok)
      change (ρ'.ρ (zTop inp.m))′ = Differential.logDeriv (ρ'.ρ (from0 inp.m c.X)) at hst'
      rw [xImg, map_mul, map_ratCast, Derivation.leibniz, derivation_ratCast, smul_zero,
        add_zero, smul_eq_mul, hst', Differential.logDeriv, hDX, map_mul, map_inv₀, map_mul,
        map_ratCast, Rat.cast_inv, mul_inv]
      ring
    | log =>
      intro _ hst'
      change (ρ'.ρ (zTop inp.m))′ = (ρ'.ρ (from0 inp.m c.X))′ * ρ'.ρ (zTop inp.m) at hst'
      rw [xImg, hst', hDX, map_mul]
  let ρL : Lvl inp.m →+* Scaled L' W⁻¹ := (Scaled.toS W⁻¹).comp ρ'.ρ
  let φ : Lvl 0 →+* Scaled L' W⁻¹ := ρL.comp (from0 inp.m)
  let ev : Lvl 0 →+* Scaled L' W⁻¹ := φ.comp (substHom c.X hX)
  have hev : ∀ g, ev g = φ (subst c.X g) := fun g => by
    simp only [ev, RingHom.comp_apply, substHom_apply]
  have hevx : ev (Lvl.x 0) = ρL (from0 inp.m c.X) := by
    rw [hev, subst_x _ hX]; rfl
  -- the stored step 0 in `Scaled L′ W⁻¹`
  have hstL : StepHolds ρL 0 (inp.kind.storedKind, from0 inp.m c.X) :=
    (steps_of_deriv inp.T ρ'.ρ ρ'.deriv 0 _ hp0).scale _
  rw [StepHolds, ← map_zTop hm] at hstL
  have hXL : ρL (from0 inp.m c.X) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero_iff _
    (from0_injective _)).2 (X_ne_zero_of_checkParamS hc))
  have hzL : ρL (zTop inp.m) ≠ 0 := (map_ne_zero _).2 (zTop_ne_zero hm)
  refine ⟨Scaled L' W⁻¹, inferInstance, inferInstance, inferInstance, ⟨
    { ρ := ρL
      ev := ev
      x := ρL (xImg inp.kind inp.m)
      y := φ c.Y
      x_deriv := ?_
      x_img := rfl
      rad := ?_
      coord := ?_
      steps := ?_
      const := Scaled.const_of _ ρ'.const
      constants := Scaled.constants_of (inv_ne_zero hW) ρ'.constants
      gen := Scaled.gen_of _ ρ'.gen }⟩⟩
  · apply Scaled.val_injective
    change W⁻¹ * (ρ'.ρ (xImg inp.kind inp.m))′ = 1
    rw [hxW, inv_mul_cancel₀ hW]
  · rw [← map_pow, hev]; exact congrArg φ hrad
  · have h := congrArg φ hcoord
    rw [evalCoord, map_list_sum, List.map_map] at h
    rw [show ρL (from0 inp.m (Lvl.x 0)) = φ (Lvl.x 0) from rfl, ← h]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, map_mul, map_pow, hev]
  · intro i s hi
    cases i with
    | zero =>
      rw [hs0, Option.some.injEq] at hi
      subst hi
      have hval : ρL (zTop inp.m) = s0.arg.eval (ρL (xImg inp.kind inp.m)) (φ c.Y) (srcGen ρL ev) :=
        toTS_eval ρL ev rfl rfl hevx ha0
      change match s0.kind with
        | .log => (ev (Lvl.x 0))′ = Differential.logDeriv (s0.arg.eval _ _ (srcGen ρL ev))
        | .exp => (ev (Lvl.x 0))′ = (s0.arg.eval _ _ (srcGen ρL ev))′ * ev (Lvl.x 0)
      rw [hk0, ← hval, hevx]
      revert hstL
      cases inp.kind with
      | exp q =>
        intro hstL
        change (ρL (zTop inp.m))′ = Differential.logDeriv (ρL (from0 inp.m c.X)) at hstL
        change (ρL (from0 inp.m c.X))′ = (ρL (zTop inp.m))′ * ρL (from0 inp.m c.X)
        rw [hstL, Differential.logDeriv, div_mul_cancel₀ _ hXL]
      | log =>
        intro hstL
        change (ρL (zTop inp.m))′ = (ρL (from0 inp.m c.X))′ * ρL (zTop inp.m) at hstL
        change (ρL (from0 inp.m c.X))′ = Differential.logDeriv (ρL (zTop inp.m))
        rw [Differential.logDeriv, hstL, mul_div_assoc, div_self hzL, mul_one]
    | succ i =>
      obtain ⟨p, hp, -⟩ := checkSrcS_step hs (i + 1) s hi
      obtain ⟨hk, hv⟩ := checkSrcS_stepSucc hs i s p hi hp
      have hst : StepHolds ρL (i + 1) p := (steps_of_deriv inp.T ρ'.ρ ρ'.deriv (i + 1) p hp).scale _
      have hval : ρL p.2 = s.arg.eval (ρL (xImg inp.kind inp.m)) (φ c.Y) (srcGen ρL ev) :=
        toTS_eval ρL ev rfl rfl hevx hv
      unfold StepHolds at hst
      rw [hk, hval] at hst
      exact hst

set_option linter.unusedVariables false in
/-- **J10** (ADR 0010, signed off). Log towers (the `exp(q·x)` substitution with log steps
above), combined. `hp` is part of the signed-off statement; the proof does not need it. -/
theorem rischSub_correct_logTower (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (hp : prod inp = some c) (hT : inp.T.IsLogTower) (hreg : IsRegularTower inp.T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SubRealization inp C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (R : SubRealization inp C L),
      (rischSubWith prod inp).Holds R) ∧
    ∀ r, rischSubWith prod inp ≠ .answer c hc hs (.unknown r) := by
  refine ⟨exists_subRealization hc hs hreg C, fun L _ _ _ R => rischSub_sound prod inp R,
    fun r h => ?_⟩
  exact (rischSub_ne_internal prod inp c hc hs _ h).2.2 hT r rfl

end Risch.G0.Sub
