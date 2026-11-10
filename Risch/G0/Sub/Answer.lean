import Risch.G0.Sub.Source
import Risch.G0.Exists

/-!
# G0-Q through the substitution: the answer (ADR 0010, stage S2)

* **J4a** `SubRealization.w_ne_zero`, `SubRealization.toRealization`, **J4a′** `toRealization_ρ`:
  with both checks, a realization is a v1 realization of the stored tower in `Scaled L w`, with
  the same embedding. The derivation `w·D`, pulled back through `ρ`, agrees with `T.D`
  (`deriv_of_steps`). The two generators of step 0 (`SubRealization.step0`):
  - `exp(q·x)`: `ρ z = q·x` (`x_img`), so `(ρ z)′ = q`; `θ₀′ = q·θ₀` (the source step 0); then
    `w·t′ = θ₀′/(q·θ₀) = 1` by J1, and `(ρ z)′ = q = θ₀′/θ₀`, the stored log step;
  - `log x`: `ρ z = x ≠ 0` (`x′ = 1`); `θ₀′ = 1/x`; then `w·t′ = x·θ₀′ = 1`, and
    `(ρ z)′ = 1 = θ₀′·x`, the stored exp step.
  Each later generator by its source step equation and J3, as in ADR 0009's G4a.
* **J4** `rischSub_answer_iff`: J3 and G2.
* **J3s, J3b, J6** from v1's `risch_sound`, `risch_unknown_sound`, `risch_ne_internal`,
  `risch_ne_unknown_of_logTower` in `toRealization`; **J7, J9** from the definition.
-/

universe u

namespace Risch.G0.Sub

open Risch Risch.Run Risch.G0
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- `X ≠ 0` for a checked certificate (`degX X = n ≥ 1`). -/
lemma X_ne_zero_of_checkParamS {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true) :
    c.X ≠ 0 := by
  obtain ⟨hn, -, -, hdeg⟩ := checkParam_iff.mp hc
  intro h0
  apply degX_ratCast_ne 0 hn
  rw [Rat.cast_zero, ← h0]
  exact hdeg

set_option linter.unusedSectionVars false in
/-- **Step 0 in a realization** (both checks): `w·t′ = 1`, and the stored step 0 (`z`'s
equation) holds for `ρ`. -/
lemma SubRealization.step0 {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) :
    R.w c * (R.ρ (from0 inp.m (Lvl.x 0)))′ = 1 ∧
      StepHolds R.ρ 0 (inp.kind.storedKind, from0 inp.m c.X) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  obtain ⟨hθ, -, hchain⟩ := checkParamS_sound hc R
  obtain ⟨hok, hm, -, -, -⟩ := checkSrcS_iff.mp hs
  obtain ⟨-, ⟨s, hs0, hk, hz, -⟩, -⟩ := checkSrcS_sound hc hs R
  have hst := R.steps 0 s hs0
  have hX0 : R.ρ (from0 inp.m c.X) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (from0_injective _)).2 (X_ne_zero_of_checkParamS hc))
  have hgz : genVal R.ρ 0 = R.ρ (zTop inp.m) := (map_zTop hm R.ρ).symm
  have hxi := R.x_img
  -- `srcGen 0` is `θ₀`
  change match s.kind with
    | .log => (R.ev (Lvl.x 0))′ = Differential.logDeriv (R.srcVal s.arg)
    | .exp => (R.ev (Lvl.x 0))′ = (R.srcVal s.arg)′ * R.ev (Lvl.x 0) at hst
  rw [← hz, hθ] at hst
  rw [hθ] at hchain
  unfold SubRealization.w wS StepHolds
  rw [hgz]
  revert hk hxi hok
  cases inp.kind with
  | exp q =>
    intro hok hk hxi
    simp only [SubKind.srcKind] at hk
    rw [hk] at hst
    have hq : (q : L) ≠ 0 := Rat.cast_ne_zero.mpr (by simpa [SubKind.ok] using hok)
    rw [xImg, map_mul, map_ratCast, Rat.cast_inv] at hxi
    have hzx : R.ρ (zTop inp.m) = (q : L) * R.x := by
      rw [← hxi, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    have hzd : (R.ρ (zTop inp.m))′ = (q : L) := by
      rw [hzx, Derivation.leibniz, derivation_ratCast, R.x_deriv, smul_eq_mul, smul_eq_mul,
        mul_one, mul_zero, add_zero]
    rw [hzd] at hst
    refine ⟨?_, ?_⟩
    · simp only [map_mul, map_inv₀, map_ratCast]
      calc R.ρ (from0 inp.m (Tower.base.D c.X)) * ((q : L) * R.ρ (from0 inp.m c.X))⁻¹ *
            (R.ρ (from0 inp.m (Lvl.x 0)))′
          = (R.ρ (from0 inp.m (Tower.base.D c.X)) * (R.ρ (from0 inp.m (Lvl.x 0)))′) *
            ((q : L) * R.ρ (from0 inp.m c.X))⁻¹ := by ring
        _ = 1 := by rw [hchain, hst, mul_comm (q : L), mul_inv_cancel₀ (mul_ne_zero hX0 hq)]
    · simp only [SubKind.storedKind]
      rw [hzd, Differential.logDeriv, hst, mul_div_assoc, div_self hX0, mul_one]
  | log =>
    intro _ hk hxi
    simp only [SubKind.srcKind] at hk
    rw [hk] at hst
    simp only [xImg] at hxi
    have hx0 : R.x ≠ 0 := by
      intro h0
      have := R.x_deriv
      rw [h0, Derivation.map_zero] at this
      exact zero_ne_one this
    rw [hxi, Differential.logDeriv, R.x_deriv] at hst
    refine ⟨?_, ?_⟩
    · rw [map_mul, hxi, mul_comm (R.ρ _) R.x, mul_assoc, hchain, hst, mul_one_div_cancel hx0]
    · simp only [SubKind.storedKind]
      rw [hxi, R.x_deriv, hst, one_div_mul_cancel hx0]

set_option linter.unusedSectionVars false in
/-- **J4a, part 1** (ADR 0010, signed off). With both checks, the scale factor is not `0`. -/
theorem SubRealization.w_ne_zero {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) : R.w c ≠ 0 :=
  left_ne_zero_of_mul_eq_one (R.step0 hc hs).1

set_option linter.unusedSectionVars false in
/-- In a realization, every stored step holds for `ρ`: step 0 by `step0`, the later ones by J3
and the source step equations. -/
lemma SubRealization.stepHolds {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) (i : ℕ)
    (p : StepKind × Lvl inp.m) (hp : (argsTop inp.T)[i]? = some p) : StepHolds R.ρ i p := by
  obtain ⟨-, ⟨-, -, -, -, hp0⟩, hsucc⟩ := checkSrcS_sound hc hs R
  cases i with
  | zero =>
    rw [hp0, Option.some.injEq] at hp
    subst hp
    exact (R.step0 hc hs).2
  | succ i =>
    obtain ⟨-, -, hlen, -, -⟩ := checkSrcS_iff.mp hs
    obtain ⟨s, hs'⟩ : ∃ s, inp.src.steps[i + 1]? = some s := by
      apply Option.isSome_iff_exists.1
      have := (List.getElem?_eq_some_iff.1 hp).1
      rw [argsTop_length] at this
      simp [hlen, this]
    obtain ⟨hk, hv⟩ := hsucc i s p hs' hp
    have hst := R.steps (i + 1) s hs'
    unfold StepHolds
    rw [hk, hv]
    exact hst

set_option linter.unusedSectionVars false in
/-- **J4a** (ADR 0010, signed off). With both checks, a realization is a v1 realization of `T` in
`Scaled L w`. -/
noncomputable def SubRealization.toRealization {inp : SubInput} (R : SubRealization inp C L)
    {c : ParamCert} (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) :
    Realization inp.T C (Scaled L (R.w c)) where
  ρ := (Scaled.toS (R.w c)).comp R.ρ
  deriv := by
    have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
    have : CharZero (Scaled L (R.w c)) := (Scaled.ringEquiv (R.w c)).toRingHom.charZero
    refine deriv_of_steps inp.T _ ?_ fun i p hp => (R.stepHolds hc hs i p hp).scale _
    apply Scaled.val_injective
    simpa [Scaled.deriv_of, from0_x] using (R.step0 hc hs).1
  const := Scaled.const_of _ R.const
  constants := Scaled.constants_of (R.w_ne_zero hc hs) R.constants
  gen := Scaled.gen_of _ R.gen

set_option linter.unusedSectionVars false in
/-- **J4a′** (ADR 0010, signed off). With the same embedding. -/
theorem toRealization_ρ {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) (g : Lvl inp.m) :
    (R.toRealization hc hs).ρ g = Scaled.of (R.ρ g) := rfl

set_option linter.unusedSectionVars false in
/-- The transformed integrand in `toRealization` is `w` times the source integrand. -/
lemma toRealization_gOfS {inp : SubInput} (R : SubRealization inp C L) {c : ParamCert}
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true) :
    (R.toRealization hc hs).ρ (gOfS inp c) = Scaled.of (R.w c * R.srcVal inp.src.f) := by
  rw [Risch.G0.Sub.toRealization_ρ, gOfS, map_mul, (checkSrcS_sound hc hs R).1, mul_comm]
  rfl

set_option linter.unusedSectionVars false in
/-- **J4** (ADR 0010, signed off; the answer correspondence). -/
theorem rischSub_answer_iff {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (R : SubRealization inp C L) :
    (HasElementaryIntegral L (R.srcVal inp.src.f) ↔
      HasElementaryIntegral (Scaled L (R.w c)) ((R.toRealization hc hs).ρ (gOfS inp c))) ∧
    (HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) ↔
      HasElementaryIntegralAnyConstants (Scaled L (R.w c))
        ((R.toRealization hc hs).ρ (gOfS inp c))) := by
  rw [toRealization_gOfS]
  exact hasElementaryIntegral_scale_iff (R.w_ne_zero hc hs) _

/-! ## The run -/

/-- **J7** (ADR 0010, signed off; pass-through). For every solver. -/
theorem rischSubCore_answer (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : SubInput → Option ParamCert) (inp : SubInput) (c : ParamCert)
    (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : RischResult inp.T (gOfS inp c)) (h : rischSubCore solve prod inp = .answer c hc hs r) :
    prod inp = some c ∧ r = solve inp.T (gOfS inp c) := by
  unfold rischSubCore at h
  split at h
  · cases h
  · rename_i c' hp
    split_ifs at h with hc' hs'
    cases h
    exact ⟨hp, rfl⟩

/-- **J9** (ADR 0010, signed off). The refusals, exactly. -/
theorem rischSub_refused_iff (prod : SubInput → Option ParamCert) (inp : SubInput) :
    (rischSubWith prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischSubWith prod inp = .refused .certificateRejected ↔
      ∃ c, prod inp = some c ∧ checkParamS inp c = false) ∧
    (rischSubWith prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkParamS inp c = true ∧ checkSrcS inp c = false) := by
  unfold rischSubWith rischSubCore
  split
  · rename_i hp
    simp [hp]
  · rename_i c hp
    split_ifs with hc hs <;> simp_all

lemma integral_identityS {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (R : SubRealization inp C L)
    (ic : TowerIntegralCert inp.T (gOfS inp c)) (h : checkTowerIntegral inp.T (gOfS inp c) ic = true) :
    R.srcVal inp.src.f = certVal C R.ρ ic := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have : CharZero (Scaled L (R.w c)) := (Scaled.ringEquiv (R.w c)).toRingHom.charZero
  have key := checkTowerIntegral_sound_gen inp.T ic h (R.toRealization hc hs).ρ
    (R.toRealization hc hs).deriv (R.toRealization hc hs).const (C := C)
  rw [toRealization_gOfS] at key
  have hw := R.w_ne_zero hc hs
  have hpoly : ∀ (p : Polynomial (Lvl inp.m)) (a : L),
      (p.map (R.toRealization hc hs).ρ).eval (Scaled.of a : Scaled L (R.w c)) =
        Scaled.of ((p.map R.ρ).eval a) := by
    intro p a
    show (p.map ((Scaled.toS (R.w c)).comp R.ρ)).eval (Scaled.toS (R.w c) a) = _
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  have hls : ∀ l : List (Scaled L (R.w c)), l.sum.val = (l.map Scaled.val).sum := fun l =>
    map_list_sum (Scaled.ringEquiv (R.w c)) l
  have hfs : ∀ (s : Finset C) (f : C → Scaled L (R.w c)), (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val :=
    fun s f => map_sum (Scaled.ringEquiv (R.w c)) f s
  have hm : ∀ a b : Scaled L (R.w c), (a * b).val = a.val * b.val := fun _ _ => rfl
  have hq : ∀ q : ℚ, ((q : Scaled L (R.w c))).val = (q : L) := fun q =>
    map_ratCast (Scaled.ringEquiv (R.w c)) q
  have h3 : ∀ a : L, (Differential.logDeriv (Scaled.of a : Scaled L (R.w c))).val =
      R.w c * Differential.logDeriv a := fun a => by rw [Scaled.logDeriv_of]
  have h4 : ∀ α : C, (algebraMap C (Scaled L (R.w c)) α) = Scaled.of (algebraMap C L α) :=
    fun _ => rfl
  have e := congrArg Scaled.val key
  simp only [Risch.G0.Sub.toRealization_ρ, Scaled.val_add, Scaled.val_deriv, hls, hfs, List.map_map,
    Function.comp_def, hm, hq, h3, h4, hpoly] at e
  apply mul_left_cancel₀ hw
  rw [e, certVal]
  simp only [mul_add, ← List.sum_map_mul_left, Finset.mul_sum]
  congr 2
  · congr 1; exact List.map_congr_left fun cu _ => by ring
  · congr 1; funext rs; exact Finset.sum_congr rfl fun α _ => by ring

set_option linter.unusedSectionVars false in
/-- **J3s** (ADR 0010, signed off; soundness). Every answer holds in every realization, for every
producer. -/
theorem rischSub_sound (prod : SubInput → Option ParamCert) (inp : SubInput)
    (R : SubRealization inp C L) : (rischSubWith prod inp).Holds R := by
  unfold rischSubWith rischSubCore
  split
  · trivial
  · rename_i c _
    split_ifs with hc hs
    · have hsound := risch_sound inp.T (gOfS inp c) (R.toRealization hc hs)
      have hiff := rischSub_answer_iff hc hs R
      show SubResult.Holds R (.answer c hc hs (risch inp.T (gOfS inp c)))
      revert hsound
      cases risch inp.T (gOfS inp c) with
      | integral ic h => exact fun _ => integral_identityS hc hs R ic h
      | notElementary => exact fun h h' => h (hiff.2.1 h')
      | invalidTower _ => exact fun h => h
      | unknown _ => exact fun _ => trivial
    · trivial
    · trivial

set_option linter.unusedSectionVars false in
/-- **J3b** (ADR 0010, signed off). `unknown` with cited questions none of which holds: not
elementary. -/
theorem rischSub_unknown_sound (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (qs : List (PLDQ inp.T)) (hne : qs ≠ [])
    (h : rischSubWith prod inp = .answer c hc hs (.unknown (.parametricLogDeriv qs hne)))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (R : SubRealization inp C L) :
    ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) := by
  have hr := (rischSubCore_answer _ prod inp c hc hs _ h).2
  have := risch_unknown_sound inp.T (gOfS inp c) qs hne hr.symm hno (R.toRealization hc hs)
  rwa [← (rischSub_answer_iff hc hs R).2] at this

/-- **J6** (ADR 0010, signed off). Never `notYetImplemented` or `internalError`; never `unknown`
on a log tower. -/
theorem rischSub_ne_internal (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : RischResult inp.T (gOfS inp c)) (h : rischSubWith prod inp = .answer c hc hs r) :
    r ≠ .unknown .notYetImplemented ∧ r ≠ .unknown .internalError ∧
      (inp.T.IsLogTower → ∀ q, r ≠ .unknown q) := by
  have hr := (rischSubCore_answer _ prod inp c hc hs r h).2
  subst hr
  exact ⟨(risch_ne_internal _ _).1, (risch_ne_internal _ _).2,
    fun hT q => risch_ne_unknown_of_logTower _ hT _ q⟩

/-- **J3s′ (new; the corollary).** An `integral` answer gives an elementary integral of the
source. -/
theorem rischSub_hasElementaryIntegral (prod : SubInput → Option ParamCert) (inp : SubInput)
    (R : SubRealization inp C L) {c : ParamCert} {hc : checkParamS inp c = true}
    {hs : checkSrcS inp c = true} {ic : TowerIntegralCert inp.T (gOfS inp c)}
    {h : checkTowerIntegral inp.T (gOfS inp c) ic = true}
    (he : rischSubWith prod inp = .answer c hc hs (.integral ic h)) :
    HasElementaryIntegral L (R.srcVal inp.src.f) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hs := rischSub_sound prod inp R
  rw [he] at hs
  change R.srcVal inp.src.f = certVal C R.ρ ic at hs
  rw [hs]
  exact Risch.Hyp.hasElementaryIntegral_of_hasLF (hasLF_certVal R.const R.ρ ic)


end Risch.G0.Sub
