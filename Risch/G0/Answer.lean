import Risch.G0.Realize
import Risch.Hyp.Split

/-!
# G0-Q: the answer (ADR 0009, stage S4)

* **G4a** `OrigRealization.toRealization`, **G4a′** `toRealization_ρ`: with both checks, a
  realization is a v1 realization of the stored tower in `Scaled L w` (`w = X′(t)`), with the same
  embedding. The derivation `w·D`, pulled back through `ρ`, agrees with `T.D`
  (`deriv_of_steps`): on `t` by G1, on each generator by the source step equation and G12.
* **G4** `rischG0_answer_iff`: G12 and G2.
* **G3, G3b, G6** from v1's `risch_sound`, `risch_unknown_sound`, `risch_ne_internal`,
  `risch_ne_unknown_of_logTower` in `toRealization`; **G7, G9** from the definition.
-/

universe u

namespace Risch.G0

open Risch.Run
open scoped Differential

/-! ## The scaled field -/

namespace Scaled

variable {L : Type u} [Field L] (w : L)

/-- `L → Scaled L w`, as a ring hom. -/
def toS : L →+* Scaled L w := (ringEquiv w).symm.toRingHom

@[simp] lemma toS_apply (a : L) : toS w a = of a := rfl
@[simp] lemma val_inv (a : Scaled L w) : a⁻¹.val = a.val⁻¹ := rfl
@[simp] lemma val_div (a b : Scaled L w) : (a / b).val = a.val / b.val := rfl

variable [Differential L]

lemma deriv_of (a : L) : (of a : Scaled L w)′ = of (w * a′) := rfl

lemma logDeriv_of (a : L) :
    Differential.logDeriv (of a : Scaled L w) = of (w * Differential.logDeriv a) := by
  apply val_injective
  simp [Differential.logDeriv, val_deriv, mul_div_assoc]

end Scaled

lemma genVal_comp {m : ℕ} {L L' : Type u} [Field L] [Field L'] (e : L →+* L') (ρ : Lvl m →+* L)
    (i : ℕ) : genVal (e.comp ρ) i = e (genVal ρ i) := by
  unfold genVal; split_ifs <;> simp

/-- A step equation, scaled. -/
lemma StepHolds.scale {k : ℕ} {L : Type u} [Field L] [Differential L] (w : L) {ρ : Lvl k →+* L}
    {i : ℕ} {p : StepKind × Lvl k} (h : StepHolds ρ i p) :
    StepHolds ((Scaled.toS w).comp ρ) i p := by
  unfold StepHolds at h ⊢
  rw [genVal_comp]
  simp only [RingHom.comp_apply, Scaled.toS_apply]
  split at h <;> simp only [*, Scaled.deriv_of, Scaled.logDeriv_of]
  apply Scaled.val_injective; simp [mul_assoc]

/-- The fields of a v1 realization that do not involve the tower, scaled. -/
lemma Scaled.const_of {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] (w : L)
    (h : ∀ c : C, (algebraMap C L c)′ = 0) (c : C) : (algebraMap C (Scaled L w) c)′ = 0 := by
  apply Scaled.val_injective
  change w * (algebraMap C L c)′ = 0
  rw [h, mul_zero]

lemma Scaled.constants_of {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    {w : L} (hw : w ≠ 0) (h : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range) (z : Scaled L w)
    (hz : z′ = 0) : z ∈ (algebraMap C (Scaled L w)).range := by
  have : w * z.val′ = 0 := congrArg Scaled.val hz
  obtain ⟨c, hc⟩ := h z.val ((mul_eq_zero.1 this).resolve_left hw)
  exact ⟨c, Scaled.val_injective w hc⟩

lemma Scaled.gen_of {C L : Type u} [Field C] [Field L] [Algebra C L] (w : L) {m : ℕ}
    {ρ : Lvl m →+* L} (h : IntermediateField.adjoin C (Set.range ρ) = ⊤) :
    IntermediateField.adjoin C (Set.range ((Scaled.toS w).comp ρ)) = ⊤ := by
  have h1 := adjoin_image (RingEquiv.refl C) (Scaled.ringEquiv w).symm (fun _ => rfl)
    (Set.range ρ)
  rw [h] at h1
  have h2 : Set.range ((Scaled.toS w).comp ρ) = (Scaled.ringEquiv w).symm '' Set.range ρ :=
    Set.range_comp (Scaled.ringEquiv w).symm ρ
  rw [h2]
  apply SetLike.coe_injective
  rw [h1]
  simp only [IntermediateField.coe_top, Set.image_univ, EquivLike.range_eq_univ]

/-! ## G4a -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

set_option linter.unusedSectionVars false in
lemma OrigRealization.w_ne_zero {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) : R.w c ≠ 0 := by
  obtain ⟨-, -, h⟩ := checkParam_sound hc R
  exact left_ne_zero_of_mul_eq_one h

set_option linter.unusedSectionVars false in
/-- In a realization, the stored steps hold for `ρ` (G12 and the source step equations). -/
lemma OrigRealization.stepHolds {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true) (i : ℕ)
    (p : StepKind × Lvl inp.m) (hp : (argsTop inp.T)[i]? = some p) : StepHolds R.ρ i p := by
  have hlen : inp.src.steps.length = inp.m := by
    simp only [checkSrc, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.1
  obtain ⟨s, hs'⟩ : ∃ s, inp.src.steps[i]? = some s := by
    apply Option.isSome_iff_exists.1
    have := (List.getElem?_eq_some_iff.1 hp).1
    rw [argsTop_length] at this
    simp [hlen, this]
  obtain ⟨hk, hv⟩ := (checkSrc_sound hc hs R).2 i s p hs' hp
  have hst := R.steps i s hs'
  unfold StepHolds
  rw [hk, hv]
  exact hst

set_option linter.unusedSectionVars false in
/-- **G4a** (ADR 0009, signed off). With both checks, a realization is a v1 realization of the
stored tower in `Scaled L w`. -/
def OrigRealization.toRealization {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true) :
    Realization inp.T C (Scaled L (R.w c)) where
  ρ := (Scaled.toS (R.w c)).comp R.ρ
  deriv := by
    have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
    have : CharZero (Scaled L (R.w c)) := (Scaled.ringEquiv (R.w c)).toRingHom.charZero
    refine deriv_of_steps inp.T _ ?_ fun i p hp => (R.stepHolds hc hs i p hp).scale _
    obtain ⟨-, -, h⟩ := checkParam_sound hc R
    apply Scaled.val_injective
    simpa [Scaled.deriv_of, from0_x] using h
  const := Scaled.const_of _ R.const
  constants := Scaled.constants_of (R.w_ne_zero hc) R.constants
  gen := Scaled.gen_of _ R.gen

set_option linter.unusedSectionVars false in
/-- **G4a′** (ADR 0009, signed off). `toRealization` is `ρ` (same embedding, new derivation). -/
theorem toRealization_ρ {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true) (g : Lvl inp.m) :
    (R.toRealization hc hs).ρ g = Scaled.of (R.ρ g) := rfl

set_option linter.unusedSectionVars false in
/-- The transformed integrand in `toRealization` is `w` times the source integrand. -/
lemma toRealization_gOf {inp : G0Input} (R : OrigRealization inp C L) {c : ParamCert}
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true) :
    (R.toRealization hc hs).ρ (gOf inp c) = Scaled.of (R.w c * R.srcVal inp.src.f) := by
  rw [toRealization_ρ, gOf, map_mul, (checkSrc_sound hc hs R).1, mul_comm]
  rfl

set_option linter.unusedSectionVars false in
/-- **G4** (ADR 0009, signed off; the answer correspondence). -/
theorem rischG0_answer_iff {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (R : OrigRealization inp C L) :
    (HasElementaryIntegral L (R.srcVal inp.src.f) ↔
      HasElementaryIntegral (Scaled L (R.w c)) ((R.toRealization hc hs).ρ (gOf inp c))) ∧
    (HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) ↔
      HasElementaryIntegralAnyConstants (Scaled L (R.w c))
        ((R.toRealization hc hs).ρ (gOf inp c))) := by
  rw [toRealization_gOf]
  exact hasElementaryIntegral_scale_iff (R.w_ne_zero hc) _

/-! ## The run -/

/-- **G7** (ADR 0009, signed off; pass-through). -/
theorem rischG0Core_answer (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : G0Input → Option ParamCert) (inp : G0Input) (c : ParamCert)
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : RischResult inp.T (gOf inp c)) (h : rischG0Core solve prod inp = .answer c hc hs r) :
    prod inp = some c ∧ r = solve inp.T (gOf inp c) := by
  unfold rischG0Core at h
  split at h
  · cases h
  · rename_i c' hp
    split_ifs at h with hc' hs'
    cases h
    exact ⟨hp, rfl⟩

/-- **G9** (ADR 0009, signed off; refusals). -/
theorem rischG0_refused_iff (prod : G0Input → Option ParamCert) (inp : G0Input) :
    (rischG0With prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischG0With prod inp = .refused .certificateRejected ↔
      ∃ c, prod inp = some c ∧ checkParam inp c = false) ∧
    (rischG0With prod inp = .refused .sourceMismatch ↔
      ∃ c, prod inp = some c ∧ checkParam inp c = true ∧ checkSrc inp c = false) := by
  unfold rischG0With rischG0Core
  split
  · rename_i hp
    simp [hp]
  · rename_i c hp
    split_ifs with hc hs <;> simp_all

set_option linter.unusedSectionVars false
/-- The integral certificate's identity in a realization (G3's `integral` case, amended). -/
lemma integral_identity {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (R : OrigRealization inp C L)
    (ic : TowerIntegralCert inp.T (gOf inp c)) (h : checkTowerIntegral inp.T (gOf inp c) ic = true) :
    R.srcVal inp.src.f = certVal C R.ρ ic := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have : CharZero (Scaled L (R.w c)) := (Scaled.ringEquiv (R.w c)).toRingHom.charZero
  have key := checkTowerIntegral_sound_gen inp.T ic h (R.toRealization hc hs).ρ
    (R.toRealization hc hs).deriv (R.toRealization hc hs).const (C := C)
  rw [toRealization_gOf] at key
  have hw := R.w_ne_zero hc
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
  simp only [toRealization_ρ, Scaled.val_add, Scaled.val_deriv, hls, hfs, List.map_map,
    Function.comp_def, hm, hq, h3, h4, hpoly] at e
  apply mul_left_cancel₀ hw
  rw [e, certVal]
  simp only [mul_add, ← List.sum_map_mul_left, Finset.mul_sum]
  congr 2
  · congr 1; exact List.map_congr_left fun cu _ => by ring
  · congr 1; funext rs; exact Finset.sum_congr rfl fun α _ => by ring

set_option linter.unusedSectionVars false in
/-- **G3** (ADR 0009, signed off; soundness), for every producer. -/
theorem rischG0_sound (prod : G0Input → Option ParamCert) (inp : G0Input)
    (R : OrigRealization inp C L) : (rischG0With prod inp).Holds R := by
  unfold rischG0With rischG0Core
  split
  · trivial
  · rename_i c _
    split_ifs with hc hs
    · have hsound := risch_sound inp.T (gOf inp c) (R.toRealization hc hs)
      have hiff := rischG0_answer_iff hc hs R
      show G0Result.Holds R (.answer c hc hs (risch inp.T (gOf inp c)))
      revert hsound
      cases risch inp.T (gOf inp c) with
      | integral ic h => exact fun _ => integral_identity hc hs R ic h
      | notElementary => exact fun h h' => h (hiff.2.1 h')
      | invalidTower _ => exact fun h => h
      | unknown _ => exact fun _ => trivial
    · trivial
    · trivial

set_option linter.unusedSectionVars false in
/-- **G3b** (ADR 0009, signed off; `unknown`, transported). -/
theorem rischG0_unknown_sound (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (qs : List (PLDQ inp.T)) (hne : qs ≠ [])
    (h : rischG0With prod inp = .answer c hc hs (.unknown (.parametricLogDeriv qs hne)))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (R : OrigRealization inp C L) :
    ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f) := by
  have hr := (rischG0Core_answer _ prod inp c hc hs _ h).2
  have := risch_unknown_sound inp.T (gOf inp c) qs hne hr.symm hno (R.toRealization hc hs)
  rwa [← (rischG0_answer_iff hc hs R).2] at this

/-- **G6** (ADR 0009, signed off; totality, inherited). -/
theorem rischG0_ne_internal (prod : G0Input → Option ParamCert) (inp : G0Input) (c : ParamCert)
    (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : RischResult inp.T (gOf inp c)) (h : rischG0With prod inp = .answer c hc hs r) :
    r ≠ .unknown .notYetImplemented ∧ r ≠ .unknown .internalError ∧
      (inp.T.IsLogTower → ∀ q, r ≠ .unknown q) := by
  have hr := (rischG0Core_answer _ prod inp c hc hs r h).2
  subst hr
  exact ⟨(risch_ne_internal _ _).1, (risch_ne_internal _ _).2,
    fun hT q => risch_ne_unknown_of_logTower _ hT _ q⟩

/-- A list sum of Liouville forms is one. -/
lemma hasLF_list_sum' {L : Type u} [Field L] [Differential L] {α : Type*} (l : List α) (f : α → L)
    (h : ∀ a ∈ l, Risch.Hyp.HasLF L (f a)) : Risch.Hyp.HasLF L (l.map f).sum := by
  induction l with
  | nil => exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, 0, by simp⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Risch.Hyp.HasLF.add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- A single log term `k·logDeriv u` with `k′ = 0` is a Liouville form. -/
lemma hasLF_log {L : Type u} [Field L] [Differential L] {k : L} (hk : k′ = 0) (u : L) :
    Risch.Hyp.HasLF L (k * Differential.logDeriv u) :=
  ⟨Unit, inferInstance, fun _ => k, fun _ => hk, fun _ => u, 0, by simp⟩

/-- The certificate's value is a Liouville form (rationals and `C` are constants). -/
lemma hasLF_certVal {n : ℕ} {T : Tower n} {g : Lvl n} [CharZero L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (ψ : Lvl n →+* L) (ic : TowerIntegralCert T g) :
    Risch.Hyp.HasLF L (certVal C ψ ic) := by
  classical
  unfold certVal
  have hv : Risch.Hyp.HasLF L (ψ ic.v)′ :=
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, ψ ic.v, by simp⟩
  refine Risch.Hyp.HasLF.add (Risch.Hyp.HasLF.add hv (hasLF_list_sum' _ _ fun cu _ =>
      hasLF_log (Risch.G0.derivation_ratCast _ _) _)) (hasLF_list_sum' _ _ fun rs _ => ?_)
  induction ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset
    using Finset.induction_on with
  | empty => exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, 0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Risch.Hyp.HasLF.add (hasLF_log (hconst a) _) ih

/-- **G3′ (new; the corollary).** An `integral` answer gives an elementary integral of the source
(G3, `hasElementaryIntegral_of_liouville`: `ρ`'s rationals and `C`'s roots are constants). -/
theorem rischG0_hasElementaryIntegral (prod : G0Input → Option ParamCert) (inp : G0Input)
    (R : OrigRealization inp C L) {c : ParamCert} {hc : checkParam inp c = true}
    {hs : checkSrc inp c = true} {ic : TowerIntegralCert inp.T (gOf inp c)}
    {h : checkTowerIntegral inp.T (gOf inp c) ic = true}
    (he : rischG0With prod inp = .answer c hc hs (.integral ic h)) :
    HasElementaryIntegral L (R.srcVal inp.src.f) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hs := rischG0_sound prod inp R
  rw [he] at hs
  change R.srcVal inp.src.f = certVal C R.ρ ic at hs
  rw [hs]
  exact Risch.Hyp.hasElementaryIntegral_of_hasLF (hasLF_certVal R.const R.ρ ic)


end Risch.G0
