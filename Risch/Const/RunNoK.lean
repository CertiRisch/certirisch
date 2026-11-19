import Risch.Const.UniqK
import Risch.Tower.Down

/-!
# ADR 0039 M2: the run's `no` over `K₀` is sound (S10a)

Today's `runX_no` (`Risch/Run/RischSound.lean`), with the model lemmas it uses (`MO_log_not_deriv`,
`down_iff`, `logStage_ok`), re-typed over `K₀`. A stage's and `LI`'s `no` come from the parameters'
`Sound` obligations, applied to the model realization; the run's check of a stage's `ok`
(`checkOkK_eq`, with M1's `contribK_sound`) makes `f` elementary iff its remainder `p` is; the
IPP loop is today's generic `ippLoop_spec`. The model result is carried to every realization over
`K₀` by `transfer_negativeK`.
-/

namespace Risch.S2

open Risch Risch.Run Polynomial
open scoped Differential

universe u

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)

/-! ## The model step -/

theorem MDK_up {n : ℕ} (T : TowerK K₀ n) (s : StepK K₀ n) (y : MO C n) :
    MDK C κ (T.snoc s) (RatFunc.C y : RatFunc (MO C n)) = RatFunc.C (MDK C κ T y) := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  cases s with
  | log u hu =>
    change monomialDerivation _ (RatFunc.C y) = _
    rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, RatFunc.algebraMap_eq_C]
    rfl
  | exp b =>
    change monomialDerivation _ (RatFunc.C y) = _
    rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, RatFunc.algebraMap_eq_C]
    rfl

theorem MDK_log_t {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) :
    MDK C κ (T.snoc (.log u hu)) (RatFunc.X : RatFunc (MO C n)) =
      RatFunc.C (embK C κ n (T.D u / u)) := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  change monomialDerivation _ RatFunc.X = _
  rw [monomialDerivation_X]

/-- **`t` is not a derivative in the model** (`MO_log_not_deriv` over `K₀`). -/
theorem MOK_log_not_deriv {n : ℕ} {T : TowerK K₀ n} {u : LvlK K₀ n} {hu : u ≠ 0}
    (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    ∀ v : MO C n, v′ ≠ embK C κ n (T.D u / u) := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  intro v hv
  have hv' : MDK C κ T v = embK C κ n (T.D u / u) := hv
  have h0 : MDK C κ (T.snoc (.log u hu)) (RatFunc.X - RatFunc.C v : RatFunc (MO C n)) = 0 := by
    refine (map_sub (MDK C κ (T.snoc (.log u hu))) (RatFunc.X : RatFunc (MO C n))
      (RatFunc.C v)).trans ?_
    erw [MDK_up, MDK_log_t, hv', sub_self]
  obtain ⟨γ, hγ⟩ := MOK_constants C κ (T.snoc (.log u hu)) hreg _ h0
  rw [algebraMap_MO] at hγ
  have : (RatFunc.X : RatFunc (MO C n)) = RatFunc.C (algC C n γ + v) := by
    rw [map_add]
    change RatFunc.C (algC C n γ) = _ at hγ
    rw [hγ]; ring
  have hX : (RatFunc.X : RatFunc (MO C n)) = algebraMap (MO C n)[X] _ Polynomial.X :=
    (RatFunc.algebraMap_X).symm
  rw [hX, ← RatFunc.algebraMap_C] at this
  exact Polynomial.X_ne_C _ (RatFunc.algebraMap_injective _ this)

/-- **`down_iff` over `K₀`, log step** (Bronstein p.136, model form): `f ∈ MO C m` is elementary
over `MO C (m+1)` iff over `MO C m`. -/
theorem down_iffK [IsAlgClosed C] {m : ℕ} {T : TowerK K₀ m} {u : LvlK K₀ m} {hu : u ≠ 0}
    (hreg : IsRegularTowerK (T.snoc (.log u hu))) (f : MO C m) :
    (letI : Differential (MO C (m + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩;
      HasElementaryIntegralAnyConstants (MO C (m + 1)) (RatFunc.C f : RatFunc (MO C m))) ↔
    (letI : Differential (MO C m) := ⟨MDK C κ T⟩; HasElementaryIntegralAnyConstants (MO C m) f) := by
  let _ : Differential (MO C m) := ⟨MDK C κ T⟩
  have : CharZero (MO C m) := charZero_of_injective_algebraMap (algebraMap C (MO C m)).injective
  have : CharZero (MO C (m + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (m + 1))).injective
  have hCk := constantsAlgClosed_MOK C κ hreg.of_snoc
  let η : (MO C m)[X] := Polynomial.C (Differential.logDeriv (embK C κ m u))
  have hD : ∀ x : MO C (m + 1), MDK C κ (T.snoc (.log u hu)) x =
      monomialDerivation (algebraMap (MO C m)[X] (RatFunc (MO C m)) η) x := fun x => by
    change monomialDerivation (RatFunc.C (embK C κ m (T.D u / u))) x = _
    rw [RatFunc.algebraMap_C, Differential.logDeriv, map_div₀, embK_D]
    rfl
  let _ : Differential (MO C (m + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
  let e : MO C (m + 1) ≃+* MonomialExt (MO C m) η := RingEquiv.refl (RatFunc (MO C m))
  have he : ∀ x, e (x′) = (e x)′ := hD
  have hCK : ConstantsAlgClosed (MO C (m + 1)) := constantsAlgClosed_MOK C κ hreg
  have hCE := constantsAlgClosed_of_equiv e he hCK
  have hnc : ModelNoNewConstants η := fun y hy => by
    obtain ⟨γ, hγ⟩ := MOK_constants C κ (T.snoc (.log u hu)) hreg y ((hD y).trans hy)
    exact ⟨algC C m γ, by rw [← hγ, algebraMap_MO]; rfl⟩
  have hef : e (show MO C (m + 1) from RatFunc.C f) =
      algebraMap (MO C m) (MonomialExt (MO C m) η) f := by
    change RatFunc.C f = algebraMap (MO C m) (RatFunc (MO C m)) f
    rw [RatFunc.algebraMap_eq_C]
  refine (hasElementaryIntegralAnyConstants_congr e he hCK
    (show MO C (m + 1) from RatFunc.C f)).trans ?_
  rw [hef]
  exact ⟨fun h => hasElemAny_down_log _ hnc hCE h, hasElemAny_up η hCk⟩

/-- **The run's check preserves elementarity** (`logStage_ok` over `K₀`): if a stage's `ok` passes
`checkOkK` with remainder `p`, then in the model `f` is elementary iff `p` is (M1's
`contribK_sound` for the root sums). -/
theorem checkOkK_elem [IsAlgClosed C] {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (f : LvlK K₀ (n + 1)) {v₀ : Frac (LvlK K₀ n)} {logs : List (K₀ × Frac (LvlK K₀ n))}
    {roots : List (RootSumC K₀ (Frac (LvlK K₀ n)))} {p : Poly (LvlK K₀ n)}
    (h : (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p) :
    letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
    (HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) ↔
      HasElementaryIntegralAnyConstants (MO C (n + 1))
        (algebraMap (MO C n)[X] (RatFunc (MO C n)) (pm (embK C κ n) p))) := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (Frac (LvlK K₀ n)) := ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))⟩
  let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
  have : CharZero (MO C (n + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (n + 1))).injective
  obtain ⟨hroots, he⟩ := checkOkK_eq (LvlK.cst n) (T.D u / u) f v₀ logs roots h
  let ψ : Frac (LvlK K₀ n) →+* MO C (n + 1) := embK C κ (n + 1)
  have hψ : ∀ a : Frac (LvlK K₀ n), ψ (a′) = (ψ a)′ := fun a => embK_D C κ (T.snoc (.log u hu)) a
  have hcomp : ∀ c, ψ ((Frac.C.comp (LvlK.cst n)) c) = algebraMap C (MO C (n + 1)) (κ c) :=
    fun c => embK_cst C κ (n + 1) c
  have hconst : ∀ c : C, (algebraMap C (MO C (n + 1)) c)′ = 0 := fun c =>
    MDK_algC C κ (T.snoc (.log u hu)) c
  have hp : ψ (Frac.mk (RatFn.ofPoly p)) =
      algebraMap (MO C n)[X] (RatFunc (MO C n)) (pm (embK C κ n) p) := by
    change psiF (embK C κ n) _ = _
    rw [psiF_mk, rm_ofPoly]
  have hrem : Frac.mk (RatFn.ofPoly p) = (show Frac (LvlK K₀ n) from f) - v₀′ -
      (logs.map fun cu => Frac.C (LvlK.cst n cu.1) * (cu.2′ / cu.2)).sum -
      (roots.map (contribK (Frac.C.comp (LvlK.cst n)))).sum := by
    rw [he]; ring
  rw [← hp, hrem]
  change HasElementaryIntegralAnyConstants (MO C (n + 1)) (ψ f) ↔
    HasElementaryIntegralAnyConstants (MO C (n + 1)) (ψ ((show Frac (LvlK K₀ n) from f) - v₀′ - _ - _))
  simp only [map_sub, map_list_sum, List.map_map]
  rw [List.map_congr_left (f := ⇑ψ ∘ contribK (Frac.C.comp (LvlK.cst n)))
    fun rs hrs => contribK_sound (Frac.C.comp (LvlK.cst n)) κ ψ hψ hcomp hconst rs
      (List.all_eq_true.mp hroots rs hrs)]
  rw [hasElemAny_sub_listSum _ _ _ fun rs _ X =>
    hasElemAny_sub_finset X _ _ _ fun α => hconst α]
  rw [hasElemAny_sub_listSum _ _ _ fun cu _ X => by
    simp only [Function.comp_apply, map_mul, map_div₀, hψ]
    rw [show ψ (Frac.C (LvlK.cst n cu.1)) = algebraMap C (MO C (n + 1)) (κ cu.1) from hcomp cu.1]
    exact hasElemAny_sub_logDeriv' X _ (ψ cu.2) (hconst _)]
  have hlast : ψ ((show Frac (LvlK K₀ n) from f) - v₀′) = ψ f - (ψ v₀)′ := by
    rw [map_sub, hψ]
  erw [hlast]
  exact (hasElemAny_sub_deriv (ψ f) (ψ v₀)).symm

/-! ## The run's `no` in every model -/

section RunNo

attribute [local instance] dumToRat

variable {C} {κ}

/-- **The run's `no` is sound in every model** (`runX_no` over `K₀`, by induction on the tower),
from the model forms of the stage's and `LI`'s `no` obligations. -/
theorem runXK_no_model (P : RunParamsK K₀)
    (hstage : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f))
    (hLI : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), T.IsLogTower → IsRegularTowerK T →
      P.LI T lc w = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C κ n lc = b′ + c * embK C κ n w) :
    ∀ {n : ℕ} (T : TowerK K₀ n), T.IsLogTower → IsRegularTowerK T → ∀ (f : LvlK K₀ n),
      runXK P T f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (embK C κ n f)
  | 0, .base, _, _, f, h, C, _, _, _, κ => by
    exfalso
    change baseRunK P.stage0 f = .no at h
    unfold baseRunK at h
    split at h
    · split at h <;> exact nomatch h
    · exact nomatch h
    · exact nomatch h
  | n + 1, .snoc T (.log u hu), hT, hreg, f, h, C, _, _, _, κ => by
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    have : CharZero (MO C n) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
    have hT' : T.IsLogTower := hT
    have hregT : IsRegularTowerK T := hreg.of_snoc
    change stepRunK (LvlK.cst n) (P.stage T u f) (T.D u / u) f
      (fun lc => P.LI T lc (T.D u / u)) (runXK P T) = .no at h
    cases hs : P.stage T u f with
    | no => exact hstage T u hu f hT hreg hs C κ
    | err => rw [hs] at h; exact nomatch h
    | ok v₀ logs roots =>
      rw [hs] at h
      unfold stepRunK at h
      simp only at h
      cases hc : checkOkK (LvlK.cst n) (T.D u / u) (show Frac (LvlK K₀ n) from f) v₀ logs roots with
      | none => simp only [hc] at h; exact nomatch h
      | some p =>
        simp only [hc] at h
        have hok := checkOkK_elem C κ T u hu f hc
        have hspec := ippLoop_spec (embK C κ n) (embK_D C κ T) (T.D u / u)
          (MOK_log_not_deriv C κ hreg) (MOK_log_noNewConstants C κ hreg)
          (constantsAlgClosed_MOK C κ hregT) (constantsAlgClosed_MOK C κ hreg)
          (fun lc => P.LI T lc (T.D u / u))
          (fun lc hlc => hLI T lc (T.D u / u) hT' hregT hlc C κ) (p.natDegree + 1) p 0
        cases hip : ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0 with
        | no => rw [hok]; exact hspec.1 hip
        | err => rw [hip] at h; exact nomatch h
        | done a₀ acc =>
          rw [hip] at h
          simp only at h
          cases hd : runXK P T a₀ with
          | no =>
            rw [hok]
            intro hint
            have h2 := (hspec.2 a₀ acc hip).mp hint
            exact runXK_no_model P hstage hLI T hT' hregT a₀ hd C κ
              ((down_iffK C κ hreg (embK C κ n a₀)).mp h2)
          | int v' logs' roots' => rw [hd] at h; exact nomatch h
          | internalError => rw [hd] at h; exact nomatch h
          | notYetImplemented => rw [hd] at h; exact nomatch h
  | _, .snoc _ (.exp _), hT, _, _, _, _, _, _, _, _ => absurd hT (by simp [TowerK.IsLogTower])

end RunNo

end Risch.S2
