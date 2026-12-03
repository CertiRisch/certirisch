import Risch.S2b.E2.WeakNormN4
import Risch.S2b.K1.Spec
import Risch.Const.ModelK

/-!
# ADR 0051 (S2b), stage E2-c: weak normalization over `K₀`, in the model

The form the `K₀` drivers' soundness (E2-d1/d2) consumes: after weak normalization the coefficient
is weakly normalized in the model `MO C n` (`MDK C κ`, `embK C κ`).

* `WeakNormEvXG.check_weaklyNormalized` (`WeakNormEvX.check_map` with `κ`): a witness over `K₀`
  passing `WeakNormEvXG.check ops` makes the image weakly normalized, for any ring map `φ` carrying
  the derivation; the no-positive-integer-root part through `NoPosIntRootEvK.sound` along `φ ∘ ρ`
  (in the model, `embK ∘ LvlK.cst`, i.e. `κ`).
* `weakNorm_totalK_base`, `weakNorm_totalK_log`, `weakNorm_totalK_exp`: the producer's witness
  passes its check at `K₀(x)` and at log and exp levels of a regular tower over `K₀`, for readers
  lawful along the constants (`WN.OpsLawful`; `dyn`'s: `opsLawful_span`).
* `wn_model_baseK`, `wn_model_logK`, `wn_model_paramK` (`K₀` forms of `wn_model_log`,
  `wn_model_param` and the base step of `belowBase_spec`).
-/

namespace Risch.S2b

open Risch Risch.Run Risch.Exp Risch.Rde Risch.S2 Polynomial
open CompPoly (CPolynomial)
open scoped Differential

universe u

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

local notation "τ" => CompPoly.CPolynomial.toPoly

section CheckMap

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [FastResultant K]
variable {L : Type*} [Field L] [CharZero L] [Differential L]

/-- **A passing check over `K₀` makes the image weakly normalized** (`WeakNormEvX.check_map` and
`weakNormCheck_sound` with `κ`): for `ops` whose `liftP` is `ρ`'s map and whose `posInt` is sound,
and any `φ : K →+* L` carrying the derivation. -/
theorem WeakNormEvXG.check_weaklyNormalized (ρ : K₀ →+* K) (ops : ExpOps K₀ K)
    (hlift : ops.liftP = CompPoly.CPolynomial.mapRingHom ρ)
    (hpos : ∀ g : Poly K₀, ops.posInt g = true →
      τ g ≠ 0 ∧ ∀ n : ℕ, 0 < n → (τ g).eval (n : K₀) ≠ 0)
    (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (f : Frac K) (e : WeakNormEvXG K₀ K)
    (h : e.check ops η f = true) : IsWeaklyNormalized (pm φ η) (rm φ f.1) := by
  unfold WeakNormEvXG.check at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hpre, h8⟩, h9⟩ := h
  let e' : WeakNormEvX K := ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, 0, e.A, e.B⟩
  have hc := WeakNormEvX.check_map_core φ hD η f e' hpre
  refine weakNormCheck_sound_of _ _ _ hc fun n hn => ?_
  have e8 := congrArg (pm φ) (of_decide_eq_true h8)
  have hm : pm φ (CompPoly.CPolynomial.mapRingHom ρ e.r₀) = (τ e.r₀).map (φ.comp ρ) := by
    rw [pm, CompPoly.CPolynomial.toPoly_mapRingHom, Polynomial.map_map]
  rw [pm_add, pm_mul, pm_mul, pm_dz φ hD, hlift, hm] at e8
  obtain ⟨-, hr⟩ := hpos _ h9
  -- `NoPosIntRootEvK.sound`'s argument (stated there for `k : Type`; `L` may be `Type u` here)
  intro h0
  change (pm φ e.rs.qa).eval (n : L) = 0 at h0
  have hD' : (Differential.mapCoeffs (pm φ e.rs.qa)).eval (n : L) = 0 := by
    have := Differential.deriv_aeval_eq (A := L) (R := L) (n : L) (pm φ e.rs.qa)
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_eq_eval_map, Polynomial.map_id, h0,
      map_zero, Derivation.map_natCast, mul_zero, add_zero] at this
    exact this.symm
  have h1 : ((τ e.r₀).map (φ.comp ρ)).eval (n : L) = 0 := by
    rw [e8, eval_add, eval_mul, eval_mul, h0, hD', mul_zero, mul_zero, add_zero]
  rw [eval_map, eval₂_at_natCast] at h1
  exact hr n hn ((φ.comp ρ).injective (by rw [h1, map_zero]))

end CheckMap

section Levels

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

/-- **Weak normalization is total at `K₀(x)`** (`weakNorm_total_base` over `K₀`; `Dx = 1`, every
constant of `K₀` read by lawful `ops0`). -/
theorem weakNorm_totalK_base (ops0 : ExpOps K₀ K₀)
    (hl : letI : Differential K₀ := ⟨0⟩; WN.OpsLawful ops0 (RingHom.id K₀)) (f : Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    (weakNormWitGK ops0 (CPolynomial.C 1) (splitWit (CPolynomial.C 1)) f).2.check ops0
      (CPolynomial.C 1)
      (f - ofP (Poly.polyDM (CPolynomial.C 1) (weakNormWitGK ops0 (CPolynomial.C 1)
        (splitWit (CPolynomial.C 1)) f).1) / ofP (weakNormWitGK ops0 (CPolynomial.C 1)
        (splitWit (CPolynomial.C 1)) f).1) = true := by
  letI : Differential K₀ := ⟨0⟩
  have hnc : ModelNoNewConstants (Polynomial.C ((RingHom.id K₀) (1 : K₀))) :=
    modelNoNewConstants_of_primitive (1 : K₀) (fun _ h => one_ne_zero (h.symm.trans rfl))
  exact WN.weakNorm_total_genK _ _ (RingHom.id K₀) ops0 hl
    (fun d hd => splitWit_check (RingHom.id K₀) (fun _ => rfl) 1 hnc d hd) f

/-- **Weak normalization is total at a log level over `K₀`** (`weakNorm_total_log`). -/
theorem weakNorm_totalK_log {n : ℕ} (T' : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (hreg : IsRegularTowerK (T'.snoc (.log u hu))) (ops : ExpOps K₀ (LvlK K₀ n))
    (hl : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; WN.OpsLawful ops (LvlK.cst n))
    (f : LvlK K₀ (n + 1)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    (weakNormWitGK ops (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
      (ofLK f)).2.check ops (CPolynomial.C (T'.D u / u))
      (ofLK f - ofP (Poly.polyDM (CPolynomial.C (T'.D u / u)) (weakNormWitGK ops
        (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u))) (ofLK f)).1) /
        ofP (weakNormWitGK ops (CPolynomial.C (T'.D u / u))
          (splitWit (CPolynomial.C (T'.D u / u))) (ofLK f)).1) = true := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hnc := K1.hnc_of_regularK T' (.log u hu) hreg (CPolynomial.C (T'.D u / u)) (fun _ => rfl)
  rw [CompPoly.CPolynomial.C_toPoly] at hnc
  exact WN.weakNorm_total_genK _ _ (LvlK.cst n) ops hl
    (fun d hd => splitWit_check (RingHom.id (LvlK K₀ n)) (fun _ => rfl) (T'.D u / u) hnc d hd)
    (ofLK f)

/-- **Weak normalization is total at an exp level over `K₀`** (`weakNorm_total_exp`). -/
theorem weakNorm_totalK_exp {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (ops : ExpOps K₀ (LvlK K₀ n))
    (hl : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; WN.OpsLawful ops (LvlK.cst n))
    (f : LvlK K₀ (n + 1)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    (weakNormWitK ops (T'.D b0) (ofLK f)).2.check ops
      (CPolynomial.C (T'.D b0) * CPolynomial.X)
      (ofLK f - ofP (Poly.polyDM (CPolynomial.C (T'.D b0) * CPolynomial.X)
        (weakNormWitK ops (T'.D b0) (ofLK f)).1) / ofP (weakNormWitK ops (T'.D b0) (ofLK f)).1) =
        true := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hη := K1.not_radical_of_regular_expK T' b0 hreg
  exact WN.weakNorm_total_genK _ _ (LvlK.cst n) ops hl
    (fun d hd => WN.splitWitExp_check (T'.D b0) hη d hd) (ofLK f)

variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)

/-- **Weak normalization at `K₀(x)`, in the model `C(x)`.** -/
theorem wn_model_baseK (ops0 : ExpOps K₀ K₀)
    (hl : letI : Differential K₀ := ⟨0⟩; WN.OpsLawful ops0 (RingHom.id K₀)) (f : Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    letI : Differential C := ⟨0⟩
    IsWeaklyNormalized (Polynomial.C 1) (psiF κ (f - ofP (Poly.polyDM (CPolynomial.C 1)
      (weakNormWitGK ops0 (CPolynomial.C 1) (splitWit (CPolynomial.C 1)) f).1) /
      ofP (weakNormWitGK ops0 (CPolynomial.C 1) (splitWit (CPolynomial.C 1)) f).1)) := by
  letI : Differential K₀ := ⟨0⟩
  letI : Differential C := ⟨0⟩
  have hc := weakNorm_totalK_base ops0 hl f
  have hM := WeakNormEvXG.check_weaklyNormalized (RingHom.id K₀) ops0 hl.lift
    (fun g hg => (hl.posInt g).mp hg) κ (fun _ => (map_zero κ).trans rfl) _ _ _ hc
  rw [pm_C, map_one] at hM
  exact hM

/-- **Weak normalization at a log level over `K₀`, in the model** (`wn_model_log`). -/
theorem wn_model_logK {n : ℕ} (T' : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (hreg : IsRegularTowerK (T'.snoc (.log u hu))) (ops : ExpOps K₀ (LvlK K₀ n))
    (hl : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; WN.OpsLawful ops (LvlK.cst n))
    (f : LvlK K₀ (n + 1)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D u / u)))
      (psiF (embK C κ n) (ofLK f - ofP (Poly.polyDM (CPolynomial.C (T'.D u / u))
        (weakNormWitGK ops (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
          (ofLK f)).1) / ofP (weakNormWitGK ops (CPolynomial.C (T'.D u / u))
            (splitWit (CPolynomial.C (T'.D u / u))) (ofLK f)).1)) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hc := weakNorm_totalK_log T' u hu hreg ops hl f
  have hM := WeakNormEvXG.check_weaklyNormalized (LvlK.cst n) ops hl.lift
    (fun g hg => (hl.posInt g).mp hg) (embK C κ n) (fun x => embK_D C κ T' x) _ _ _ hc
  simpa [pm_C, psiF_apply] using hM

/-- **Weak normalization at an exp level over `K₀`, in the model** (`wn_model_param`). -/
theorem wn_model_paramK {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (ops : ExpOps K₀ (LvlK K₀ n))
    (hl : letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; WN.OpsLawful ops (LvlK.cst n))
    (f : LvlK K₀ (n + 1)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    letI : Differential (MO C n) := ⟨MDK C κ T'⟩
    IsWeaklyNormalized (Polynomial.C (embK C κ n (T'.D b0)) * X)
      (psiF (embK C κ n) (ofLK f - ofP (Poly.polyDM (CPolynomial.C (T'.D b0) * CPolynomial.X)
        (weakNormWitK ops (T'.D b0) (ofLK f)).1) / ofP (weakNormWitK ops (T'.D b0) (ofLK f)).1)) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T'⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have hc := weakNorm_totalK_exp T' b0 hreg ops hl f
  have hM := WeakNormEvXG.check_weaklyNormalized (LvlK.cst n) ops hl.lift
    (fun g hg => (hl.posInt g).mp hg) (embK C κ n) (fun x => embK_D C κ T' x) _ _ _ hc
  simpa [pm_mul, pm_C, pm_X, psiF_apply] using hM

/-- **`dyn`'s readers at a regular level are lawful** along `LvlK.cst n` (`opsLawful_span` with the
constants from regularity). -/
theorem opsLawful_span_lvl [ConstSpan K₀] {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    WN.OpsLawful (ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (LvlK.cst n) := by
  letI : Differential (LvlK K₀ n) := ⟨T.D⟩
  exact opsLawful_span (LvlK.cst n) (lvlToConst_lawful n) fun x hx => hreg x hx

/-- **`dyn`'s base readers are lawful** (`K₀` with the zero derivation, `selfConst`). -/
theorem opsLawful_span_base [ConstSpan K₀] :
    letI : Differential K₀ := ⟨0⟩
    letI : ToConst K₀ K₀ := selfConst K₀
    WN.OpsLawful (ExpOps.span K₀ K₀ (RingHom.id K₀)) (RingHom.id K₀) := by
  letI : Differential K₀ := ⟨0⟩
  letI : ToConst K₀ K₀ := selfConst K₀
  exact opsLawful_span (RingHom.id K₀) selfConst_lawful fun x _ => ⟨x, rfl⟩

end Levels

end Risch.S2b
