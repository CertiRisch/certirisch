import Risch.S2b.Run
import Risch.S2b.Total
import Risch.Const.RunNoK
import Risch.Exp.Spec.ExpPoly
import Risch.Exp.Spec.BaseChange
import Risch.Const.StatementsK

/-!
# ADR 0051 (S2b), stage S2b-F: soundness over `K₀`, every tower (B-S2)

ADR 0039's model argument (`runXK_no_model`) with the exp case: at an exp level the run's `no` is
sound in the model `MO C (n + 1)` (`exp_step_no` over `K₀`), from the stage's `no` obligation and
the coefficient RDE's `no` obligation on the model realization one level down (Bronstein
Thm 5.1.2 / §6.1, through `expPoly_no`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp Polynomial
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section Model

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)

theorem MDK_exp_t {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n) :
    MDK C κ (T.snoc (.exp b)) (RatFunc.X : RatFunc (MO C n)) =
      RatFunc.C (MDK C κ T (embK C κ n b)) * RatFunc.X := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  change monomialDerivation _ RatFunc.X = _
  rw [monomialDerivation_X, embK_D]
  rfl

/-- **`Db` is not a logarithmic-derivative radical in the model** at a regular exp step
(`not_isLogDerivRadical_emb` over `K₀`). -/
theorem not_isLogDerivRadical_embK [IsAlgClosed C] {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n)
    (hreg : IsRegularTowerK (T.snoc (.exp b))) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    ¬ IsLogDerivRadical (embK C κ n (T.D b)) := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  rintro ⟨N, v, hN, hv, h⟩
  obtain ⟨M, w, hM, hw, hMw⟩ : ∃ (M : ℕ) (w : MO C n), 0 < M ∧ w ≠ 0 ∧
      (M : MO C n) * embK C κ n (T.D b) = MDK C κ T w / w := by
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · refine ⟨N.natAbs, v⁻¹, by omega, inv_ne_zero hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : MO C n) = -(N : MO C n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = -N := by omega
        rw [← Int.cast_natCast, e, Int.cast_neg]
      have h2 := Risch.Exp.OracleSpec.logDeriv_inv' v
      simp only [Differential.logDeriv] at h2 h
      rw [h1, neg_mul, h]; exact h2.symm
    · refine ⟨N.natAbs, v, by omega, hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : MO C n) = (N : MO C n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = N := by omega
        rw [← Int.cast_natCast, e]
      rw [h1]; exact h
  let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
  let Xm : MO C (n + 1) := (RatFunc.X : RatFunc (MO C n))
  let Cw : MO C (n + 1) := (RatFunc.C w⁻¹ : RatFunc (MO C n))
  have hX : Xm ≠ 0 := RatFunc.X_ne_zero
  have hCw : Cw ≠ 0 := (_root_.map_ne_zero (RatFunc.C (K := MO C n))).mpr (inv_ne_zero hw)
  have hW0 : Differential.logDeriv (Xm ^ M * Cw) = 0 := by
    have hm := Differential.logDeriv_mul (Xm ^ M) Cw (pow_ne_zero M hX) hCw
    have hp := Differential.logDeriv_pow M Xm
    rw [hm, hp]
    have e1 : Differential.logDeriv Xm = (RatFunc.C (embK C κ n (T.D b)) : RatFunc (MO C n)) := by
      show MDK C κ (T.snoc (.exp b)) Xm / Xm = _
      rw [show MDK C κ (T.snoc (.exp b)) Xm =
          (RatFunc.C (MDK C κ T (embK C κ n b)) : RatFunc (MO C n)) * (RatFunc.X : RatFunc (MO C n))
          from MDK_exp_t C κ T b, ← embK_D]
      exact mul_div_cancel_right₀ (M₀ := MO C (n + 1)) _ hX
    have e2 : Differential.logDeriv Cw =
        (RatFunc.C (MDK C κ T w⁻¹ / w⁻¹) : RatFunc (MO C n)) := by
      show MDK C κ (T.snoc (.exp b)) Cw / Cw = _
      rw [show MDK C κ (T.snoc (.exp b)) Cw = (RatFunc.C (MDK C κ T w⁻¹) : RatFunc (MO C n))
        from MDK_up C κ T _ _]
      exact (map_div₀ (RatFunc.C (K := MO C n)) _ _).symm
    have e3 : MDK C κ T w⁻¹ / w⁻¹ = -(MDK C κ T w / w) := by
      have := Risch.Exp.OracleSpec.logDeriv_inv' (F := MO C n) w
      simp only [Differential.logDeriv] at this
      exact this
    rw [e1, e2, e3, ← hMw]
    show (M : RatFunc (MO C n)) * _ + _ = 0
    rw [map_neg, map_mul, map_natCast]
    ring
  have hDW : MDK C κ (T.snoc (.exp b)) (Xm ^ M * Cw) = 0 :=
    (Differential.logDeriv_eq_zero _).mp hW0
  obtain ⟨γ, hγ⟩ := MOK_constants C κ (T.snoc (.exp b)) hreg _ hDW
  have hγ' : (algebraMap C (MO C (n + 1)) γ : RatFunc (MO C n)) =
      RatFunc.C (algebraMap C (MO C n) γ) := rfl
  have hq' : (RatFunc.X ^ M : RatFunc (MO C n)) = RatFunc.C (algebraMap C (MO C n) γ * w) := by
    have : (RatFunc.X ^ M * RatFunc.C w⁻¹ : RatFunc (MO C n)) * RatFunc.C w =
        RatFunc.C (algebraMap C (MO C n) γ * w) := by
      rw [map_mul, ← hγ', hγ]
      rfl
    rw [← this, mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, mul_one]
  rw [← RatFunc.algebraMap_X, ← map_pow, ← RatFunc.algebraMap_C] at hq'
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ hq')
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at h4
  omega

/-- **The run's check of an exp stage preserves elementarity** (`exp_hasElem_iff` over `K₀`): if an
exp stage's `ok` passes `checkOkEK` with Laurent remainder `(s, a)`, then in the model `f` is
elementary iff `Σ_{i ∈ {0} ∪ s} aᵢ tⁱ` is, in the monomial extension `MO C n(t)`, `Dt = η·t`. -/
theorem checkOkEK_elem [IsAlgClosed C] {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n)
    (hreg : IsRegularTowerK (T.snoc (.exp b))) (f : LvlK K₀ (n + 1)) {v₀ : Frac (LvlK K₀ n)}
    {logs : List (K₀ × Frac (LvlK K₀ n))} {roots : List (RootSumC K₀ (Frac (LvlK K₀ n)))}
    {s : Finset ℤ} {a : ℤ → LvlK K₀ n}
    (h : (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      checkOkEK (LvlK.cst n) (T.D b) f v₀ logs roots) = some (s, a)) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
    (HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) ↔
      HasElementaryIntegralAnyConstants
        (MonomialExt (MO C n) (Polynomial.C (embK C κ n (T.D b)) * X))
        (∑ i ∈ insert 0 s, algebraMap (MO C n)
          (MonomialExt (MO C n) (Polynomial.C (embK C κ n (T.D b)) * X)) (embK C κ n (a i)) *
            MonomialExt.t ^ i)) := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (Frac (LvlK K₀ n)) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
  have : CharZero (MO C (n + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (n + 1))).injective
  obtain ⟨hroots, he, -⟩ := checkOkEK_eq (LvlK.cst n) (T.D b) f v₀ logs roots h
  let ψ : Frac (LvlK K₀ n) →+* MO C (n + 1) := embK C κ (n + 1)
  have hψ : ∀ x : Frac (LvlK K₀ n), ψ (x′) = (ψ x)′ := fun x => embK_D C κ (T.snoc (.exp b)) x
  have hcomp : ∀ c, ψ ((Frac.C.comp (LvlK.cst n)) c) = algebraMap C (MO C (n + 1)) (κ c) :=
    fun c => embK_cst C κ (n + 1) c
  have hconst : ∀ c : C, (algebraMap C (MO C (n + 1)) c)′ = 0 := fun c =>
    MDK_algC C κ (T.snoc (.exp b)) c
  -- the Laurent part in the model, and as an element of the monomial extension
  set η : (MO C n)[X] := Polynomial.C (embK C κ n (T.D b)) * X with hη
  have hDeq : ∀ x : MO C (n + 1), MDK C κ (T.snoc (.exp b)) x =
      monomialDerivation (algebraMap (MO C n)[X] (RatFunc (MO C n)) η) x := fun x => by
    change monomialDerivation (RatFunc.C (embK C κ n (T.D b)) * RatFunc.X) x = _
    rw [hη, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  let e : MO C (n + 1) ≃+* MonomialExt (MO C n) η := RingEquiv.refl (RatFunc (MO C n))
  have hev : ∀ x, e (x′) = (e x)′ := hDeq
  have hcongr := hasElementaryIntegralAnyConstants_congr e hev (constantsAlgClosed_MOK C κ hreg)
  set P : Frac (LvlK K₀ n) := ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i with hP
  have hPe : e (ψ P) = ∑ i ∈ insert 0 s,
      algebraMap (MO C n) (MonomialExt (MO C n) η) (embK C κ n (a i)) * MonomialExt.t ^ i := by
    simp only [hP, map_sum, map_mul, map_zpow₀]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ψ (Frac.C (a i)) = RatFunc.C (embK C κ n (a i)) from embK_up C κ n (a i),
      show ψ Frac.X = RatFunc.X from embK_t C κ n]
    rfl
  rw [← hPe, ← hcongr]
  have hrem : P = (show Frac (LvlK K₀ n) from f) - v₀′ -
      (logs.map fun cu => Frac.C (LvlK.cst n cu.1) * (cu.2′ / cu.2)).sum -
      (roots.map (contribK (Frac.C.comp (LvlK.cst n)))).sum := by
    rw [he]; ring
  rw [hrem]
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

end Model


section NoCases

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **Where an exp level's `no` comes from** (`stepExpR_no_cases` over `K₀`): the stage's `no`, or a
checked `ok` with `down`'s `no` on `a₀` or some coefficient RDE's `no`. -/
theorem stepExpK_no_cases (ι : K₀ →+* K) (stage : ExpResC K₀ K) (η₀ : K) (f : Frac K)
    (rde : K → K → RdeAnsK K) (down : K → RunResC K₀ K)
    (h : stepExpK ι stage η₀ f rde down = .no) :
    stage = .no ∨ ∃ v₀ logs roots s a, stage = .ok v₀ logs roots ∧
      checkOkEK ι η₀ f v₀ logs roots = some (s, a) ∧
      (down (a 0) = .no ∨ ∃ i ∈ s, rde ((i : K) * η₀) (a i) = .no) := by
  unfold stepExpK at h
  cases stage with
  | no => exact Or.inl rfl
  | err => cases h
  | ok v₀ logs roots =>
    right
    simp only at h
    cases hc : checkOkEK ι η₀ f v₀ logs roots with
    | none => rw [hc] at h; cases h
    | some sa =>
      obtain ⟨s, a⟩ := sa
      refine ⟨v₀, logs, roots, s, a, rfl, hc, ?_⟩
      rw [hc] at h
      simp only at h
      cases hd : down (a 0) with
      | no => exact Or.inl rfl
      | internalError => rw [hd] at h; split_ifs at h
      | notYetImplemented => rw [hd] at h; split_ifs at h
      | int v' logs' roots' =>
        rw [hd] at h
        right
        split_ifs at h with hb hn
        all_goals first
          | (simp at h; done)
          | (obtain ⟨r, hr, hrv⟩ := List.any_eq_true.mp hn
             obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
             refine ⟨i, (Finset.mem_sort _).mp hi, ?_⟩
             revert hrv
             cases rde ((i : K) * η₀) (a i) <;> simp)

end NoCases

section RunNo

attribute [local instance] dumToRat

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **An exp level's `no` is sound in the model** (`exp_step_no` over `K₀`), from the model forms
of the stage's and the coefficient RDE's `no` obligations and `down`'s one level down. -/
theorem stepExpK_no_model {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C)
    {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n) (hreg : IsRegularTowerK (T.snoc (.exp b)))
    (stage : ExpResC K₀ (LvlK K₀ n)) (rde : LvlK K₀ n → LvlK K₀ n → RdeAnsK (LvlK K₀ n))
    (down : LvlK K₀ n → RunResC K₀ (LvlK K₀ n)) (f : LvlK K₀ (n + 1))
    (hstage : stage = .no →
      letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f))
    (hrde : ∀ (i : ℤ) (g : LvlK K₀ n), i ≠ 0 → rde ((i : LvlK K₀ n) * T.D b) g = .no →
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ ∃ y : MO C n, y′ + embK C κ n ((i : LvlK K₀ n) * T.D b) * y = embK C κ n g)
    (hdown : ∀ g, down g = .no →
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (embK C κ n g))
    (h : (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      stepExpK (LvlK.cst n) stage (T.D b) f rde down) = .no) :
    letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
    ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) := by
  classical
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  rcases stepExpK_no_cases _ _ _ _ _ _ h with hs | ⟨v₀, logs, roots, s, a, hs, hck, hcase⟩
  · exact hstage hs
  have h0 := (checkOkEK_eq (LvlK.cst n) (T.D b) f v₀ logs roots hck).2.2
  rw [checkOkEK_elem C κ T b hreg f hck]
  have hη := not_isLogDerivRadical_embK C κ T b hreg
  have hCF := constantsAlgClosed_MOK C κ hreg.of_snoc
  have hb : embK C κ n (T.D b) = (embK C κ n b)′ := embK_D C κ T b
  have hno : ∀ i ∈ s, (¬ ∃ v : MO C n, v′ + (i : MO C n) * embK C κ n (T.D b) * v =
      embK C κ n (a i)) →
      ¬ HasElementaryIntegralAnyConstants
        (MonomialExt (MO C n) (Polynomial.C (embK C κ n (T.D b)) * X))
        (∑ i ∈ insert 0 s, algebraMap (MO C n)
          (MonomialExt (MO C n) (Polynomial.C (embK C κ n (T.D b)) * X)) (embK C κ n (a i)) *
            MonomialExt.t ^ i) := fun i hi hn =>
    expPoly_no _ hη hCF s (fun i => embK C κ n (a i)) i hi (ne_of_mem_of_not_mem hi h0) hn
  rcases hcase with hd | ⟨i, hi, hr⟩
  · by_cases hall : ∀ i ∈ s, ∃ v : MO C n, v′ + (i : MO C n) * embK C κ n (T.D b) * v =
        embK C κ n (a i)
    · choose v hv using hall
      let v' : ℤ → MO C n := fun i => if h : i ∈ s then v i h else 0
      have hv' : ∀ i ∈ s, (v' i)′ + (i : MO C n) * embK C κ n (T.D b) * v' i = embK C κ n (a i) :=
        fun i hi => by
          have e : v' i = v i hi := by simp [v', hi]
          rw [e]; exact hv i hi
      rw [expPoly_a0_of_eq_deriv _ hη hCF (embK C κ n b) hb s _ v' h0 hv']
      exact hdown (a 0) hd
    · push Not at hall
      obtain ⟨i, hi, hn⟩ := hall
      exact hno i hi (by push Not; exact hn)
  · apply hno i hi
    rintro ⟨v, hv⟩
    apply hrde i (a i) (ne_of_mem_of_not_mem hi h0) hr
    refine ⟨v, ?_⟩
    rw [map_mul, map_intCast]
    exact hv

/-- **The run's `no` is sound in every model** (`runXK_no_model` on every regular tower, with the
exp case), from the model forms of the components' `no` obligations. -/
theorem runXE_no_model (P : RunParamsE K₀)
    (hstage : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f))
    (hLI : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), IsRegularTowerK T →
      P.LI T lc w = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C κ n lc = b′ + c * embK C κ n w)
    (hstageE : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
      IsRegularTowerK (T.snoc (.exp b)) →
      P.stageE T b f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f))
    (hrdeE : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
      IsRegularTowerK (T.snoc (.exp b)) →
      P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .no →
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ ∃ y : MO C n, y′ + embK C κ n ((i : LvlK K₀ n) * T.D b) * y = embK C κ n g) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → ∀ (f : LvlK K₀ n),
      runXE P T f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (embK C κ n f)
  | 0, .base, _, f, h, C, _, _, _, κ => by
    exfalso
    change baseRunK P.stage0 f = .no at h
    unfold baseRunK at h
    split at h
    · split at h <;> exact nomatch h
    · exact nomatch h
    · exact nomatch h
  | n + 1, .snoc T (.log u hu), hreg, f, h, C, _, _, _, κ => by
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    have : CharZero (MO C n) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
    have hregT : IsRegularTowerK T := hreg.of_snoc
    change stepRunK (LvlK.cst n) (P.stage T u f) (T.D u / u) f
      (fun lc => P.LI T lc (T.D u / u)) (runXE P T) = .no at h
    cases hs : P.stage T u f with
    | no => exact hstage T u hu f hreg hs C κ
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
          (fun lc hlc => hLI T lc (T.D u / u) hregT hlc C κ) (p.natDegree + 1) p 0
        cases hip : ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0 with
        | no => rw [hok]; exact hspec.1 hip
        | err => rw [hip] at h; exact nomatch h
        | done a₀ acc =>
          rw [hip] at h
          simp only at h
          cases hd : runXE P T a₀ with
          | no =>
            rw [hok]
            intro hint
            have h2 := (hspec.2 a₀ acc hip).mp hint
            exact runXE_no_model P hstage hLI hstageE hrdeE T hregT a₀ hd C κ
              ((down_iffK C κ hreg (embK C κ n a₀)).mp h2)
          | int v' logs' roots' => rw [hd] at h; exact nomatch h
          | internalError => rw [hd] at h; exact nomatch h
          | notYetImplemented => rw [hd] at h; exact nomatch h
  | n + 1, .snoc T (.exp b), hreg, f, h, C, _, _, _, κ => by
    have hregT : IsRegularTowerK T := hreg.of_snoc
    exact stepExpK_no_model κ T b hreg (P.stageE T b f) (P.rdeE T b) (runXE P T) f
      (fun hs => hstageE T b f hreg hs C κ)
      (fun i g hi hr => hrdeE T b i g hi hreg hr C κ)
      (fun g hd => runXE_no_model P hstage hLI hstageE hrdeE T hregT g hd C κ) h

/-- **B-S2. Soundness over `K₀`, every tower:** every answer of `rischK₀E` holds in every
realization over `K₀` (S10a extended: the exp level's `no` by Liouville at an exp level, Bronstein
Thm 5.1.2 / §6.1, from `stageE_no` and `rdeE_no` on the model realization). -/
theorem rischK₀E_sound (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.SoundE.{u} check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : TowerK K₀ n)
    (f : LvlK K₀ n) (ρ : RealizationK T C L) : (rischK₀E P check T f).Holds ρ := by
  -- the model realization of a regular tower
  let mR : ∀ {m} (T : TowerK K₀ m), IsRegularTowerK T → ∀ (C : Type u) [Field C] [IsAlgClosed C]
      [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C m) := ⟨MDK C κ T⟩
      RealizationK T C (MO C m) := fun {m} T hreg C _ _ _ κ =>
    letI : Differential (MO C m) := ⟨MDK C κ T⟩
    { ρ := embK C κ m, κ := κ, cst := embK_cst C κ m, deriv := embK_D C κ T,
      const := MDK_algC C κ T, constants := fun y hy => MOK_constants C κ T hreg y hy,
      gen := embK_gen C κ m }
  have hstage : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) := by
    intro n T u hu f hreg hs C _ _ _ κ
    let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
    exact hP.stage_no T u hu f hreg hs C (MO C (n + 1)) (mR _ hreg C κ)
  have hLI : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), IsRegularTowerK T →
      P.LI T lc w = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C κ n lc = b′ + c * embK C κ n w := by
    intro n T lc w hreg hl C _ _ _ κ
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    exact hP.LI_no T lc w hreg hl C (MO C n) (mR _ hreg C κ)
  have hstageE : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)),
      IsRegularTowerK (T.snoc (.exp b)) →
      P.stageE T b f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) := by
    intro n T b f hreg hs C _ _ _ κ
    let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
    exact hP.stageE_no T b f hreg hs C (MO C (n + 1)) (mR _ hreg C κ)
  have hrdeE : ∀ {n} (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ) (g : LvlK K₀ n), i ≠ 0 →
      IsRegularTowerK (T.snoc (.exp b)) →
      P.rdeE T b ((i : LvlK K₀ n) * T.D b) g = .no →
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ ∃ y : MO C n, y′ + embK C κ n ((i : LvlK K₀ n) * T.D b) * y = embK C κ n g := by
    intro n T b i g hi hreg hr C _ _ _ κ
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    exact hP.rdeE_no T b i g hi hreg hr C (MO C n) (mR _ hreg.of_snoc C κ)
  unfold rischK₀E
  beta_reduce
  cases hc : check T with
  | relation w => exact hP.check_relation T w hc
  | failed => trivial
  | regular =>
    have hreg := hP.check_regular T hc
    simp only
    cases hr : runXE P T f with
    | int v logs roots =>
      simp only
      split
      · next hk => exact integralK_holds ⟨v, logs, roots⟩ hk ρ
      · trivial
    | no =>
      exact transfer_negativeK hreg ρ f
        (runXE_no_model P hstage hLI hstageE hrdeE T hreg f hr C ρ.κ)
    | internalError => trivial
    | notYetImplemented => trivial

end RunNo

end Risch.S2b
