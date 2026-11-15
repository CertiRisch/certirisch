import Risch.NonVac.Meaning
import Risch.NonVac.Algebraic
import Risch.Build.EndToEnd
import Risch.Tower.Realization

/-!
# ADR 0030, M3: the model of a checked state (L2)

**The named construction** (ADR 0030 §3, review L-2), for a state `s` with a regular tower:

* `modelBase`: ADR 0005's model `MO C n` of the tower, with the derivation `MD` (constants `C`,
  `MO_constants`);
* `rootD s`: the lcm `D` of the root indices;
* `radPoly`: `∏ⱼ (X^D − ρⱼ)` over the base, `ρⱼ = emb (T.rad j)`;
* `modelField`: its splitting field, with Mathlib's derivation **passed locally** (`fieldDiff`,
  a `def`, never an instance; decision 3);
* `zroot j`: a root of `X^D − ρⱼ`;
* `modelS`: the exp/log structure of the families `(ρθⱼ/D, zⱼ)` (`ofFamilies`; independence from
  the tower's regularity, `zcomb_theta_hw`).

**L2 (`exists_agrees`)** follows: the structure agrees with the state (root `i` is
`E(Σkᵢθ/Nᵢ)`, in the span since `Nᵢ ∣ D`), `X′ = 1`, and the constants are `C`
(`MO_constants`, then `constants_of_algebraic` for the splitting field).
-/

namespace Risch.NonVac

open Risch Risch.Build Polynomial
open scoped Differential

universe u

/-! ## The lcm of the root indices -/

/-- `D`: the lcm of the root indices. -/
def rootD (s : MSt) : ℕ := s.roots.foldl (fun a r => Nat.lcm a r.1) 1

theorem foldl_lcm_spec : ∀ (l : List (ℕ × List ℤ)) (a : ℕ),
    a ∣ l.foldl (fun a r => Nat.lcm a r.1) a ∧ ∀ r ∈ l, r.1 ∣ l.foldl (fun a r => Nat.lcm a r.1) a
  | [], a => ⟨dvd_rfl, by simp⟩
  | r :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_lcm_spec l (Nat.lcm a r.1)
    refine ⟨(Nat.dvd_lcm_left a r.1).trans h1, ?_⟩
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (Nat.dvd_lcm_right a r'.1).trans h1
    · exact h2 r' hr'

theorem foldl_lcm_pos : ∀ (l : List (ℕ × List ℤ)) (a : ℕ), 0 < a → (∀ r ∈ l, 0 < r.1) →
    0 < l.foldl (fun a r => Nat.lcm a r.1) a
  | [], a, ha, _ => ha
  | r :: l, a, ha, hl => foldl_lcm_pos l _ (Nat.lcm_pos ha (hl r (by simp)))
      (fun r' hr' => hl r' (by simp [hr']))

theorem dvd_rootD {s : MSt} {r : ℕ × List ℤ} (hr : r ∈ s.roots) : r.1 ∣ rootD s :=
  (foldl_lcm_spec s.roots 1).2 r hr

theorem rootD_pos {sub : List Expr} {s : MSt} (hwf : WF sub s) : 0 < rootD s := by
  refine foldl_lcm_pos s.roots 1 one_pos fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have := (hwf.rel i (by rw [hwf.relsLen, ← hwf.rootsLen]; exact hi) hi).2.1
  omega

/-! ## The named model -/

section TheModel

variable (C : Type u) [Field C] [CharZero C] (s : MSt)

/-- `MO C n` has characteristic `0` (it contains `C`). Local: a `def`, not an instance. -/
theorem charZeroMO : CharZero (MO C s.n) :=
  charZero_of_injective_algebraMap (algebraMap C (MO C s.n)).injective

/-- The base's derivation: ADR 0005's `MD` (a `def`, passed locally). -/
@[instance_reducible]
noncomputable def baseDiff : Differential (MO C s.n) := ⟨MD C s.T⟩

/-- `∏ⱼ (X^D − ρⱼ)` over the base. -/
noncomputable def radPoly : (MO C s.n)[X] :=
  ∏ j : Fin s.n, (X ^ rootD s - Polynomial.C (emb C s.n (s.T.rad j)))

/-- **The model field**: the splitting field of `radPoly` over the tower's model. -/
abbrev modelField : Type u := SplittingField (radPoly C s)

/-- The model field's derivation: Mathlib's unique extension of `MD` (a `def`, passed locally;
ADR 0030 decision 3). -/
@[instance_reducible]
noncomputable def fieldDiff : Differential (modelField C s) :=
  letI := baseDiff C s
  letI := charZeroMO C s
  Differential.differentialFiniteDimensional (MO C s.n) (modelField C s)

theorem fieldDiffAlg :
    letI := baseDiff C s
    letI := fieldDiff C s
    DifferentialAlgebra (MO C s.n) (modelField C s) :=
  letI := baseDiff C s
  letI := charZeroMO C s
  Differential.differentialAlgebraFiniteDimensional

/-- The base in the field. -/
noncomputable abbrev ιM : MO C s.n →+* modelField C s := algebraMap (MO C s.n) (modelField C s)

open Classical in
/-- A root of `X^D − ρⱼ` (`0` if there is none, which does not happen: `zroot_spec`). -/
noncomputable def zroot (j : Fin s.n) : modelField C s :=
  if h : ∃ z : modelField C s, z ^ rootD s = ιM C s (emb C s.n (s.T.rad j)) then h.choose else 0

theorem radPoly_ne_zero (hD : 0 < rootD s) : radPoly C s ≠ 0 := by
  rw [radPoly, Finset.prod_ne_zero_iff]
  intro j _
  exact X_pow_sub_C_ne_zero hD _

theorem zroot_spec (hD : 0 < rootD s) (j : Fin s.n) :
    zroot C s j ^ rootD s = ιM C s (emb C s.n (s.T.rad j)) := by
  have hex : ∃ z : modelField C s, z ^ rootD s = ιM C s (emb C s.n (s.T.rad j)) := by
    have hsp := SplittingField.splits (radPoly C s)
    have hdvd : (X ^ rootD s - Polynomial.C (emb C s.n (s.T.rad j))).map (ιM C s) ∣
        (radPoly C s).map (ιM C s) :=
      Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hne : (radPoly C s).map (ιM C s) ≠ 0 :=
      Polynomial.map_ne_zero (radPoly_ne_zero C s hD)
    have hfac := hsp.of_dvd hne hdvd
    have hdeg : ((X ^ rootD s - Polynomial.C (emb C s.n (s.T.rad j))).map (ιM C s)).degree ≠ 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.degree_X_pow_sub_C hD]
      exact_mod_cast hD.ne'
    obtain ⟨z, hz⟩ := hfac.exists_eval_eq_zero hdeg
    exact ⟨z, by simpa [sub_eq_zero] using hz⟩
  unfold zroot
  split
  · next h => exact h.choose_spec
  · next h => exact absurd hex h

end TheModel

/-! ## The families and the structure -/

section Families

variable (C : Type u) [Field C] [CharZero C] (s : MSt)

/- The model's derivations and characteristic are instances **in this section only**
(decision 3: passed locally; nothing global). -/
attribute [local instance] charZeroMO baseDiff fieldDiff fieldDiffAlg

/-- `θⱼ/D` in the model field. -/
noncomputable def thetaM (j : Fin s.n) : modelField C s :=
  ιM C s (emb C s.n (s.T.theta j)) / (rootD s : modelField C s)

theorem deriv_ιM_emb (a : Lvl s.n) : (ιM C s (emb C s.n a))′ = ιM C s (emb C s.n (s.T.D a)) := by
  rw [DifferentialAlgebra.deriv_algebraMap, emb_D]; rfl

theorem rootD_cast_ne (hD : 0 < rootD s) : (rootD s : modelField C s) ≠ 0 := by
  exact_mod_cast hD.ne'

theorem ιM_emb_injective : Function.Injective fun a : Lvl s.n => ιM C s (emb C s.n a) :=
  (ιM C s).injective.comp (emb C s.n).injective

theorem zroot_ne (hD : 0 < rootD s) (j : Fin s.n) : zroot C s j ≠ 0 := by
  intro h
  have := zroot_spec C s hD j
  rw [h, zero_pow hD.ne'] at this
  exact (Tower.rad_spec s.T j).1 (ιM_emb_injective C s (by simpa using this.symm))

/-- `zcomb k (θ/D) = ι(emb(Σkθ))/D`. -/
theorem zcomb_thetaM (k : Fin s.n → ℤ) :
    zcomb k (thetaM C s) = ιM C s (emb C s.n (zcomb k s.T.theta)) / (rootD s : modelField C s) := by
  simp only [zcomb, thetaM, map_sum, map_mul, map_intCast, Finset.sum_div, mul_div_assoc]

/-- `zprod k z` with `D·k`: `∏ zⱼ^{D·kⱼ} = ι(emb(∏ρᵏ))`. -/
theorem zprod_zroot (hD : 0 < rootD s) (k : Fin s.n → ℤ) :
    zprod (fun j => (rootD s : ℤ) * k j) (zroot C s) = ιM C s (emb C s.n (zprod k s.T.rad)) := by
  simp only [zprod, map_prod, map_zpow₀]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_mul, zpow_natCast, zroot_spec C s hD j]

theorem zcomb_thetaM_D (hD : 0 < rootD s) (k : Fin s.n → ℤ) :
    zcomb (fun j => (rootD s : ℤ) * k j) (thetaM C s) = ιM C s (emb C s.n (zcomb k s.T.theta)) := by
  have h := rootD_cast_ne C s hD
  simp only [zcomb, thetaM, map_sum, map_mul, map_intCast, Int.cast_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem hD_model (hD : 0 < rootD s) (j : Fin s.n) :
    (zroot C s j)′ = (thetaM C s j)′ * zroot C s j := by
  have hz := zroot_ne C s hD j
  have hDn := rootD_cast_ne C s hD
  have hspec := zroot_spec C s hD j
  -- differentiate zᴰ = ι(emb ρ)
  have d : (zroot C s j ^ rootD s)′ = (ιM C s (emb C s.n (s.T.rad j)))′ := by rw [hspec]
  rw [Derivation.leibniz_pow, deriv_ιM_emb, rad_hD, map_mul, map_mul, ← hspec, nsmul_eq_mul,
    smul_eq_mul] at d
  have dθ : (thetaM C s j)′ = ιM C s (emb C s.n (s.T.D (s.T.theta j))) / (rootD s : modelField C s) := by
    have h2 : ((rootD s : modelField C s) * thetaM C s j)′ = ιM C s (emb C s.n (s.T.D (s.T.theta j))) := by
      rw [show (rootD s : modelField C s) * thetaM C s j = ιM C s (emb C s.n (s.T.theta j)) by
        rw [thetaM]; field_simp, deriv_ιM_emb]
    rw [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero] at h2
    rw [← h2]; field_simp
  rw [dθ]
  have hpow : zroot C s j ^ rootD s = zroot C s j ^ (rootD s - 1) * zroot C s j := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  rw [hpow] at d
  rw [div_mul_eq_mul_div, eq_div_iff hDn]
  apply mul_left_cancel₀ (pow_ne_zero (rootD s - 1) hz)
  linear_combination d

theorem hw_model (hreg : IsRegularTower s.T) (hD : 0 < rootD s) :
    ∀ k : Fin s.n → ℤ, (zcomb k (thetaM C s))′ = 0 → k = 0 := by
  intro k hk
  rw [zcomb_thetaM] at hk
  have h2 : ((rootD s : modelField C s) * (ιM C s (emb C s.n (zcomb k s.T.theta)) /
      (rootD s : modelField C s)))′ = 0 := by
    rw [Derivation.leibniz, Derivation.map_natCast, hk, smul_zero, smul_eq_mul, mul_zero,
      add_zero]
  rw [mul_div_cancel₀ _ (rootD_cast_ne C s hD), deriv_ιM_emb] at h2
  apply zcomb_theta_hw s.T hreg k
  exact ιM_emb_injective C s (by simpa using h2)

/-- **The model's exp/log structure**: `ofFamilies (θⱼ/D) (zⱼ)`. -/
noncomputable def modelS (hreg : IsRegularTower s.T) (hD : 0 < rootD s) : ExpLog (modelField C s) :=
  ofFamilies (thetaM C s) (zroot C s) (zroot_ne C s hD) (hD_model C s hD)
    (zcomb_injective_of (hw_model C s hreg hD))
    (zprod_injective_of (zroot_ne C s hD) (hD_model C s hD) (hw_model C s hreg hD))

/-- `X` in the model. -/
noncomputable def modelX : modelField C s := ιM C s (emb C s.n (Lvl.x s.n))

/-- `φ`: the tower's level into the model. -/
noncomputable def modelφ : Lvl s.n →+* modelField C s := (ιM C s).comp (emb C s.n)

/-- The root values: root `i` is `E((Σ kᵢⱼθⱼ)/Nᵢ)`. -/
noncomputable def modelZ (hreg : IsRegularTower s.T) (hD : 0 < rootD s) : List (modelField C s) :=
  s.roots.map fun r => (modelS C s hreg hD).E
    (modelφ C s (combZ (vecOf r.2 s.n) s.T.theta) / (r.1 : modelField C s))

end Families

/-! ## Agreement and L2 -/

section L2

variable (C : Type u) [Field C] [CharZero C]

attribute [local instance] charZeroMO baseDiff fieldDiff fieldDiffAlg

/-- **The named model agrees with the checked state.** -/
theorem model_agrees {sub : List Expr} {s : MSt} (hwf : WF sub s) (hreg : IsRegularTower s.T)
    (hD : 0 < rootD s) :
    Agrees s (modelS C s hreg hD) (modelX C s) (modelφ C s) (modelZ C s hreg hD) where
  x := rfl
  expA := fun k => by
    have e1 : modelφ C s (combZ k s.T.theta) = zcomb (fun j => (rootD s : ℤ) * k j) (thetaM C s) := by
      rw [zcomb_thetaM_D C s hD, combZ_eq_zcomb]; rfl
    have e2 : modelφ C s (radProd k s.T.rad) = zprod (fun j => (rootD s : ℤ) * k j) (zroot C s) := by
      rw [zprod_zroot C s hD, radProd_eq_zprod]; rfl
    rw [e1, e2]
    exact ⟨ofFamilies_mem_A _, ofFamilies_E _⟩
  logP := fun k => by
    have e1 : modelφ C s (combZ k s.T.theta) = zcomb (fun j => (rootD s : ℤ) * k j) (thetaM C s) := by
      rw [zcomb_thetaM_D C s hD, combZ_eq_zcomb]; rfl
    have e2 : modelφ C s (radProd k s.T.rad) = zprod (fun j => (rootD s : ℤ) * k j) (zroot C s) := by
      rw [zprod_zroot C s hD, radProd_eq_zprod]; rfl
    rw [e1, e2]
    exact ⟨ofFamilies_mem_P _, ofFamilies_Lg _⟩
  len := by simp [modelZ, hwf.rootsLen]
  root := fun i hi => by
    refine ⟨?_, by simp [modelZ, List.getElem?_map, List.getElem?_eq_getElem hi]⟩
    -- the argument is `zcomb ((D/Nᵢ)·kᵢ) (θ/D)`
    obtain ⟨q, hq⟩ := dvd_rootD (List.getElem_mem hi)
    have hN : 0 < (s.roots[i]).1 := by
      have := (hwf.rel i (by rw [hwf.relsLen, ← hwf.rootsLen]; exact hi) hi).2.1; omega
    have hNL : ((s.roots[i]).1 : modelField C s) ≠ 0 := by exact_mod_cast hN.ne'
    have hDn := rootD_cast_ne C s hD
    have e : modelφ C s (combZ (vecOf (s.roots[i]).2 s.n) s.T.theta) / ((s.roots[i]).1 : modelField C s) =
        zcomb (fun j => (q : ℤ) * vecOf (s.roots[i]).2 s.n j) (thetaM C s) := by
      rw [zcomb_thetaM, combZ_eq_zcomb]
      show ιM C s (emb C s.n _) / _ = _
      simp only [zcomb, map_sum, map_mul, map_intCast, Int.cast_mul, Int.cast_natCast,
        map_natCast, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (rootD s : modelField C s) = ((s.roots[i]).1 : modelField C s) * q := by
        exact_mod_cast hq
      have hq0 : (q : modelField C s) ≠ 0 := by
        intro h0; rw [this, h0, mul_zero] at hDn; exact hDn rfl
      rw [this]; field_simp
    rw [e]; exact ofFamilies_mem_A _

theorem model_X_deriv (s : MSt) : (modelX C s)′ = 1 := by
  rw [modelX, deriv_ιM_emb, Tower.D_x, map_one, map_one]

theorem model_const (s : MSt) (c : C) : (algebraMap C (modelField C s) c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply C (MO C s.n) (modelField C s), DifferentialAlgebra.deriv_algebraMap]
  show ιM C s (MD C s.T (algebraMap C (MO C s.n) c)) = 0
  rw [algebraMap_MO, MD_algC, map_zero]

theorem model_constants [IsAlgClosed C] (s : MSt) (hreg : IsRegularTower s.T) (y : modelField C s)
    (hy : y′ = 0) : y ∈ (algebraMap C (modelField C s)).range := by
  have := constants_of_algebraic (algebraMap C (MO C s.n))
    (fun a ha => MO_constants C s.T hreg a ha) y hy
  rwa [← IsScalarTower.algebraMap_eq] at this

end L2

/-- **L2 (the formal model; signed off, ADR 0030 Appendix A).** Over every algebraically closed
`C` of characteristic `0`, a checked state has an agreeing structure with `X′ = 1` and constants
exactly `C`. The structure is the named model (`modelField`, `modelS`). -/
theorem exists_agrees {e : Expr} {c : MCert} {s : MSt} (h : modelCheckE e c = .ok s)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (S : ExpLog L) (X : L)
      (φ : Lvl s.n →+* L) (z : List L), Agrees s S X φ z ∧ X′ = 1 ∧
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) := by
  -- the checked state: well formed, with a regular tower
  unfold modelCheckE at h
  cases hw : mwalk e.subterms c.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s₀ =>
    simp only [hw, bind, Except.bind] at h
    split_ifs at h with hlen hreg
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst s₀
    have hwf : WF e.subterms s :=
      mwalk_induction (WF e.subterms) (fun s p s' hn hv h => h.step hn hv)
        c.visit MSt.init s (WF.init _) hw
    have hT : IsRegularTower s.T := (regularB_iff s.T).mp (by simpa using hreg)
    have hD := rootD_pos hwf
    let _ := charZeroMO C s
    let _ := baseDiff C s
    let _ := fieldDiff C s
    have _ := fieldDiffAlg C s
    exact ⟨modelField C s, inferInstance, fieldDiff C s, inferInstance, modelS C s hT hD,
      modelX C s, modelφ C s, modelZ C s hT hD, model_agrees C hwf hT hD, model_X_deriv C s,
      model_const C s, model_constants C s hT⟩

end Risch.NonVac
