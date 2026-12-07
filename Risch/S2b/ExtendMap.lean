import Risch.TB.Spec2b
import Risch.S2b.RelFree

/-!
# ADR 0051 S2b-C2: extending a realization along the coefficient map (the `ranRel` `integral` half)

* `extend_mapF`: a differential embedding `ρ₀` of a tower `T₀` over `K₀` (constants through
  `κ'' ∘ ιh`) extends, for a field hom `ιh : K₀ → K` and any constant-valued `κ'' : K → L`, to a
  differential embedding `ψ` of `mapF ιh T₀` over `K` with constants `κ''`, `ψ ∘ mapRH ιh = ρ₀`,
  provided `mapF ιh T₀` is regular. Level by level: `exists_baseC` at the base, `extend_stepK` at a
  step with the generator's value `ρ₀ t`, agreement by `Frac.subfield_eq_top`.
* `hasElementaryIntegral_of_certK`: a checked integral certificate is an elementary integral under
  every differential hom with `κ`-constants (`integralK_holds` without a `RealizationK`).
* `constantsAlgClosed_of`: `L`'s constants are an algebraically closed `C`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.FF Risch.TB Risch.M2I
open scoped Differential

universe u

section Extend

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K]
variable {L : Type u} [Field L] [Differential L]

omit [Differential L] in
/-- Two ring homs out of `Frac A` agreeing on the constants and the variable are equal. -/
theorem frac_hom_ext {A : Type} [Field A] [DecidableEq A] (f g : Frac A →+* L)
    (hC : ∀ c, f (Frac.C c) = g (Frac.C c)) (hX : f Frac.X = g Frac.X) : f = g := by
  ext a
  have h := Frac.subfield_eq_top (K := A) (RingHom.eqLocusField f g) hC hX
  have : a ∈ RingHom.eqLocusField f g := by rw [h]; trivial
  exact this

/-- **Extension along the coefficient map.** -/
theorem extend_mapF (ιh : K₀ →+* K) (κ'' : K →+* L) (hκc : ∀ c, (κ'' c)′ = 0) (X : L)
    (hX : X′ = 1) :
    ∀ {j : ℕ} (T₀ : TowerK K₀ j), IsRegularTowerK (TowerK.mapF ιh T₀) →
      ∀ ρ₀ : LvlK K₀ j →+* L, (∀ a, ρ₀ (T₀.D a) = (ρ₀ a)′) → ρ₀ (LvlK.x j) = X →
        (∀ c, ρ₀ (LvlK.cst j c) = κ'' (ιh c)) →
        ∃ ψ : LvlK K j →+* L, (∀ a, ψ ((TowerK.mapF ιh T₀).D a) = (ψ a)′) ∧
          ψ (LvlK.x j) = X ∧ (∀ c, ψ (LvlK.cst j c) = κ'' c) ∧
          ∀ a, ψ (LvlK.mapRH ιh j a) = ρ₀ a
  | 0, .base, _, ρ₀, _, hx₀, hc₀ => by
    obtain ⟨ψ, hD, hx, hc⟩ := exists_baseC κ'' hκc X hX
    refine ⟨ψ, hD, hx, hc, fun a => ?_⟩
    have := frac_hom_ext (A := K₀) (ψ.comp (LvlK.mapRH ιh 0)) ρ₀ (fun c => ?_) ?_
    · exact RingHom.congr_fun this a
    · show ψ (Frac.mapF ιh (Frac.C c)) = ρ₀ (Frac.C c)
      rw [Frac.mapF_C]
      exact (hc (ιh c)).trans (hc₀ c).symm
    · show ψ (Frac.mapF ιh Frac.X) = ρ₀ Frac.X
      rw [Frac.mapF_X]
      exact hx.trans hx₀.symm
  | j + 1, .snoc T₀' s₀, hreg, ρ₀, hD₀, hx₀, hc₀ => by
    set ρ₀' : LvlK K₀ j →+* L := ρ₀.comp LvlK.up with hρ₀'
    have hD₀' : ∀ a, ρ₀' (T₀'.D a) = (ρ₀' a)′ := fun a => by
      simp only [hρ₀', RingHom.comp_apply]
      rw [← TowerK.D_up T₀' s₀ a, hD₀]
    have hregT : IsRegularTowerK (TowerK.mapF ιh (T₀'.snoc s₀)) := hreg
    -- the step's image, as a step over `mapF ιh T₀'`
    obtain ⟨s', hs', hlaw⟩ : ∃ s' : StepK K j, TowerK.mapF ιh (T₀'.snoc s₀) = (TowerK.mapF ιh T₀').snoc s' ∧
        ∀ ψ' : LvlK K j →+* L, (∀ a, ψ' (LvlK.mapRH ιh j a) = ρ₀' a) →
          StepLawK (TowerK.mapF ιh T₀') ψ' s' (ρ₀ (LvlK.t j)) := by
      cases s₀ with
      | log u₀ hu₀ =>
        refine ⟨_, TowerK.mapF_log ιh T₀' u₀ hu₀, fun ψ' hag => ?_⟩
        show (ρ₀ (LvlK.t j))′ = ψ' ((TowerK.mapF ιh T₀').D (LvlK.mapF ιh j u₀)) /
          ψ' (LvlK.mapF ιh j u₀)
        rw [← TowerK.mapF_D, ← LvlK.mapRH_coe, hag, hag, ← hD₀, TowerK.D_log_t, map_div₀]
        rw [map_div₀]
        rfl
      | exp b₀ =>
        refine ⟨_, rfl, fun ψ' hag => ⟨?_, ?_⟩⟩
        · exact (map_ne_zero ρ₀).mpr (LvlK.t_ne_zero (K := K₀) j)
        · show (ρ₀ (LvlK.t j))′ = ψ' ((TowerK.mapF ιh T₀').D (LvlK.mapF ιh j b₀)) * ρ₀ (LvlK.t j)
          rw [← TowerK.mapF_D, ← LvlK.mapRH_coe, hag, ← hD₀, TowerK.D_exp_t, map_mul]
          rfl
    have hreg' : IsRegularTowerK (TowerK.mapF ιh T₀') := by
      rw [hs'] at hregT; exact IsRegularTowerK.of_snoc hregT
    obtain ⟨ψ', hD', hx', hc', hag'⟩ :=
      extend_mapF ιh κ'' hκc X hX T₀' hreg' ρ₀' hD₀' hx₀ (fun c => hc₀ c)
    have hregS : IsRegularTowerK ((TowerK.mapF ιh T₀').snoc s') := by rw [← hs']; exact hregT
    obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK (TowerK.mapF ιh T₀') s' hregS ψ' hD' _ (hlaw ψ' hag')
    refine ⟨ψ, fun a => by rw [hs']; exact hD a, ?_, fun c => ?_, fun a => ?_⟩
    · change ψ (LvlK.up (LvlK.x j)) = X; rw [hup, hx']
    · change ψ (LvlK.up (LvlK.cst j c)) = κ'' c; rw [hup, hc']
    · have := frac_hom_ext (A := LvlK K₀ j) (ψ.comp (LvlK.mapRH ιh (j + 1))) ρ₀ (fun b => ?_) ?_
      · exact RingHom.congr_fun this a
      · show ψ (Frac.mapF (LvlK.mapRH ιh j) (Frac.C b)) = ρ₀ (LvlK.up b)
        rw [Frac.mapF_C]
        exact (hup _).trans (hag' b)
      · show ψ (Frac.mapF (LvlK.mapRH ιh j) Frac.X) = ρ₀ (LvlK.t j)
        rw [Frac.mapF_X]
        exact ht

end Extend

section Cert

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **A checked integral certificate under a differential hom** (`integralK_holds` for any
differential `ψ` with `κ`-constants: no generation, no constants hypothesis). -/
theorem hasElementaryIntegral_of_certK {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n}
    (c : TowerIntegralCertK T f) (h : checkTowerIntegralK T f c = true) (κ : K₀ →+* C)
    (ψ : LvlK K₀ n →+* L) (hψ : ∀ a, ψ (T.D a) = (ψ a)′)
    (hcomp : ∀ c, ψ (LvlK.cst n c) = algebraMap C L (κ c))
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) :
    HasElementaryIntegral L (ψ f) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hc := checkTowerIntegralK_sound_gen c h κ ψ hψ hcomp hconst
  let ev : RootSumC K₀ (LvlK K₀ n) → C → L × L := fun rs α =>
    (algebraMap C L α, ((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap C L α))
  let sR : RootSumC K₀ (LvlK K₀ n) → Finset C := fun rs =>
    ((CompPoly.CPolynomial.toPoly rs.R).map κ).roots.toFinset
  let l : List (L × L) := c.logs.map (fun cu => (ψ (LvlK.cst n cu.1), ψ cu.2)) ++
    c.roots.flatMap fun rs => (sR rs).toList.map (ev rs)
  refine hasElementaryIntegral_of_list _ (ψ c.v) l ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨cu, -, rfl⟩ := List.mem_map.mp hp
      show (ψ (LvlK.cst n cu.1))′ = 0
      rw [hcomp]
      exact hconst _
    · obtain ⟨rs, -, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨α, -, rfl⟩ := List.mem_map.mp hp
      exact hconst α
  · rw [hc, add_assoc]
    congr 1
    simp only [l, List.map_append, List.sum_append, List.map_map]
    congr 1
    induction c.roots with
    | nil => rfl
    | cons rs rest ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih,
        List.map_map, Finset.sum_map_toList]
      rfl

end Cert

/-- **`L`'s constants are an algebraically closed `C`** (as in `not_anyConst_of_constExt`). -/
theorem constantsAlgClosed_of {C L : Type} [Field C] [IsAlgClosed C] [Field L] [Differential L]
    [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) : ConstantsAlgClosed L := by
  have hmem : ∀ c : C, algebraMap C L c ∈ Risch.Constants L := fun c => by
    rw [Risch.mem_constants_iff]; exact hconst c
  let φ : C →+* Risch.Constants L := (algebraMap C L).codRestrict _ hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap C L).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨c, hc⟩ := hC z.1 z.2
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv C (Risch.Constants L) (RingEquiv.ofBijective φ hbij)

end Risch.S2b
