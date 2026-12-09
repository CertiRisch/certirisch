import Risch.TB.CoordUnique

/-!
# Known debt 27 (ADR 0051, the restart alternative): the cross-pass lemma's building blocks

The pass after a re-basing restart is, up to the restart's position, the re-based image
(`BSt.mapRebase`) of the pass before it (TB-S8's strictly increasing claim rests on it). This file
proves that each ingredient of a builder step commutes with the re-basing ψ:
- `constOfK_mapF`: a constant is read off the image as the image of the constant;
- `spanQS_rel`: a `spanQS` over a family with unique coordinates, mapped by ψ and divided by
  positive integers, gives the solution times those integers (the ledger after the re-basing).
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Polynomial

/-! ## A constant read off an image -/

section ConstImage

theorem CP.C_mem_range_ratFuncMap {A B : Type} [Field A] [Field B] (ψ : A →+* B) (r : RatFunc A)
    (b : B) (h : RatFunc.C b = ratFuncMap ψ r) : b ∈ ψ.fieldRange := by
  rw [← RatFunc.num_div_denom r, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap] at h
  have hd : (algebraMap B[X] (RatFunc B)) (r.denom.map ψ) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective B)]
    exact (Polynomial.map_ne_zero_iff ψ.injective).mpr r.denom_ne_zero
  rw [eq_div_iff hd, ← RatFunc.algebraMap_C, ← map_mul] at h
  have hp := RatFunc.algebraMap_injective B h
  have hl := congrArg Polynomial.leadingCoeff hp
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective ψ.injective,
    leadingCoeff_map_of_injective ψ.injective] at hl
  have hd0 : ψ r.denom.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero ψ).mpr (leadingCoeff_ne_zero.mpr r.denom_ne_zero)
  refine RingHom.mem_fieldRange.mpr ⟨r.num.leadingCoeff / r.denom.leadingCoeff, ?_⟩
  rw [map_div₀, ← hl, mul_div_cancel_right₀ _ hd0]

theorem CP.C_mem_range_frac {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B]
    (ψ : A →+* B) (f : Frac A) (b : B) (h : Frac.C b = Frac.mapF ψ f) : b ∈ ψ.fieldRange := by
  have := congrArg Frac.toRF h
  rw [Frac.toRF_C, Frac.toRF_mapF] at this
  exact CP.C_mem_range_ratFuncMap ψ _ b this

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] [Field K'] [DecidableEq K']
  [CharZero K'] [ConstSpan K']

theorem CP.cst_mem_range (φ : K →+* K') : ∀ (n : ℕ) (c : K') (w : LvlK K n),
    LvlK.cst n c = LvlK.mapRH φ n w → c ∈ φ.fieldRange
  | 0, c, w, h => CP.C_mem_range_frac φ w c h
  | n + 1, c, w, h => by
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (CP.C_mem_range_frac (LvlK.mapRH φ n) w (LvlK.cst n c) h)
    exact CP.cst_mem_range φ n c y hy.symm

theorem mapF_cst_gen (φ : K →+* K') (n : ℕ) (c : K) :
    LvlK.mapF φ n (LvlK.cst n c) = LvlK.cst n (φ c) := by
  obtain ⟨ψ, hψ, -, hc⟩ := LvlK.mapF_hom φ n; rw [← hψ, hc]

/-- **A constant read off an image is the image of the constant.** -/
theorem constOfK_mapF (φ : K →+* K') {n : ℕ} (v : LvlK K n) :
    constOfK (LvlK.mapF φ n v) = (constOfK v).map φ := by
  cases h : constOfK v with
  | some c =>
    rw [← constOfK_spec h, mapF_cst_gen, constOfK_cst]; rfl
  | none =>
    cases h' : constOfK (LvlK.mapF φ n v) with
    | none => rfl
    | some c' =>
      have hc' := constOfK_spec h'
      rw [← LvlK.mapRH_coe] at hc'
      obtain ⟨c0, rfl⟩ := RingHom.mem_fieldRange.mp (CP.cst_mem_range φ n c' v hc')
      have hv : v = LvlK.cst n c0 := by
        apply LvlK.mapF_injective φ n
        rw [mapF_cst_gen, ← LvlK.mapRH_coe, ← hc']
      rw [hv, constOfK_cst] at h
      cases h

end ConstImage

/-! ## `spanQS` over a mapped, divided family -/

section SpanRel

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **The ledger after the re-basing, as a `spanQS`:** a family with unique coordinates, mapped by
`φ` and divided by nonzero rationals `Dⱼ`, gives the solution times `D` (as lists, so that families
of equal length but different index types compare). -/
theorem spanQS_rel (φ : K →+* K) {m m' : ℕ} (hmm : m' = m) {g : Fin m → LvlK K 0}
    {g' : Fin m' → LvlK K 0} (hg : QIndep g) (D : Fin m → ℚ) (hD : ∀ j, D j ≠ 0)
    (hrel : ∀ j', g' j' = LvlK.mapF φ 0 (g (Fin.cast hmm j')) / ((D (Fin.cast hmm j') : ℚ) : LvlK K 0))
    (f : LvlK K 0) :
    (spanQS g' (LvlK.mapF φ 0 f)).map List.ofFn =
      (spanQS g f).map (fun r => List.ofFn fun j => r j * D j) := by
  subst hmm
  have hg' : g' = fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0) := funext hrel
  subst hg'
  have hcomb : ∀ r : Fin m' → ℚ, combQK r (fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0)) =
      LvlK.mapF φ 0 (combQK (fun j => r j / D j) g) := by
    intro r
    rw [← combQK_mapF]
    unfold combQK
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : ((D j : ℚ) : LvlK K 0) ≠ 0 := by rw [Rat.cast_ne_zero]; exact hD j
    rw [Rat.cast_div]; field_simp
  have hinj := LvlK.mapF_injective φ 0
  cases h : spanQS g f with
  | some r =>
    have hr := (spanQS_spec g f).1 r h
    cases h' : spanQS (fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0)) (LvlK.mapF φ 0 f) with
    | some r' =>
      have h2 := (spanQS_spec _ _).1 r' h'
      rw [hcomb] at h2
      have h3 := hinj h2
      rw [← hr] at h3
      have h4 := hg _ _ h3
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      funext j
      have := congrFun h4 j
      rw [← this]; field_simp [hD j]
    | none =>
      exfalso
      apply (spanQS_spec _ _).2 h' (fun j => r j * D j)
      rw [hcomb, ← hr]
      congr 2; funext j; field_simp [hD j]
  | none =>
    cases h' : spanQS (fun j => LvlK.mapF φ 0 (g j) / ((D j : ℚ) : LvlK K 0)) (LvlK.mapF φ 0 f) with
    | some r' =>
      have h2 := (spanQS_spec _ _).1 r' h'
      rw [hcomb] at h2
      exact absurd (hinj h2) ((spanQS_spec g f).2 h _)
    | none => rfl

end SpanRel

end Risch.TB
