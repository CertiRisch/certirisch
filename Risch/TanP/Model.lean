import Risch.TanP.Class
import Risch.Analytic.Antideriv
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

/-!
# ADR 0053 T6: non-vacuity (TP-S7, TP-S7b)

**TP-S7.** On the germ field `M z₀` (ADR 0037), `sin` and `cos` on the analytic germs:
`S a = −(i/2)·(exp(i a) − exp(−i a))`, `C a = (exp(i a) + exp(−i a))/2` (`expAn`), with
`expAn_add` for the addition laws and `logDeriv_expAn` for the derivative law. A computed problem
is defined there at `X z₀`: every trig argument is a multiple of the analytic `θ₀`, every affine
argument is defined, and every inverted value is `φ v` with `v ≠ 0` (`pull` checked it) and `φ`
injective.

**TP-S7b.** A transcendence basis of `ℂ` over `ℚ` is infinite (`ℂ` is uncountable), so it contains
`k + 1` algebraically independent elements.
-/

universe u

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run Risch.Analytic
open scoped Differential

/-! ## `sin`, `cos` on analytic germs -/

section Germs

variable (z₀ : ℂ)

/-- `i·a`. -/
noncomputable def iG (a : M z₀) : M z₀ := algebraMap ℂ (M z₀) Complex.I * a

variable {z₀}

theorem algebraMap_mk (c : ℂ) :
    algebraMap ℂ (M z₀) c = mk z₀ (fun _ => c) (MeromorphicAt.const c z₀) := rfl

theorem const_mul_mem_AnG (c : ℂ) {a : M z₀} (ha : a ∈ AnG z₀) :
    algebraMap ℂ (M z₀) c * a ∈ AnG z₀ := by
  obtain ⟨f, hf, rfl⟩ := ha
  refine ⟨fun z => c * f z, analyticAt_const.mul hf, ?_⟩
  rw [algebraMap_mk, mk_mul]; rfl

theorem const_mem_AnG (c : ℂ) : algebraMap ℂ (M z₀) c ∈ AnG z₀ :=
  ⟨fun _ => c, analyticAt_const, rfl⟩

theorem X_mem_AnG : Risch.Analytic.X z₀ ∈ AnG z₀ := ⟨id, analyticAt_id, rfl⟩

theorem iG_mem {a : M z₀} (ha : a ∈ AnG z₀) : iG z₀ a ∈ AnG z₀ := const_mul_mem_AnG _ ha

theorem expAn_zero : expAn z₀ (0 : M z₀) = 1 := by
  have h0 : (0 : M z₀) = mk z₀ (fun _ => 0) analyticAt_const.meromorphicAt := rfl
  rw [h0, expAn_mk (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z₀), mk_one, mk_eq_mk]
  exact Filter.Eventually.of_forall fun z => by simp

theorem expAn_mul_neg {a : M z₀} (ha : a ∈ AnG z₀) : expAn z₀ a * expAn z₀ (-a) = 1 := by
  have hn : -a ∈ AnG z₀ := (anSub z₀).neg_mem ha
  rw [← expAn_add ha hn, add_neg_cancel, expAn_zero]

theorem deriv_expAn {a : M z₀} (ha : a ∈ AnG z₀) : (expAn z₀ a)′ = a′ * expAn z₀ a := by
  have h := logDeriv_expAn z₀ ha
  rw [Differential.logDeriv, div_eq_iff (expAn_ne_zero ha)] at h
  exact h

theorem iG_deriv (a : M z₀) : (iG z₀ a)′ = algebraMap ℂ (M z₀) Complex.I * a′ := by
  rw [iG, Derivation.leibniz, const_deriv, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

theorem I_sq : (algebraMap ℂ (M z₀) Complex.I) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

/-- **`TrigFns` on the germs** (TP-S7's model). -/
noncomputable def trigG (z₀ : ℂ) : TrigFns (M z₀) where
  A := anSub z₀
  S a := -(algebraMap ℂ (M z₀) Complex.I) / 2 * (expAn z₀ (iG z₀ a) - expAn z₀ (-iG z₀ a))
  C a := (expAn z₀ (iG z₀ a) + expAn z₀ (-iG z₀ a)) / 2
  deriv_S a ha := by
    have h1 := deriv_expAn (iG_mem ha)
    have h2 := deriv_expAn ((anSub z₀).neg_mem (iG_mem ha))
    have hk : (-(algebraMap ℂ (M z₀) Complex.I) / 2)′ = 0 := by
      have : -(algebraMap ℂ (M z₀) Complex.I) / 2 = algebraMap ℂ (M z₀) (-Complex.I / 2) := by
        simp [map_neg, map_div₀, map_ofNat]
      rw [this]; exact const_deriv z₀ _
    rw [Derivation.leibniz, hk, Derivation.map_sub, h1, h2, Derivation.map_neg, iG_deriv,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    linear_combination (-(a′ * (expAn z₀ (iG z₀ a) + expAn z₀ (-iG z₀ a))) / 2) *
      (I_sq (z₀ := z₀))
  S_add a ha b hb := by
    have ea := iG_mem ha; have eb := iG_mem hb
    have h1 : expAn z₀ (iG z₀ (a + b)) = expAn z₀ (iG z₀ a) * expAn z₀ (iG z₀ b) := by
      rw [iG, mul_add, ← iG, ← iG, expAn_add ea eb]
    have h2 : expAn z₀ (-iG z₀ (a + b)) = expAn z₀ (-iG z₀ a) * expAn z₀ (-iG z₀ b) := by
      rw [iG, mul_add, ← iG, ← iG, neg_add, expAn_add ((anSub z₀).neg_mem ea)
        ((anSub z₀).neg_mem eb)]
    rw [h1, h2]; ring
  C_add a ha b hb := by
    have ea := iG_mem ha; have eb := iG_mem hb
    have h1 : expAn z₀ (iG z₀ (a + b)) = expAn z₀ (iG z₀ a) * expAn z₀ (iG z₀ b) := by
      rw [iG, mul_add, ← iG, ← iG, expAn_add ea eb]
    have h2 : expAn z₀ (-iG z₀ (a + b)) = expAn z₀ (-iG z₀ a) * expAn z₀ (-iG z₀ b) := by
      rw [iG, mul_add, ← iG, ← iG, neg_add, expAn_add ((anSub z₀).neg_mem ea)
        ((anSub z₀).neg_mem eb)]
    rw [h1, h2]
    linear_combination ((expAn z₀ (iG z₀ a) - expAn z₀ (-iG z₀ a)) *
      (expAn z₀ (iG z₀ b) - expAn z₀ (-iG z₀ b)) / 4) * (I_sq (z₀ := z₀))
  pyth a ha := by
    have hE := expAn_mul_neg (iG_mem ha)
    linear_combination ((expAn z₀ (iG z₀ a) - expAn z₀ (-iG z₀ a)) ^ 2 / 4) * (I_sq (z₀ := z₀)) + hE

end Germs

/-! ## TP-S7: a computed problem is defined in the germ model -/

section NonVac

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

omit [DecidableEq K] [ConstSpan K] in
/-- An affine form is defined everywhere. -/
theorem Affine.defined {L : Type u} [Field L] [Differential L] [CharZero L] {a : ExprT K} {α β : K}
    (h : Affine a α β) (σ : K →+* L) (T : TrigFns L) (X : L) : a.Defined σ T X := by
  induction h with
  | x => trivial
  | cst c => trivial
  | add _ _ h1 h2 => exact ⟨h1, h2⟩
  | neg _ h1 => exact h1
  | mulL _ _ h1 h2 => exact ⟨h1, h2⟩
  | mulR _ _ _ h1 h2 => exact ⟨h1, h2⟩
  | inv h0 hβ h1 =>
    refine ⟨h1, ?_⟩
    rw [Affine.eval h0, map_zero, zero_mul, zero_add]
    exact (map_ne_zero σ).mpr hβ

/-- What `pull` succeeds on is defined, given `θ₀ ∈ A` and an injective `φ` as in TP-S2. -/
theorem defined_of_pull {q : ℚ} {a₀ b₀ : K} (hq : q ≠ 0) {L : Type u} [Field L] [Differential L]
    [CharZero L] (σ : K →+* L) (T : TrigFns L) (X : L)
    (hA : σ ((q : K) * a₀) * X + σ ((q : K) * b₀) ∈ T.A) (φ : LvlK K 0 →+* L)
    (hφ : ∀ c, φ (LvlK.const c) = σ c)
    (hs : φ s1 = T.S (σ ((q : K) * a₀) * X + σ ((q : K) * b₀)))
    (hc : φ c1 = T.C (σ ((q : K) * a₀) * X + σ ((q : K) * b₀))) :
    ∀ (e : ExprT K) (v : LvlK K 0), pull q a₀ b₀ e = some v → e.Defined σ T X
  | .x, v, h => by simp [pull] at h
  | .cst c, _, _ => trivial
  | .add a b, v, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, -⟩ := h
    exact ⟨defined_of_pull hq σ T X hA φ hφ hs hc a u hu,
      defined_of_pull hq σ T X hA φ hφ hs hc b w hw⟩
  | .mul a b, v, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, -⟩ := h
    exact ⟨defined_of_pull hq σ T X hA φ hφ hs hc a u hu,
      defined_of_pull hq σ T X hA φ hφ hs hc b w hw⟩
  | .neg a, v, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, -⟩ := h
    exact defined_of_pull hq σ T X hA φ hφ hs hc a u hu
  | .inv a, v, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    split_ifs at h with hu0
    refine ⟨defined_of_pull hq σ T X hA φ hφ hs hc a u hu, ?_⟩
    rw [pull_value hq σ T X hA φ hφ hs hc a u hu]
    exact (map_ne_zero φ).mpr hu0
  | .zpow a k, v, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    split_ifs at h with hk
    refine ⟨defined_of_pull hq σ T X hA φ hφ hs hc a u hu, fun hk' => ?_⟩
    rw [pull_value hq σ T X hA φ hφ hs hc a u hu]
    exact (map_ne_zero φ).mpr fun hu0 => hk ⟨hk', hu0⟩
  | .sin a, v, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, -⟩ := h
    have hl : ∃ ab, linT a = some ab := by
      unfold mult at hn
      cases hla : linT a with
      | none => simp [hla] at hn
      | some ab => exact ⟨ab, rfl⟩
    obtain ⟨⟨α, β⟩, hla⟩ := hl
    refine ⟨((linT_iff a α β).mp hla).defined σ T X, ?_⟩
    rw [mult_eval hn hq σ T X]
    have := T.A.zsmul_mem hA n
    rwa [zsmul_eq_mul] at this
  | .cos a, v, h => by
    simp only [pull, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, -⟩ := h
    have hl : ∃ ab, linT a = some ab := by
      unfold mult at hn
      cases hla : linT a with
      | none => simp [hla] at hn
      | some ab => exact ⟨ab, rfl⟩
    obtain ⟨⟨α, β⟩, hla⟩ := hl
    refine ⟨((linT_iff a α β).mp hla).defined σ T X, ?_⟩
    rw [mult_eval hn hq σ T X]
    have := T.A.zsmul_mem hA n
    rwa [zsmul_eq_mul] at this

/-- **TP-S7. Non-vacuity.** -/
theorem tanRun_nonvacuous (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p)
    (κ : K →+* ℂ) (z₀ : ℂ) :
    ∃ T : TrigFns (Risch.Analytic.M z₀),
      (∀ c : ℂ, (algebraMap ℂ (Risch.Analytic.M z₀) c)′ = 0) ∧
      (∀ y : Risch.Analytic.M z₀, y′ = 0 → y ∈ (algebraMap ℂ (Risch.Analytic.M z₀)).range) ∧
      (Risch.Analytic.X z₀)′ = 1 ∧
      e.Defined ((algebraMap ℂ (Risch.Analytic.M z₀)).comp κ) T (Risch.Analytic.X z₀) := by
  refine ⟨trigG z₀, const_deriv z₀, fun y hy => constants z₀ y hy, X_deriv z₀, ?_⟩
  set σ : K →+* M z₀ := (algebraMap ℂ (M z₀)).comp κ
  have hσ : ∀ c, (σ c)′ = 0 := fun c => const_deriv z₀ _
  unfold toTan at hp
  cases hfr : front e with
  | none => simp [hfr] at hp
  | some qab =>
    obtain ⟨q, a₀, b₀⟩ := qab
    rw [hfr] at hp
    by_cases hb : bareX e = true
    · simp [hb] at hp
    simp only [hb, Bool.false_eq_true, ite_false] at hp
    cases hpl : pull q a₀ b₀ e with
    | none => simp [hpl] at hp
    | some f =>
      obtain ⟨hq, ha, -⟩ := front_spec hfr
      set X := Risch.Analytic.X z₀
      set θ₀ : M z₀ := σ ((q : K) * a₀) * X + σ ((q : K) * b₀)
      have hA : θ₀ ∈ (trigG z₀).A := by
        show θ₀ ∈ AnG z₀
        exact (anSub z₀).add_mem (const_mul_mem_AnG _ X_mem_AnG) (const_mem_AnG _)
      have hX : X′ = 1 := X_deriv z₀
      have hθ' : θ₀′ = σ ((q : K) * a₀) := by
        simp only [θ₀, map_add, Derivation.leibniz, hσ, hX, smul_eq_mul]; ring
      have hc0 : σ ((q : K) * a₀) ≠ 0 :=
        (map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast hq) ha)
      obtain ⟨-, h1t, hSt, hCt, ht'⟩ := (trigG z₀).half_angle θ₀ hA (hθ' ▸ hc0)
      set t : M z₀ := (trigG z₀).S θ₀ / (1 + (trigG z₀).C θ₀)
      have htne : t′ ≠ 0 := by
        rw [ht']; exact div_ne_zero (mul_ne_zero (hθ' ▸ hc0) h1t) two_ne_zero
      set φ := phiT σ hσ t htne
      have hφx : φ tT = t := phiT_x σ hσ t htne
      have hs : φ s1 = (trigG z₀).S θ₀ := by
        rw [hSt]; simp only [s1, map_div₀, map_mul, map_add, map_pow, map_one, map_ofNat, hφx]
      have hcc : φ c1 = (trigG z₀).C θ₀ := by
        rw [hCt]; simp only [c1, map_div₀, map_sub, map_add, map_pow, map_one, hφx]
      exact defined_of_pull hq σ (trigG z₀) X hA φ (phiT_const σ hσ t htne) hs hcc e f hpl

/-- **TP-S7b. Independent parameter values exist in `ℂ`.** -/
theorem exists_indep_complex (k : ℕ) : ∃ γ : Fin (k + 1) → ℂ, AlgebraicIndependent ℚ γ := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have hinf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hc : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic ℚ ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
        simpa [Cardinal.mkRat] using h
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id, Cardinal.mkRat] at h
        rw [h]
        exact max_le (max_le le_rfl (Cardinal.lt_aleph0_of_finite ι).le) le_rfl
    rw [Cardinal.mk_complex] at hc
    exact absurd hc (not_le.mpr Cardinal.aleph0_lt_continuum)
  let f : Fin (k + 1) ↪ ι := (Fin.valEmbedding).trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ f, hx.1.comp f f.injective⟩

end NonVac

end Risch.TanP
