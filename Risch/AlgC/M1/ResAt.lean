import Risch.AlgC.M1.ResZero

/-!
# ADR 0054 stage P5 (M1⁰): residues at the places of a realization (for M1-S13⁰)

Every `DPlace` has `x ↦ s` either regular (`s = α + (order e ≥ 1)`, a finite place) or of negative
order (over `∞`). At a finite place, `F/D(s)·s′` with `F` regular has residue `e·F(0)/D′(α)` if
`D(α) = 0` and `0` otherwise (`res_FD`).
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Polynomial Laurent HahnSeries

section Laurent

variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [DecidableEq C]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := C)

/-- **The residue of `F/D(s)·s′`** at a finite parameter, `F` regular, `D` separable. -/
lemma res_FD {F s : LaurentSeries C} {α : C} {e : ℤ} (he : 1 ≤ e)
    (hse : (s - Cc α).orderTop = (e : WithTop ℤ)) (hF : (0 : WithTop ℤ) ≤ F.orderTop) {D : C[X]}
    (hD : D.Separable) :
    Laurent.res (F / aeval s D * ld s) =
      if D.eval α = 0 then (e : C) * F.coeff 0 / D.derivative.eval α else 0 := by
  split_ifs with h0
  · refine res_div_simple he hse hF h0 ?_
    have := hD.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact h0)
    rwa [coe_aeval_eq_eval] at this
  · have hnear : ((1 : ℤ) : WithTop ℤ) ≤ (s - Cc α).orderTop := by rw [hse]; exact WithTop.coe_le_coe.2 he
    obtain ⟨hV0, hVc⟩ := aeval_near hnear D
    have hVo : (aeval s D).orderTop = ((0 : ℤ) : WithTop ℤ) :=
      le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hVc]; exact h0)) hV0
    have hld : ld s = ld (s - Cc α) := by
      rw [show ld (s - Cc α) = ld s - ld (Cc α) from map_sub _ _ _, Risch.GCInt.C_eq_algebraMap', ld_C,
        sub_zero]
    refine res_eq_zero_of_nonneg ?_
    rw [div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, orderTop_inv_eq hVo, hld,
      orderTop_ld hse (by omega)]
    have : (0 : WithTop ℤ) ≤ ((-0 : ℤ) : WithTop ℤ) + ((e - 1 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.2 (by omega)
    calc (0 : WithTop ℤ) = 0 + 0 := (add_zero 0).symm
      _ ≤ _ := by rw [add_assoc]; exact add_le_add hF this

lemma coeff_zero_pow {x : LaurentSeries C} (hx : (0 : WithTop ℤ) ≤ x.orderTop) (k : ℕ) :
    (0 : WithTop ℤ) ≤ (x ^ k).orderTop ∧ (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => exact ⟨by rw [pow_zero, HahnSeries.orderTop_one], by simp⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨nonneg_mul ih.1 hx, by rw [coeff_zero_mul ih.1 hx, ih.2]⟩

end Laurent

section DP

open Risch.GC Risch.GCInt Risch.G5 CompPoly

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

lemma DPlace.w_eq (R : AlgReal inp Ck L) (p : DPlace Ck L) : p.w = ld (p.φ R.x) := by
  have := p.deriv R.x; rw [R.x_deriv, map_one, one_mul] at this; exact this.symm

/-- **A place is finite or over `∞`.** -/
lemma DPlace.cases (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ((0 : WithTop ℤ) ≤ (p.φ R.x).orderTop ∧ ∃ e : ℤ, 1 ≤ e ∧
      (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) ∨
    ∃ e : ℤ, 0 < e ∧ (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ) := by
  set s := p.φ R.x
  have hld : ld s ≠ 0 := by rw [← DPlace.w_eq R p]; exact p.w_ne
  have hs0 : s ≠ 0 := by intro h; rw [h] at hld; exact hld (map_zero _)
  have hso := (HahnSeries.order_eq_orderTop_of_ne_zero hs0).symm
  by_cases h0 : 0 ≤ s.order
  · left
    have hnn : (0 : WithTop ℤ) ≤ s.orderTop := by rw [hso]; exact WithTop.coe_le_coe.2 h0
    refine ⟨hnn, ?_⟩
    have hf0 : s - Cc (s.coeff 0) ≠ 0 := by
      intro h
      have : s = Cc (s.coeff 0) := sub_eq_zero.1 h
      apply hld; rw [this, Risch.GCInt.C_eq_algebraMap', ld_C]
    have h1 := one_le_orderTop_sub_C hnn
    refine ⟨(s - Cc (s.coeff 0)).order, ?_, (HahnSeries.order_eq_orderTop_of_ne_zero hf0).symm⟩
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf0] at h1; exact_mod_cast h1
  · right; exact ⟨-s.order, by omega, by rw [hso, neg_neg]⟩

/-- At a finite place, `y` is regular and `y(0)ⁿ = T(α)` (ADR 0060 S3: from `[L : Ck⟮x⟯] = n` and the
irreducibility, generalized in place). -/
lemma DPlace.y_reg_of (R : AlgReal inp Ck L)
    (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n)
    [Fact (Irreducible (gin inp).C.toPolyK)] (p : DPlace Ck L) {T : PQ}
    (hT : superF inp.C = some T) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) :
    (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop ∧
      (p.φ R.y).coeff 0 ^ inp.C.n = (tCk (Ck := Ck) T).eval ((p.φ R.x).coeff 0) := by
  classical
  set G := R.toGd hdeg
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  have hT' : superF (gin inp).C = some T := hT
  have hyn : (p.φ R.y) ^ inp.C.n = aeval (p.φ R.x) (tCk (Ck := Ck) T) := by
    rw [← map_pow, show R.y ^ inp.C.n = G.y ^ (gin inp).C.n from rfl, G.y_pow hT', G.ψ_algebraMap,
      DPlace.φ_aeval]; rfl
  have hnear := one_le_orderTop_sub_C hx
  obtain ⟨hA0, hAc⟩ := aeval_near hnear (tCk (Ck := Ck) T)
  have hY0 : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
    by_contra hneg
    push Not at hneg
    have hYne : p.φ R.y ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hneg; exact absurd hneg (not_lt.2 le_top)
    have hoy := (HahnSeries.order_eq_orderTop_of_ne_zero hYne).symm
    rw [hoy] at hneg
    have h1 := congrArg HahnSeries.orderTop hyn
    rw [← zpow_natCast, Risch.GC.orderTop_zpow hoy] at h1
    rw [← h1] at hA0
    have h2 : (0 : ℤ) ≤ (p.φ R.y).order * inp.C.n := by exact_mod_cast hA0
    have h3 : (p.φ R.y).order < 0 := by exact_mod_cast hneg
    nlinarith
  refine ⟨hY0, ?_⟩
  rw [← (coeff_zero_pow hY0 inp.C.n).2, hyn, hAc]

/-- At a finite place, `y` is regular and `y(0)ⁿ = T(α)`. -/
lemma DPlace.y_reg (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L) {T : PQ}
    (hT : superF inp.C = some T) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) :
    (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop ∧
      (p.φ R.y).coeff 0 ^ inp.C.n = (tCk (Ck := Ck) T).eval ((p.φ R.x).coeff 0) := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  exact DPlace.y_reg_of R (R.deg hS) p hT hx

/-- **The residue of `(Σ cₖ(x) yᵏ)/D(x)` at a finite place.** -/
lemma DPlace.res_fin_of (R : AlgReal inp Ck L)
    (hdeg : Module.finrank (IntermediateField.adjoin Ck {R.x}) L = inp.C.n)
    [Fact (Irreducible (gin inp).C.toPolyK)] (p : DPlace Ck L) {T : PQ}
    (hT : superF inp.C = some T) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) (m : ℕ) (c : ℕ → Ck[X])
    {D : Ck[X]} (hD : D.Separable) [DecidableEq Ck] :
    p.res ((∑ k ∈ Finset.range m, R.ψ (ι (c k)) * R.y ^ k) / R.ψ (ι D)) =
      if D.eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * (∑ k ∈ Finset.range m, (c k).eval ((p.φ R.x).coeff 0) * (p.φ R.y).coeff 0 ^ k) /
          D.derivative.eval ((p.φ R.x).coeff 0)
      else 0 := by
  obtain ⟨hY0, -⟩ := DPlace.y_reg_of R hdeg p hT hx
  have hnear := one_le_orderTop_sub_C hx
  have hφψ : ∀ q : Ck[X], p.φ (R.ψ (ι q)) = aeval (p.φ R.x) q := fun q => by
    rw [R.ψ_algebraMap, DPlace.φ_aeval]
  set F := ∑ k ∈ Finset.range m, aeval (p.φ R.x) (c k) * (p.φ R.y) ^ k
  have hF : (0 : WithTop ℤ) ≤ F.orderTop ∧ F.coeff 0 =
      ∑ k ∈ Finset.range m, (c k).eval ((p.φ R.x).coeff 0) * (p.φ R.y).coeff 0 ^ k := by
    simp only [F]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      obtain ⟨h1, h2⟩ := aeval_near hnear (c m)
      obtain ⟨h3, h4⟩ := coeff_zero_pow hY0 m
      refine ⟨le_trans (le_min ih.1 (nonneg_mul h1 h3)) HahnSeries.min_orderTop_le_orderTop_add, ?_⟩
      rw [HahnSeries.coeff_add, ih.2, coeff_zero_mul h1 h3, h2, h4]
  rw [DPlace.res, map_div₀, map_sum, DPlace.w_eq R p]
  simp only [map_mul, map_pow, hφψ]
  exact res_FD he hse hF.1 hD ▸ (by rw [hF.2])

/-- **The residue of `(Σ cₖ(x) yᵏ)/D(x)` at a finite place.** -/
lemma DPlace.res_fin (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (p : DPlace Ck L) {T : PQ}
    (hT : superF inp.C = some T) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) (m : ℕ) (c : ℕ → Ck[X])
    {D : Ck[X]} (hD : D.Separable) [DecidableEq Ck] :
    p.res ((∑ k ∈ Finset.range m, R.ψ (ι (c k)) * R.y ^ k) / R.ψ (ι D)) =
      if D.eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * (∑ k ∈ Finset.range m, (c k).eval ((p.φ R.x).coeff 0) * (p.φ R.y).coeff 0 ^ k) /
          D.derivative.eval ((p.φ R.x).coeff 0)
      else 0 := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  exact DPlace.res_fin_of R (R.deg hS) p hT hx he hse m c hD

end DP

end Risch.AlgC.M1
