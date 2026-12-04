import Risch.AlgC.M3.InfDatum

/-!
# ADR 0060 stage S4: M3-S13n, the normalized branch (§11g; signed off by the lead, 2026-12-04)

The infinity datum's third contract item: at each root `u` of `R`, the branch has `x = s^{−e}` exactly.
K1's producer meets it by definition (M3-S13nK1). For class P: normalization needs `p ∤ e` on the residue
side, supplied by `p ∤ n` since `e ∣ n`.

Also `lres c`, the rescaling `s ↦ c·s` of Laurent series (a ring hom preserving orders and the coefficient
`0`), used by the tests and by D-S1 at infinity (the conjugate branches).
-/

namespace Risch.AlgC.M3

open Polynomial

section Rescale

variable {L : Type*} [Field L]

/-- `f(c·s)`: the coefficient of `sᵏ` multiplied by `cᵏ`. -/
noncomputable def lresFun (c : L) (f : LaurentSeries L) : LaurentSeries L :=
  ⟨fun k => c ^ k * f.coeff k, f.isPWO_support.mono fun k hk => by
    simp only [Function.mem_support, ne_eq] at hk ⊢
    exact fun h => hk (by rw [h, mul_zero])⟩

@[simp] lemma lresFun_coeff (c : L) (f : LaurentSeries L) (k : ℤ) :
    (lresFun c f).coeff k = c ^ k * f.coeff k := rfl

lemma support_lresFun {c : L} (hc : c ≠ 0) (f : LaurentSeries L) :
    (lresFun c f).support = f.support := by
  ext k
  rw [HahnSeries.mem_support, HahnSeries.mem_support, lresFun_coeff]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]),
    fun h h0 => h ((mul_eq_zero.1 h0).resolve_left (zpow_ne_zero k hc))⟩

/-- **The rescaling `s ↦ c·s`** (`c ≠ 0`), a ring hom. -/
noncomputable def lres (c : L) (hc : c ≠ 0) : LaurentSeries L →+* LaurentSeries L where
  toFun := lresFun c
  map_one' := by
    ext k
    simp only [lresFun_coeff, HahnSeries.coeff_one]
    split_ifs with h
    · rw [h, zpow_zero, mul_one]
    · rw [mul_zero]
  map_mul' f g := by
    ext k
    rw [lresFun_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun ij hij => ?_
    · ext ij
      simp only [Finset.mem_antidiagonal, support_lresFun hc]
    rw [Finset.mem_antidiagonal] at hij
    rw [lresFun_coeff, lresFun_coeff, ← hij.2.2, zpow_add₀ hc]
    ring
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp [mul_add]

@[simp] lemma lres_coeff {c : L} (hc : c ≠ 0) (f : LaurentSeries L) (k : ℤ) :
    (lres c hc f).coeff k = c ^ k * f.coeff k := rfl

lemma lres_C {c : L} (hc : c ≠ 0) (a : L) : lres c hc (HahnSeries.C a) = HahnSeries.C a := by
  ext k
  rw [lres_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h, zpow_zero, one_mul]
  · rw [mul_zero]

lemma lres_single {c : L} (hc : c ≠ 0) (m : ℤ) (a : L) :
    lres c hc (HahnSeries.single m a) = HahnSeries.single m (c ^ m * a) := by
  ext k
  rw [lres_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

lemma lres_coeff_zero {c : L} (hc : c ≠ 0) (f : LaurentSeries L) : (lres c hc f).coeff 0 = f.coeff 0 := by
  rw [lres_coeff, zpow_zero, one_mul]

lemma lres_eq_zero_iff {c : L} (hc : c ≠ 0) (f : LaurentSeries L) : lres c hc f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext k
    have := congrArg (fun g : LaurentSeries L => g.coeff k) h
    simp only [lres_coeff, HahnSeries.coeff_zero, mul_eq_zero, zpow_ne_zero k hc, false_or] at this
    simpa using this
  · rintro rfl; exact map_zero _

lemma orderTop_lres {c : L} (hc : c ≠ 0) (f : LaurentSeries L) : (lres c hc f).orderTop = f.orderTop := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  have hf' : lres c hc f ≠ 0 := (lres_eq_zero_iff hc f).not.2 hf
  have hne : ∀ k, (lres c hc f).coeff k ≠ 0 ↔ f.coeff k ≠ 0 := fun k => by
    rw [← HahnSeries.mem_support, ← HahnSeries.mem_support]
    exact Iff.of_eq (congrArg (k ∈ ·) (support_lresFun hc f))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (HahnSeries.orderTop_ne_top.2 hf)
  obtain ⟨m', hm'⟩ := WithTop.ne_top_iff_exists.1 (HahnSeries.orderTop_ne_top.2 hf')
  apply le_antisymm
  · rw [← hm]
    exact HahnSeries.orderTop_le_of_coeff_ne_zero ((hne m).2 (HahnSeries.coeff_orderTop_ne hm.symm))
  · rw [← hm']
    exact HahnSeries.orderTop_le_of_coeff_ne_zero ((hne m').1 (HahnSeries.coeff_orderTop_ne hm'.symm))

lemma lres_eval₂ {c : L} (hc : c ≠ 0) {K : Type*} [CommSemiring K] (σ : K →+* L) (P : K[X])
    (x : LaurentSeries L) :
    lres c hc (P.eval₂ ((HahnSeries.C : L →+* LaurentSeries L).comp σ) x) =
      P.eval₂ ((HahnSeries.C : L →+* LaurentSeries L).comp σ) (lres c hc x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  ext a
  simp only [RingHom.comp_apply, lres_C]

end Rescale

/-- **M3-S13n (`InfDatum.Normal`; §11g, signed off 2026-12-04).** At each root `u` of `R` the branch is
normalized: `x = s^{−e}` exactly. -/
def InfDatum.Normal {K : Type*} [Field K] (D : InfDatum K) : Prop :=
  ∀ u, D.R.IsRoot u → (D.br u).1 = HahnSeries.single (-(D.e : ℤ)) 1

/-- **M3-S13nK1 (cyclic-specific).** K1's producer is normalized, by definition. -/
theorem infDatumK1_normal {K : Type*} [Field K] (n : ℕ) (F : K[X]) : (infDatumK1 n F).Normal :=
  fun _ _ => rfl

end Risch.AlgC.M3
