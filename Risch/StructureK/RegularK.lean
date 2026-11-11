import Risch.Tower.Regular
import Risch.TowerK.Check
import Risch.Tower.Realization

/-! (M2 trial) `Tower/Regular.lean` over `K`; the `ℚ` theorems as instances through the bridge. -/

namespace Risch
open scoped Differential
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem IsRegularTowerK.base : IsRegularTowerK (TowerK.base : TowerK K 0) := by
  intro a ha
  let _ : Differential K := ⟨0⟩
  have hprim : ∀ v : K, v′ ≠ (1 : K) := fun _ h => one_ne_zero (h.symm.trans rfl)
  have hD : Frac.toRF ((TowerK.base : TowerK K 0).D a) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1)) (Frac.toRF a) :=
    Frac.toRF_derivation _ a
  rw [ha] at hD
  erw [Frac.toRF_zero] at hD
  have hz : monomialDerivation (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C 1))
      (Frac.toRF a) = 0 := by
    have e : Frac.tpRF (CompPoly.CPolynomial.C (1 : K)) =
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.C 1) := by
      rw [Frac.tpRF, CompPoly.CPolynomial.C_toPoly]
    rw [monomialDerivation_apply, ← e]
    exact hD.symm
  obtain ⟨q, hq⟩ := modelNoNewConstants_of_primitive (1 : K) hprim _ hz
  refine ⟨q, Frac.toRF_injective ?_⟩
  change Frac.toRF a = Frac.toRF (Frac.C q)
  rw [← hq, Frac.toRF_C, RatFunc.algebraMap_eq_C]

theorem IsRegularTowerK.of_snoc {n : ℕ} {T : TowerK K n} {s : StepK K n}
    (h : IsRegularTowerK (T.snoc s)) : IsRegularTowerK T := fun a ha => by
  obtain ⟨q, hq⟩ := h (LvlK.up a) (by rw [TowerK.D_up, ha, map_zero])
  exact ⟨q, LvlK.up_injective (by rw [hq]; rfl)⟩

theorem IsRegularTowerK.snoc_log {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T)
    {u : LvlK K n} (hu : u ≠ 0) (hprim : ∀ v : LvlK K n, T.D v ≠ T.D u / u) :
    IsRegularTowerK (T.snoc (.log u hu)) := by
  intro a ha
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  have hD : Frac.toRF ((T.snoc (.log u hu)).D a) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C (T.D u / u))) (Frac.toRF a) :=
    Frac.toRF_derivation _ a
  rw [ha] at hD
  erw [Frac.toRF_zero] at hD
  have hz : monomialDerivation (algebraMap (Polynomial (LvlK K n)) (RatFunc (LvlK K n))
      (Polynomial.C (T.D u / u))) (Frac.toRF a) = 0 := by
    have e : Frac.tpRF (CompPoly.CPolynomial.C (T.D u / u)) =
        algebraMap (Polynomial (LvlK K n)) (RatFunc (LvlK K n)) (Polynomial.C (T.D u / u)) := by
      rw [Frac.tpRF, CompPoly.CPolynomial.C_toPoly]
    rw [monomialDerivation_apply, ← e]
    exact hD.symm
  obtain ⟨c, hc⟩ := modelNoNewConstants_of_primitive (T.D u / u) hprim _ hz
  have hac : a = LvlK.up c := Frac.toRF_injective (by
    change Frac.toRF a = Frac.toRF (Frac.C c)
    rw [← hc, Frac.toRF_C, RatFunc.algebraMap_eq_C])
  have hc0 : T.D c = 0 := by
    apply LvlK.up_injective
    rw [map_zero, ← TowerK.D_up T (.log u hu), ← hac, ha]
  obtain ⟨q, hq⟩ := hT c hc0
  exact ⟨q, by rw [hac, hq]; rfl⟩


/-- At `K = ℚ`, `LvlK.cst n q = (q : Lvl n)` (propositional, not `rfl`; the M2 spike's trial
branch). -/
theorem LvlK.cst_rat (n : ℕ) (q : ℚ) : LvlK.cst (K := ℚ) n q = (q : Lvl n) := by
  induction n with
  | zero => simpa using map_ratCast (LvlK.const (K := ℚ)) q
  | succ n ih => simp only [LvlK.cst, RingHom.comp_apply, ih]; exact map_ratCast _ q

/-- **K8 (the bridge at `ℚ`; ADR 0018, signed off 2026-11-11).** Regularity over `K = ℚ` is
today's. (The trial branch's proof.) -/
theorem isRegularTowerK_rat_iff {n : ℕ} (T : Tower n) : IsRegularTowerK T ↔ IsRegularTower T := by
  simp only [IsRegularTowerK, IsRegularTower, LvlK.cst_rat]

/-- The `ℚ` theorems as instances (the bridge pattern). -/
example : IsRegularTower Tower.base := (isRegularTowerK_rat_iff _).1 IsRegularTowerK.base
example {n : ℕ} {T : Tower n} (hT : IsRegularTower T) {u : Lvl n} (hu : u ≠ 0)
    (hprim : ∀ v : Lvl n, T.D v ≠ T.D u / u) : IsRegularTower (T.snoc (.log u hu)) :=
  (isRegularTowerK_rat_iff _).1 (((isRegularTowerK_rat_iff _).2 hT).snoc_log hu hprim)
end Risch
