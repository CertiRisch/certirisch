import Risch.AlgC.M4.P6.Ord
import Risch.AlgC.M4.Chart
import Risch.AlgC.M3.InfDatum
import Risch.AlgC.M3.RiemInf3

/-!
# ADR 0062 P6 (§2.27, signed off 2026-12-10): the points at infinity of a plane curve, over any field

`F ∈ E[x][y]` of class P's shape (`deg F_j ≤ n − j`), with `F* = Fst n F` its dehomogenization at infinity
(`s = 1/x`, `u = y/x`; `Chart.lean`). At a simple root `u` of `F_n(1, ·) = F*(0, ·)`:
- **the branch at infinity** `U(s) = brY F* 0 u` (`F*(s, U(s)) = 0`, `U(0) = u`);
- **P6-D7** `infDatumP n F`: `a = b = e = 1`, `R = F_n(1, Y)`, `br u = (s⁻¹, s⁻¹·U(s))`;
- the order at `u` is milestone 3's `ordInfDatum` of this datum (decision 2: one model);
- **`evalBr_inf`**: for `deg bₖ + k ≤ M`, `Σ bₖ(s⁻¹)(s⁻¹U)ᵏ = s⁻ᴹ·vStar M b U`, with
  `vStar M b U = Σ reflect_{M−k}(bₖ)(s)·Uᵏ` (by `eval₂_reflect_mul_pow`), so the order is `ord(vStar) − M`.
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3

variable {E : Type} [Field E]

/-- `s⁻¹` in `E⸨s⸩`. -/
noncomputable def sInv : LaurentSeries E := HahnSeries.single (-1) 1

/-- `s` in `E⸨s⸩`. -/
noncomputable def sL : LaurentSeries E := HahnSeries.single 1 1

lemma sInv_mul_sL : (sInv : LaurentSeries E) * sL = 1 := by
  rw [sInv, sL, HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

lemma sL_mul_sInv : (sL : LaurentSeries E) * sInv = 1 := by rw [mul_comm, sInv_mul_sL]

noncomputable instance : Invertible (sInv : LaurentSeries E) := ⟨sL, sL_mul_sInv, sInv_mul_sL⟩

lemma invOf_sInv : ⅟(sInv : LaurentSeries E) = sL := rfl

lemma ofPS_X : HahnSeries.ofPowerSeries ℤ E PowerSeries.X = sL := by
  rw [sL, HahnSeries.ofPowerSeries_X]

/-- **The branch at infinity** at a root `u` of `F_n(1, ·)`. -/
noncomputable def brInf (n : ℕ) (F : E[X][X]) (u : E) : PowerSeries E := brY (Fst n F) 0 u

/-- **P6-D7. P's infinity datum.** -/
noncomputable def infDatumP (n : ℕ) (F : E[X][X]) : InfDatum E :=
  ⟨1, 1, 1, topF n F, fun u => (sInv, sInv * HahnSeries.ofPowerSeries ℤ E (brInf n F u))⟩

/-- `Σ reflect_{M−k}(bₖ)(s)·Uᵏ`. -/
noncomputable def vStar {n : ℕ} (M : ℕ) (b : Fin n → E[X]) (U : PowerSeries E) : PowerSeries E :=
  ∑ k : Fin n, (reflect (M - k) (b k)).eval₂ PowerSeries.C PowerSeries.X * U ^ (k : ℕ)

lemma ofPS_eval₂_X (f : E[X]) :
    HahnSeries.ofPowerSeries ℤ E (f.eval₂ PowerSeries.C PowerSeries.X) = f.eval₂ HahnSeries.C sL := by
  rw [← LaurentSeries.coe_algebraMap, Polynomial.hom_eval₂, LaurentSeries.coe_algebraMap, ofPS_X]
  congr 1
  ext c : 1
  rw [RingHom.comp_apply, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]

/-- **The order at infinity by reflection.** -/
theorem evalBr_inf {n : ℕ} (M : ℕ) (b : Fin n → E[X]) (hM : ∀ k : Fin n, (b k).natDegree + k ≤ M)
    (U : PowerSeries E) :
    evalBr b (sInv, sInv * HahnSeries.ofPowerSeries ℤ E U) =
      sInv ^ M * HahnSeries.ofPowerSeries ℤ E (vStar M b U) := by
  rw [evalBr, vStar, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ M := by have := hM k; omega
  have hr := eval₂_reflect_mul_pow (HahnSeries.C : E →+* LaurentSeries E) (sInv : LaurentSeries E) (M - k) (b k)
    (by have := hM k; omega)
  rw [invOf_sInv] at hr
  rw [map_mul, map_pow, ofPS_eval₂_X, ← hr, mul_pow]
  have hM' : sInv ^ M = (sInv : LaurentSeries E) ^ (M - k) * sInv ^ (k : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hM']
  ring

lemma sInv_pow (M : ℕ) : (sInv : LaurentSeries E) ^ M = HahnSeries.single (-(M : ℤ)) 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, sInv, HahnSeries.single_mul_single, mul_one,
      show (-(m : ℤ) + -1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring]

/-- **The order at infinity** of `b` with `deg bₖ + k ≤ M`: `ord(vStar M b U) − M`. -/
theorem ordInf_eq {n : ℕ} (N : ℕ) (F : E[X][X]) (u : E) (M : ℕ) (b : Fin n → E[X])
    (hM : ∀ k : Fin n, (b k).natDegree + k ≤ M) :
    ordInfDatum (infDatumP N F) b u = Risch.G5.ofENat (vStar M b (brInf N F u)).order - (M : ℤ) := by
  rw [ordInfDatum, infDatumP]
  dsimp only
  rw [evalBr_inf M b hM, HahnSeries.orderTop_mul, sInv_pow, HahnSeries.orderTop_single one_ne_zero,
    orderTop_ofPS_ofENat']
  cases h : (vStar M b (brInf N F u)).order using ENat.recTopCoe with
  | top => rfl
  | coe o =>
    show (((-(M : ℤ)) : ℤ) : WithTop ℤ) + ((o : ℤ) : WithTop ℤ) = ((o : ℤ) : WithTop ℤ) - ((M : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_add, show (((-(M : ℤ)) + (o : ℤ) : ℤ)) = (o : ℤ) - M by ring]
    rfl

/-- The branch at infinity exists at a simple root of `F_n(1, ·)`. -/
theorem brInf_spec (n : ℕ) (F : E[X][X]) (u : E) (hu : (topF n F).IsRoot u)
    (hs : (derivative (topF n F)).eval u ≠ 0) :
    (shiftX (Fst n F) 0).IsRoot (brInf n F u) ∧ PowerSeries.constantCoeff (brInf n F u) = u := by
  have h0 : evalAt (Fst n F) 0 u = 0 := by
    rw [evalAt, Risch.AlgC.M4.Fst_zero n F]; exact hu
  have hy : evalAt (derivative (Fst n F)) 0 u ≠ 0 := by
    rw [evalAt, ← Polynomial.derivative_map, Risch.AlgC.M4.Fst_zero n F]; exact hs
  exact brY_spec _ 0 u h0 hy

section CondInf

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- `vStar` is additive and `k`-homogeneous (after mapping to `L`). -/
lemma vStar_add {n : ℕ} (M : ℕ) (b c : Fin n → E[X]) (U : PowerSeries E) :
    vStar M (b + c) U = vStar M b U + vStar M c U := by
  simp only [vStar, Pi.add_apply, reflect_add, Polynomial.eval₂_add, add_mul, Finset.sum_add_distrib]

lemma vStar_smul {n : ℕ} (M : ℕ) (a : k) (b : Fin n → k[X]) (U : PowerSeries L) :
    vStar M (fun i => (a • b i).map (algebraMap k L)) U =
      PowerSeries.C (algebraMap k L a) * vStar M (fun i => (b i).map (algebraMap k L)) U := by
  simp only [vStar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, reflect_C_mul,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  ring

/-- **The conditions at infinity**: for weight `≤ M`, a `k`-linear map into `L^c` whose kernel has
`ord(vStar) ≥ c`. -/
theorem exists_condInf {n : ℕ} (M : ℕ) (U : PowerSeries L) (c : ℕ) :
    ∃ Φ : (Fin n → k[X]) →ₗ[k] (Fin c → L), ∀ b, Φ b = 0 →
      (c : ℕ∞) ≤ (vStar M (fun i => (b i).map (algebraMap k L)) U).order := by
  refine ⟨{ toFun := fun b i => PowerSeries.coeff (i : ℕ) (vStar M (fun j => (b j).map (algebraMap k L)) U)
            map_add' := fun a b => by
              funext i
              simp only [Pi.add_apply, Polynomial.map_add]
              rw [show (fun j => (a j).map (algebraMap k L) + (b j).map (algebraMap k L)) =
                (fun j => (a j).map (algebraMap k L)) + (fun j => (b j).map (algebraMap k L)) from rfl,
                vStar_add, map_add]
            map_smul' := fun a b => by
              funext i
              simp only [Pi.smul_apply, RingHom.id_apply]
              rw [vStar_smul, PowerSeries.coeff_C_mul, Algebra.smul_def] }, fun b hb => ?_⟩
  exact PowerSeries.nat_le_order _ c fun i hi => congrFun hb ⟨i, hi⟩

end CondInf

end Risch.AlgC.M4.P6
