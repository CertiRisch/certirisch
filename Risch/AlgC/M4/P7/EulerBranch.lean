import Risch.AlgC.M4.P7.EulerP
import Risch.AlgC.M4.P6.Ord
import Risch.AlgC.M4.BranchA
import Mathlib.RingTheory.LaurentSeries

/-!
# ADR 0062 P7 (A1 step 2): Euler's identity on the branches over `x = ξ`, in any characteristic

`euler_branches`: if the fibre over `ξ` has `n` distinct roots `η_i` with `F_y(ξ, η_i) ≠ 0` (a separable fibre), the
branches `Y_i = brY F ξ η_i` satisfy, for `G` of `y`-degree `< n`,

  `Σ_i G(ξ + s, Y_i)·F_y(ξ + s, Y_i)⁻¹ = [yⁿ⁻¹]G (ξ + s)`   in `E⟦s⟧`.

Over `E((s))`, `F(ξ + s, Y)` is monic of degree `n` with the `n` distinct roots `Y_i`, so it is `∏ (Y − Y_i)`
(Lagrange's `nodal`), and `F_y(Y_i) = ∏_{j ≠ i}(Y_i − Y_j)`; Euler's identity (`coeff_eq_sum_eval_div`) does the rest.
-/

open Polynomial Risch.GC Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

variable {E : Type} [Field E]

local notation "cc" => PowerSeries.constantCoeff (R := E)

theorem euler_branches {n : ℕ} (hn : 0 < n) (F : E[X][X]) (hF : F.Monic) (hdeg : F.natDegree = n) (ξ : E)
    (η : Fin n → E) (hη : Function.Injective η) (h0 : ∀ i, evalAt F ξ (η i) = 0)
    (hy : ∀ i, evalAt (derivative F) ξ (η i) ≠ 0) (G : E[X][X]) (hG : G.natDegree < n) :
    ∑ i, (shiftX G ξ).eval (brY F ξ (η i)) * ((shiftX (derivative F) ξ).eval (brY F ξ (η i)))⁻¹ =
      (G.coeff (n - 1)).eval₂ PowerSeries.C (PowerSeries.C ξ + PowerSeries.X) := by
  classical
  set ι : PowerSeries E →+* LaurentSeries E := HahnSeries.ofPowerSeries ℤ E with hιdef
  have hι : Function.Injective ι := HahnSeries.ofPowerSeries_injective
  set Y : Fin n → PowerSeries E := fun i => brY F ξ (η i) with hYdef
  have hYs : ∀ i, (shiftX F ξ).IsRoot (Y i) ∧ cc (Y i) = η i := fun i => brY_spec F ξ (η i) (h0 i) (hy i)
  set v : Fin n → LaurentSeries E := fun i => ι (Y i) with hvdef
  have hv : Function.Injective v := fun i j h => hη (by rw [← (hYs i).2, ← (hYs j).2, hι h])
  set P := (shiftX F ξ).map ι with hPdef
  have hPm : P.Monic := (hF.map _).map _
  have hsm : (shiftX F ξ).Monic := hF.map _
  have hsdeg : (shiftX F ξ).natDegree = n := by rw [shiftX, hF.natDegree_map, hdeg]
  have hPdeg : P.natDegree = n := by rw [hPdef, hsm.natDegree_map, hsdeg]
  -- `P = ∏ (Y − v_i)`
  have hP : P = Lagrange.nodal Finset.univ v := by
    set S : Multiset (LaurentSeries E) := (Finset.univ : Finset (Fin n)).val.map v with hS
    have hSnd : S.Nodup := Multiset.Nodup.map hv Finset.univ.nodup
    have hsub : S ≤ P.roots := (Multiset.le_iff_subset hSnd).2 fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      rw [mem_roots hPm.ne_zero, IsRoot, hPdef, eval_map, eval₂_at_apply, (hYs i).1, map_zero]
    have hScard : S.card = n := by simp [hS]
    have hroots : S = P.roots := Multiset.eq_of_le_of_card_le hsub (by
      rw [hScard]; exact (card_roots' P).trans hPdeg.le)
    have hcard : P.roots.card = P.natDegree := by rw [← hroots, hScard, hPdeg]
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm hcard, ← hroots, Lagrange.nodal, hS,
      Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  -- Euler on `Ĝ`
  have hGd : ((shiftX G ξ).map ι).natDegree < n :=
    lt_of_le_of_lt (natDegree_map_le.trans natDegree_map_le) hG
  have he := coeff_eq_sum_eval_div hn v hv _ hGd
  have hdsh : derivative (shiftX F ξ) = shiftX (derivative F) ξ := by rw [shiftX, shiftX, derivative_map]
  rw [← hP, hPdef, derivative_map, hdsh, coeff_map] at he
  rw [show (shiftX G ξ).coeff (n - 1) = (G.coeff (n - 1)).eval₂ PowerSeries.C (PowerSeries.C ξ + PowerSeries.X) by
    rw [shiftX, coeff_map]; rfl] at he
  apply hι
  rw [map_sum, he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : cc ((shiftX (derivative F) ξ).eval (Y i)) ≠ 0 := by
    rw [shiftX_eval, Risch.AlgC.M4.constantCoeff_evalSerL, (hYs i).2]
    simpa using hy i
  have hinv : ι (((shiftX (derivative F) ξ).eval (Y i))⁻¹) = (ι ((shiftX (derivative F) ξ).eval (Y i)))⁻¹ := by
    refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hu, map_one]
  rw [map_mul, hinv, hvdef]
  simp only [eval_map, eval₂_at_apply]
  rfl

end Risch.AlgC.M4.P7
