import Risch.AlgC.M4.P6.OrdRowsHensel
import Risch.AlgC.M4.P6.Ord
import Risch.AlgC.M1.OrdRedRows

/-!
# ADR 0062 P6 (C): the rows at a place give the order (soundness, local)

`rowsPlace_coeff`: if `v` satisfies a place's rows and the computed `(X, Y)` agree with series `(Xs, Ys)` below `c`,
then `b(Xs, Ys)` vanishes below `c`, for `b = Σ v_{kl} xˡyᵏ` (M1's `bVec`, read as a bivariate by `bivOfVec`).
`rowsPlace_ge`: with `(Xs, Ys) = parP` at the point the place reduces to, `ordAff ≥ c`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra (ZMod p) L]

/-- `b(Xs, Ys)` column by column. -/
lemma evalSerL_bVec (n : ℕ) (U : List (ℕ × ℕ)) (hU : ∀ j : Fin U.length, (U.get j).1 < n)
    (v : Fin U.length → ZMod p) (Xs Ys : PowerSeries L) :
    evalSerL (bivOfVec fun k => (bVec n U v k).map (algebraMap (ZMod p) L)) Xs Ys =
      ∑ j : Fin U.length, PowerSeries.C (algebraMap (ZMod p) L (v j)) * (Xs ^ (U.get j).2 * Ys ^ (U.get j).1) := by
  classical
  have hk : ∀ k : Fin n, ((bVec n U v k).map (algebraMap (ZMod p) L)).eval₂ PowerSeries.C Xs =
      ∑ j : Fin U.length, if (U.get j).1 = k.1 then
        PowerSeries.C (algebraMap (ZMod p) L (v j)) * Xs ^ (U.get j).2 else 0 := by
    intro k
    rw [bVec, Polynomial.map_sum, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp only [evalSerL, bivOfVec, Polynomial.map_sum, Polynomial.map_monomial, eval_finset_sum, eval_monomial,
    coe_eval₂RingHom]
  rw [Finset.sum_congr rfl fun k _ => by rw [hk k, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single ⟨(U.get j).1, hU j⟩]
  · rw [if_pos rfl]; ring
  · intro k _ hk'
    rw [if_neg (fun h => hk' (Fin.ext h.symm)), zero_mul]
  · simp

/-- **The rows force `b(Xs, Ys)` to vanish below `c`.** -/
lemma rowsPlace_coeff (n : ℕ) (F : List (PF p)) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ))
    (hU : ∀ j : Fin U.length, (U.get j).1 < n) (v : Fin U.length → ZMod p)
    (hv : ∀ ρ ∈ rowsPlaceP p F w c U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
    (θ : L) (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic) (hφ : oEv θ (oRedP p w.μ) = 0)
    (Xs Ys : PowerSeries L)
    (hX : ∀ i < c, oEv θ ((branchP p c F w).1.getD i 0) = PowerSeries.coeff i Xs)
    (hY : ∀ i < c, oEv θ ((branchP p c F w).2.getD i 0) = PowerSeries.coeff i Ys) :
    ∀ i < c, PowerSeries.coeff i
      (evalSerL (bivOfVec fun k => (bVec n U v k).map (algebraMap (ZMod p) L)) Xs Ys) = 0 := by
  classical
  intro i hi
  set μ := oRedP p w.μ with hμdef
  set φ := oEv (p := p) θ
  set cols := colsP p c μ U (branchP p c F w) with hcols
  have hcj : ∀ j : Fin U.length, cols.getD j [] =
      oMul p c μ (oPow p c μ (branchP p c F w).1 (U.get j).2) (oPow p c μ (branchP p c F w).2 (U.get j).1) := by
    intro j; rw [hcols, colsP, List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
  have hcol : ∀ j : Fin U.length, φ ((cols.getD j []).getD i 0) =
      PowerSeries.coeff i (Xs ^ (U.get j).2 * Ys ^ (U.get j).1) := by
    intro j
    rw [hcj j, oMul_spec φ μ hμ hφ c _ _ i hi]
    refine coeff_mul_congr c (fun m hm => ?_) (fun m hm => ?_) i hi
    · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm]
      exact coeff_pow_congr c (fun j hj => by rw [coeff_oSer]; exact hX j hj) _ m hm
    · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm]
      exact coeff_pow_congr c (fun j hj => by rw [coeff_oSer]; exact hY j hj) _ m hm
  have hQ : (∑ j : Fin U.length, C (v j) * CPolynomial.toPoly ((cols.getD j []).getD i 0)) = 0 := by
    apply eq_zero_of_coeff_lt _ (CPolynomial.toPoly μ).natDegree
    · refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.2
        (by exact WithBot.coe_ne_bot))).2 fun j _ => ?_)
      rw [← smul_eq_C_mul]
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [hcj j]
      exact degree_oMul_lt c μ hμ _ _ i
    · intro r hr
      have hrow : (cols.map fun S => (S.getD i 0).coeff r) ∈ rowsPlaceP p F w c U := by
        rw [rowsPlaceP, List.mem_flatMap]
        refine ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨r, List.mem_range.2 ?_, rfl⟩⟩
        rw [CPolynomial.natDegree_toPoly]; exact hr
      have := hv _ hrow
      rw [finsetSum_coeff, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlen : (j : ℕ) < cols.length := by simp [hcols, colsP]
      have e1 : cols.getD j [] = cols[(j : ℕ)] := List.getD_eq_getElem _ _ hlen
      have e2 : (cols.map fun S => (S.getD i 0).coeff r).getD j 0 =
          (cols[(j : ℕ)].getD i 0).coeff r := by
        rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map]
      rw [coeff_C_mul, e1, e2, mul_comm, ← CPolynomial.coeff_toPoly]
  have hφQ := congrArg (fun P => P.eval₂ (algebraMap (ZMod p) L) θ) hQ
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_zero] at hφQ
  rw [evalSerL_bVec n U hU, map_sum, ← hφQ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_C_mul, ← hcol j]
  simp only [φ, oEv_apply]

lemma oEv_lin (θ : L) (a : PF p) : ∀ i : ℕ, oEv θ (([a, 1] : List (PF p)).getD i 0) =
    PowerSeries.coeff i (PowerSeries.C (oEv θ a) + PowerSeries.X) := by
  intro i
  rw [← oSer_lin, coeff_oSer]

section Ge

variable (n : ℕ) (F : List (PF p)) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ))
  (hU : ∀ j : Fin U.length, (U.get j).1 < n) (v : Fin U.length → ZMod p)
  (hv : ∀ ρ ∈ rowsPlaceP p F w c U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
  (θ : L) (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic) (hφ : oEv θ (oRedP p w.μ) = 0)

local notation "μ̄" => oRedP p w.μ
local notation "ᾱ" => CPolynomial.modByMonic (oRedP p w.α) (oRedP p w.μ)
local notation "ȳ" => CPolynomial.modByMonic (oRedP p (lget w.ys 0)) (oRedP p w.μ)

include hU hv hμ hφ

/-- **At a place with `e = 1`** (the y-branch). If `F̄_y` is inverted by the computed `κ` at the point the place
reduces to, the rows give `ordAff ≥ c` there. -/
theorem rowsPlace_ge_y (hw : w.e = 1)
    (h0 : evalAt (bivLL F) (oEv θ ᾱ) (oEv θ ȳ) = 0)
    (hκ : oEv θ (oInvP p μ̄ (oEvalPt p μ̄ (dYList p F) ᾱ ȳ)) *
      evalAt (derivative (bivLL F)) (oEv θ ᾱ) (oEv θ ȳ) = 1) :
    (c : ℕ∞) ≤ ordAff (bivLL F) (bivOfVec fun k => (bVec n U v k).map (algebraMap (ZMod p) L))
      (oEv θ ᾱ) (oEv θ ȳ) := by
  have hy : evalAt (derivative (bivLL F)) (oEv θ ᾱ) (oEv θ ȳ) ≠ 0 := fun h => by
    rw [h, mul_zero] at hκ; exact zero_ne_one hκ
  obtain ⟨hroot, hcc⟩ := brY_spec _ _ _ h0 hy
  have hbr : branchP p c F w = ([ᾱ, 1], hList p c μ̄ (oInvP p μ̄ (oEvalPt p μ̄ (dYList p F) ᾱ ȳ)) ȳ
      fun c' Z => oEvalF p c' μ̄ F [ᾱ, 1] Z) := by
    rw [branchP]; simp only [hw, ↓reduceIte]
  rw [ordAff, parP, if_pos hy]
  refine PowerSeries.nat_le_order _ _ fun i hi => ?_
  refine rowsPlace_coeff n F w c U hU v hv θ hμ hφ _ _ (fun i _ => ?_) (fun i hi => ?_) i hi
  · rw [hbr]; exact oEv_lin θ _ i
  · rw [hbr]
    refine hList_spec θ μ̄ hμ hφ (shiftX (bivLL F) (oEv θ ᾱ)) _ hroot _ _ hcc.symm ?_ _ ?_ c i hi
    · rw [hcc, shiftX_cc, Polynomial.derivative_map]; exact hκ
    · intro c' Z j hj
      rw [oEvalF_spec θ μ̄ hμ hφ c' F _ Z j hj, shiftX_eval, oSer_lin]

/-- **At a place with `e ≠ 1`** (the x-branch). Where `F̄_y = 0` and `F̄_x` is inverted by the computed `κ`. -/
theorem rowsPlace_ge_x (hw : w.e ≠ 1)
    (h0 : evalAt (bivLL F) (oEv θ ᾱ) (oEv θ ȳ) = 0)
    (hy : evalAt (derivative (bivLL F)) (oEv θ ᾱ) (oEv θ ȳ) = 0)
    (hκ : oEv θ (oInvP p μ̄ (oEvalPt p μ̄ (dXList p F) ᾱ ȳ)) *
      evalAt (dXL (bivLL F)) (oEv θ ᾱ) (oEv θ ȳ) = 1) :
    (c : ℕ∞) ≤ ordAff (bivLL F) (bivOfVec fun k => (bVec n U v k).map (algebraMap (ZMod p) L))
      (oEv θ ᾱ) (oEv θ ȳ) := by
  have hx : evalAt (dXL (bivLL F)) (oEv θ ᾱ) (oEv θ ȳ) ≠ 0 := fun h => by
    rw [h, mul_zero] at hκ; exact zero_ne_one hκ
  obtain ⟨hroot, hcc⟩ := brX_spec _ _ _ h0 hx
  have hbr : branchP p c F w = (hList p c μ̄ (oInvP p μ̄ (oEvalPt p μ̄ (dXList p F) ᾱ ȳ)) ᾱ
      (fun c' Z => oEvalF p c' μ̄ F Z [ȳ, 1]), [ȳ, 1]) := by
    rw [branchP]; simp only [hw, ↓reduceIte]
  rw [ordAff, parP, if_neg (not_not.2 hy)]
  refine PowerSeries.nat_le_order _ _ fun i hi => ?_
  refine rowsPlace_coeff n F w c U hU v hv θ hμ hφ _ _ (fun i hi => ?_) (fun i _ => ?_) i hi
  · rw [hbr]
    refine hList_spec θ μ̄ hμ hφ (shiftY (bivLL F) (oEv θ ȳ)) _ hroot _ _ hcc.symm ?_ _ ?_ c i hi
    · rw [hcc, shiftY_cc, derivative_eval_C, eval_eval_C]; exact hκ
    · intro c' Z j hj
      rw [oEvalF_spec θ μ̄ hμ hφ c' F Z _ j hj, shiftY_eval, oSer_lin]
  · rw [hbr]; exact oEv_lin θ _ i

end Ge

end Risch.AlgC.M4.P6
