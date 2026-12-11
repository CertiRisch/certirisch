import Risch.AlgC.M4.P6.OrdRowsLocal
import Risch.AlgC.M1.OrdRedConv

/-!
# ADR 0062 P6 (C): the converse at a place (completeness, local)

Over an algebraically closed `L`, with `μ̄` separable: if at every root `θ` of `μ̄` the function `b = Σ v_{kl}xˡyᵏ`
(`v` over `L`, M1's `bVecL`) has order `≥ c` at the point the place reduces to, then `v` satisfies the place's
rows (mapped to `L`). As M1's `unram_rows_of_coeff`: the rows' combination is a polynomial of degree `< deg μ̄`
vanishing at its `deg μ̄` distinct roots.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra (ZMod p) L]

/-- `b(Xs, Ys)` column by column, `b` over `L`. -/
lemma evalSerL_bVecL (n : ℕ) (U : List (ℕ × ℕ)) (hU : ∀ j : Fin U.length, (U.get j).1 < n)
    (v : Fin U.length → L) (Xs Ys : PowerSeries L) :
    evalSerL (bivOfVec (bVecL n U v)) Xs Ys =
      ∑ j : Fin U.length, PowerSeries.C (v j) * (Xs ^ (U.get j).2 * Ys ^ (U.get j).1) := by
  classical
  have hk : ∀ k : Fin n, (bVecL n U v k).eval₂ PowerSeries.C Xs =
      ∑ j : Fin U.length, if (U.get j).1 = k.1 then PowerSeries.C (v j) * Xs ^ (U.get j).2 else 0 := by
    intro k
    rw [bVecL, eval₂_finset_sum]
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

/-- **The converse, generic in the series.** -/
lemma rowsPlace_of_coeff [IsAlgClosed L] (n : ℕ) (F : List (PF p)) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ))
    (hU : ∀ j : Fin U.length, (U.get j).1 < n) (v : Fin U.length → L)
    (hμ : (CPolynomial.toPoly (oRedP p w.μ)).Monic)
    (hsepμ : ((CPolynomial.toPoly (oRedP p w.μ)).map (algebraMap (ZMod p) L)).Separable)
    (hroot : ∀ θ : L, oEv θ (oRedP p w.μ) = 0 → ∃ Xs Ys : PowerSeries L,
      (∀ i < c, oEv θ ((branchP p c F w).1.getD i 0) = PowerSeries.coeff i Xs) ∧
      (∀ i < c, oEv θ ((branchP p c F w).2.getD i 0) = PowerSeries.coeff i Ys) ∧
      ∀ i < c, PowerSeries.coeff i (evalSerL (bivOfVec (bVecL n U v)) Xs Ys) = 0) :
    ∀ ρ ∈ rowsPlaceP p F w c U, ∑ j : Fin U.length, algebraMap (ZMod p) L (ρ.getD j.1 0) * v j = 0 := by
  classical
  intro ρ hρ
  set μ := oRedP p w.μ with hμdef
  set cols := colsP p c μ U (branchP p c F w) with hcols
  have hcj : ∀ j : Fin U.length, cols.getD j [] =
      oMul p c μ (oPow p c μ (branchP p c F w).1 (U.get j).2) (oPow p c μ (branchP p c F w).2 (U.get j).1) := by
    intro j; rw [hcols, colsP, List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
  rw [rowsPlaceP, List.mem_flatMap] at hρ
  obtain ⟨i, hi, hρ⟩ := hρ
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hρ
  have hic : i < c := List.mem_range.1 hi
  set Q : L[X] := ∑ j : Fin U.length, C (v j) *
    (CPolynomial.toPoly ((cols.getD j []).getD i 0)).map (algebraMap (ZMod p) L) with hQdef
  set μL := (CPolynomial.toPoly μ).map (algebraMap (ZMod p) L) with hμL
  have hμLm : μL.Monic := hμ.map _
  have hQdeg : Q.degree < μL.natDegree := by
    rw [hμL, natDegree_map]
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.2
      (by exact WithBot.coe_ne_bot))).2 fun j _ => ?_)
    rw [← smul_eq_C_mul]
    refine lt_of_le_of_lt (degree_smul_le _ _) (lt_of_le_of_lt (degree_map_le) ?_)
    rw [hcj j]
    exact degree_oMul_lt c μ hμ _ _ i
  have hQroot : ∀ θ ∈ μL.roots, Q.eval θ = 0 := by
    intro θ hθ
    have hφ : oEv θ μ = 0 := by
      rw [oEv_apply, ← eval_map]
      exact (mem_roots hμLm.ne_zero).1 hθ
    obtain ⟨Xs, Ys, hX, hY, hcoef⟩ := hroot θ hφ
    set φ := oEv (p := p) θ
    have hcol : ∀ j : Fin U.length, φ ((cols.getD j []).getD i 0) =
        PowerSeries.coeff i (Xs ^ (U.get j).2 * Ys ^ (U.get j).1) := by
      intro j
      rw [hcj j, oMul_spec φ μ hμ hφ c _ _ i hic]
      refine coeff_mul_congr c (fun m hm => ?_) (fun m hm => ?_) i hic
      · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm]
        exact coeff_pow_congr c (fun j hj => by rw [coeff_oSer]; exact hX j hj) _ m hm
      · rw [coeff_oSer, oPow_spec φ μ hμ hφ c _ _ m hm]
        exact coeff_pow_congr c (fun j hj => by rw [coeff_oSer]; exact hY j hj) _ m hm
    have hsum := hcoef i hic
    rw [evalSerL_bVecL n U hU, map_sum] at hsum
    rw [← hsum, hQdef, eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_C_mul, ← hcol j, eval_mul, eval_C, eval_map, ← oEv_apply]
  have hQ0 : Q = 0 := by
    by_contra hQ0
    have hnd : μL.roots.Nodup := nodup_roots hsepμ
    have hle : μL.roots ≤ Q.roots :=
      (Multiset.le_iff_subset hnd).2 fun θ hθ => (mem_roots hQ0).2 (hQroot θ hθ)
    have h1 := Multiset.card_le_card hle
    rw [IsAlgClosed.card_roots_eq_natDegree] at h1
    have h2 := card_roots' Q
    have h3 : Q.natDegree < μL.natDegree := (natDegree_lt_iff_degree_lt hQ0).2 hQdeg
    omega
  have hc := congrArg (fun P => P.coeff r) hQ0
  simp only [hQdef, finsetSum_coeff, coeff_zero, coeff_C_mul, coeff_map] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlen : (j : ℕ) < cols.length := by simp [hcols, colsP]
  have e1 : cols.getD j [] = cols[(j : ℕ)] := List.getD_eq_getElem _ _ hlen
  have e2 : (cols.map fun S => (S.getD i 0).coeff r).getD j 0 = (cols[(j : ℕ)].getD i 0).coeff r := by
    rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map]
  rw [e2, e1, mul_comm, ← CPolynomial.coeff_toPoly]

section Pt

variable (F : List (PF p)) (w : PlaceW) (θ : L)

local notation "μ̄" => oRedP p w.μ
local notation "ᾱ" => CPolynomial.modByMonic (oRedP p w.α) (oRedP p w.μ)
local notation "ȳ" => CPolynomial.modByMonic (oRedP p (lget w.ys 0)) (oRedP p w.μ)

/-- **The point conditions at a root `θ` of `μ̄`.** The point `(ᾱ(θ), ȳ(θ))` is on `F̄`; for `e = 1` the computed
`κ` inverts `F̄_y` there; for `e ≠ 1`, `F̄_y = 0` there and the computed `κ` inverts `F̄_x`. -/
def PtOK : Prop :=
  evalAt (bivLL (L := L) F) (oEv θ ᾱ) (oEv θ ȳ) = 0 ∧
  (w.e = 1 → oEv θ (oInvP p μ̄ (oEvalPt p μ̄ (dYList p F) ᾱ ȳ)) *
    evalAt (derivative (bivLL (L := L) F)) (oEv θ ᾱ) (oEv θ ȳ) = 1) ∧
  (w.e ≠ 1 → evalAt (derivative (bivLL (L := L) F)) (oEv θ ᾱ) (oEv θ ȳ) = 0 ∧
    oEv θ (oInvP p μ̄ (oEvalPt p μ̄ (dXList p F) ᾱ ȳ)) * evalAt (dXL (bivLL (L := L) F)) (oEv θ ᾱ) (oEv θ ȳ) = 1)

variable {F w θ}

/-- **The computed parametrization is `parP`'s, to `c` terms.** -/
theorem branchP_parP (hμ : (CPolynomial.toPoly μ̄).Monic) (hφ : oEv θ μ̄ = 0) (hok : PtOK F w θ) (c : ℕ) :
    (∀ i < c, oEv θ ((branchP p c F w).1.getD i 0) =
      PowerSeries.coeff i (parP (bivLL F) (oEv θ ᾱ) (oEv θ ȳ)).1) ∧
    (∀ i < c, oEv θ ((branchP p c F w).2.getD i 0) =
      PowerSeries.coeff i (parP (bivLL F) (oEv θ ᾱ) (oEv θ ȳ)).2) := by
  obtain ⟨h0, hyc, hxc⟩ := hok
  by_cases hw : w.e = 1
  · have hκ := hyc hw
    have hy : evalAt (derivative (bivLL F)) (oEv θ ᾱ) (oEv θ ȳ) ≠ 0 := fun h => by
      rw [h, mul_zero] at hκ; exact zero_ne_one hκ
    obtain ⟨hroot, hcc⟩ := brY_spec _ _ _ h0 hy
    have hbr : branchP p c F w = ([ᾱ, 1], hList p c μ̄ (oInvP p μ̄ (oEvalPt p μ̄ (dYList p F) ᾱ ȳ)) ȳ
        fun c' Z => oEvalF p c' μ̄ F [ᾱ, 1] Z) := by
      rw [branchP]; simp only [hw, ↓reduceIte]
    rw [parP, if_pos hy, hbr]
    refine ⟨fun i _ => oEv_lin θ _ i, fun i hi => ?_⟩
    refine hList_spec θ μ̄ hμ hφ (shiftX (bivLL F) (oEv θ ᾱ)) _ hroot _ _ hcc.symm ?_ _ ?_ c i hi
    · rw [hcc, shiftX_cc, Polynomial.derivative_map]; exact hκ
    · intro c' Z j hj
      rw [oEvalF_spec θ μ̄ hμ hφ c' F _ Z j hj, shiftX_eval, oSer_lin]
  · obtain ⟨hy, hκ⟩ := hxc hw
    have hx : evalAt (dXL (bivLL F)) (oEv θ ᾱ) (oEv θ ȳ) ≠ 0 := fun h => by
      rw [h, mul_zero] at hκ; exact zero_ne_one hκ
    obtain ⟨hroot, hcc⟩ := brX_spec _ _ _ h0 hx
    have hbr : branchP p c F w = (hList p c μ̄ (oInvP p μ̄ (oEvalPt p μ̄ (dXList p F) ᾱ ȳ)) ᾱ
        (fun c' Z => oEvalF p c' μ̄ F Z [ȳ, 1]), [ȳ, 1]) := by
      rw [branchP]; simp only [hw, ↓reduceIte]
    rw [parP, if_neg (not_not.2 hy), hbr]
    refine ⟨fun i hi => ?_, fun i _ => oEv_lin θ _ i⟩
    refine hList_spec θ μ̄ hμ hφ (shiftY (bivLL F) (oEv θ ȳ)) _ hroot _ _ hcc.symm ?_ _ ?_ c i hi
    · rw [hcc, shiftY_cc, derivative_eval_C, eval_eval_C]; exact hκ
    · intro c' Z j hj
      rw [oEvalF_spec θ μ̄ hμ hφ c' F Z _ j hj, shiftY_eval, oSer_lin]

/-- **Soundness at a place, both branch types.** -/
theorem rowsPlace_ge (n : ℕ) (c : ℕ) (U : List (ℕ × ℕ)) (hU : ∀ j : Fin U.length, (U.get j).1 < n)
    (v : Fin U.length → ZMod p) (hv : ∀ ρ ∈ rowsPlaceP p F w c U, ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0)
    (hμ : (CPolynomial.toPoly μ̄).Monic) (hφ : oEv θ μ̄ = 0) (hok : PtOK F w θ) :
    (c : ℕ∞) ≤ ordAff (bivLL F) (bivOfVec fun k => (bVec n U v k).map (algebraMap (ZMod p) L))
      (oEv θ ᾱ) (oEv θ ȳ) := by
  obtain ⟨hX, hY⟩ := branchP_parP hμ hφ hok c
  exact PowerSeries.nat_le_order _ _ fun i hi => rowsPlace_coeff n F w c U hU v hv θ hμ hφ _ _ hX hY i hi

/-- **Completeness at a place, both branch types.** If at every root of `μ̄` the point conditions hold and
`b` has order `≥ c`, the rows hold. -/
theorem rowsPlace_of_ord [IsAlgClosed L] (n : ℕ) (c : ℕ) (U : List (ℕ × ℕ))
    (hU : ∀ j : Fin U.length, (U.get j).1 < n) (v : Fin U.length → L)
    (hμ : (CPolynomial.toPoly μ̄).Monic) (hsepμ : ((CPolynomial.toPoly μ̄).map (algebraMap (ZMod p) L)).Separable)
    (hroot : ∀ θ : L, oEv θ μ̄ = 0 → PtOK F w θ ∧
      (c : ℕ∞) ≤ ordAff (bivLL F) (bivOfVec (bVecL n U v)) (oEv θ ᾱ) (oEv θ ȳ)) :
    ∀ ρ ∈ rowsPlaceP p F w c U, ∑ j : Fin U.length, algebraMap (ZMod p) L (ρ.getD j.1 0) * v j = 0 := by
  refine rowsPlace_of_coeff n F w c U hU v hμ hsepμ fun θ hφ => ?_
  obtain ⟨hok, hord⟩ := hroot θ hφ
  obtain ⟨hX, hY⟩ := branchP_parP hμ hφ hok c
  refine ⟨_, _, hX, hY, fun i hi => PowerSeries.coeff_of_lt_order _ ?_⟩
  exact lt_of_lt_of_le (by exact_mod_cast hi) hord

end Pt

end Risch.AlgC.M4.P6
