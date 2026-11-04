import Risch.Run.ProducerSpec
import Risch.Run.UnitTestTotal
import Mathlib.Data.List.DropRight

/-!
# Core 3, Euclid half: `dynGcd_spec` (ADR 0005 P10c status 7, Appendix I v2 §4)

Lists over `K[z]` are polynomials in `t` over `K[z]/(R)`. Evaluating `z` at a root `α` of `R` in any
field `k` (after `φ : K →+* k`) is a ring hom `ev`, and `evalAt` maps a list to `k[t]`. Every
operation of `dynRem` / `dynGcd` acts on `evalAt` as the corresponding operation on polynomials,
so the result is the monic gcd at every root.
-/


namespace CompPoly.CPolynomial

theorem raw_go_zero {R : Type} [Field R] [BEq R] [LawfulBEq R] :
    ∀ (n : ℕ) (p : CPolynomial.Raw R),
      (CPolynomial.Raw.divModByMonicAux.go n p 0).2.toPoly = p.toPoly
  | 0, p => rfl
  | n + 1, p => by
    unfold CPolynomial.Raw.divModByMonicAux.go
    split_ifs with h
    · rfl
    · simp only
      rw [raw_go_zero n, Raw.toPoly_trim, Raw.toPoly_sub, Raw.toPoly_mul, Raw.toPoly_mul,
        Raw.toPoly_zero, MulZeroClass.zero_mul, MulZeroClass.mul_zero, sub_zero]

theorem modU_zero {R : Type} [Field R] [DecidableEq R] (p : CPolynomial R) : modU p 0 = p := by
  apply toPoly_injective
  unfold modU
  rw [modByMonicRemainderOnly_eq_modByMonic]
  have h0 : C (0 : CPolynomial R).leadingCoeff⁻¹ * (0 : CPolynomial R) = 0 := by
    apply toPoly_injective; rw [toPoly_mul, toPoly_zero, MulZeroClass.mul_zero]
  rw [h0]
  exact raw_go_zero _ _

end CompPoly.CPolynomial

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

/-- Evaluation at `z = α` of a polynomial in `t` over `K[z]` (a list, as in `dynGcd`), after `φ`
(signed off, Appendix I v2 §3). -/
noncomputable def evalAt {K : Type} [Field K] [DecidableEq K] {k : Type*} [Field k] (φ : K →+* k)
    (S : List (Poly K)) (α : k) : k[X] :=
  ∑ j ∈ Finset.range S.length, Polynomial.C ((pm φ (S.getD j 0)).eval α) * Polynomial.X ^ j

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
  {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (α : k)

/-- Evaluation of `z` at `α` after `φ`, as a ring hom on `Poly K`. -/
noncomputable def evZ : Poly K →+* k :=
  (Polynomial.evalRingHom α).comp ((Polynomial.mapRingHom φ).comp
    (CompPoly.CPolynomial.ringEquiv (R := K)).toRingHom)

theorem evZ_apply (x : Poly K) : evZ φ α x = (pm φ x).eval α := rfl

/-- `evalAt`, with the coefficient evaluation named. -/
theorem evalAt_def (S : List (Poly K)) :
    evalAt φ S α = ∑ j ∈ Finset.range S.length, Polynomial.C (evZ φ α (S.getD j 0)) * X ^ j := rfl

variable {φ α}

section Root

variable (R : Poly ℚ) (hα : ((CompPoly.CPolynomial.toPoly R).map (Rat.castHom k)).IsRoot α)
include hα

/-- `R` vanishes at `α`. -/
theorem evZ_toK : evZ φ α (toK K R) = 0 := by
  rw [evZ_apply, pm, toPoly_toK, Polynomial.map_map]
  have : φ.comp (Rat.castHom K) = Rat.castHom k := RingHom.ext_rat _ _
  rw [this]; exact hα

/-- Reduction modulo `R` does not change the value at `α` (for `R = 0` it is the identity,
`modU_zero`). -/
theorem evZ_eRed (x : Poly K) : evZ φ α (eRed (toK K R) x) = evZ φ α x := by
  by_cases hR : toK K R = 0
  · rw [hR]; unfold eRed; rw [CompPoly.CPolynomial.modU_zero]
  have h : x = eRed (toK K R) x + toK K R * CompPoly.CPolynomial.divR x (toK K R) := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul, toPoly_eRed _ _ hR,
      toPoly_divR]
    exact (EuclideanDomain.mod_add_div _ _).symm
  conv_rhs => rw [h]
  rw [map_add, map_mul, evZ_toK R hα, zero_mul, add_zero]

end Root

/-- `evalAt` may sum over any range covering the list. -/
theorem evalAt_eq_sum (S : List (Poly K)) (N : ℕ) (hN : S.length ≤ N) :
    evalAt φ S α = ∑ j ∈ Finset.range N, Polynomial.C (evZ φ α (S.getD j 0)) * X ^ j := by
  rw [evalAt_def]
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _) (fun j hj => by
    rw [List.getD_eq_default _ _ (Finset.mem_Ico.mp hj).1, map_zero, map_zero, zero_mul]), add_zero]

/-- Trimming trailing zeros does not change `evalAt`. -/
theorem evalAt_tTrim (S : List (Poly K)) : evalAt φ (tTrim S) α = evalAt φ S α := by
  have hsplit := List.rdropWhile_append_rtakeWhile (p := fun x : Poly K => decide (x = 0)) (l := S)
  have htr : tTrim S = List.rdropWhile (fun x : Poly K => decide (x = 0)) S := rfl
  set T := List.rtakeWhile (fun x : Poly K => decide (x = 0)) S
  have hT : ∀ x ∈ T, x = 0 := fun x hx =>
    of_decide_eq_true (List.mem_rtakeWhile_imp (p := fun x : Poly K => decide (x = 0)) hx)
  have hlen : (tTrim S).length ≤ S.length := by
    have := congrArg List.length hsplit
    rw [List.length_append, ← htr] at this; omega
  rw [evalAt_eq_sum (tTrim S) S.length hlen, evalAt_def]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 3
  conv_rhs => rw [← hsplit]
  rw [← htr]
  by_cases hj' : j < (tTrim S).length
  · rw [List.getD_append _ _ _ _ hj']
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    by_cases hj'' : j - (tTrim S).length < T.length
    · rw [List.getD_eq_getElem _ _ hj'']
      exact (hT _ (List.getElem_mem hj'')).symm
    · rw [List.getD_eq_default _ _ (by omega)]

/-- Mapping an entrywise scaling scales `evalAt`. -/
theorem evalAt_map (S : List (Poly K)) (f : Poly K → Poly K) (c : k) (hf0 : f 0 = 0)
    (hf : ∀ x, evZ φ α (f x) = c * evZ φ α x) :
    evalAt φ (S.map f) α = Polynomial.C c * evalAt φ S α := by
  rw [evalAt_def, evalAt_def, List.length_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (S.map f).getD j 0 = f (S.getD j 0) := by rw [← hf0, List.getD_map, hf0]
  rw [this, hf, map_mul, mul_assoc]

/-- A sum `Σ_{j<n} C(eⱼ) Xʲ` has degree below `n`. -/
theorem degree_sum_range_lt (e : ℕ → k) (n : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.C (e j) * X ^ j).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hj; omega)]

/-- **The leading term**: a list whose last entry is nonzero at `α` evaluates to a polynomial of
degree `len − 1` with that leading coefficient. -/
theorem evalAt_leading (S : List (Poly K)) (hS : S ≠ []) (hl : evZ φ α (S.getLast hS) ≠ 0) :
    (evalAt φ S α).natDegree = S.length - 1 ∧
      (evalAt φ S α).leadingCoeff = evZ φ α (S.getLast hS) := by
  have hlen : S.length = (S.length - 1) + 1 := by
    have := List.length_pos_of_ne_nil hS; omega
  have hlast : S.getD (S.length - 1) 0 = S.getLast hS := by
    rw [List.getLast_eq_getElem, List.getD_eq_getElem]
  rw [evalAt_def, hlen, Finset.sum_range_succ, ← hlen, hlast]
  set P := ∑ j ∈ Finset.range (S.length - 1), Polynomial.C (evZ φ α (S.getD j 0)) * X ^ j
  have hP := degree_sum_range_lt (fun j => evZ φ α (S.getD j 0)) (S.length - 1)
  have hT : (Polynomial.C (evZ φ α (S.getLast hS)) * X ^ (S.length - 1)).degree =
      ((S.length - 1 : ℕ) : WithBot ℕ) := Polynomial.degree_C_mul_X_pow _ hl
  have hlt : P.degree < (Polynomial.C (evZ φ α (S.getLast hS)) * X ^ (S.length - 1)).degree := by
    rw [hT]; exact hP
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, Polynomial.natDegree_C_mul_X_pow _ _ hl]
  · rw [Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.leadingCoeff_C_mul_X_pow]

/-- Dropping a last entry that vanishes at `α` does not change `evalAt`. -/
theorem evalAt_dropLast (S : List (Poly K)) (h : ∀ hS : S ≠ [], evZ φ α (S.getLast hS) = 0) :
    evalAt φ S.dropLast α = evalAt φ S α := by
  rcases S.eq_nil_or_concat with rfl | ⟨L, b, rfl⟩
  · rfl
  · have hb : evZ φ α b = 0 := by simpa using h (by simp)
    rw [List.concat_eq_append, List.dropLast_concat, evalAt_def, evalAt_def, List.length_append,
      List.length_singleton,
      Finset.sum_range_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
      List.getD_cons_zero, hb, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hj)]

omit [CharZero K] in
/-- The top entry of the shifted subtraction (when the shift aligns the tops). -/
theorem tSubShift_getLast (RK : Poly K) (p q : List (Poly K)) (c : Poly K) (m : ℕ)
    (hlen : m + q.length = p.length) (hp : p ≠ []) (hq : q ≠ [])
    (hS : tSubShift RK p q c m ≠ []) :
    (tSubShift RK p q c m).getLast hS = eRed RK (p.getLast hp - eRed RK (c * q.getLast hq)) := by
  have hq1 := List.length_pos_of_ne_nil hq
  have hq' : (List.replicate m 0 ++ q.map fun x => eRed RK (c * x)).length = p.length := by
    rw [List.length_append, List.length_replicate, List.length_map, hlen]
  have hn : max p.length (List.replicate m 0 ++ q.map fun x => eRed RK (c * x)).length =
      p.length := by rw [hq', max_self]
  have hS' : (List.range p.length).map (fun i => eRed RK (p.getD i 0 -
      (List.replicate m 0 ++ q.map fun x => eRed RK (c * x)).getD i 0)) ≠ [] := by
    simpa [List.length_pos_iff] using List.length_pos_of_ne_nil hp
  have e : tSubShift RK p q c m = (List.range p.length).map (fun i => eRed RK (p.getD i 0 -
      (List.replicate m 0 ++ q.map fun x => eRed RK (c * x)).getD i 0)) := by
    unfold tSubShift; simp only [hn]
  rw [List.getLast_congr _ hS' e, List.getLast_map, List.getLast_range]
  have hlq : q.length - 1 < (q.map fun x => eRed RK (c * x)).length := by
    rw [List.length_map]; have := List.length_pos_of_ne_nil hq; omega
  congr 2
  · rw [List.getLast_eq_getElem, List.getD_eq_getElem]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega),
      List.length_replicate, show p.length - 1 - m = q.length - 1 by omega,
      List.getD_eq_getElem _ _ hlq, List.getElem_map, List.getLast_eq_getElem]

omit [CharZero K] in
theorem eRed_zero (RK : Poly K) : eRed RK 0 = 0 := by
  by_cases hRK : RK = 0
  · rw [hRK]; unfold eRed; rw [CompPoly.CPolynomial.modU_zero]
  exact CompPoly.CPolynomial.toPoly_injective (by
    rw [toPoly_eRed _ _ hRK, CompPoly.CPolynomial.toPoly_zero, EuclideanDomain.zero_mod])

section Ops

variable (R : Poly ℚ) (hα : ((CompPoly.CPolynomial.toPoly R).map (Rat.castHom k)).IsRoot α)
include hα

/-- The shifted, scaled copy of `q` evaluates to `c(α)·tᵏ·q`. -/
theorem evalAt_shift (q : List (Poly K)) (c : Poly K) (m : ℕ) :
    evalAt φ (List.replicate m 0 ++ q.map fun x => eRed (toK K R) (c * x)) α =
      Polynomial.C (evZ φ α c) * X ^ m * evalAt φ q α := by
  rw [evalAt_def, List.length_append, List.length_replicate, List.length_map,
    Finset.sum_range_add, Finset.sum_eq_zero (fun j hj => by
      rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact Finset.mem_range.mp hj)]
      simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp hj]), zero_add,
    evalAt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate,
    Nat.add_sub_cancel_left]
  have : (q.map fun x => eRed (toK K R) (c * x)).getD i 0 = eRed (toK K R) (c * q.getD i 0) := by
    have hf0 : (fun x => eRed (toK K R) (c * x)) 0 = 0 := by
      simp only [mul_zero]; exact eRed_zero _
    conv_lhs => rw [← hf0]
    exact List.getD_map (l := q) 0 _
  rw [this, evZ_eRed R hα _, map_mul, map_mul, pow_add]
  ring

/-- **The shifted subtraction** evaluates to `p − c(α)·tᵏ·q`. -/
theorem evalAt_tSubShift (p q : List (Poly K)) (c : Poly K) (m : ℕ) :
    evalAt φ (tSubShift (toK K R) p q c m) α =
      evalAt φ p α - Polynomial.C (evZ φ α c) * X ^ m * evalAt φ q α := by
  unfold tSubShift
  simp only
  set q' := List.replicate m 0 ++ q.map fun x => eRed (toK K R) (c * x)
  set n := max p.length q'.length
  rw [← evalAt_shift R hα q c m, evalAt_def, List.length_map, List.length_range,
    evalAt_eq_sum p n (le_max_left _ _), evalAt_eq_sum q' n (le_max_right _ _),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < ((List.range n).map fun i => eRed (toK K R) (p.getD i 0 - q'.getD i 0)).length := by
    rw [List.length_map, List.length_range]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ hjn, List.getElem_map, List.getElem_range, evZ_eRed R hα _,
    map_sub, map_sub, sub_mul]

/-- A checked inverse inverts at `α`. -/
theorem evZ_unit [ToRat K] (c inv : Poly K) (h : unitTest R c = .unit inv) :
    evZ φ α c * evZ φ α inv = 1 := by
  have := congrArg (evZ φ α) ((unitTest_spec R c).1 inv h)
  rwa [evZ_eRed R hα _, map_one, map_mul] at this

/-- **One remainder step**: `p = M·q + r` after evaluation. -/
theorem dynRem_spec [ToRat K] : ∀ (fuel : ℕ) (p q r : List (Poly K)), dynRem R fuel p q = .gcd r →
    ∃ M : k[X], evalAt φ p α = M * evalAt φ q α + evalAt φ r α
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, q, r, h => by
    unfold dynRem at h
    simp only at h
    split_ifs at h with hlt
    · cases h; exact ⟨0, by rw [zero_mul, zero_add, evalAt_tTrim]⟩
    · cases hq : (tTrim q).getLast? with
      | none => rw [hq] at h; cases h
      | some lq =>
        rw [hq] at h
        simp only at h
        cases hu : unitTest R lq with
        | split G H => rw [hu] at h; cases h
        | fail => rw [hu] at h; cases h
        | unit li =>
          rw [hu] at h
          simp only at h
          set p' := tTrim p
          set q' := tTrim q
          set c := eRed (toK K R) (p'.getLastD 0 * li)
          set m := p'.length - q'.length
          obtain ⟨M', hM'⟩ := dynRem_spec fuel _ _ r h
          refine ⟨Polynomial.C (evZ φ α c) * X ^ m + M', ?_⟩
          have hq0 : q' ≠ [] := fun h0 => by rw [h0] at hq; cases hq
          have hlq : lq = q'.getLast hq0 := by
            rw [List.getLast?_eq_some_getLast hq0] at hq; exact (Option.some.inj hq).symm
          have hp0 : p' ≠ [] := fun h0 => by
            rw [h0] at hlt; exact hlt (List.length_pos_of_ne_nil hq0)
          have hinv := evZ_unit (φ := φ) R hα lq li hu
          -- the top entry of the subtraction vanishes at `α`
          have htop : ∀ hS, evZ φ α ((tSubShift (toK K R) p' q' c m).getLast hS) = 0 := by
            intro hS
            have hlen : m + q'.length = p'.length := by
              have := List.length_pos_of_ne_nil hq0; omega
            rw [tSubShift_getLast _ p' q' c m hlen hp0 hq0, evZ_eRed R hα _, map_sub,
              evZ_eRed R hα _, map_mul, ← hlq]
            have hc : evZ φ α c = evZ φ α (p'.getLast hp0) * evZ φ α li := by
              simp only [c]
              rw [evZ_eRed R hα _, map_mul, List.getLastD_eq_getLast?,
                List.getLast?_eq_some_getLast hp0, Option.getD_some]
            rw [hc]
            linear_combination (-(evZ φ α (p'.getLast hp0))) * hinv
          rw [evalAt_dropLast _ htop, evalAt_tSubShift R hα] at hM'
          rw [← evalAt_tTrim (S := p), ← evalAt_tTrim (S := q)]
          change evalAt φ p' α = _ * evalAt φ q' α + _
          rw [add_mul, add_assoc, ← hM']
          ring

/-- The gcd property, by induction on `dynGcd`'s fuel. -/
theorem dynGcd_spec_aux [ToRat K] : ∀ (fuel : ℕ) (p q S : List (Poly K)), dynGcd R fuel p q = .gcd S →
    (evalAt φ S α).Monic ∧ evalAt φ S α ∣ evalAt φ p α ∧ evalAt φ S α ∣ evalAt φ q α ∧
      ∀ w : k[X], w ∣ evalAt φ p α → w ∣ evalAt φ q α → w ∣ evalAt φ S α
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, q, S, h => by
    unfold dynGcd at h
    simp only at h
    split_ifs at h with hq
    · -- `q` is zero: `S` is `p` made monic
      cases hp : (tTrim p).getLast? with
      | none => rw [hp] at h; cases h
      | some lp =>
        rw [hp] at h
        simp only at h
        cases hu : unitTest R lp with
        | split G H => rw [hu] at h; cases h
        | fail => rw [hu] at h; cases h
        | unit li =>
          rw [hu] at h
          cases h
          have hinv := evZ_unit (φ := φ) R hα lp li hu
          have hp0 : tTrim p ≠ [] := fun h0 => by rw [h0] at hp; cases hp
          have hlp : lp = (tTrim p).getLast hp0 := by
            rw [List.getLast?_eq_some_getLast hp0] at hp; exact (Option.some.inj hp).symm
          have hlp0 : evZ φ α ((tTrim p).getLast hp0) ≠ 0 := fun h0 => by
            rw [hlp, h0, zero_mul] at hinv; exact zero_ne_one hinv
          have hS : evalAt φ ((tTrim p).map fun x => eRed (toK K R) (x * li)) α =
              Polynomial.C (evZ φ α li) * evalAt φ p α := by
            rw [evalAt_map _ _ (evZ φ α li) (by rw [MulZeroClass.zero_mul]; exact eRed_zero _)
              (fun x => by rw [evZ_eRed R hα, map_mul, mul_comm]), evalAt_tTrim]
          have hq0 : evalAt φ q α = 0 := by
            rw [← evalAt_tTrim, hq]; rfl
          obtain ⟨-, hlc⟩ := evalAt_leading (tTrim p) hp0 hlp0
          rw [evalAt_tTrim] at hlc
          have hli0 : evZ φ α li ≠ 0 := fun h0 => by rw [h0, mul_zero] at hinv; exact zero_ne_one hinv
          have hu' : IsUnit (Polynomial.C (evZ φ α li)) := Polynomial.isUnit_C.mpr
            (isUnit_iff_ne_zero.mpr hli0)
          rw [hS, hq0]
          refine ⟨?_, (associated_unit_mul_left _ _ hu').dvd, dvd_zero _,
            fun w hw _ => hw.trans (associated_unit_mul_left _ _ hu').symm.dvd⟩
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc, ← hlp,
            mul_comm]
          exact hinv
    · cases hr : dynRem R (p.length + 1) p (tTrim q) with
      | split G H => rw [hr] at h; cases h
      | fail => rw [hr] at h; cases h
      | gcd r =>
        rw [hr] at h
        obtain ⟨hm, hSq, hSr, hgcd⟩ := dynGcd_spec_aux fuel _ _ S h
        obtain ⟨M, hM⟩ := dynRem_spec R hα _ _ _ r hr
        rw [evalAt_tTrim] at hSq hgcd hM
        refine ⟨hm, ?_, hSq, fun w hwp hwq => hgcd w hwq ?_⟩
        · rw [hM]; exact dvd_add (dvd_mul_of_dvd_right hSq _) hSr
        · have : evalAt φ r α = evalAt φ p α - M * evalAt φ q α := by rw [hM]; ring
          rw [this]; exact dvd_sub hwp (dvd_mul_of_dvd_right hwq _)

end Ops

/-- **Core 3, Euclid half** (Appendix I v2 §4, signed off): at every root `α` of `R` in any field
`k` under any `φ`, the gcd `S` evaluates to the monic gcd of the evaluated inputs. -/
theorem dynGcd_spec {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] (R : Poly ℚ)
    (fuel : ℕ) (p q S : List (Poly K))
    (h : dynGcd R fuel p q = .gcd S) {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly R).map (Rat.castHom k)).IsRoot α) :
    (evalAt φ S α).Monic ∧ evalAt φ S α ∣ evalAt φ p α ∧ evalAt φ S α ∣ evalAt φ q α ∧
      ∀ w : k[X], w ∣ evalAt φ p α → w ∣ evalAt φ q α → w ∣ evalAt φ S α :=
  dynGcd_spec_aux R hα fuel p q S h

end Risch.Run
