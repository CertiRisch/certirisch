import Risch.AlgC.M2.RB.DescKCL
import Risch.AlgC.M1.DescentInf

/-!
# ADR 0058 part B, B3: M2-S25K, 4: the place at infinity over `K`; CL at infinity

* `dplace_over_infK`: milestone 1's place of `L` at infinity (`exists_dplace_inf`) lies over the
  (unique, `infPlace_uniqueK`) infinite `K`-place.
* `cl_infK`: milestone 1's `cl_inf` (M1-S25-4) over `K`: the terms `bₖ(x)·yᵏ` have distinct orders
  (`orderTop_cmp_inf`), and by linear independence over `K` (through `τ`) the top coefficients of
  `Σⱼ βⱼ·τ(cⱼₖ)` do not cancel.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M2

section InfK

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

/-- A place of `L` where `x` has a pole lies over the infinite `K`-place. -/
lemma dplace_over_infK (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K)) (q : DPlace Ck L) (hx0 : q.φ R.x ≠ 0)
    (hxo : (q.φ R.x).order < 0) : ∃ e : ℕ, DOverK K R τ q (.inr w) e := by
  have hxF : xF (inp.C.baseChange K) ≠ 0 := Risch.GC.K.xF_ne_zero _
  have hex : embRK K R τ (xF (inp.C.baseChange K)) = R.x := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  obtain ⟨P, e, hPe⟩ := dplace_overK K R τ q ⟨xF (inp.C.baseChange K), hxF, by rw [hex]; omega⟩
  rcases P with v | w'
  · exfalso
    have hxv : v.valuation (FF (inp.C.baseChange K)) (xF (inp.C.baseChange K)) ≤ 1 := by
      rw [Risch.GC.K.xF_eq_algebraMap, IsScalarTower.algebraMap_apply K[X]
        (Risch.GC.K.OC (inp.C.baseChange K)) (FF (inp.C.baseChange K))]
      exact v.valuation_le_one _
    have h := orderTop_nonneg_of_DOverK K R τ q v hPe _ hxv
    rw [hex, ← HahnSeries.order_eq_orderTop_of_ne_zero hx0] at h
    have := WithTop.coe_le_coe.1 h
    omega
  · obtain ⟨f, hf, -, -, hgcd, -, gw, hgw⟩ := bcCurve_facts (K := K) inp.C hS
    have : w' = w := Risch.G5.K.infPlace_uniqueK (inp.C.baseChange K) f hf hgcd gw hgw w' w
    subst this
    exact ⟨e, hPe⟩

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- **M1-S25-4 over `K` (CL at the infinite place).** -/
theorem cl_infK (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K)) {r : ℕ} (β : Fin r → Ck)
    (hβ : ∀ c : Fin r → K, ∑ j, τ (c j) * β j = 0 → ∀ j, c j = 0)
    (c : Fin r → Fin (inp.C.baseChange K).n → K[X]) (κ : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embRK K R τ (∑ k, algebraMap (RatFunc K) (FF (inp.C.baseChange K))
      (algebraMap K[X] (RatFunc K) (c j k)) * yF (inp.C.baseChange K) ^ (k : ℕ)) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inr w) e →
      (e : ℤ) * κ ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (∑ k, algebraMap (RatFunc K)
        (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (c j k)) *
          yF (inp.C.baseChange K) ^ (k : ℕ)))).order) :
    ∀ j, Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (∑ k, algebraMap (RatFunc K)
      (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (c j k)) *
        yF (inp.C.baseChange K) ^ (k : ℕ)) ≤ WithZero.exp (-κ) := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, hn2, hd2, hgcd, -⟩ := infData_facts hS
  have hn : 0 < (inp.C.baseChange K).n := by show 0 < inp.C.n; omega
  obtain ⟨q, hx0, hxo, hy0, hyo⟩ := exists_dplace_inf hS R hT
  obtain ⟨e, hD⟩ := dplace_over_infK K hS R τ w q hx0 (by rw [hxo]; omega)
  set a : Fin r → FF (inp.C.baseChange K) := fun j => ∑ k, algebraMap (RatFunc K) (FF (inp.C.baseChange K))
      (algebraMap K[X] (RatFunc K) (c j k)) * yF (inp.C.baseChange K) ^ (k : ℕ) with ha
  set s := q.φ R.x
  set Y := q.φ R.y
  have hs : s.orderTop = ((-((inp.C.baseChange K).n : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, hxo]; rfl
  have hdeg : (tCk (Ck := Ck) T).natDegree = T.natDegree := by
    rw [tCk, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective,
      CPolynomial.natDegree_toPoly]
  have hY : Y.orderTop = ((-((tCk (Ck := Ck) T).natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy0, hyo]
  have hcop : Nat.Coprime (inp.C.baseChange K).n (tCk (Ck := Ck) T).natDegree := by
    rw [hdeg]; exact hgcd
  set mC : K[X] → Ck[X] := Polynomial.map τ
  have haev : ∀ f : K[X], f.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s = aeval s (mC f) := fun f => by
    rw [aeval_def, eval₂_map]; congr 1
    ext x : 1
    simp only [RingHom.comp_apply, Risch.GCInt.C_eq_algebraMap']
  have hφa : ∀ j, q.φ (embRK K R τ (a j)) = ∑ k, aeval s (mC (c j k)) * Y ^ (k : ℕ) := fun j => by
    rw [ha, phi_embRK_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [haev]
  set B : Fin (inp.C.baseChange K).n → Ck[X] := fun k => ∑ j, Polynomial.C (β j) * mC (c j k) with hB
  have hφZ : q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (a j)) = ∑ k, aeval s (B k) * Y ^ (k : ℕ) := by
    rw [map_sum]
    simp_rw [map_mul, q.φ_C, hφa, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hB, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, ← Risch.GCInt.C_eq_algebraMap']; ring
  have hZ0 : q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (a j)) ≠ 0 := (_root_.map_ne_zero _).2 hu
  -- `deg Bₖ ≥ deg cⱼₖ` by linear independence over `K`
  have hBw : ∀ j k, mC (c j k) ≠ 0 → B k ≠ 0 ∧ (mC (c j k)).natDegree ≤ (B k).natDegree := by
    intro j k hc
    have hc' : c j k ≠ 0 := fun h0 => hc (by rw [h0]; exact Polynomial.map_zero _)
    set m := (c j k).natDegree
    have hcoef : ∀ m', (B k).coeff m' = ∑ j', τ ((c j' k).coeff m') * β j' := fun m' => by
      rw [hB, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
    have hm : (B k).coeff m ≠ 0 := by
      intro h0
      rw [hcoef] at h0
      have := hβ (fun j' => (c j' k).coeff m) h0 j
      exact hc' (Polynomial.leadingCoeff_eq_zero.1 this)
    refine ⟨fun h0 => hm (by rw [h0, Polynomial.coeff_zero]), ?_⟩
    rw [Polynomial.natDegree_map_eq_of_injective τ.injective]
    exact Polynomial.le_natDegree_of_ne_zero hm
  have hBne : ∃ k, B k ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hZ0
    rw [hφZ]
    exact Finset.sum_eq_zero fun k _ => by rw [hno k, map_zero, zero_mul]
  intro j
  by_cases haj : a j = 0
  · show Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j) ≤ _
    rw [haj]; simp only [Risch.GC.K.Place.val, map_zero]; exact zero_le
  have hcmp := orderTop_cmp_inf hn hcop hs hY B (fun k => mC (c j k)) hBne (hBw j)
  rw [← hφZ, ← hφa j] at hcmp
  have hφaj : q.φ (embRK K R τ (a j)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 haj)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hZ0, ← HahnSeries.order_eq_orderTop_of_ne_zero hφaj,
    WithTop.coe_le_coe] at hcmp
  have hle := h q e hD
  have hvne : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 haj)
  have hord := hD.2 (a j) (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j))) haj
    (by rw [neg_neg, WithZero.exp_log hvne])
  show Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j) ≤ _
  rw [← WithZero.exp_log hvne, WithZero.exp_le_exp]
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  have : (e : ℤ) * κ ≤ (e : ℤ) * (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j))) := by
    rw [← hord]; exact le_trans hle hcmp
  have := le_of_mul_le_mul_left this (by omega)
  linarith

end InfK

end Risch.AlgC.M2
