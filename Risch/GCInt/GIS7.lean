import Risch.GCInt.GIS5
import Risch.GCInt.GIS9
import Risch.Monomial.ElemExtend

/-!
# ADR 0032 GI-S7 (soundness) and GI-S10 (consistency)

* `lin_sol_deriv`: an accepted solution `cs` of the linear system gives `(Σ c_{ji} xⁱvⱼ)′ = r`.
* GI-S7 `rischGC_sound`: `integral` by GI-S3 and the solution; `notElementary`: an elementary
  integral of `g` gives one of `r = g − h′`, then GI-S4, GI-S5, GI-S6.
* GI-S10 `rischGC_consistent`: GI-S7 in GI-S9's realization over `ℚ̄`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

lemma GReal.deriv_algebraMap_rat (q : ℚ) : (algebraMap ℚ L q)′ = 0 := deriv_algebraMap_rat_L q

/-- **An accepted solution solves `Σ c (xⁱvⱼ)′ = r`** (semantic hypotheses: `f` irreducible, `δ ≠ 0`). -/
theorem GReal.lin_sol_deriv_of [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hδ : tp (piPow (c.s.fins.map (·.π)) c.lc.dexp) ≠ 0)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (cs : List ℚ) (hsol : c.lin = .sol cs)
    (h : checkLinG inp.C.n c = true) :
    (((cs.zip (gIdx inp.C.n c.lc)).map fun cj =>
      algebraMap ℚ L cj.1 * R.eVal c.B (wElt inp.C.n c.s c.lc cj.2)).sum)′ = R.eVal c.B c.hw.r := by
  set n := inp.C.n
  set δ := piPow (c.s.fins.map (·.π)) c.lc.dexp
  have hδ' : δ ≠ 0 := fun h0 => hδ (by rw [h0, CPolynomial.toPoly_zero])
  have hd := (show checkDeriv inp.C c.B c.dw = true by
    simp only [checkHerm, Bool.and_eq_true] at hh; exact hh.1.1.1.1.1)
  have hE := checkDeriv_E hd
  simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
  have hrd : c.hw.r.d ≠ 0 := hh.1.1.2
  have hvxne : ∀ p : PQ, p ≠ 0 → R.vx p ≠ 0 := fun p hp => by
    rw [← R.toFF_ιA]; exact (_root_.map_ne_zero _).2 (ιA_ne hp)
  simp only [checkLinG, hsol, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hlen, hk⟩ := h
  set idx := gIdx n c.lc
  set l := cs.zip idx
  -- the derivative of each `xⁱvⱼ`, in coordinates
  have hW : ∀ ji, R.vx c.dw.E * R.vx δ ^ 2 * (R.eVal c.B (wElt n c.s c.lc ji))′ =
      ∑ k ∈ Finset.range n, R.vx (dcoord n c.dw (wElt n c.s c.lc ji) k) * R.bL c.B k := by
    intro ji
    have := congrArg R.toFF (deriv_val hd (wElt n c.s c.lc ji) hδ')
    rw [show (wElt n c.s c.lc ji).d = δ from rfl] at this
    rw [map_mul, map_mul, map_pow, R.toFF_ιA, R.toFF_ιA, R.toFF_deriv, R.toFF_val, map_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, R.toFF_ιA, R.toFF_bE]
  -- linear in the list
  have hlin : ∀ l' : List (ℚ × (ℕ × ℕ)),
      R.vx c.dw.E * R.vx δ ^ 2 * ((l'.map fun cj => algebraMap ℚ L cj.1 *
        R.eVal c.B (wElt n c.s c.lc cj.2)).sum)′ =
      ∑ k ∈ Finset.range n, (l'.map fun cj => algebraMap ℚ L cj.1 *
        R.vx (dcoord n c.dw (wElt n c.s c.lc cj.2) k)).sum * R.bL c.B k := by
    intro l'
    induction l' with
    | nil => simp
    | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons, map_add, mul_add, add_mul, Finset.sum_add_distrib, ← ih]
      congr 1
      rw [Derivation.leibniz, deriv_algebraMap_rat_L, smul_zero, add_zero, smul_eq_mul]
      rw [show R.vx c.dw.E * R.vx δ ^ 2 * (algebraMap ℚ L a.1 * (R.eVal c.B (wElt n c.s c.lc a.2))′) =
        algebraMap ℚ L a.1 * (R.vx c.dw.E * R.vx δ ^ 2 * (R.eVal c.B (wElt n c.s c.lc a.2))′) by ring,
        hW, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  -- the checked equations, in `L`
  have hvx_sum : ∀ (l' : List (ℚ × (ℕ × ℕ))) (f : ℕ × ℕ → PQ),
      R.vx ((l'.map fun cc => pC cc.1 * f cc.2).sum) =
        (l'.map fun cc => algebraMap ℚ L cc.1 * R.vx (f cc.2)).sum := by
    intro l' f
    induction l' with
    | nil => simp [GReal.vx]
    | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons, ← ih, R.vx_mul]
      rw [show ∀ p q : PQ, R.vx (p + q) = R.vx p + R.vx q from fun p q => by
        simp [GReal.vx, CPolynomial.toPoly_add]]
      congr 1
      simp [GReal.vx, pC, CPolynomial.C_toPoly]
  have hcheck : ∀ k < n, R.vx c.hw.r.d * (l.map fun cj => algebraMap ℚ L cj.1 *
      R.vx (dcoord n c.dw (wElt n c.s c.lc cj.2) k)).sum = R.vx (lget c.hw.r.c k) * (R.vx δ ^ 2 * R.vx c.dw.E) := by
    intro k hkn
    have h1 := congrArg R.vx (hk k hkn)
    rw [linCols, List.zip_map_right, List.map_map] at h1
    have h2 : (l.map ((fun cc => pC cc.1 * lget cc.2 k) ∘ Prod.map id fun ji =>
        (List.range n).map fun k => c.hw.r.d * dcoord n c.dw (wElt n c.s c.lc ji) k)) =
        l.map fun cc => pC cc.1 * (c.hw.r.d * dcoord n c.dw (wElt n c.s c.lc cc.2) k) := by
      refine List.map_congr_left fun cc _ => ?_
      simp [lget, List.getD_eq_getElem?_getD, hkn]
    rw [h2, hvx_sum l (fun ji => c.hw.r.d * dcoord n c.dw (wElt n c.s c.lc ji) k)] at h1
    have hr : lget (linRhs n c) k = lget c.hw.r.c k * (δ * δ * c.dw.E) := by
      simp [linRhs, lget, List.getD_eq_getElem?_getD, hkn, δ]
    rw [hr, R.vx_mul, R.vx_mul, R.vx_mul] at h1
    simp only [R.vx_mul, mul_left_comm _ (R.vx c.hw.r.d)] at h1
    rw [List.sum_map_mul_left] at h1
    rw [h1]; ring
  -- combine
  have hA : R.vx c.dw.E * R.vx δ ^ 2 ≠ 0 := mul_ne_zero (hvxne _ hE) (pow_ne_zero _ (hvxne _ hδ'))
  have hrd' := hvxne _ hrd
  apply mul_left_cancel₀ hA
  rw [hlin l, GReal.eVal, mul_div_assoc', Finset.mul_sum, eq_div_iff hrd', Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hkn => ?_
  have := hcheck k (Finset.mem_range.1 hkn)
  linear_combination (R.bL c.B k) * this

/-- **An accepted solution solves `Σ c (xⁱvⱼ)′ = r`** (through `checkCurveG`). -/
theorem GReal.lin_sol_deriv (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (cs : List ℚ) (hsol : c.lin = .sol cs)
    (h : checkLinG inp.C.n c = true) :
    (((cs.zip (gIdx inp.C.n c.lc)).map fun cj =>
      algebraMap ℚ L cj.1 * R.eVal c.B (wElt inp.C.n c.s c.lc cj.2)).sum)′ = R.eVal c.B c.hw.r := by
  letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  have hs := checkCurveG_supp hc
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true] at hs
  exact R.lin_sol_deriv_of c (toPoly_piPow_ne_zero hmax c.s.fins hs.1.1.1.2 c.lc.dexp) hh cs hsol h

/-- **GI-S7. Soundness:** every answer holds in every realization, for every producer. -/
theorem rischGC_sound (prod : GInput → GCert) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC prod inp).Holds R := by
  simp only [rischGC]
  set c := prod inp
  cases hc : checkCurveG inp c
  · simp [GResult.Holds]
  cases hs : checkSrcG inp c
  · simp [GResult.Holds]
  cases hh : checkHerm inp.C c.B c.dw c.g c.hw
  · simp [GResult.Holds]
  cases hn : checkNil inp.C c.mc c.hw.r c.k c.Q
  · simp [GResult.Holds]
  cases hi : checkResInf inp.C c
  · simp [GResult.Holds]
  cases hD : dInf inp.C c with
  | none => simp [GResult.Holds]
  | some mD =>
    cases hl : checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc
    · simp [hl, GResult.Holds]
    cases hlin : checkLinG inp.C.n c
    · simp [hl, hlin, GResult.Holds]
    simp only [hl, hlin, Bool.not_true, Bool.false_eq_true, ite_false]
    cases hsol : c.lin with
    | sol cs =>
      simp only [hsol]
      show R.gVal = (R.antider c)′
      rw [GReal.antider, hsol, map_add, R.lin_sol_deriv c hc hh cs hsol hlin]
      exact R.herm_sound c hc hs hh
    | incons lam =>
      simp only [hsol]
      show ¬ HasElementaryIntegralAnyConstants L R.gVal
      intro he
      have hg := R.herm_sound c hc hs hh
      have hr : HasElementaryIntegralAnyConstants L (R.eVal c.B c.hw.r) := by
        have := (hasElemAny_sub_deriv R.gVal (R.eVal c.B c.hw.h)).2 he
        rwa [hg, add_sub_cancel_left] at this
      obtain ⟨w, hw⟩ := residueFree_algebraic R c hc hh hn hi hr
      obtain ⟨a, cs, hwcs⟩ := antideriv_bound R c hc hh hn mD hD hl w hw
      have hd : checkDeriv inp.C c.B c.dw = true := by
        simp only [checkHerm, Bool.and_eq_true] at hh; exact hh.1.1.1.1.1
      refine checkLinG_incons_sound R c hc hd hh lam hsol hlin cs ?_
      rw [← hw, hwcs, map_add, R.const, zero_add]

/-- **GI-S10. Consistency:** two producers never give `integral` and `notElementary` on one input. -/
theorem rischGC_consistent (p₁ p₂ : GInput → GCert) (inp : GInput) (c₁ c₂ : GCert)
    (h₁ : rischGC p₁ inp = .integral c₁) (h₂ : rischGC p₂ inp = .notElementary c₂) : False := by
  have hc : checkCurveG inp (p₁ inp) = true := by
    cases hcc : checkCurveG inp (p₁ inp)
    · simp [rischGC, hcc] at h₁
    · rfl
  obtain ⟨L', _, _, _, _, ⟨R'⟩⟩ := exists_gReal (p₁ inp) hc
  have e₁ := rischGC_sound p₁ inp R'
  have e₂ := rischGC_sound p₂ inp R'
  rw [h₁] at e₁
  rw [h₂] at e₂
  exact e₂ (hasElementaryIntegral_of_eq_deriv e₁.symm).anyConstants

end Risch.GCInt
