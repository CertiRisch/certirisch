import Risch.AlgC.M4.P6.SupportP

/-!
# ADR 0062 P6-S1 for `supportP`: generic lemmas

- `list_split`, `taylor_split`: if `f = Π gⱼ^{eⱼ}` and `η` is a simple root of `gᵢ` and a root of no other `gⱼ`, then `η`
  is a root of `f` of multiplicity exactly `eᵢ` (in the Taylor form `placeP`'s hypotheses read);
- `checkFibreK_of_parts`: a fibre passes `checkFibreK` from its parts.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

section Mult

variable {E : Type} [Field E]

/-- Splitting off a simple root. -/
lemma split_simple (g : E[X]) (η : E) (hg : g.eval η = 0) (hsep : (derivative g).eval η ≠ 0) :
    ∃ q : E[X], g = (X - C η) * q ∧ q.eval η ≠ 0 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hg
  refine ⟨q, hq, fun h0 => hsep ?_⟩
  rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  simp [h0]

open Classical in
/-- **Splitting a product at `η`.** -/
lemma list_split (η : E) (L : List (E[X] × ℕ))
    (hL : ∀ ge ∈ L, ge.1.eval η = 0 → (derivative ge.1).eval η ≠ 0) :
    ∃ h : E[X], (L.map fun ge => ge.1 ^ ge.2).prod =
      (X - C η) ^ ((L.filter fun ge => decide (ge.1.eval η = 0)).map (·.2)).sum * h ∧ h.eval η ≠ 0 := by
  induction L with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons ge L ih =>
    obtain ⟨h, hh, hh0⟩ := ih fun ge' hge' => hL ge' (List.mem_cons_of_mem _ hge')
    by_cases hr : ge.1.eval η = 0
    · obtain ⟨q, hq, hq0⟩ := split_simple ge.1 η hr (hL ge (List.mem_cons_self ..) hr)
      refine ⟨q ^ ge.2 * h, ?_, by rw [eval_mul, eval_pow]; exact mul_ne_zero (pow_ne_zero _ hq0) hh0⟩
      rw [List.map_cons, List.prod_cons, hh, List.filter_cons_of_pos (by simpa using hr), List.map_cons,
        List.sum_cons, hq, mul_pow, pow_add]
      ring
    · refine ⟨ge.1 ^ ge.2 * h, ?_, by rw [eval_mul, eval_pow]; exact mul_ne_zero (pow_ne_zero _ hr) hh0⟩
      rw [List.map_cons, List.prod_cons, hh, List.filter_cons_of_neg (by simpa using hr)]
      ring

/-- **The Taylor form of an exact multiplicity.** -/
lemma taylor_split (f h : E[X]) (η : E) (e : ℕ) (hf : f = (X - C η) ^ e * h) (hh : h.eval η ≠ 0) :
    (∀ j < e, (taylor η f).coeff j = 0) ∧ (taylor η f).coeff e ≠ 0 := by
  have ht : taylor η f = X ^ e * taylor η h := by
    rw [hf, taylor_apply, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, ← taylor_apply]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [ht, coeff_X_pow_mul', if_neg (by omega)]
  · rw [ht, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, taylor_coeff_zero]; exact hh

end Mult

section Parts

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **A fibre passes `checkFibreK` from its parts.** -/
lemma checkFibreK_of_parts (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W)
    (hpl : ∀ w ∈ fw.places, checkPlaceK S C B fw.π w = true ∧ w.μ.natDegree % fw.π.natDegree = 0)
    (hsum : (fw.places.map fun w => w.e * (w.μ.natDegree / fw.π.natDegree)).sum = C.n)
    (hlen : ((List.range fw.places.length).flatMap fun i =>
      ((List.range fw.places.length).filter (i < ·)).map fun j => (i, j)).length = fw.sep.length)
    (hsep : ∀ x ∈ ((List.range fw.places.length).flatMap fun i =>
        ((List.range fw.places.length).filter (i < ·)).map fun j => (i, j)).zip fw.sep,
      let wi := fw.places.getD x.1.1 default
      let wj := fw.places.getD x.1.2 default
      let Ti := max (wi.M + 1) (wi.ys.length + 1)
      let Tj := max (wj.M + 1) (wj.ys.length + 1)
      sord wi.μ Ti (wi.elemSeries C B Ti x.2).2 + 1 < wi.ys.length ∧
        sord wi.μ Ti (wi.elemSeries C B Ti x.2).1 > sord wi.μ Ti (wi.elemSeries C B Ti x.2).2 ∧
        sord wj.μ Tj (wj.elemSeries C B Tj x.2).2 < wj.ys.length ∧
        sord wj.μ Tj (wj.elemSeries C B Tj x.2).1 = sord wj.μ Tj (wj.elemSeries C B Tj x.2).2) :
    checkFibreK S C B fw = true := by
  unfold checkFibreK
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun w hw => ?_, hsum⟩, hlen⟩, fun x hx => ?_⟩
  · exact ⟨(hpl w hw).1, (hpl w hw).2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hsep x hx
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

end Parts

end Risch.AlgC.M4.P6
