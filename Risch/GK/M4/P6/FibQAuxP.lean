import Risch.GK.M4.P6.SupportP
import Risch.Algebraic.Generic.AlgC.M4.P6.BranchH
import Risch.Algebraic.Generic.AlgC.M4.P6.FibQAuxP
import Risch.Algebraic.Generic.AlgC.M4.P6.SuppAuxP

/-!
# ADR 0065 GK group 3 (over a field `K`): bridges for the fibres over a linear `π`

Ported from `Risch/AlgC/M4/P6/FibQAuxP.lean` (ADR 0065 §28.49, route R): the declarations M4's linear fibre and C2's
θ-model smoothness use that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and proofs. Reused
generic twins: `sum_filter_key`, `list_split`, `taylor_split`, `deriv_gH0` (already over any field). The ℚ file is
unchanged. Its original description follows.

- `LocSmooth`: at every point over a root of `π` where `F` and `F_y` vanish, `F_x ≠ 0`;
- `fibAtQ_map`: `F(a, Y)` over the residue field is the image of `fibAtQ C a`;
- `mult_of_factors`: the exact multiplicity of a root of one factor of a factorization over `ℚ`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K
open Risch.AlgC.M4.P6 (Fμ gH sum_filter_key list_split taylor_split)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **Smoothness over `π` (ADR 0065 C2, amendment A).** At every point over a root of `π` where `F` and `F_y` vanish,
`F_x ≠ 0`. On C2's θ-model it comes from A-S6 (`thetaCurve_locSmooth`). -/
def LocSmooth (D : Curve K) (π : Poly K) : Prop :=
  ∀ (μ : Poly K) (_ : Fact (Irreducible (tp μ))) (a₀ b₀ : Risch.GC.K.Kμ μ), Polynomial.aeval a₀ (tp π) = 0 →
    ((Fμ D μ).map (evalRingHom a₀)).eval b₀ = 0 → (derivative ((Fμ D μ).map (evalRingHom a₀))).eval b₀ = 0 →
    (derivative (gH (Fμ D μ) b₀ 0)).eval a₀ ≠ 0

/-- `tp` of `fibAtQ`. -/
lemma tp_fibAtQ (D : Curve K) (a : K) :
    tp (fibAtQ D a) = ∑ i ∈ Finset.range (D.n + 1), Polynomial.C ((tp (Risch.GC.K.coefA D i)).eval a) * X ^ i := by
  rw [fibAtQ]
  have htp : ∀ (l : List (Poly K)), tp l.sum = (l.map tp).sum := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => rw [List.sum_cons, CPolynomial.toPoly_add, ih, List.map_cons, List.sum_cons]
  rw [htp, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pXK]
  rw [show tp (pCK ((Risch.GC.K.coefA D i).eval a)) = Polynomial.C ((Risch.GC.K.coefA D i).eval a) from
    CPolynomial.C_toPoly _, CPolynomial.X_toPoly, CPolynomial.eval_toPoly]

/-- **`F(a, Y)` over the residue field** is the image of `fibAtQ D a`. -/
lemma fibAtQ_map (D : Curve K) (μ : Poly K) [Fact (Irreducible (tp μ))] (a : K) :
    (Fμ D μ).map (evalRingHom (algebraMap K (Risch.GC.K.Kμ μ) a)) =
      (tp (fibAtQ D a)).map (algebraMap K (Risch.GC.K.Kμ μ)) := by
  rw [tp_fibAtQ, Fμ, ← Risch.G5.K.sum_coefA D]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    coe_mapRingHom, coe_evalRingHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
  rfl

/-- **The exact multiplicity from a factorization over `K`.** If `f = c · Π gⱼ^{eⱼ}` over `K` (distinct monic
irreducibles) and `η ∈ E` is a root of `gᵢ`, then over `E`, `η` is a root of `f` of multiplicity exactly `eᵢ`. -/
lemma mult_of_factors {E : Type} [Field E] [Algebra K E] (f : Poly K) (c : K) (hc : c ≠ 0)
    (gs : List (Poly K × ℕ)) (hf : tp f = Polynomial.C c * (gs.map fun ge => tp ge.1 ^ ge.2).prod)
    (hnd : (gs.map (·.1)).Nodup) (hgs : ∀ ge ∈ gs, ge.1.leadingCoeff = 1 ∧ Irreducible (tp ge.1))
    (gi : Poly K × ℕ) (hgi : gi ∈ gs) (η : E) (hη : ((tp gi.1).map (algebraMap K E)).eval η = 0) :
    (∀ j < gi.2, (taylor η ((tp f).map (algebraMap K E))).coeff j = 0) ∧
      (taylor η ((tp f).map (algebraMap K E))).coeff gi.2 ≠ 0 := by
  classical
  have hroot : ∀ ge ∈ gs, ((tp ge.1).map (algebraMap K E)).eval η = 0 ↔ ge.1 = gi.1 := by
    intro ge hge
    refine ⟨fun h => ?_, fun h => by rw [h]; exact hη⟩
    have hm : ∀ g : Poly K, g.leadingCoeff = 1 → (tp g).Monic := fun g hg => by
      rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hg
    have h1 := minpoly.eq_of_irreducible_of_monic (hgs ge hge).2
      (by rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at h) (hm _ (hgs ge hge).1)
    have h2 := minpoly.eq_of_irreducible_of_monic (hgs gi hgi).2
      (by rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at hη) (hm _ (hgs gi hgi).1)
    exact CPolynomial.toPoly_injective (h1.trans h2.symm)
  set L := gs.map fun ge => ((tp ge.1).map (algebraMap K E), ge.2) with hL
  obtain ⟨h, hh, hh0⟩ := list_split η L (fun ge hge h0 => by
    obtain ⟨ge', hge', rfl⟩ := List.mem_map.1 hge
    simp only at h0 ⊢
    have hsep : (tp ge'.1).Separable := (hgs ge' hge').2.separable
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    rw [Polynomial.eval_map, ← Polynomial.aeval_def] at h0
    exact hsep.aeval_derivative_ne_zero h0)
  have hfilt : ((L.filter fun ge => decide (ge.1.eval η = 0)).map (·.2)).sum = gi.2 := by
    rw [hL, List.filter_map, List.map_map]
    have : (gs.filter ((fun ge => decide (ge.1.eval η = 0)) ∘ fun ge : Poly K × ℕ =>
        ((tp ge.1).map (algebraMap K E), ge.2))) = gs.filter fun y => decide (y.1 = gi.1) :=
      List.filter_congr fun ge hge => by rw [Function.comp_apply, decide_eq_decide]; exact hroot ge hge
    rw [this]
    exact sum_filter_key gs hnd gi hgi
  rw [hfilt] at hh
  refine taylor_split _ (Polynomial.C (algebraMap K E c) * h) η gi.2 ?_ (by
    rw [eval_mul, eval_C]; exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K E).injective).2 hc) hh0)
  rw [hf, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod, List.map_map]
  have : ((gs.map fun ge => tp ge.1 ^ ge.2).map (Polynomial.map (algebraMap K E))) =
      L.map fun ge => ge.1 ^ ge.2 := by
    rw [hL, List.map_map, List.map_map]
    exact List.map_congr_left fun ge _ => by simp [Polynomial.map_pow]
  rw [List.map_map] at this
  rw [this, hh]; ring

end Risch.GK.M4.P6
