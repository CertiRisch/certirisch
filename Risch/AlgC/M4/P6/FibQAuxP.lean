import Risch.AlgC.M4.P6.SuppAuxP
import Risch.AlgC.M4.P6.Fibre

/-!
# ADR 0062 P6-S1 for `supportP`: bridges for the fibres over `ℚ`

- `fx_ne_zero_of_smooth`: at a point of `F` over `ℚ[z]/(μ)` with `F_y = 0`, `F_x ≠ 0` (smoothness over `ℚ̄`, through
  an embedding, as `exists_placeW_P`);
- `deriv_gH0`: `g₀′(a) = F_x(a, b)` for `g₀ = F(·, b)`;
- `fibAtQ_map`: `F(a, Y)` over the residue field is the image of `fibAtQ C a`;
- `mult_of_factors`: the exact multiplicity of a root of one factor of a factorization over `ℚ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

section Gen

variable {E : Type} [Field E]

/-- `g₀′(a) = F_x(a, b)`, `g₀ = F(·, b)`. -/
lemma deriv_gH0 (F : E[X][X]) (a b : E) : (derivative (gH F b 0)).eval a = evalAt (dXL F) a b := by
  rw [evalAt, map_evalRingHom_eval, gH, hasseDeriv_zero, LinearMap.id_apply]
  show eval a (derivative (F.eval (Polynomial.C b))) = eval a ((dXL F).eval (Polynomial.C b))
  congr 1
  rw [dXL, Polynomial.eval_eq_sum, Polynomial.sum_def, derivative_sum, eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.C_pow, derivative_mul, derivative_C, mul_zero, add_zero, eval_monomial, Polynomial.C_pow]

end Gen

variable {W : Type} [Inhabited W]

/-- **`F_x ≠ 0` at a singular-in-`y` point** (smoothness over `ℚ̄`). -/
lemma fx_ne_zero_of_smooth (D : Curve ℚ)
    (hsm : SmoothProjP D.n (D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (μ : PQ) [Fact (Irreducible (tp μ))] (a₀ b₀ : Risch.GC.K.Kμ μ)
    (h0 : ((Fμ D μ).map (evalRingHom a₀)).eval b₀ = 0)
    (hy : (derivative ((Fμ D μ).map (evalRingHom a₀))).eval b₀ = 0) :
    (derivative (gH (Fμ D μ) b₀ 0)).eval a₀ ≠ 0 := by
  rw [deriv_gH0]
  have hμirr : Irreducible (tp μ) := Fact.out
  have : FiniteDimensional ℚ (Risch.GC.K.Kμ μ) := (AdjoinRoot.powerBasis hμirr.ne_zero).finite
  let ψ : Risch.GC.K.Kμ μ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  set ψr : Risch.GC.K.Kμ μ →+* AlgebraicClosure ℚ := ψ.toRingHom with hψr
  have hF' : D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))) = (Fμ D μ).map (mapRingHom ψr) := by
    rw [Fμ, Polynomial.map_map, Polynomial.mapRingHom_comp, hψr]
    congr 2
    exact (AlgHom.comp_algebraMap ψ).symm
  have h0' : evalAt (D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))) (ψr a₀) (ψr b₀) = 0 := by
    rw [hF', evalAt_mapP]
    rw [show evalAt (Fμ D μ) a₀ b₀ = 0 from h0, map_zero]
  rcases hsm.1 _ _ h0' with hdx | hdy
  · rw [hF', dXL_mapP, evalAt_mapP] at hdx
    exact fun h => hdx (by rw [h, map_zero])
  · rw [hF', derivative_mapP, evalAt_mapP] at hdy
    exfalso; apply hdy
    rw [show evalAt (derivative (Fμ D μ)) a₀ b₀ = 0 by
      rw [evalAt, ← Polynomial.derivative_map]; exact hy, map_zero]

/-- **Smoothness over `π` (ADR 0065 C2, amendment A).** At every point over a root of `π` where `F` and `F_y` vanish,
`F_x ≠ 0`. `SmoothProjP` gives it at every `π` (`locSmooth_of_smooth`); on C2's θ-model it comes from A-S6. -/
def LocSmooth (D : Curve ℚ) (π : PQ) : Prop :=
  ∀ (μ : PQ) (_ : Fact (Irreducible (tp μ))) (a₀ b₀ : Risch.GC.K.Kμ μ), Polynomial.aeval a₀ (tp π) = 0 →
    ((Fμ D μ).map (evalRingHom a₀)).eval b₀ = 0 → (derivative ((Fμ D μ).map (evalRingHom a₀))).eval b₀ = 0 →
    (derivative (gH (Fμ D μ) b₀ 0)).eval a₀ ≠ 0

lemma locSmooth_of_smooth (D : Curve ℚ)
    (hsm : SmoothProjP D.n (D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) (π : PQ) :
    LocSmooth D π := fun μ hμ a₀ b₀ _ h0 hy => by
  haveI := hμ
  exact fx_ne_zero_of_smooth D hsm μ a₀ b₀ h0 hy

/-- `tp` of `fibAtQ`. -/
lemma tp_fibAtQ (D : Curve ℚ) (a : ℚ) :
    tp (fibAtQ D a) = ∑ i ∈ Finset.range (D.n + 1), Polynomial.C ((tp (Risch.GC.K.coefA D i)).eval a) * X ^ i := by
  rw [fibAtQ]
  have htp : ∀ (l : List PQ), tp l.sum = (l.map tp).sum := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => rw [List.sum_cons, CPolynomial.toPoly_add, ih, List.map_cons, List.sum_cons]
  rw [htp, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pXK]
  rw [show tp (pC ((Risch.GC.K.coefA D i).eval a)) = Polynomial.C ((Risch.GC.K.coefA D i).eval a) from
    CPolynomial.C_toPoly _,
    show tp (pX : PQ) = X from CPolynomial.X_toPoly, CPolynomial.eval_toPoly]

/-- **`F(a, Y)` over the residue field** is the image of `fibAtQ D a`. -/
lemma fibAtQ_map (D : Curve ℚ) (μ : PQ) [Fact (Irreducible (tp μ))] (a : ℚ) :
    (Fμ D μ).map (evalRingHom (algebraMap ℚ (Risch.GC.K.Kμ μ) a)) = (tp (fibAtQ D a)).map (algebraMap ℚ (Risch.GC.K.Kμ μ)) := by
  rw [tp_fibAtQ, Fμ, ← Risch.G5.K.sum_coefA D]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    coe_mapRingHom, coe_evalRingHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
  rfl

/-- Keys of a duplicate-free list: the filter by a key sums to its value. -/
lemma sum_filter_key {α : Type*} [DecidableEq α] (L : List (α × ℕ)) (hnd : (L.map (·.1)).Nodup) (x : α × ℕ)
    (hx : x ∈ L) : ((L.filter fun y => decide (y.1 = x.1)).map (·.2)).sum = x.2 := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons]
      have : L.filter (fun y' => decide (y'.1 = x.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht h
        exact hnd.1 (by rw [← of_decide_eq_true h]; exact List.mem_map.2 ⟨t, ht, rfl⟩)
      rw [this]; simp
    · have hne : z.1 ≠ x.1 := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
      rw [List.filter_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 hx

/-- **The exact multiplicity from a factorization over `ℚ`.** If `f = c · Π gⱼ^{eⱼ}` over `ℚ` (distinct monic
irreducibles) and `η ∈ E` is a root of `gᵢ`, then over `E`, `η` is a root of `f` of multiplicity exactly `eᵢ`. -/
lemma mult_of_factors {E : Type} [Field E] [CharZero E] [Algebra ℚ E] (f : PQ) (c : ℚ) (hc : c ≠ 0)
    (gs : List (PQ × ℕ)) (hf : tp f = Polynomial.C c * (gs.map fun ge => tp ge.1 ^ ge.2).prod)
    (hnd : (gs.map (·.1)).Nodup) (hgs : ∀ ge ∈ gs, ge.1.leadingCoeff = 1 ∧ Irreducible (tp ge.1))
    (gi : PQ × ℕ) (hgi : gi ∈ gs) (η : E) (hη : ((tp gi.1).map (algebraMap ℚ E)).eval η = 0) :
    (∀ j < gi.2, (taylor η ((tp f).map (algebraMap ℚ E))).coeff j = 0) ∧
      (taylor η ((tp f).map (algebraMap ℚ E))).coeff gi.2 ≠ 0 := by
  classical
  have hroot : ∀ ge ∈ gs, ((tp ge.1).map (algebraMap ℚ E)).eval η = 0 ↔ ge.1 = gi.1 := by
    intro ge hge
    refine ⟨fun h => ?_, fun h => by rw [h]; exact hη⟩
    have hm : ∀ g : PQ, g.leadingCoeff = 1 → (tp g).Monic := fun g hg => by
      rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hg
    have h1 := minpoly.eq_of_irreducible_of_monic (hgs ge hge).2
      (by rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at h) (hm _ (hgs ge hge).1)
    have h2 := minpoly.eq_of_irreducible_of_monic (hgs gi hgi).2
      (by rwa [Polynomial.eval_map, ← Polynomial.aeval_def] at hη) (hm _ (hgs gi hgi).1)
    exact CPolynomial.toPoly_injective (h1.trans h2.symm)
  set L := gs.map fun ge => ((tp ge.1).map (algebraMap ℚ E), ge.2) with hL
  obtain ⟨h, hh, hh0⟩ := list_split η L (fun ge hge h0 => by
    obtain ⟨ge', hge', rfl⟩ := List.mem_map.1 hge
    simp only at h0 ⊢
    have hsep : (tp ge'.1).Separable := (hgs ge' hge').2.separable
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    rw [Polynomial.eval_map, ← Polynomial.aeval_def] at h0
    exact hsep.aeval_derivative_ne_zero h0)
  have hfilt : ((L.filter fun ge => decide (ge.1.eval η = 0)).map (·.2)).sum = gi.2 := by
    rw [hL, List.filter_map, List.map_map]
    have : (gs.filter ((fun ge => decide (ge.1.eval η = 0)) ∘ fun ge : PQ × ℕ =>
        ((tp ge.1).map (algebraMap ℚ E), ge.2))) = gs.filter fun y => decide (y.1 = gi.1) :=
      List.filter_congr fun ge hge => by rw [Function.comp_apply, decide_eq_decide]; exact hroot ge hge
    rw [this]
    exact sum_filter_key gs hnd gi hgi
  rw [hfilt] at hh
  refine taylor_split _ (Polynomial.C (algebraMap ℚ E c) * h) η gi.2 ?_ (by
    rw [eval_mul, eval_C]; exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ E).injective).2 hc) hh0)
  rw [hf, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod, List.map_map]
  have : ((gs.map fun ge => tp ge.1 ^ ge.2).map (Polynomial.map (algebraMap ℚ E))) =
      L.map fun ge => ge.1 ^ ge.2 := by
    rw [hL, List.map_map, List.map_map]
    exact List.map_congr_left fun ge _ => by simp [Polynomial.map_pow]
  rw [List.map_map] at this
  rw [this, hh]; ring

end Risch.AlgC.M4.P6
