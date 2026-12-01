import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M2.RB.PsiTrace
import Risch.AlgC.M2.B2

/-!
# ADR 0058 part B, B3: `trK` as a sum over roots, and the traces over a ℚ-place (M2-S19K)

* `trK_map`: through `σ : K →+* Ck`, `trK μ r = Σ_{σμ(θ)=0} Σ_{j<deg μ} σ(r_j)·θʲ` (`psGen`'s power sums,
  B2's `psGen_get`, `psGen_map`);
* `sum_trK_facs`: over the `K`-factors `μₖ` of a monic irreducible `μ` over ℚ,
  `σ(Σₖ trK μₖ (r mod μₖ)) = Σ_{μ(θ)=0} V(θ)` for `r = V mod μ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2

local notation "tp" => CPolynomial.toPoly

lemma psGen_size {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d N : ℕ) :
    (psGen cast a d N).size = N := by
  rw [psGen_eq_foldl]
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append]; simp [psStep]; exact ih

lemma msum_fsum {M : Type*} [AddCommMonoid M] {α : Type*} (s : Multiset α) (t : Finset ℕ) (f : ℕ → α → M) :
    (s.map fun θ => ∑ j ∈ t, f j θ).sum = ∑ j ∈ t, (s.map (f j)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Finset.sum_add_distrib]

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **`trK` is the sum over the roots** (through any `σ : K →+* Ck`), on the coefficients below `deg μ`. -/
theorem trK_map (σ : K →+* Ck) (μ r : Poly K) (hμ : μ.leadingCoeff = 1) :
    σ (trK μ r) = (((tp μ).map σ).roots.map fun θ =>
      ∑ j ∈ Finset.range μ.natDegree, σ (r.coeff j) * θ ^ j).sum := by
  let _ : Inhabited Ck := ⟨0⟩
  set d := μ.natDegree
  set a : Array K := ((List.range (d + 1)).map fun k => μ.coeff k).toArray with ha
  have hsize : d < a.size := by simp [a]
  have hps : ∀ j < d, σ ((powSumsK μ).getD j 0) = psumR ((tp μ).map σ) j := by
    intro j hj
    have h1 := psGen_map σ (fun q : ℚ => (q : K)) a d hsize d j hj
    have hsz := psGen_size (fun q : ℚ => (q : K)) a d d
    unfold powSumsK
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hj), Option.getD_some,
      ← getElem!_pos _ j (by rw [hsz]; exact hj), ← h1]
    have hfun : (fun q : ℚ => σ (q : K)) = fun q : ℚ => (q : Ck) := funext fun q => map_ratCast σ q
    rw [hfun]
    have hmon : (tp μ).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hμ]
    refine psGen_get _ (hmon.map _) (IsAlgClosed.splits _) _ d
      (by rw [natDegree_map]; exact (CPolynomial.natDegree_toPoly μ).symm) (fun i hi => ?_) d j hj
    rw [getElem!_pos (a.map _) i (by simp [a]; omega), Array.getElem_map]
    simp only [a, coeff_map, List.getElem_toArray, List.getElem_map, List.getElem_range]
    exact congrArg _ (CPolynomial.coeff_toPoly μ i)
  unfold trK
  simp only []
  rw [map_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [msum_fsum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Function.comp_apply, map_mul]
  rw [hps j (Finset.mem_range.1 hj), psumR, Multiset.sum_map_mul_left]

lemma toPoly_nred_monic {E : Type} [Field E] [DecidableEq E] {μ : Poly E} (hμ : μ.leadingCoeff = 1)
    (x : Poly E) : tp (nred μ x) = tp x %ₘ tp μ := by
  have hm : (tp μ).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hμ]
  rw [nred, Risch.GC.toPoly_mod_monic hm, Polynomial.mod_def, hm.leadingCoeff, inv_one, Polynomial.C_1,
    mul_one]

lemma eval_nred {E : Type} [Field E] [DecidableEq E] (φ : E →+* Ck) {μ : Poly E}
    (hμ : μ.leadingCoeff = 1) (x : Poly E) {θ : Ck} (hθ : ((tp μ).map φ).eval θ = 0) :
    ((tp (nred μ x)).map φ).eval θ = ((tp x).map φ).eval θ := by
  have hm : (tp μ).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hμ]
  conv_rhs => rw [← Polynomial.modByMonic_add_div (tp x) (tp μ)]
  rw [toPoly_nred_monic hμ, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hθ, zero_mul,
    add_zero]

/-- `trK` of a reduced polynomial: the sum of its values at the roots. -/
lemma trK_nred_map (σ : K →+* Ck) {μ : Poly K} (hμ : μ.leadingCoeff = 1)
    (hirr : Irreducible (tp μ)) (x : Poly K) :
    σ (trK μ (nred μ x)) = (((tp μ).map σ).roots.map fun θ => ((tp x).map σ).eval θ).sum := by
  rw [trK_map σ μ _ hμ]
  congr 1
  refine Multiset.map_congr rfl fun θ hθ => ?_
  have hm : (tp μ).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hμ]
  have hθ' : ((tp μ).map σ).eval θ = 0 := (mem_roots (hm.map σ).ne_zero).1 hθ
  rw [← eval_nred σ hμ x hθ']
  have hdeg : ((tp (nred μ x)).map σ).natDegree < μ.natDegree := by
    rw [natDegree_map, toPoly_nred_monic hμ, CPolynomial.natDegree_toPoly]
    exact natDegree_modByMonic_lt _ hm hirr.ne_one
  rw [eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_map, ← CPolynomial.coeff_toPoly]

lemma msum_list_map {α : Type*} (L : List α) (Rt : α → Multiset Ck) (G : Ck → Ck) :
    (L.map fun a => ((Rt a).map G).sum).sum = ((L.map Rt).sum.map G).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Multiset.map_add, Multiset.sum_add]

/-- **The traces over the `K`-factors of a ℚ-place's `μ`** are the sum over all roots of `μ`. -/
theorem sum_trK_facs (Fs : FactorSystem K) (σ : K →+* Ck) {μ : PQ} (hμ : μ.leadingCoeff = 1)
    (hirr : Irreducible (tp μ)) (r : PQ) :
    σ (((b2_facs Fs (mapP μ)).map fun μk => trK μk (nred μk (mapP r))).sum) =
      (((tp μ).map (algebraMap ℚ Ck)).roots.map fun θ => (tp r).eval₂ (algebraMap ℚ Ck) θ).sum := by
  have hne := b2_mapP_ne_zero (K := K) hμ
  have hcast : σ.comp (Rat.castHom K) = algebraMap ℚ Ck := RingHom.ext_rat _ _
  rw [map_list_sum, List.map_map]
  have hterm : ∀ μk ∈ b2_facs Fs (mapP μ), (σ ∘ fun μk => trK μk (nred μk (mapP r))) μk =
      (((tp μk).map σ).roots.map fun θ => (tp r).eval₂ (algebraMap ℚ Ck) θ).sum := by
    intro μk hμk
    simp only [Function.comp_apply]
    rw [trK_nred_map σ (b2_facs_lc Fs hne hμk) (b2_facs_irr Fs hne hμk)]
    congr 1
    refine Multiset.map_congr rfl fun θ _ => ?_
    rw [ebc_toPoly_mapP, Polynomial.map_map, hcast, eval_map]
  rw [List.map_congr_left hterm, msum_list_map]
  congr 2
  have hprod := b2_facs_prod Fs hne (b2_lc_mapP hμ) (b2_sqfree_mapP hirr)
  have h0 : (0 : Ck[X]) ∉ (b2_facs Fs (mapP μ)).map fun μk => (tp μk).map σ := by
    intro h
    obtain ⟨μk, hμk, he⟩ := List.mem_map.1 h
    have hm : (tp μk).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, b2_facs_lc Fs hne hμk]
    exact (hm.map σ).ne_zero he
  have e1 : ((b2_facs Fs (mapP μ)).map fun a => ((tp a).map σ).roots) =
      (((b2_facs Fs (mapP μ)).map fun μk => (tp μk).map σ)).map Polynomial.roots := by
    rw [List.map_map]; rfl
  have e2 : ((b2_facs Fs (mapP μ)).map fun μk => (tp μk).map σ) =
      ((b2_facs Fs (mapP μ)).map tp).map (Polynomial.map σ) := by
    rw [List.map_map]; rfl
  have e3 : ∀ L : List Ck[X], (L.map Polynomial.roots).sum = (↑L : Multiset Ck[X]).bind Polynomial.roots := by
    intro L; induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih, ← Multiset.cons_coe, Multiset.cons_bind]
  rw [e1, e3, ← Polynomial.roots_list_prod _ h0, e2, ← Polynomial.map_list_prod, ← hprod, ebc_toPoly_mapP,
    Polynomial.map_map, hcast]

end Risch.AlgC.M2
