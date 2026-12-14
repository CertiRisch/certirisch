import Risch.GC.C4.ResFin

/-!
# ADR 0065 C4-S4/S5 at infinity, the polynomial step

`R_∞`'s pure part `normPoly zs` (D3 after the readings): over `ℚ̄` it is `Π_{(μ,u) ∈ zs} Π_{μ(θ)=0} (Z − u(θ))`
(`normPoly_map`, with every `μ` monic), so **its roots are the conjugates `u(θ)`** (`normPoly_root_iff`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure ℚ

/-- `N(Z − u)` over `ℚ̄`: `Π_{μ(θ)=0} (Z − u(θ))`. -/
noncomputable def PN (μ u : PQ) : Qb[X] :=
  ((((tp μ).map (algebraMap ℚ Qb)).roots).map fun θ => X - Polynomial.C (Polynomial.aeval θ (tp u))).prod

/-- D3's pure part: the interpolated norm product, made monic. -/
def normPoly (zs : List (PQ × PQ)) : PQ :=
  let D := (zs.map fun p => p.1.natDegree).sum
  let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
    (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod)
  pC (p.leadingCoeff)⁻¹ * p

lemma monic_lprod : ∀ l : List Qb[X], (∀ f ∈ l, f.Monic) → l.prod.Monic
  | [], _ => monic_one
  | f :: l, h => by
    rw [List.prod_cons]
    exact (h f List.mem_cons_self).mul (monic_lprod l fun g hg => h g (List.mem_cons_of_mem _ hg))

lemma natDegree_lprod : ∀ l : List Qb[X], (∀ f ∈ l, f.Monic) → l.prod.natDegree = (l.map natDegree).sum
  | [], _ => by simp
  | f :: l, h => by
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      (h f List.mem_cons_self).natDegree_mul (monic_lprod l fun g hg => h g (List.mem_cons_of_mem _ hg)),
      natDegree_lprod l fun g hg => h g (List.mem_cons_of_mem _ hg)]

lemma PN_monic (μ u : PQ) : (PN μ u).Monic :=
  monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _

lemma PN_natDegree {μ : PQ} (hμm : (tp μ).Monic) (u : PQ) : (PN μ u).natDegree = μ.natDegree := by
  rw [PN, natDegree_multiset_prod_of_monic _ fun f hf => by
    obtain ⟨θ, -, rfl⟩ := Multiset.mem_map.1 hf; exact monic_X_sub_C _]
  simp only [Multiset.map_map, Function.comp_apply, natDegree_X_sub_C, Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul, mul_one, IsAlgClosed.card_roots_eq_natDegree, hμm.natDegree_map, natDegree_cp]

/-- **`normAt` is `N(z − u)`**, for `μ` monic. -/
theorem normAt_map {μ : PQ} (hμm : (tp μ).Monic) (u : PQ) (z : ℚ) :
    algebraMap ℚ Qb (normAt μ u z) = (PN μ u).eval (algebraMap ℚ Qb z) := by
  have hc : ∀ p : PQ, p.coeff = (tp p).coeff := fun p => funext (CPolynomial.coeff_toPoly p)
  rw [normAt, hc, hc, resGE_eq, ← Polynomial.resultant_map_map]
  have hdμ : μ.natDegree = ((tp μ).map (algebraMap ℚ Qb)).natDegree := by
    rw [hμm.natDegree_map, natDegree_cp]
  have key := Polynomial.resultant_eq_prod_eval ((tp μ).map (algebraMap ℚ Qb)) ((tp (pC z - u)).map (algebraMap ℚ Qb))
    (pC z - u).natDegree (by rw [natDegree_map, natDegree_cp]) (IsAlgClosed.splits _)
  rw [(hμm.map _).leadingCoeff, one_pow, one_mul] at key
  rw [hdμ, key, PN, Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun θ _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_sub, tp_pC, Polynomial.map_sub, Polynomial.map_C, eval_sub,
    eval_C, eval_X, Polynomial.eval_map, Polynomial.aeval_def]

/-- **`normPoly` over `ℚ̄`**, for every `μ` monic. -/
theorem normPoly_map (zs : List (PQ × PQ)) (hm : ∀ p ∈ zs, (tp p.1).Monic) :
    (tp (normPoly zs)).map (algebraMap ℚ Qb) = (zs.map fun p => PN p.1 p.2).prod := by
  classical
  set D := (zs.map fun p => p.1.natDegree).sum
  set Q := (zs.map fun p => PN p.1 p.2).prod
  have hQm : Q.Monic := monic_lprod _ fun f hf => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf; exact PN_monic _ _
  have hQd : Q.natDegree = D := by
    rw [natDegree_lprod _ fun f hf => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf; exact PN_monic _ _, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p hp => PN_natDegree (hm p hp) p.2)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) (Finset.range (D + 1)) := fun a _ b _ h => Nat.cast_injective h
  set I := Lagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
    (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod)
  have hI : tp (CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
      (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod)) = I :=
    CompPoly.CPolynomial.CLagrange.cinterpolate_eq_interpolate
  have hIdeg : I.degree < (D + 1 : ℕ) := by
    have := Lagrange.degree_interpolate_lt (s := Finset.range (D + 1)) (v := fun i : ℕ => (i : ℚ))
      (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod) hinj
    rwa [Finset.card_range] at this
  have hIQ : I.map (algebraMap ℚ Qb) = Q := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.range (D + 1)).image fun i : ℕ => (i : Qb))
      ?_ fun x hx => ?_
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · rw [degree_map]; exact hIdeg
      · rw [degree_eq_natDegree hQm.ne_zero, hQd]
        exact_mod_cast Nat.lt_succ_self D
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Polynomial.eval_natCast_map, Lagrange.eval_interpolate_at_node _ hinj hi, map_list_prod, List.map_map,
        Polynomial.eval_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
      simp only [Function.comp_apply]
      rw [normAt_map (hm p hp), map_natCast]
  have hlc : I.leadingCoeff = 1 := by
    apply (algebraMap ℚ Qb).injective
    rw [← Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ Qb).injective, hIQ, hQm.leadingCoeff, map_one]
  change (tp (pC (CPolynomial.leadingCoeff (CPolynomial.CLagrange.interpolate (Finset.range (D + 1))
    (fun i : ℕ => (i : ℚ)) (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod)))⁻¹ *
    CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : ℚ))
      (fun i => (zs.map fun p => normAt p.1 p.2 (i : ℚ)).prod))).map (algebraMap ℚ Qb) = Q
  rw [CPolynomial.toPoly_mul, tp_pC, CPolynomial.leadingCoeff_toPoly, hI, hlc, inv_one, map_one, one_mul, hIQ]

/-- `normPoly` is monic. -/
theorem normPoly_monic (zs : List (PQ × PQ)) (hm : ∀ p ∈ zs, (tp p.1).Monic) : (tp (normPoly zs)).Monic := by
  have h := congrArg Polynomial.leadingCoeff (normPoly_map zs hm)
  rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ Qb).injective,
    (monic_lprod _ fun f hf => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf; exact PN_monic _ _).leadingCoeff] at h
  exact (algebraMap ℚ Qb).injective (by rw [h, map_one])

/-- **The roots of `normPoly`** are the conjugates `u(θ)`. -/
theorem normPoly_root_iff (zs : List (PQ × PQ)) (hm : ∀ p ∈ zs, (tp p.1).Monic) (z : Qb) :
    Polynomial.aeval z (tp (normPoly zs)) = 0 ↔
      ∃ p ∈ zs, ∃ θ : Qb, Polynomial.aeval θ (tp p.1) = 0 ∧ z = Polynomial.aeval θ (tp p.2) := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, normPoly_map zs hm, Polynomial.eval_list_prod,
    List.prod_eq_zero_iff, List.map_map]
  constructor
  · intro h
    obtain ⟨p, hp, h0⟩ := List.mem_map.1 h
    simp only [Function.comp_apply, PN, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.map_map] at h0
    obtain ⟨θ, hθ, h0⟩ := Multiset.mem_map.1 h0
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at h0
    rw [Polynomial.mem_roots ((hm p hp).map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def] at hθ
    exact ⟨p, hp, θ, hθ, h0⟩
  · rintro ⟨p, hp, θ, hθ, rfl⟩
    refine List.mem_map.2 ⟨p, hp, ?_⟩
    simp only [Function.comp_apply, PN, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map]
    refine Multiset.mem_map.2 ⟨θ, ?_, by simp⟩
    rw [Polynomial.mem_roots ((hm p hp).map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hθ

end Risch.GC.C4
