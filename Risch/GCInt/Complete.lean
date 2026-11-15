import Risch.GCInt.Fam
import Risch.GCInt.ResInf

/-!
# ADR 0032 stage GI3: "no zeros or poles at the family ⇒ constant", the generic algebra

`coeff_minpoly_mem` (generic): `n = [L : K]` distinct embeddings `σᵢ : L → F` agreeing on `K` (as
`τ`) make `τ(minpoly_K w)` split, with roots among the `σᵢ(w)`. So a subring of `F` containing every
`σᵢ(w)` contains every `τ`-coefficient of `minpoly_K w`. (The `σᵢ` with one value at `w` agree on
`K⟮w⟯`, so there are at most `[L : K⟮w⟯]` of them: `w` takes at least `deg minpoly` values.)
-/

set_option linter.unusedSectionVars false

open Polynomial Module

namespace Risch.GCInt

/-- **Embeddings bound the minimal polynomial.** -/
theorem coeff_minpoly_mem {K L F : Type*} [Field K] [Field L] [Field F] [Algebra K L]
    [FiniteDimensional K L] (τ : K →+* F) (σ : Fin (finrank K L) → (L →+* F))
    (hσ : Function.Injective σ) (hτ : ∀ i, (σ i).comp (algebraMap K L) = τ) (S : Subring F) (w : L)
    (hw : ∀ i, σ i w ∈ S) (k : ℕ) : τ ((minpoly K w).coeff k) ∈ S := by
  classical
  letI : Algebra K F := τ.toAlgebra
  have hint : IsIntegral K w := .of_finite K w
  set m := minpoly K w with hm
  have hmon : m.Monic := minpoly.monic hint
  set E := IntermediateField.adjoin K ({w} : Set L)
  set V : Finset F := Finset.univ.image fun i => σ i w
  -- every `σᵢ(w)` is a root of `τ(m)`
  have hroot : ∀ i, (m.map τ).IsRoot (σ i w) := by
    intro i
    rw [IsRoot, eval_map, ← hτ i, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  -- the `K`-algebra homs
  let σ' : Fin (finrank K L) → (L →ₐ[K] F) := fun i =>
    { σ i with commutes' := fun a => RingHom.congr_fun (hτ i) a }
  -- a fiber has at most `[L : E]` elements
  have hfib : ∀ v ∈ V, (Finset.univ.filter fun i => σ i w = v).card ≤ finrank E L := by
    intro v hv
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hv
    let φ : E →ₐ[K] F := (σ' i₀).comp (IsScalarTower.toAlgHom K E L)
    letI : Algebra E F := φ.toRingHom.toAlgebra
    have hres : ∀ j, σ j w = σ i₀ w → (σ' j).comp (IsScalarTower.toAlgHom K E L) = φ := by
      intro j hj
      refine IntermediateField.algHom_ext_of_eq_adjoin K rfl fun x hx => ?_
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact hj
    let g : (Finset.univ.filter fun i => σ i w = σ i₀ w) → (L →ₐ[E] F) := fun j =>
      { σ j.1 with
        commutes' := fun e => by
          have := AlgHom.congr_fun (hres j.1 (Finset.mem_filter.1 j.2).2) e
          exact this }
    have hg : Function.Injective g := by
      intro a b hab
      exact Subtype.ext (hσ (RingHom.ext fun z => AlgHom.congr_fun hab z))
    have : Finite (L →ₐ[E] F) := Finite.algHom E L F
    calc (Finset.univ.filter fun i => σ i w = σ i₀ w).card
        = Nat.card (Finset.univ.filter fun i => σ i w = σ i₀ w) := (Nat.card_eq_finsetCard _).symm
      _ ≤ Nat.card (L →ₐ[E] F) := Nat.card_le_card_of_injective g hg
      _ ≤ finrank E L := card_algHom_le_finrank E L F
  have hcount : finrank K L ≤ V.card * finrank E L := by
    calc finrank K L = (Finset.univ : Finset (Fin (finrank K L))).card := by simp
      _ = ∑ v ∈ V, (Finset.univ.filter fun i => σ i w = v).card :=
          Finset.card_eq_sum_card_image (fun i => σ i w) Finset.univ
      _ ≤ ∑ v ∈ V, finrank E L := Finset.sum_le_sum hfib
      _ = V.card * finrank E L := by simp
  have htower : finrank K E * finrank E L = finrank K L := Module.finrank_mul_finrank K E L
  have hd : finrank K E = m.natDegree := IntermediateField.adjoin.finrank hint
  have hEL : 0 < finrank E L := Module.finrank_pos
  have hVd : m.natDegree ≤ V.card := by
    rw [← hd]
    exact Nat.le_of_mul_le_mul_right (htower ▸ hcount) hEL
  -- `τ(m)` has its roots in `V`
  have hm0 : m.map τ ≠ 0 := (hmon.map τ).ne_zero
  have hsub : V.val ≤ (m.map τ).roots := by
    rw [Multiset.le_iff_subset V.nodup]
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_val ▸ hv)
    exact (mem_roots hm0).2 (hroot i)
  have hdeg : (m.map τ).natDegree = m.natDegree := hmon.natDegree_map τ
  have hcardle : (m.map τ).roots.card ≤ V.val.card := by
    rw [← hdeg] at hVd; exact (card_roots' _).trans hVd
  have hrootsV : (m.map τ).roots = V.val := (Multiset.eq_of_le_of_card_le hsub hcardle).symm
  have hcard : (m.map τ).roots.card = (m.map τ).natDegree :=
    le_antisymm (card_roots' _) (by rw [hrootsV, hdeg]; exact hVd)
  have heq := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [(hmon.map τ).leadingCoeff, C_1, one_mul] at heq
  -- so its coefficients lie in `S`
  have hl : m.map τ ∈ Polynomial.lifts S.subtype := by
    rw [← heq]
    refine Subsemiring.multiset_prod_mem _ _ fun p hp => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
    rw [hrootsV] at hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_val ▸ hr)
    exact ⟨X - C ⟨σ i w, hw i⟩, by simp⟩
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).1 hl k
  rw [coeff_map] at ha
  rw [← ha]; exact a.2

/-! ## Substitutions `t ↦ λ s^k` of Laurent series -/

section Subst

variable {K : Type*} [Field K]

/-- The coefficient rescaling `t ↦ λ t` (`λ ≠ 0`), a ring hom (the localization lift of
`PowerSeries.rescale`). -/
noncomputable def lres (l : K) (hl : l ≠ 0) : LaurentSeries K →+* LaurentSeries K :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PowerSeries K)) (S := LaurentSeries K)
    (g := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.rescale l)) (by
      rintro ⟨_, n, rfl⟩
      refine IsUnit.mk0 _ ?_
      rw [RingHom.comp_apply, map_pow, map_pow, PowerSeries.rescale_X, map_mul,
        HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
      refine pow_ne_zero _ (mul_ne_zero ?_ (HahnSeries.single_ne_zero one_ne_zero))
      rw [HahnSeries.C_apply]; exact HahnSeries.single_ne_zero hl)

lemma lres_coe (l : K) (hl : l ≠ 0) (F : PowerSeries K) :
    lres l hl (HahnSeries.ofPowerSeries ℤ K F) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale l F) := by
  rw [← LaurentSeries.coe_algebraMap, lres, IsLocalization.lift_eq]; rfl

lemma lres_single (l : K) (hl : l ≠ 0) (o : ℤ) :
    lres l hl (HahnSeries.single o 1) = HahnSeries.single o (l ^ o) := by
  have hpos : ∀ m : ℕ, lres l hl (HahnSeries.single (m : ℤ) 1) = HahnSeries.single (m : ℤ) (l ^ m) := by
    intro m
    rw [← HahnSeries.ofPowerSeries_X_pow, lres_coe, map_pow, PowerSeries.rescale_X, mul_pow,
      map_mul, ← map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  rcases Int.eq_nat_or_neg o with ⟨m, rfl | rfl⟩
  · rw [hpos, zpow_natCast]
  · have h1 : (HahnSeries.single (-(m : ℤ)) (1 : K) : LaurentSeries K) =
        (HahnSeries.single (m : ℤ) 1)⁻¹ := by
      rw [single_inv' _ one_ne_zero, inv_one]
    rw [h1, map_inv₀, hpos, single_inv' _ (pow_ne_zero _ hl), zpow_neg, zpow_natCast]

/-- **The coefficients of the rescaling:** `(f(λt))ₙ = λⁿ fₙ`. -/
lemma lres_coeff (l : K) (hl : l ≠ 0) (f : LaurentSeries K) (n : ℤ) :
    (lres l hl f).coeff n = l ^ n * f.coeff n := by
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  conv_rhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  rw [map_mul, lres_single, lres_coe, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    one_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with h
  · simp
  · rw [PowerSeries.coeff_rescale, ← mul_assoc, ← zpow_natCast, Int.natAbs_of_nonneg (by omega),
      ← zpow_add₀ hl]
    congr 2; ring

end Subst

end Risch.GCInt
