import Risch.GC.C5c.RedRank
import Risch.GC.C6.C5c.RedCompat

/-!
# ADR 0065 C6-7c: S3 over `K` — a saturated `S`-lattice keeps its rank under reduction (C5c's `RedRank`)

For a `K`-subspace `W ⊆ K^ι`, the `R`-integral points of `W` have a basis (`S` is a PID, `SDVR`); it has `dim W`
members, and their reductions by `R.res` are linearly independent over `𝔽_p` because the lattice is saturated. Over ℚ
denominators were cleared by integers; here by powers of `p` (`exists_pow_mul_mem`), and residues are lifted through
`σS` (onto). `linearIndependent_extend` is C5c's (field-generic).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
  {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

/-- Clearing denominators: some power `pᴺ` makes every `pᴺ·w k` `R`-integral. -/
lemma exists_pow_den {α : Type*} [Fintype α] (w : α → K) : ∃ N : ℕ, ∀ k, (R.p : K) ^ N * w k ∈ ZS hR := by
  classical
  choose a ha using fun k => exists_pow_mul_mem (hR := hR) (w k)
  exact ⟨Finset.univ.sup a, fun k => ha k _ (Finset.le_sup (Finset.mem_univ k))⟩

/-- The cast `S^ι → K^ι`. -/
def castZq {ι : Type*} : (ι → ZS hR) →ₗ[ZS hR] (ι → K) :=
  { toFun := fun v k => (v k : K), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma castZq_injective {ι : Type*} : Function.Injective (castZq hR (ι := ι)) := fun v w h =>
  funext fun k => Subtype.ext (congrFun h k)

/-- **S3 over `K`.** The `R`-integral points of a subspace `W ⊆ K^ι` contain `dim W` vectors whose reductions are
linearly independent over `𝔽_p`. -/
theorem exists_indep_reduction {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule K (ι → K)) :
    ∃ e : Fin (Module.finrank K W) → ι → K, (∀ i, e i ∈ W) ∧ (∀ i k, e i k ∈ ZS hR) ∧
      LinearIndependent (ZMod R.p) (fun i k => R.res (e i k)) := by
  classical
  let Lat : Submodule (ZS hR) (ι → ZS hR) := (W.restrictScalars (ZS hR)).comap (castZq hR)
  obtain ⟨s, bas⟩ := Submodule.basisOfPid (Pi.basisFun (ZS hR) ι) Lat
  let e : Fin s → ι → K := fun i => castZq hR (bas i : ι → ZS hR)
  have he : ∀ i, e i ∈ W := fun i => (bas i).2
  have heZ : ∀ i k, e i k ∈ ZS hR := fun i k => ((bas i : ι → ZS hR) k).2
  have hq0 : (R.p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : R.p.Prime).ne_zero
  -- an `S`-combination of the basis, cast to `K`
  have hcomb : ∀ z : Fin s → ZS hR, castZq hR ((∑ i, z i • bas i : Lat) : ι → ZS hR) = ∑ i, (z i : K) • e i :=
    fun z => by
      rw [Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, map_smul]
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, e]
      rfl
  -- `K`-independence
  have hli : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam i
    obtain ⟨N, hN⟩ := exists_pow_den hR lam
    let z : Fin s → ZS hR := fun j => ⟨_, hN j⟩
    have h0 : (∑ i, z i • bas i : Lat) = 0 := by
      apply Subtype.ext
      apply castZq_injective hR
      rw [hcomb, ZeroMemClass.coe_zero, map_zero]
      simp only [z, mul_smul, ← Finset.smul_sum, hlam, smul_zero]
    have := (Fintype.linearIndependent_iff.1 bas.linearIndependent) _ h0 i
    have h1 : (R.p : K) ^ N * lam i = 0 := congrArg Subtype.val this
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hq0)
  -- `W ⊆ span e`
  have hspan : W ≤ Submodule.span K (Set.range e) := fun w hw => by
    obtain ⟨N, hN⟩ := exists_pow_den hR w
    let v : ι → ZS hR := fun k => ⟨_, hN k⟩
    have hv : castZq hR v = ((R.p : K) ^ N) • w := by funext k; simp only [Pi.smul_apply, smul_eq_mul]; rfl
    have hvW : v ∈ Lat := by
      show castZq hR v ∈ W
      rw [hv]; exact W.smul_mem _ hw
    have hrep := congrArg (fun x : Lat => castZq hR (x : ι → ZS hR)) (bas.sum_repr ⟨v, hvW⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at hrep
    have hD0 : ((R.p : K) ^ N) ≠ 0 := pow_ne_zero _ hq0
    have hrep2 : ∑ i, (bas.repr ⟨v, hvW⟩ i) • e i = ((R.p : K) ^ N) • w := by rw [← hv]; exact hrep
    have hw' : w = ∑ i, (((bas.repr ⟨v, hvW⟩ i : ZS hR) : K) / (R.p : K) ^ N) • e i := by
      have hrep' : w = ((R.p : K) ^ N)⁻¹ • ∑ i, (bas.repr ⟨v, hvW⟩ i) • e i := by
        rw [hrep2, smul_smul, inv_mul_cancel₀ hD0, one_smul]
      rw [hrep', Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul, mul_smul]
      congr 1
    rw [hw']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hs : s = Module.finrank K W := by
    apply le_antisymm
    · have hli' : LinearIndependent K (fun i => (⟨e i, he i⟩ : W)) :=
        LinearIndependent.of_comp W.subtype hli
      simpa using hli'.fintype_card_le_finrank
    · calc Module.finrank K W ≤ Module.finrank K (Submodule.span K (Set.range e)) := Submodule.finrank_mono hspan
        _ ≤ Fintype.card (Fin s) := finrank_range_le_card e
        _ = s := Fintype.card_fin s
  -- the reductions are independent (saturation)
  have hred : LinearIndependent (ZMod R.p) (fun i k => R.res (e i k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose z hz using fun j => σS_surjective hR (c j)
    let E : Fin s → ι → ZS hR := fun j k => ⟨e j k, heZ j k⟩
    have hsumZ : ∀ k, (∑ j, (z j : K) • e j) k = ((∑ j, z j * E j k : ZS hR) : K) := fun k => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finset_sum,
        MulMemClass.coe_mul]
      rfl
    -- `Σ zⱼ·eⱼ` vanishes mod `p`
    have hvan : ∀ k, R.res ((∑ j, z j * E j k : ZS hR) : K) = 0 := fun k => by
      rw [res_eq_σS hR]
      have := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hz, res_eq_σS hR ⟨e j k, heZ j k⟩]
    have hdiv : ∀ k, ((∑ j, (z j : K) • e j) k / R.p) ∈ ZS hR := fun k => by
      rw [hsumZ]
      exact div_mem_Zq (Subtype.mem _) (hvan k)
    -- so `(1/p)·Σ zⱼ·eⱼ` is a lattice point
    let v : ι → ZS hR := fun k => ⟨(∑ j, (z j : K) • e j) k / R.p, hdiv k⟩
    have hv : castZq hR v = (R.p : K)⁻¹ • ∑ j, (z j : K) • e j := by
      funext k; simp only [Pi.smul_apply, smul_eq_mul]; rw [inv_mul_eq_div]; rfl
    have hvW : v ∈ Lat := by
      show castZq hR v ∈ W
      rw [hv]
      exact W.smul_mem _ (Submodule.sum_mem _ fun j _ => W.smul_mem _ (he j))
    have hrep := congrArg (fun x : Lat => castZq hR (x : ι → ZS hR)) (bas.sum_repr ⟨v, hvW⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at hrep
    have hrep2 : ∑ j, (bas.repr ⟨v, hvW⟩ j) • e j = (R.p : K)⁻¹ • ∑ j, (z j : K) • e j := by
      rw [← hv]; exact hrep
    -- compare coefficients over `K`
    have hcoef : ∑ j, ((z j : K) - R.p * (bas.repr ⟨v, hvW⟩ j : K)) • e j = 0 := by
      have : ∑ j, (z j : K) • e j = (R.p : K) • ∑ j, (bas.repr ⟨v, hvW⟩ j) • e j := by
        rw [hrep2, smul_smul, mul_inv_cancel₀ hq0, one_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
      rw [this, sub_eq_zero]
      congr 1
    have hzi := (Fintype.linearIndependent_iff.1 hli) _ hcoef i
    rw [sub_eq_zero] at hzi
    have h1 : z i = pS hR * bas.repr ⟨v, hvW⟩ i := Subtype.ext (by rw [Subring.coe_mul]; exact hzi)
    have h2 := congrArg (σS hR) h1
    rw [map_mul, show σS hR (pS hR) = 0 by
      rw [show pS hR = (R.p : ZS hR) from Subtype.ext rfl, map_natCast, ZMod.natCast_self], zero_mul, hz] at h2
    exact h2
  refine ⟨fun i => e (Fin.cast hs.symm i), fun i => he _, fun i k => heZ _ k, ?_⟩
  exact hred.comp _ (Fin.cast_injective hs.symm)

end Risch.GC.C5c.OverK
