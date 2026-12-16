import Risch.GC.C5c.RedSandwich

/-!
# ADR 0065 C5c-3, S3: a saturated `ℤ_(p)`-lattice keeps its rank under reduction (§19.24)

For a `ℚ`-subspace `W ⊆ ℚ^ι` (`ι` finite), the `p`-integral points of `W` have a basis (`Zq` is a PID,
`Submodule.basisOfPid`); it has `dim W` members, and their reductions mod `p` are linearly independent over `𝔽_p`
because the lattice is saturated (`exists_indep_reduction`). Independence over `𝔽_p` stays independence over any
extension field (`linearIndependent_extend`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open Risch.GC.C5

/-- Independence over a subfield is independence over the extension (coordinatewise). -/
lemma linearIndependent_extend {k L ι N : Type*} [Field k] [Field L] [Algebra k L] [Fintype ι]
    {v : ι → N → k} (hv : LinearIndependent k v) :
    LinearIndependent L (fun i n => algebraMap k L (v i n)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg i
  set b := Module.Basis.ofVectorSpace k L
  have hcoord : ∀ s, (∑ j, b.repr (g j) s • v j : N → k) = 0 := fun s => by
    funext n
    have h0 := congrFun hg n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have h1 : ∑ j, v j n • g j = 0 := by
      rw [← h0]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]
    have h2 := congrArg (fun x => b.repr x s) h1
    simp only [map_sum, map_smul, map_zero, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have : b.repr (g i) = 0 := Finsupp.ext fun s => hv _ (hcoord s) i
  rw [← b.repr.map_zero] at this
  exact b.repr.injective this

variable (q : ℕ) [Fact q.Prime]

/-- Clearing denominators: some `D > 0` makes every `D·w k` an integer. -/
lemma exists_den {α : Type*} [Fintype α] (w : α → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ k, ∃ z : ℤ, (D : ℚ) * w k = z := by
  classical
  refine ⟨∏ k, (w k).den, Finset.prod_pos fun k _ => (w k).den_pos, fun k => ?_⟩
  refine ⟨(∏ l ∈ Finset.univ.erase k, (w l).den : ℕ) * (w k).num, ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  push_cast
  rw [mul_comm ((w k).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- The cast `ℤ_(p)^ι → ℚ^ι`. -/
def castZq {ι : Type*} : (ι → Zq q) →ₗ[Zq q] (ι → ℚ) :=
  { toFun := fun v k => (v k : ℚ), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma castZq_injective {ι : Type*} : Function.Injective (castZq q (ι := ι)) := fun v w h =>
  funext fun k => Subtype.ext (congrFun h k)

/-- **S3.** The `p`-integral points of a subspace `W ⊆ ℚ^ι` contain `dim W` vectors whose reductions mod `p` are
linearly independent. -/
theorem exists_indep_reduction {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Submodule ℚ (ι → ℚ)) :
    ∃ e : Fin (Module.finrank ℚ W) → ι → ℚ, (∀ i, e i ∈ W) ∧ (∀ i k, e i k ∈ Zq q) ∧
      LinearIndependent (ZMod q) (fun i k => ((e i k : ℚ) : ZMod q)) := by
  classical
  let Lat : Submodule (Zq q) (ι → Zq q) := (W.restrictScalars (Zq q)).comap (castZq q)
  obtain ⟨s, bas⟩ := Submodule.basisOfPid (Pi.basisFun (Zq q) ι) Lat
  let e : Fin s → ι → ℚ := fun i => castZq q (bas i : ι → Zq q)
  have he : ∀ i, e i ∈ W := fun i => (bas i).2
  have heZ : ∀ i k, e i k ∈ Zq q := fun i k => ((bas i : ι → Zq q) k).2
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  -- an integer combination of the basis, cast to `ℚ`
  have hcomb : ∀ z : Fin s → ℤ, castZq q ((∑ i, (z i : Zq q) • bas i : Lat) : ι → Zq q) = ∑ i, (z i : ℚ) • e i :=
    fun z => by
      rw [Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, map_smul]
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, e]
      rfl
  -- `ℚ`-independence
  have hli : LinearIndependent ℚ e := by
    rw [Fintype.linearIndependent_iff]
    intro lam hlam i
    obtain ⟨D, hD, hz⟩ := exists_den lam
    choose z hz using hz
    have h0 : (∑ i, (z i : Zq q) • bas i : Lat) = 0 := by
      apply Subtype.ext
      apply castZq_injective q
      rw [hcomb, ZeroMemClass.coe_zero, map_zero]
      simp_rw [← hz, mul_smul, ← Finset.smul_sum, hlam, smul_zero]
    have := (Fintype.linearIndependent_iff.1 bas.linearIndependent) _ h0 i
    have h1 : (z i : ℚ) = 0 := by exact_mod_cast congrArg (fun x : Zq q => (x : ℚ)) this
    rw [← hz] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hD.ne')
  -- `W ⊆ span e`
  have hspan : W ≤ Submodule.span ℚ (Set.range e) := fun w hw => by
    obtain ⟨D, hD, hz⟩ := exists_den w
    choose z hz using hz
    let v : ι → Zq q := fun k => ⟨(z k : ℚ), intCast_mem (Zq q) (z k)⟩
    have hvW : v ∈ Lat := by
      show castZq q v ∈ W
      have : castZq q v = (D : ℚ) • w := by funext k; simp only [Pi.smul_apply, smul_eq_mul, hz]; rfl
      rw [this]; exact W.smul_mem _ hw
    have hrep := congrArg (fun x : Lat => castZq q (x : ι → Zq q)) (bas.sum_repr ⟨v, hvW⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at hrep
    have hw' : w = ∑ i, ((bas.repr ⟨v, hvW⟩ i : ℚ) / D) • e i := by
      have hv : castZq q v = (D : ℚ) • w := by funext k; simp only [Pi.smul_apply, smul_eq_mul, hz]; rfl
      rw [hv] at hrep
      have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      have hrep2 : ∑ i, (bas.repr ⟨v, hvW⟩ i) • e i = (D : ℚ) • w := hrep
      have hrep' : w = (D : ℚ)⁻¹ • ∑ i, (bas.repr ⟨v, hvW⟩ i) • e i := by
        rw [hrep2, smul_smul, inv_mul_cancel₀ hD0, one_smul]
      rw [hrep', Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul, mul_smul]
      congr 1
    rw [hw']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hs : s = Module.finrank ℚ W := by
    apply le_antisymm
    · have hli' : LinearIndependent ℚ (fun i => (⟨e i, he i⟩ : W)) :=
        LinearIndependent.of_comp W.subtype hli
      simpa using hli'.fintype_card_le_finrank
    · calc Module.finrank ℚ W ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range e)) := Submodule.finrank_mono hspan
        _ ≤ Fintype.card (Fin s) := finrank_range_le_card e
        _ = s := Fintype.card_fin s
  -- the reductions are independent (saturation)
  have hred : LinearIndependent (ZMod q) (fun i k => ((e i k : ℚ) : ZMod q)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let z : Fin s → ℤ := fun j => ((c j).val : ℤ)
    have hzc : ∀ j, ((z j : ℤ) : ZMod q) = c j := fun j => by simp [z]
    let E : Fin s → ι → Zq q := fun j k => ⟨e j k, heZ j k⟩
    have hsumZ : ∀ k, (∑ j, (z j : ℚ) • e j) k = ((∑ j, (z j : Zq q) * E j k : Zq q) : ℚ) := fun k => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finset_sum,
        MulMemClass.coe_mul, SubringClass.coe_intCast]
      rfl
    -- `Σ zⱼ·eⱼ` vanishes mod `p`
    have hvan : ∀ k, σq q (∑ j, (z j : Zq q) * E j k) = 0 := fun k => by
      have := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_intCast, hzc]
      rfl
    have hdiv : ∀ k, ((∑ j, (z j : ℚ) • e j) k / q) ∈ Zq q := fun k => by
      rw [hsumZ]
      exact div_mem_Zq (Subtype.mem _) (hvan k)
    -- so `(1/p)·Σ zⱼ·eⱼ` is a lattice point
    let v : ι → Zq q := fun k => ⟨(∑ j, (z j : ℚ) • e j) k / q, hdiv k⟩
    have hvW : v ∈ Lat := by
      show castZq q v ∈ W
      have : castZq q v = (q : ℚ)⁻¹ • ∑ j, (z j : ℚ) • e j := by
        funext k; simp only [Pi.smul_apply, smul_eq_mul]; rw [inv_mul_eq_div]; rfl
      rw [this]
      exact W.smul_mem _ (Submodule.sum_mem _ fun j _ => W.smul_mem _ (he j))
    have hrep := congrArg (fun x : Lat => castZq q (x : ι → Zq q)) (bas.sum_repr ⟨v, hvW⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at hrep
    have hrep2 : ∑ j, (bas.repr ⟨v, hvW⟩ j) • e j = (q : ℚ)⁻¹ • ∑ j, (z j : ℚ) • e j := by
      rw [show (∑ j, (bas.repr ⟨v, hvW⟩ j) • e j) = castZq q v from hrep]
      funext k; simp only [Pi.smul_apply, smul_eq_mul]; rw [inv_mul_eq_div]; rfl
    -- compare coefficients over `ℚ`
    have hcoef : ∑ j, ((z j : ℚ) - q * (bas.repr ⟨v, hvW⟩ j : ℚ)) • e j = 0 := by
      have : ∑ j, (z j : ℚ) • e j = (q : ℚ) • ∑ j, (bas.repr ⟨v, hvW⟩ j) • e j := by
        rw [hrep2, smul_smul, mul_inv_cancel₀ hq0, one_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
      rw [this, sub_eq_zero]
      congr 1
    have hzi := (Fintype.linearIndependent_iff.1 hli) _ hcoef i
    rw [sub_eq_zero] at hzi
    have hd := (bas.repr ⟨v, hvW⟩ i).2
    have : ((z i : ℤ) : ZMod q) = 0 := by
      have h1 : (z i : Zq q) = (q : Zq q) * bas.repr ⟨v, hvW⟩ i := Subtype.ext (by
        rw [Subring.coe_mul, SubringClass.coe_intCast, SubringClass.coe_natCast]; exact hzi)
      have h2 := congrArg (σq q) h1
      rw [map_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h2
      exact h2
    rw [← hzc]; exact this
  refine ⟨fun i => e (Fin.cast hs.symm i), fun i => he _, fun i k => heZ _ k, ?_⟩
  exact hred.comp _ (Fin.cast_injective hs.symm)

end Risch.GC.C5c
