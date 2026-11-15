import Risch.Hyp.Liouville

/-!
# ADR 0032 stage GI2: residue-free Liouville over an abstract family of places

**Base-agnostic** (the lead, 2026-11-15: prefer interfaces that do not hard-wire the base field to
`ℚ(x)`). A *place* of a differential field `L` over its constants `Ck` is a ring hom
`φ : L → Ck⸨t⸩` fixing `Ck`, with a nonzero `w ∈ Ck⸨t⸩` such that `d/dt φ(z) = φ(z′)·w` for every
`z` (for a curve over `Ck(x)`, `w = d/dt φ(x)`; nothing here mentions `x`). The residue of `z` at
`p` is the coefficient of `t⁻¹` in `φ(z)·w`.

**`residueFree_of_family`**: if `r` has zero residue at every place of a family `P` that is
*complete* (an element with order `0` at every place of `P` is a constant), and `r` has an
elementary integral (new constants allowed), then `r` has an antiderivative in `L`. This is
ADR 0011's H5 argument (Trager pp.54–55 with p.49), with the explicit places of `y² = P` replaced by
the abstract family. GI-S4 instantiates it with the family of a checked general curve.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.GCInt

open Risch Risch.Hyp Risch.Hyp.Laurent Polynomial HahnSeries
open scoped Differential

variable {Ck L : Type u} [Field Ck] [Field L] [Differential L] [Algebra Ck L]

/-- **A place** of `L` over `Ck` (base-agnostic): a ring hom into `Ck⸨t⸩` fixing `Ck`, compatible with
the derivation through a nonzero factor `w`. -/
structure DPlace (Ck L : Type u) [Field Ck] [Field L] [Differential L] [Algebra Ck L] where
  φ : L →+* LaurentSeries Ck
  φ_C : ∀ k : Ck, φ (algebraMap Ck L k) = HahnSeries.C k
  w : LaurentSeries Ck
  w_ne : w ≠ 0
  deriv : ∀ z : L, ld (φ z) = φ (z′) * w

namespace DPlace

variable (p : DPlace Ck L)

/-- The residue of `z dx` at `p`: the coefficient of `t⁻¹` in `φ(z)·w`. -/
noncomputable def res (z : L) : Ck := Laurent.res (p.φ z * p.w)

lemma res_add (z z' : L) : p.res (z + z') = p.res z + p.res z' := by
  rw [res, res, res, map_add, add_mul, Laurent.res_add]

lemma res_const_mul (k : Ck) (z : L) : p.res (algebraMap Ck L k * z) = k * p.res z := by
  rw [res, res, map_mul, p.φ_C, mul_assoc, Laurent.res_smul]

lemma res_sum {ι : Type*} (s : Finset ι) (z : ι → L) : p.res (∑ i ∈ s, z i) = ∑ i ∈ s, p.res (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [res, map_zero, zero_mul]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, res_add, ih]

/-- `res_p(v′ dx) = 0`. -/
lemma res_deriv (v : L) : p.res (v′) = 0 := by
  rw [res, ← p.deriv, Laurent.res_deriv]

/-- `res_p(u′/u dx) = ord_p(u)`. -/
lemma res_logDeriv {u : L} (hu : u ≠ 0) : p.res (u′ / u) = ((p.φ u).order : Ck) := by
  have hφ : p.φ u ≠ 0 := (_root_.map_ne_zero _).mpr hu
  rw [res, map_div₀, div_mul_eq_mul_div, ← p.deriv, Laurent.res_logDeriv hφ]

end DPlace

/-- The constants of `L` are `Ck` (algebraically closed), so `L` has algebraically closed constants. -/
lemma constantsAlgClosed_of [IsAlgClosed Ck] (hk : ∀ k : Ck, (algebraMap Ck L k)′ = 0)
    (hc : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range) : ConstantsAlgClosed L := by
  have hmem : ∀ k : Ck, algebraMap Ck L k ∈ Constants L := fun k => by
    rw [mem_constants_iff]; exact hk k
  let φ : Ck →+* Constants L := (algebraMap Ck L).codRestrict (Constants L) hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap Ck L).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨k, hk⟩ := hc z.1 z.2
    exact ⟨k, Subtype.ext hk⟩
  exact IsAlgClosed.of_ringEquiv Ck (Constants L) (RingEquiv.ofBijective φ hbij)

/-- **Residue-free Liouville over an abstract complete family** (base-agnostic). If `r` has zero
residue at every place of `P`, `P` is complete (order `0` everywhere on `P` ⇒ constant), the
constants of `L` are the algebraically closed `Ck`, and `r` has an elementary integral (new constants
allowed), then `r = v′` for some `v ∈ L`. -/
theorem residueFree_of_family [IsAlgClosed Ck] [CharZero Ck] (P : DPlace Ck L → Prop)
    (hk : ∀ k : Ck, (algebraMap Ck L k)′ = 0) (hc : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range)
    (hcomplete : ∀ w : L, w ≠ 0 → (∀ p, P p → (p.φ w).order = 0) → w′ = 0)
    {r : L} (hres : ∀ p, P p → p.res r = 0) (he : HasElementaryIntegralAnyConstants L r) :
    ∃ v : L, v′ = r := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ck L).injective
  obtain ⟨ι, _, cc, hcc, u, v, hf⟩ := liouville_anyConstants (constantsAlgClosed_of hk hc) he
  choose γ hγ using fun i => hc (cc i) (hcc i)
  set u' : ι → L := fun i => if u i = 0 then 1 else u i with hu'def
  have hu' : ∀ i, u' i ≠ 0 := fun i => by
    simp only [hu'def]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hlu : ∀ i, Differential.logDeriv (u' i) = Differential.logDeriv (u i) := fun i => by
    simp only [hu'def]; split_ifs with h
    · rw [h, Differential.logDeriv_one, Differential.logDeriv_zero]
    · rfl
  set ℓ : ι → L := fun i => Differential.logDeriv (u' i)
  have hfF : r = ∑ i, algebraMap Ck L (γ i) * ℓ i + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    show _ = algebraMap Ck L (γ i) * Differential.logDeriv (u' i)
    rw [hlu i, hγ i]
  set ν : DPlace Ck L → ι → ℤ := fun q i => (q.φ (u' i)).order
  have hrel : ∀ q, P q → ∑ i, γ i * ((ν q i : ℤ) : Ck) = 0 := fun q hq => by
    have h0 := hres q hq
    rw [hfF, DPlace.res_add, DPlace.res_deriv, add_zero, DPlace.res_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro i _
    rw [DPlace.res_const_mul]
    congr 1
    show _ = q.res ((u' i)′ / u' i)
    rw [q.res_logDeriv (hu' i)]
  let V := Submodule.span ℚ (Set.range γ)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range γ)
  let b := Module.Basis.ofVectorSpace ℚ V
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℚ V) := Fintype.ofFinite _
  let gV : ι → V := fun i => ⟨γ i, Submodule.subset_span ⟨i, rfl⟩⟩
  set qq : ι → Module.Basis.ofVectorSpaceIndex ℚ V → ℚ := fun i j => b.repr (gV i) j
  have hγsum : ∀ i, γ i = ∑ j, qq i j • ((b j : V) : Ck) := fun i => by
    have := congrArg Subtype.val (b.sum_repr (gV i))
    change ((gV i : V) : Ck) = _
    rw [← this, Submodule.coe_sum]
    rfl
  have hrelj : ∀ q, P q → ∀ j, ∑ i, (ν q i : ℚ) * qq i j = 0 := fun q hq j => by
    have hx : (∑ i, (ν q i : ℚ) • gV i : V) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hrel q hq]
      apply Finset.sum_congr rfl; intro i _
      rw [Submodule.coe_smul, Rat.smul_def, mul_comm]; push_cast; rfl
    have := congrArg (fun x => b.repr x j) hx
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact this
  obtain ⟨D, hD, hn⟩ := exists_common_den (Finset.univ (α := ι × Module.Basis.ofVectorSpaceIndex ℚ V))
    (fun ij => qq ij.1 ij.2)
  choose! n hn using hn
  set nn : ι → Module.Basis.ofVectorSpaceIndex ℚ V → ℤ := fun i j => n (i, j)
  have hnn : ∀ i j, (nn i j : ℚ) = qq i j * D := fun i j => hn (i, j) (Finset.mem_univ _)
  have hconst : ∀ j, ∑ i, (nn i j : L) * ℓ i = 0 := fun j => by
    set w : L := ∏ i, u' i ^ nn i j
    have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hu' i)
    have hord : ∀ q, P q → (q.φ w).order = 0 := fun q hq => by
      rw [map_prod, order_prod' _ _ fun i _ => by
        rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).mpr (hu' i))]
      simp only [map_zpow₀]
      rw [Finset.sum_congr rfl fun i _ => order_zpow' ((_root_.map_ne_zero _).mpr (hu' i)) _]
      have h := hrelj q hq j
      have : ((∑ i, nn i j * ν q i : ℤ) : ℚ) = 0 := by
        push_cast
        rw [Finset.sum_congr rfl fun i _ => by rw [hnn i j]]
        rw [show ∑ i, qq i j * (D : ℚ) * (ν q i : ℚ) = D * ∑ i, (ν q i : ℚ) * qq i j by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring, h, mul_zero]
      exact_mod_cast this
    have hl : Differential.logDeriv w = 0 := by
      rw [Differential.logDeriv_eq_zero]; exact hcomplete w hw hord
    rw [Differential.logDeriv_prod _ _ _ fun i _ => zpow_ne_zero _ (hu' i)] at hl
    rw [← hl]
    apply Finset.sum_congr rfl; intro i _
    rw [logDeriv_zpow' (hu' i)]
  refine ⟨v, ?_⟩
  rw [hfF]
  suffices hF : ∑ i, algebraMap Ck L (γ i) * ℓ i = 0 by rw [hF, zero_add]
  have hD' : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  calc ∑ i, algebraMap Ck L (γ i) * ℓ i
      = ∑ j, algebraMap Ck L ((b j : V) : Ck) * (D : L)⁻¹ * ∑ i, (nn i j : L) * ℓ i := by
        simp only [hγsum, map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        have h1 : ((nn i j : ℤ) : L) = ((qq i j : ℚ) : L) * D := by
          have := congrArg (fun x : ℚ => (x : L)) (hnn i j); push_cast at this; exact this
        rw [h1, Rat.smul_def, map_mul, map_ratCast]
        field_simp
    _ = 0 := by simp [hconst]

end Risch.GCInt
