import Risch.Hyp.Liouville
import Risch.Algebraic.Generic.GCInt.Family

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


namespace DPlace

variable (p : DPlace Ck L)


end DPlace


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
