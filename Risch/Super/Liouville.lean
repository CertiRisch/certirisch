import Risch.Super.Bound

/-!
# ADR 0019 S3: H5′, residue-free Liouville on `yⁿ = T`

**H5′** (`residueFree_algebraic`, signed off): on a checked curve, for a polynomial `c` and a
component `0 < k < n` with `n ∤ k·deg T`, if `(c/T)·y^k` has an elementary integral (new constants
allowed), it has an antiderivative in `L`. ADR 0011's H5 proof (Trager pp.54–55 with p.49,
specialized to zero residues) on the uniform family of expansions (S2):
1. Liouville (`liouville_anyConstants`; the constants `C` of `L` are algebraically closed):
   `(c/T)·y^k = v′ + Σ γᵢ uᵢ′/uᵢ`, `γᵢ ∈ C`;
2. at every used place `q` (S2, `res_used`), `res_q((c/T)·y^k) = 0`, `res_q(v′) = 0`,
   `res_q(u′/u) = ord_q u`, so `Σ γᵢ ord_q(uᵢ) = 0`;
3. over a `ℚ`-basis of the span of the `γᵢ`, `wⱼ = Π uᵢ^{D·qᵢⱼ}` has no zeros or poles at the used
   places, so it is a constant (`const_of_noPole`), and the log part vanishes.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial Laurent HahnSeries
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SupInput}

/-- The constants of a realization are `C`, so they are algebraically closed. -/
lemma SupRealization.constantsAlgClosed (R : SupRealization inp C L) : ConstantsAlgClosed L := by
  have hmem : ∀ c : C, algebraMap C L c ∈ Constants L := fun c => by
    rw [mem_constants_iff]; exact R.const c
  let φ : C →+* Constants L := (algebraMap C L).codRestrict (Constants L) hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap C L).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨c, hc⟩ := R.constants z.1 z.2
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv C (Constants L) (RingEquiv.ofBijective φ hbij)

/-- **H5′** (ADR 0019, signed off; residue-free Liouville on `yⁿ = T`). On a checked curve, for a
polynomial `cp` and a component `k` with `n ∤ k·deg T`: if `(cp/T)·y^k` has an elementary integral
(new constants allowed), it has an antiderivative in `L`. -/
theorem residueFree_algebraic {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {k : ℕ} (hk : k ∈ ks inp)
    (hinf : infFree inp k = true)
    (he : HasElementaryIntegralAnyConstants L (R.ev cp / R.ev inp.T * R.y ^ k)) :
    ∃ v : L, v′ = R.ev cp / R.ev inp.T * R.y ^ k := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨ι, _, cc, hcc, u, v, hf⟩ := liouville_anyConstants R.constantsAlgClosed he
  choose γ hγ using fun i => R.constants (cc i) (hcc i)
  -- `u = 0` contributes nothing; replace it by `1`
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
  have hfF : R.ev cp / R.ev inp.T * R.y ^ k = ∑ i, algebraMap C L (γ i) * ℓ i + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    show _ = algebraMap C L (γ i) * Differential.logDeriv (u' i)
    rw [hlu i, hγ i]
  -- the residue relations: `Σ γᵢ ord_q(uᵢ) = 0` at every used place
  set ν : SPlace inp C → ι → ℤ := fun q i => (q.phi hc R (u' i)).order
  have hrel : ∀ q, IsUsedS hc q → ∑ i, γ i * ((ν q i : ℤ) : C) = 0 := fun q hq => by
    have h0 := res_used hc R hp hk hinf hq
    rw [hfF, SPlace.res_add, SPlace.res_deriv, add_zero, SPlace.res_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro i _
    rw [SPlace.res_const_mul]
    congr 1
    show _ = q.res hc R ((u' i)′ / u' i)
    rw [SPlace.res_logDeriv hc R q (hu' i)]
  -- a `ℚ`-basis of the span of the `γᵢ`
  let V := Submodule.span ℚ (Set.range γ)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range γ)
  let b := Module.Basis.ofVectorSpace ℚ V
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℚ V) := Fintype.ofFinite _
  let gV : ι → V := fun i => ⟨γ i, Submodule.subset_span ⟨i, rfl⟩⟩
  set qq : ι → Module.Basis.ofVectorSpaceIndex ℚ V → ℚ := fun i j => b.repr (gV i) j
  have hγsum : ∀ i, γ i = ∑ j, qq i j • ((b j : V) : C) := fun i => by
    have := congrArg Subtype.val (b.sum_repr (gV i))
    change ((gV i : V) : C) = _
    rw [← this, Submodule.coe_sum]
    rfl
  -- the relations, coordinatewise
  have hrelj : ∀ q, IsUsedS hc q → ∀ j, ∑ i, (ν q i : ℚ) * qq i j = 0 := fun q hq j => by
    have hx : (∑ i, (ν q i : ℚ) • gV i : V) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hrel q hq]
      apply Finset.sum_congr rfl; intro i _
      rw [Submodule.coe_smul, Rat.smul_def, mul_comm]; push_cast; rfl
    have := congrArg (fun x => b.repr x j) hx
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact this
  -- a common denominator
  obtain ⟨D, hD, hn⟩ := exists_common_den (Finset.univ (α := ι × Module.Basis.ofVectorSpaceIndex ℚ V))
    (fun ij => qq ij.1 ij.2)
  choose! n hn using hn
  set nn : ι → Module.Basis.ofVectorSpaceIndex ℚ V → ℤ := fun i j => n (i, j)
  have hnn : ∀ i j, (nn i j : ℚ) = qq i j * D := fun i j => hn (i, j) (Finset.mem_univ _)
  -- `wⱼ = Π uᵢ^{nᵢⱼ}` is a constant
  have hconst : ∀ j, ∑ i, (nn i j : L) * ℓ i = 0 := fun j => by
    set w : L := ∏ i, u' i ^ nn i j
    have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hu' i)
    have hord : ∀ q, IsUsedS hc q → (q.phi hc R w).order = 0 := fun q hq => by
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
    obtain ⟨γ0, hγ0⟩ := const_of_noPole hc R (w := w) fun q hq =>
      (noPole_iff _).mpr fun _ => (hord q hq).ge
    have hl : Differential.logDeriv w = 0 := by
      rw [Differential.logDeriv_eq_zero, hγ0, R.const]
    rw [Differential.logDeriv_prod _ _ _ fun i _ => zpow_ne_zero _ (hu' i)] at hl
    rw [← hl]
    apply Finset.sum_congr rfl; intro i _
    rw [logDeriv_zpow' (hu' i)]
  -- the log part vanishes
  refine ⟨v, ?_⟩
  rw [hfF]
  suffices hF : ∑ i, algebraMap C L (γ i) * ℓ i = 0 by rw [hF, zero_add]
  have hD' : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  calc ∑ i, algebraMap C L (γ i) * ℓ i
      = ∑ j, algebraMap C L ((b j : V) : C) * (D : L)⁻¹ * ∑ i, (nn i j : L) * ℓ i := by
        simp only [hγsum, map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        have h1 : ((nn i j : ℤ) : L) = ((qq i j : ℚ) : L) * D := by
          have := congrArg (fun x : ℚ => (x : L)) (hnn i j); push_cast at this; exact this
        rw [h1, Rat.smul_def, map_mul, map_ratCast]
        field_simp
    _ = 0 := by simp [hconst]

end Risch.Super
