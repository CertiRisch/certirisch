import Risch.Hyp.Units

/-!
# ADR 0011 S3: H5, residue-free Liouville on `y² = P`

**H5** (`residueFree_algebraic`, signed off): with a checked curve, a polynomial `c` with no residue
at infinity, if `c/y` has an elementary integral (new constants allowed), it has an antiderivative
in `L`. Trager pp.54–55 (Ch. 5 §1) with p.49's remark, specialized to zero residues (ADR 0011 v2,
review R4):
1. Liouville (`liouville_anyConstants`; the constants `C` of `L` are algebraically closed):
   `c/y = v′ + Σ γᵢ uᵢ′/uᵢ`, `γᵢ ∈ C`;
2. at every explicit place `p` (S2), `res_p(c/y) = 0`, `res_p(v′) = 0`, `res_p(u′/u) = ord_p u`,
   so `Σ γᵢ ord_p(uᵢ) = 0`;
3. over a `ℚ`-basis `β` of the span of the `γᵢ` (`γᵢ = Σ qᵢⱼ βⱼ`), `Σᵢ qᵢⱼ ord_p(uᵢ) = 0` for each
   `j`; with a common denominator `D`, `wⱼ = Π uᵢ^{D·qᵢⱼ}` has no zeros or poles, so it is a
   constant (S2), and `Σᵢ qᵢⱼ uᵢ′/uᵢ = wⱼ′/(D wⱼ) = 0`;
4. so the log part vanishes and `c/y = v′`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial Laurent HahnSeries
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : HypInput}

/-! ## The constants of a realization -/

/-- The constants of a realization are `C`, so they are algebraically closed. -/
lemma HypRealization.constantsAlgClosed (R : HypRealization inp C L) : ConstantsAlgClosed L := by
  have hmem : ∀ c : C, algebraMap C L c ∈ Constants L := fun c => by
    rw [mem_constants_iff]; exact R.const c
  let φ : C →+* Constants L := (algebraMap C L).codRestrict (Constants L) hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap C L).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨c, hc⟩ := R.constants z.1 z.2
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv C (Constants L) (RingEquiv.ofBijective φ hbij)

/-! ## Orders and logarithmic derivatives of products of powers -/

lemma order_pow' {f : LaurentSeries C} (hf : f ≠ 0) (k : ℕ) : (f ^ k).order = k * f.order := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hf) hf, ih]; push_cast; ring

lemma order_zpow' {f : LaurentSeries C} (hf : f ≠ 0) (n : ℤ) : (f ^ n).order = n * f.order := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, order_pow' hf]
  · rw [zpow_negSucc, order_inv (pow_ne_zero _ hf), order_pow' hf, Int.negSucc_eq]; push_cast; ring

lemma order_prod' {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries C) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      HahnSeries.order_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma logDeriv_zpow' [CharZero L] {a : L} (ha : a ≠ 0) (n : ℤ) :
    Differential.logDeriv (a ^ n) = n * Differential.logDeriv a := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Differential.logDeriv_pow]; push_cast; ring
  · rw [zpow_negSucc]
    have hk : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha
    have h := Differential.logDeriv_mul (a := a ^ (k + 1)) (b := (a ^ (k + 1))⁻¹) hk (inv_ne_zero hk)
    rw [mul_inv_cancel₀ hk, Differential.logDeriv_one, Differential.logDeriv_pow] at h
    rw [Int.cast_negSucc]
    linear_combination -h

/-! ## Residues at a place: linearity -/

section Res

variable {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
include hc

lemma Place.phi_algebraMap (p : Place inp C) (k : C) :
    p.phi hc R (algebraMap C L k) = algebraMap C (LaurentSeries C) k := by
  rw [← R.psi_C, Place.phi_psi, expand_C]

lemma Place.res_add (p : Place inp C) (z z' : L) :
    p.res hc R (z + z') = p.res hc R z + p.res hc R z' := by
  rw [Place.res, Place.res, Place.res, map_add, add_mul, Laurent.res_add]

lemma Place.res_const_mul (p : Place inp C) (k : C) (z : L) :
    p.res hc R (algebraMap C L k * z) = k * p.res hc R z := by
  rw [Place.res, Place.res, map_mul, Place.phi_algebraMap, mul_assoc, algebraMap_laurent,
    Laurent.res_smul]

lemma Place.res_sum (p : Place inp C) {ι : Type*} (s : Finset ι) (z : ι → L) :
    p.res hc R (∑ i ∈ s, z i) = ∑ i ∈ s, p.res hc R (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Place.res, map_zero, zero_mul]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Place.res_add, ih]

end Res

/-! ## H5 -/

/-- The places H5 uses: the explicit places and their sign changes. -/
def IsUsed {c : HypCert} (hc : checkCurve inp c = true) (q : Place inp C) : Prop :=
  IsExplicit hc q ∨ ∃ p, IsExplicit hc p ∧ q = p.neg

/-- `c dx/y` has no residue at the explicit places and their sign changes (H5's hypotheses). -/
lemma res_used_cy {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
    {cp : Lvl 0} (hp : isPoly cp = true) (hinf : pdeg inp.P % 2 = 1 ∨ resInfQ inp.P cp = 0)
    {q : Place inp C} (hq : IsUsed hc q) : q.res hc R (R.ev cp / R.y) = 0 := by
  have hexp : ∀ p, IsExplicit hc p → p.res hc R (R.ev cp / R.y) = 0 := by
    rintro p (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ | ⟨ho, rfl⟩ | ⟨he, h0, hh0, rfl⟩)
    · exact res_place1 hc R α hα hp
    · exact res_place2 hc R α hα cp
    · exact res_place3 hc R ho cp
    · rw [res_place4' hc R he h0 hh0 hp]
      rcases hinf with hodd | hz
      · exfalso; rw [Nat.even_iff] at he; omega
      · rw [hz]; simp
  rcases hq with hq | ⟨p, hp', rfl⟩
  · exact hexp q hq
  · rw [Place.res_neg_cy, hexp p hp', neg_zero]

/-- A finite family of rationals has a common denominator. -/
lemma exists_common_den {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i ∈ s, ∃ n : ℤ, (n : ℚ) = q i * D := by
  refine ⟨∏ i ∈ s, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) hi
  refine ⟨(q i).num * k, ?_⟩
  rw [hk]; push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- **H5** (ADR 0011, signed off; residue-free Liouville on `y² = P`, Trager pp.54–55 with p.49).
With a checked curve, a polynomial `cp` with no residue at infinity: if `cp/y` has an elementary
integral (new constants allowed), it has an antiderivative in `L`. -/
theorem residueFree_algebraic {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true)
    (hinf : pdeg inp.P % 2 = 1 ∨ resInfQ inp.P cp = 0)
    (he : HasElementaryIntegralAnyConstants L (R.ev cp / R.y)) :
    ∃ v : L, v′ = R.ev cp / R.y := by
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
  have hfF : R.ev cp / R.y = ∑ i, algebraMap C L (γ i) * ℓ i + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    show _ = algebraMap C L (γ i) * Differential.logDeriv (u' i)
    rw [hlu i, hγ i]
  -- the residue relations: `Σ γᵢ ord_q(uᵢ) = 0` at every used place
  set ν : Place inp C → ι → ℤ := fun q i => (q.phi hc R (u' i)).order
  have hrel : ∀ q, IsUsed hc q → ∑ i, γ i * ((ν q i : ℤ) : C) = 0 := fun q hq => by
    have h0 := res_used_cy hc R hp hinf hq
    rw [hfF, Place.res_add, Place.res_deriv, add_zero, Place.res_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro i _
    rw [Place.res_const_mul]
    congr 1
    show _ = q.res hc R ((u' i)′ / u' i)
    rw [Place.res_logDeriv hc R q (hu' i)]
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
  have hrelj : ∀ q, IsUsed hc q → ∀ j, ∑ i, (ν q i : ℚ) * qq i j = 0 := fun q hq j => by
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
    have hord : ∀ q, IsUsed hc q → (q.phi hc R w).order = 0 := fun q hq => by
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
    obtain ⟨k, hk⟩ := const_of_orders hc R (w := w) fun p hp =>
      ⟨hord p (Or.inl hp), hord p.neg (Or.inr ⟨p, hp, rfl⟩)⟩
    have hl : Differential.logDeriv w = 0 := by
      rw [Differential.logDeriv_eq_zero, hk, R.const]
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

end Risch.Hyp
