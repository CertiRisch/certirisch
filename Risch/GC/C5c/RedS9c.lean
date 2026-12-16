import Risch.GC.C5c.RedS9b
import Risch.AlgC.M4.PointCount

/-!
# ADR 0065 C5c-4, S9b part 5: the reduced minimal polynomial

`ℤ_(p)` is integrally closed with fraction field `ℚ`; for `c ∈ Λ` integral over `ℤ_(p)` in `M = Λ/(Λ ∩ P)`, if every ring
map `M → K̄` killing a maximal ideal over `p` sends `c` to `γ̄`, the reduction of `c`'s minimal polynomial over `ℤ_(p)`
is `(T − γ̄)^{deg}` (lying-over at each irreducible factor). No local instance override here: `charpolyAt` elaborates as
in its definition.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

variable (q : ℕ) [Fact q.Prime]

instance isFractionRing_Zq : IsFractionRing (Zq q) ℚ := by
  haveI := isLocalization_Zq q
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {(q : ℤ)}).primeCompl (Zq q) ℚ

/-- A monic polynomial over a field all of whose monic irreducible factors are `T − a` is `(T − a)^deg`. -/
lemma eq_X_sub_C_pow {F : Type*} [Field F] [DecidableEq F] {f : F[X]} (hf : f.Monic) (a : F)
    (h : ∀ π : F[X], π.Monic → Irreducible π → π ∣ f → π = X - C a) : f = (X - C a) ^ f.natDegree := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  have hall : ∀ b ∈ UniqueFactorizationMonoid.normalizedFactors f, b = X - C a := fun b hb => by
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor b hb
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor b hb
    have hmon : b.Monic := by
      rw [← hnorm]; exact Polynomial.monic_normalize hirr.ne_zero
    exact h b hmon hirr (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hb)
  set m := Multiset.card (UniqueFactorizationMonoid.normalizedFactors f)
  have hrep : UniqueFactorizationMonoid.normalizedFactors f = Multiset.replicate m (X - C a) :=
    Multiset.eq_replicate.2 ⟨rfl, hall⟩
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf0
  rw [hrep, Multiset.prod_replicate] at hassoc
  have heq : (X - C a) ^ m = f := Polynomial.eq_of_monic_of_associated ((monic_X_sub_C a).pow m) hf hassoc
  rw [← heq, natDegree_pow, natDegree_X_sub_C, mul_one]

lemma inv_mem_Zq {a : ℚ} (ha : a ∈ Zq q) (h0 : σq q ⟨a, ha⟩ ≠ 0) : a⁻¹ ∈ Zq q := by
  have hnum : ((a.num : ℤ) : ZMod q) ≠ 0 := by
    intro h
    apply h0
    change ((a : ℚ) : ZMod q) = 0
    rw [Rat.cast_def, h, zero_div]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, a.num = N ∨ a.num = -N := ⟨_, Int.natAbs_eq a.num⟩
  have hnat : ((N : ℕ) : ZMod q) ≠ 0 := by
    intro h; apply hnum
    rcases hN with h' | h'
    · rw [h', Int.cast_natCast, h]
    · rw [h', Int.cast_neg, Int.cast_natCast, h, neg_zero]
  have ha' : a⁻¹ = ((a.den : ℚ)) / (a.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a]
    rw [inv_div]
  rcases hN with h' | h'
  · have : a⁻¹ = ((a.den : ℤ) : ℚ) / ((N : ℕ) : ℚ) := by
      rw [ha', h', Int.cast_natCast, Int.cast_natCast]
    rw [this]; exact mem_Zq_div _ _ hnat
  · have : a⁻¹ = ((-(a.den : ℤ)) : ℚ) / ((N : ℕ) : ℚ) := by
      rw [ha', h']; push_cast; rw [div_neg, neg_div]
    rw [this]; exact mem_Zq_div _ _ hnat

lemma coeff_resPoly {R : DegOnePrime ℚ} (h0 : R.res 0 = 0) (u : ℚ[X]) (i : ℕ) :
    (Risch.AlgC.M4.resPoly R u).coeff i = R.res (u.coeff i) := by
  classical
  rw [Risch.AlgC.M4.resPoly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hi, h0]

/-- `resPoly` of a `ℤ_(p)`-polynomial is its reduction. -/
lemma resPoly_map {R : DegOnePrime ℚ} [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]} (hR : R.Realizes σ) (r : (Zq R.p)[X]) :
    Risch.AlgC.M4.resPoly R (r.map (Zq R.p).subtype) = r.map (σq R.p) := by
  have h0 : R.res 0 = 0 := by rw [res_eq_σq hR (Zq R.p).zero_mem]; exact map_zero _
  ext i
  rw [coeff_resPoly h0, Polynomial.coeff_map, Polynomial.coeff_map]
  exact res_eq_σq hR (r.coeff i).2

/-- The `ℤ_(p)`-algebra structure on a field through `ℚ → κ`. -/
noncomputable def algZqK {κ : Type*} [Field κ] (ιQ : ℚ →+* κ) : Algebra (Zq q) κ :=
  (ιQ.comp (Zq q).subtype).toAlgebra

/-- **The reduced minimal polynomial.** Let `M` be integral over `ℤ_(p)` and embed in a field `κ ⊇ ℚ`. If `m − γ`
lies in every maximal ideal of `M` over `p`, the reduction of the minimal polynomial of `m` over `ℤ_(p)` is
`(T − γ̄)^deg`. -/
lemma red_minpoly_eq {M κ : Type*} [CommRing M] [Field κ] (ιQ : ℚ →+* κ) (φM : Zq q →+* M)
    (hint : ∀ y : M, φM.IsIntegralElem y) (π : M →+* κ)
    (hπφ : π.comp φM = ιQ.comp (Zq q).subtype) (m : M) (γ' : Zq q)
    (H : ∀ 𝔔 : Ideal M, 𝔔.IsMaximal → φM ((q : ℕ) : Zq q) ∈ 𝔔 → m - φM γ' ∈ 𝔔) :
    letI := algZqK q ιQ
    (minpoly (Zq q) (π m)).map (σq q) = (X - C (σq q γ')) ^ (minpoly (Zq q) (π m)).natDegree := by
  classical
  letI : Algebra (Zq q) κ := algZqK q ιQ
  haveI : Module.IsTorsionFree (Zq q) κ := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact ιQ.injective.comp Subtype.val_injective
  have hφ : algebraMap (Zq q) κ = π.comp φM := by rw [hπφ]; rfl
  have hs : IsIntegral (Zq q) (π m) := by
    obtain ⟨p, hpm, hp⟩ := hint m
    refine ⟨p, hpm, ?_⟩
    rw [hφ, ← Polynomial.hom_eval₂, hp, map_zero]
  set μ := minpoly (Zq q) (π m)
  have hμm : μ.Monic := minpoly.monic hs
  have hμbar : (μ.map (σq q)).Monic := hμm.map _
  rw [← hμm.natDegree_map (σq q)]
  refine eq_X_sub_C_pow hμbar _ fun πb hπm hπi hπd => ?_
  -- lying-over at `(p, πb)`
  letI algX : Algebra (Zq q)[X] M := (Polynomial.eval₂RingHom φM m).toAlgebra
  have halg : ∀ r, algebraMap (Zq q)[X] M r = Polynomial.eval₂ φM m r := fun _ => rfl
  haveI : Algebra.IsIntegral (Zq q)[X] M := ⟨fun y => by
    obtain ⟨p, hpm, hp⟩ := hint y
    refine ⟨p.map Polynomial.C, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap (Zq q)[X] M).comp Polynomial.C = φM := RingHom.ext fun r => by
      rw [RingHom.comp_apply, halg, Polynomial.eval₂_C]
    rw [this]; exact hp⟩
  haveI : Fact (Irreducible πb) := ⟨hπi⟩
  set 𝔭 : Ideal (Zq q)[X] := Ideal.comap (Polynomial.mapRingHom (σq q)) (Ideal.span {πb})
  haveI h𝔭 : 𝔭.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (Polynomial.map_surjective _ (σq_surjective q)) (K := Ideal.span {πb})
  have hker : (⊥ : Ideal M).under (Zq q)[X] ≤ 𝔭 := by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, halg] at hr
    have hr' : Polynomial.aeval (π m) r = 0 := by
      rw [Polynomial.aeval_def, hφ, ← Polynomial.hom_eval₂, hr, map_zero]
    obtain ⟨t, ht⟩ := minpoly.isIntegrallyClosed_dvd hs hr'
    rw [Ideal.mem_comap, Polynomial.coe_mapRingHom, ht, Polynomial.map_mul, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left hπd _
  obtain ⟨𝔔, -, h𝔔p, h𝔔u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 ⊥ hker
  have h𝔔m : 𝔔.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (Zq q)[X] M)
    (Algebra.IsIntegral.isIntegral (R := (Zq q)[X]) (A := M)) 𝔔 (by
      change (𝔔.under (Zq q)[X]).IsMaximal; rw [h𝔔u]; exact h𝔭)
  have hq𝔔 : φM ((q : ℕ) : Zq q) ∈ 𝔔 := by
    have hC : Polynomial.C ((q : ℕ) : Zq q) ∈ 𝔭 := by
      rw [Ideal.mem_comap, Polynomial.coe_mapRingHom, Polynomial.map_C, map_natCast, ZMod.natCast_self,
        Polynomial.C_0]
      exact Ideal.zero_mem _
    rw [← h𝔔u, Ideal.mem_comap, halg, Polynomial.eval₂_C] at hC
    exact hC
  have hm𝔔 := H 𝔔 h𝔔m hq𝔔
  have hX : (X - Polynomial.C γ' : (Zq q)[X]) ∈ 𝔭 := by
    rw [← h𝔔u, Ideal.mem_comap, halg, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact hm𝔔
  rw [Ideal.mem_comap, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Ideal.mem_span_singleton] at hX
  obtain ⟨u, hu⟩ := hX
  have hu' : IsUnit u := ((Polynomial.irreducible_X_sub_C _).isUnit_or_isUnit hu).resolve_left hπi.not_isUnit
  exact (Polynomial.eq_of_monic_of_associated hπm (Polynomial.monic_X_sub_C _) ⟨hu'.unit, hu.symm⟩)

/-! ## `charpolyAt` and `placeDeg`, stated over any field of characteristic 0 (their own instances) -/

section GenK

variable {F : Type} [Field F] [DecidableEq F] [CharZero F] (C : Curve F) [Fact (Irreducible C.toPolyK)]

/-- `charpolyAt = p^{[κ : K]/deg p}` for the minimal polynomial `p`, given by a root condition through an explicit
ring map (no `K`-algebra structure on `κ` is elaborated at the call site). -/
lemma charpolyAt_eq_of (v : HeightOneSpectrum (K.OC C)) (c : K.OC C) (p : F[X]) (hm : p.Monic) (hirr : Irreducible p)
    (hroot : p.eval₂ ((Ideal.Quotient.mk v.asIdeal).comp ((algebraMap F[X] (K.OC C)).comp Polynomial.C))
      (Ideal.Quotient.mk v.asIdeal c) = 0) :
    Risch.AlgC.M4.charpolyAt C v c = p ^ (Module.finrank F (K.OC C ⧸ v.asIdeal) / p.natDegree) := by
  have halg : algebraMap F (K.OC C ⧸ v.asIdeal) =
      (Ideal.Quotient.mk v.asIdeal).comp ((algebraMap F[X] (K.OC C)).comp Polynomial.C) := RingHom.ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply,
      show algebraMap F[X] (K.OC C) (Polynomial.C r) = algebraMap F (K.OC C) r from
        (IsScalarTower.algebraMap_apply F F[X] (K.OC C) r).symm]
    exact (Ideal.Quotient.mk_algebraMap F _ _).symm
  have hμ : minpoly F (Ideal.Quotient.mk v.asIdeal c) = p :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [Polynomial.aeval_def, halg]; exact hroot) hm).symm
  unfold Risch.AlgC.M4.charpolyAt
  rw [hμ]

lemma placeDeg_eq_natDegree (v : HeightOneSpectrum (K.OC C)) (c : K.OC C) :
    placeDeg C (.inl v) = (Risch.AlgC.M4.charpolyAt C v c).natDegree := by
  rw [Risch.AlgC.M4.natDegree_charpolyAt]; rfl

end GenK

end Risch.GC.C5c
