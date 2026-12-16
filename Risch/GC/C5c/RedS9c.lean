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

/-! ## S9b -/

section Main

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

lemma redK_one' : redK q (1 : ℚ[X]) = 1 := by
  have := redK_C_natCast q 1; simpa using this

/-- **S9b (`checkI_charpolyAt`, review M-1).** If a finite place `P` reduces to `deg P` times one finite place `Ā`,
and `c ∈ O_(p)` has `c̄ − γ̄ ∈ Ā`, then `c`'s characteristic polynomial on `κ(P)` is `p`-integral and
`≡ (T − γ̄)^{deg P}` (check (i) at `P`). -/
theorem checkI_charpolyAt (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)
    [Fact (Irreducible (redCurve R.p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]
    (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC R.p C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C)) (wA : HeightOneSpectrum (K.OC (redCurve R.p C)))
    (hP : redPlace R.p C B Bi (.inl v) = (placeDeg C (.inl v) : ℤ) • Finsupp.single (.inl wA) 1)
    {u : Fin C.n → ℚ[X]} (hu : ∀ i, IntP R.p (u i)) (c : K.OC C) (hc : (c : FF C) = LamF C B u)
    (γ : ℚ) (hγ : pIntK R γ = true)
    (hcγ : ∀ z : K.OC (redCurve R.p C), (z : FF (redCurve R.p C)) = LamK C (redCurve R.p C) (redBasis R.p B) u -
      algebraMap (Kbar R.p)[X] (FF (redCurve R.p C)) (redK R.p (Polynomial.C γ)) → z ∈ wA.asIdeal) :
    Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.charpolyAt C v c) γ (placeDeg C (.inl v)) := by
  classical
  have hγZ : γ ∈ Zq R.p := (isInt_iff_Zq hR γ).1 hγ
  set γ' : Zq R.p := ⟨γ, hγZ⟩
  -- the affine lattice
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  have hf := KR.checkMaxAt_basis hmax.1.1
  have hint := isIntegral_of_checkMaxAt hmax.1.1
  have hI := IntP_m3 R.p (goodRedC_integral R.p hg).2.2.2.1
  obtain ⟨o, ho⟩ : ∃ o : Fin C.n → ℚ[X], o = fun i : Fin C.n => if (i : ℕ) = 0 then (1 : ℚ[X]) else 0 := ⟨_, rfl⟩
  obtain ⟨hoF, hoK⟩ := LamF_LamK_poly R.p hA hg (1 : ℚ[X])
  rw [← ho, map_one] at hoF
  rw [← ho, redK_one', map_one] at hoK
  have hoI : ∀ i, IntP R.p (o i) := fun i => by
    rw [ho]; dsimp only; split_ifs
    · exact fun k => by
        rw [Polynomial.coeff_one]; split_ifs
        · exact (Zq R.p).one_mem
        · exact (Zq R.p).zero_mem
    · exact IntP_zero
  obtain ⟨ιO, hιO⟩ : ∃ ι : latRing R.p C B hf hI ⟨o, hoI, hoF⟩ →+* K.OC C, ι = latToOC R.p hint := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Ideal (latRing R.p C B hf hI ⟨o, hoI, hoF⟩), J = v.asIdeal.comap ιO := ⟨_, rfl⟩
  -- the monic polynomial in `x` in `J` (S9a)
  obtain ⟨f, hfprim, hfspan⟩ := exists_prim_gen v
  have haff : ∀ w : K.InfPlace (redCurve R.p C), redPlace R.p C B Bi (.inl v) (.inr w) = 0 := fun w => by
    rw [hP]; simp
  have hlc := lc_unit_of_affine R.p hA hg v haff f hfspan hfprim
  have hlcZ : ((f.leadingCoeff : ℤ) : ℚ) ∈ Zq R.p := intCast_mem _ _
  have hlcσ : σq R.p ⟨_, hlcZ⟩ ≠ 0 := by
    change ((((f.leadingCoeff : ℤ) : ℚ)) : ZMod R.p) ≠ 0
    rw [Rat.cast_intCast]; exact hlc
  have hinvZ := inv_mem_Zq R.p hlcZ hlcσ
  obtain ⟨g, hgdef⟩ : ∃ g : (Zq R.p)[X],
      g = Polynomial.C (⟨_, hinvZ⟩ : Zq R.p) * f.map (Int.castRingHom (Zq R.p)) := ⟨_, rfl⟩
  have hlc0 : ((f.leadingCoeff : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hfprim.ne_zero ∘ Polynomial.leadingCoeff_eq_zero.1
  have hgm : g.Monic := by
    have hfl : (f.map (Int.castRingHom (Zq R.p))).leadingCoeff = ((f.leadingCoeff : ℤ) : Zq R.p) :=
      Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _) f
    rw [hgdef, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hfl]
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_intCast, OneMemClass.coe_one]
    exact inv_mul_cancel₀ hlc0
  have hzg : zqPoly R.p g = Polynomial.C (((f.leadingCoeff : ℤ) : ℚ))⁻¹ * f.map (algebraMap ℤ ℚ) := by
    rw [hgdef, zqPoly, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_map]
    congr 1
  have hgJ : latι R.p g ∈ J := by
    rw [hJ, Ideal.mem_comap, hιO]
    have hmem : f.map (algebraMap ℤ ℚ) ∈ v.asIdeal.under ℚ[X] := by
      rw [← hfspan]; exact Ideal.mem_span_singleton_self _
    have h1 : zqPoly R.p g ∈ v.asIdeal.under ℚ[X] := by rw [hzg]; exact Ideal.mul_mem_left _ _ hmem
    have h2 : latToOC R.p (hf := hf) (hI := hI) (ho := ⟨o, hoI, hoF⟩) hint (latι R.p g) =
        algebraMap ℚ[X] (K.OC C) (zqPoly R.p g) := Subtype.ext rfl
    rw [h2]; exact h1
  -- `M = Λ/J`, integral over `ℤ_(p)`, inside `κ(P)`
  have hintM := quot_isIntegralElem R.p J g hgm hgJ
  letI : Field (K.OC C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨ιQ, hιQ⟩ : ∃ ιQ : ℚ →+* K.OC C ⧸ v.asIdeal,
      ιQ = (Ideal.Quotient.mk v.asIdeal).comp ((algebraMap ℚ[X] (K.OC C)).comp Polynomial.C) := ⟨_, rfl⟩
  have hJle : ∀ z ∈ J, ((Ideal.Quotient.mk v.asIdeal).comp ιO) z = 0 := fun z hz => by
    rw [hJ, Ideal.mem_comap] at hz
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hz
  obtain ⟨π, hπ⟩ : ∃ π : latRing R.p C B hf hI ⟨o, hoI, hoF⟩ ⧸ J →+* K.OC C ⧸ v.asIdeal,
      π = Ideal.Quotient.lift J ((Ideal.Quotient.mk v.asIdeal).comp ιO) hJle := ⟨_, rfl⟩
  have hπφ : π.comp (zqToQuot R.p J) = ιQ.comp (Zq R.p).subtype := RingHom.ext fun r => by
    rw [hπ, hιQ, RingHom.comp_apply, zqToQuot, RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    rw [hιO]
    change algebraMap ℚ[X] (FF C) (zqPoly R.p (Polynomial.C r)) = _
    simp [zqPoly]
  obtain ⟨zc, hzc⟩ : ∃ zc : latRing R.p C B hf hI ⟨o, hoI, hoF⟩, (zc : FF C) = (c : FF C) :=
    ⟨⟨c, (mem_latRing R.p (hf := hf) (hI := hI) (ho := ⟨o, hoI, hoF⟩)).2 ⟨u, hu, hc.symm⟩⟩, rfl⟩
  have hπm : π (Ideal.Quotient.mk J zc) = Ideal.Quotient.mk v.asIdeal c := by
    rw [hπ, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    congr 1
    apply Subtype.ext; rw [hιO]; exact hzc
  -- every maximal ideal of `M` over `p` contains `c − γ`
  have H : ∀ 𝔔 : Ideal (latRing R.p C B hf hI ⟨o, hoI, hoF⟩ ⧸ J), 𝔔.IsMaximal →
      zqToQuot R.p J ((R.p : ℕ) : Zq R.p) ∈ 𝔔 → Ideal.Quotient.mk J zc - zqToQuot R.p J γ' ∈ 𝔔 := by
    intro 𝔔 h𝔔 hq
    letI : Algebra (Zq R.p) (latRing R.p C B hf hI ⟨o, hoI, hoF⟩ ⧸ J) := (zqToQuot R.p J).toAlgebra
    haveI : Algebra.IsIntegral (Zq R.p) (latRing R.p C B hf hI ⟨o, hoI, hoF⟩ ⧸ J) := ⟨hintM⟩
    obtain ⟨ρM, hρM⟩ := exists_hom_of_maxZq R.p 𝔔 hq
    have hzγ : ((zc - latι R.p (Polynomial.C γ') : latRing R.p C B hf hI ⟨o, hoI, hoF⟩) : FF C) =
        LamF C B u - algebraMap ℚ[X] (FF C) (Polynomial.C γ) := by
      rw [AddSubgroupClass.coe_sub, hzc, latι_coe, hc]; simp [zqPoly, γ']
    have hk := rho0_kills R.p hA hg v wA hP hf hI o hoI hoF hoK hint (ρM.comp (Ideal.Quotient.mk J))
      (fun z hz => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (by rw [hJ, Ideal.mem_comap, hιO]; exact hz),
          map_zero])
      hu γ hγZ hcγ _ hzγ
    have hker : Ideal.Quotient.mk J zc - zqToQuot R.p J γ' ∈ RingHom.ker ρM := by
      rw [RingHom.mem_ker]
      have : Ideal.Quotient.mk J zc - zqToQuot R.p J γ' = Ideal.Quotient.mk J (zc - latι R.p (Polynomial.C γ')) := by
        rw [map_sub]; rfl
      rw [this]; exact hk
    have hle : 𝔔 ≤ RingHom.ker ρM := fun z hz => hρM z hz
    have hne : RingHom.ker ρM ≠ ⊤ := RingHom.ker_ne_top ρM
    rw [← h𝔔.eq_of_le hne hle] at hker
    exact hker
  have hred := red_minpoly_eq R.p ιQ (zqToQuot R.p J) hintM π hπφ (Ideal.Quotient.mk J zc) γ' H
  rw [hπm] at hred
  -- the minimal polynomial over `ℤ_(p)` and over `ℚ`
  letI : Algebra (Zq R.p) (K.OC C ⧸ v.asIdeal) := algZqK R.p ιQ
  have halgZ : algebraMap (Zq R.p) (K.OC C ⧸ v.asIdeal) = π.comp (zqToQuot R.p J) := by rw [hπφ]; rfl
  have hs : IsIntegral (Zq R.p) (Ideal.Quotient.mk v.asIdeal c) := by
    obtain ⟨p, hpm, hp⟩ := hintM (Ideal.Quotient.mk J zc)
    refine ⟨p, hpm, ?_⟩
    rw [halgZ, ← hπm, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = minpoly (Zq R.p) (Ideal.Quotient.mk v.asIdeal c) := ⟨_, rfl⟩
  rw [← hμ] at hred
  have hμm : μ.Monic := by rw [hμ]; exact minpoly.monic hs
  have hμirr : Irreducible μ := by rw [hμ]; exact minpoly.irreducible hs
  have hpm : (μ.map (algebraMap (Zq R.p) ℚ)).Monic := hμm.map _
  have hpirr : Irreducible (μ.map (algebraMap (Zq R.p) ℚ)) :=
    (hμm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hμirr
  have hroot : (μ.map (algebraMap (Zq R.p) ℚ)).eval₂
      ((Ideal.Quotient.mk v.asIdeal).comp ((algebraMap ℚ[X] (K.OC C)).comp Polynomial.C))
      (Ideal.Quotient.mk v.asIdeal c) = 0 := by
    rw [← hιQ, Polynomial.eval₂_map]
    have : ιQ.comp (algebraMap (Zq R.p) ℚ) = algebraMap (Zq R.p) (K.OC C ⧸ v.asIdeal) := rfl
    rw [this, ← Polynomial.aeval_def, hμ]
    exact minpoly.aeval _ _
  have hch := charpolyAt_eq_of C v c _ hpm hpirr hroot
  have hdeg := placeDeg_eq_natDegree C v c
  rw [hch, natDegree_pow, hμm.natDegree_map] at hdeg
  refine ⟨fun i => ?_, ?_⟩
  · rw [hch, ← Polynomial.map_pow, Polynomial.coeff_map]
    exact (isInt_iff_Zq hR _).2 ((μ ^ _).coeff i).2
  · rw [hch, ← Polynomial.map_pow, show algebraMap (Zq R.p) ℚ = (Zq R.p).subtype from rfl, resPoly_map hR,
      Polynomial.map_pow, hred, ← pow_mul, res_eq_σq hR hγZ, hdeg, mul_comm, hμm.natDegree_map]

end Main

end Risch.GC.C5c
