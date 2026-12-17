import Risch.GC.C5c.RedS9c
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS9b
import Risch.AlgC.M4.PointCount

/-!
# ADR 0065 C5c-4, S9b part 5: the reduced minimal polynomial

`ℤ_(p)` is integrally closed with fraction field `K`; for `c ∈ Λ` integral over `ℤ_(p)` in `M = Λ/(Λ ∩ P)`, if every ring
map `M → K̄` killing a maximal ideal over `p` sends `c` to `γ̄`, the reduction of `c`'s minimal polynomial over `ℤ_(p)`
is `(T − γ̄)^{deg}` (lying-over at each irreducible factor). No local instance override here: `charpolyAt` elaborates as
in its definition.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

lemma inv_mem_Zq {a : K} (ha : a ∈ ZS hR) (h0 : σS hR ⟨a, ha⟩ ≠ 0) : a⁻¹ ∈ ZS hR :=
  (RedData.ofPrime R hR).inv_mem a ha h0

lemma coeff_resPoly {R : DegOnePrime K} (h0 : R.res 0 = 0) (u : K[X]) (i : ℕ) :
    (Risch.AlgC.M4.resPoly R u).coeff i = R.res (u.coeff i) := by
  classical
  rw [Risch.AlgC.M4.resPoly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hi, h0]

/-- `resPoly` of a `ℤ_(p)`-polynomial is its reduction. -/
lemma resPoly_map {R : DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (r : (ZS hR)[X]) :
    Risch.AlgC.M4.resPoly R (r.map (ZS hR).subtype) = r.map (σS hR) := by
  have h0 : R.res 0 = 0 := by rw [res_eq_σq hR (ZS hR).zero_mem]; exact map_zero _
  ext i
  rw [coeff_resPoly h0, Polynomial.coeff_map, Polynomial.coeff_map]
  exact res_eq_σq hR (r.coeff i).2

/-- The `ℤ_(p)`-algebra structure on a field through `K → κ`. -/
noncomputable def algZqK {κ : Type*} [Field κ] (ιQ : K →+* κ) : Algebra (ZS hR) κ :=
  (ιQ.comp (ZS hR).subtype).toAlgebra

/-- **The reduced minimal polynomial.** Let `M` be integral over `ℤ_(p)` and embed in a field `κ ⊇ K`. If `m − γ`
lies in every maximal ideal of `M` over `p`, the reduction of the minimal polynomial of `m` over `ℤ_(p)` is
`(T − γ̄)^deg`. -/
lemma red_minpoly_eq {M κ : Type*} [CommRing M] [Field κ] (ιQ : K →+* κ) (φM : ZS hR →+* M)
    (hint : ∀ y : M, φM.IsIntegralElem y) (π : M →+* κ)
    (hπφ : π.comp φM = ιQ.comp (ZS hR).subtype) (m : M) (γ' : ZS hR)
    (H : ∀ 𝔔 : Ideal M, 𝔔.IsMaximal → φM ((R.p : ℕ) : ZS hR) ∈ 𝔔 → m - φM γ' ∈ 𝔔) :
    letI := algZqK hR ιQ
    (minpoly (ZS hR) (π m)).map (σS hR) = (X - C (σS hR γ')) ^ (minpoly (ZS hR) (π m)).natDegree := by
  classical
  letI : Algebra (ZS hR) κ := algZqK hR ιQ
  haveI : Module.IsTorsionFree (ZS hR) κ := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact ιQ.injective.comp Subtype.val_injective
  have hφ : algebraMap (ZS hR) κ = π.comp φM := by rw [hπφ]; rfl
  have hs : IsIntegral (ZS hR) (π m) := by
    obtain ⟨p, hpm, hp⟩ := hint m
    refine ⟨p, hpm, ?_⟩
    rw [hφ, ← Polynomial.hom_eval₂, hp, map_zero]
  set μ := minpoly (ZS hR) (π m)
  have hμm : μ.Monic := minpoly.monic hs
  have hμbar : (μ.map (σS hR)).Monic := hμm.map _
  rw [← hμm.natDegree_map (σS hR)]
  refine eq_X_sub_C_pow hμbar _ fun πb hπm hπi hπd => ?_
  -- lying-over at `(p, πb)`
  letI algX : Algebra (ZS hR)[X] M := (Polynomial.eval₂RingHom φM m).toAlgebra
  have halg : ∀ r, algebraMap (ZS hR)[X] M r = Polynomial.eval₂ φM m r := fun _ => rfl
  haveI : Algebra.IsIntegral (ZS hR)[X] M := ⟨fun y => by
    obtain ⟨p, hpm, hp⟩ := hint y
    refine ⟨p.map Polynomial.C, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap (ZS hR)[X] M).comp Polynomial.C = φM := RingHom.ext fun r => by
      rw [RingHom.comp_apply, halg, Polynomial.eval₂_C]
    rw [this]; exact hp⟩
  haveI : Fact (Irreducible πb) := ⟨hπi⟩
  set 𝔭 : Ideal (ZS hR)[X] := Ideal.comap (Polynomial.mapRingHom (σS hR)) (Ideal.span {πb})
  haveI h𝔭 : 𝔭.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (Polynomial.map_surjective _ (σq_surjective hR)) (K := Ideal.span {πb})
  have hker : (⊥ : Ideal M).under (ZS hR)[X] ≤ 𝔭 := by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, halg] at hr
    have hr' : Polynomial.aeval (π m) r = 0 := by
      rw [Polynomial.aeval_def, hφ, ← Polynomial.hom_eval₂, hr, map_zero]
    obtain ⟨t, ht⟩ := minpoly.isIntegrallyClosed_dvd hs hr'
    rw [Ideal.mem_comap, Polynomial.coe_mapRingHom, ht, Polynomial.map_mul, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left hπd _
  obtain ⟨𝔔, -, h𝔔p, h𝔔u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 ⊥ hker
  have h𝔔m : 𝔔.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (ZS hR)[X] M)
    (Algebra.IsIntegral.isIntegral (R := (ZS hR)[X]) (A := M)) 𝔔 (by
      change (𝔔.under (ZS hR)[X]).IsMaximal; rw [h𝔔u]; exact h𝔭)
  have hq𝔔 : φM ((R.p : ℕ) : ZS hR) ∈ 𝔔 := by
    have hC : Polynomial.C ((R.p : ℕ) : ZS hR) ∈ 𝔭 := by
      rw [Ideal.mem_comap, Polynomial.coe_mapRingHom, Polynomial.map_C, map_natCast, ZMod.natCast_self,
        Polynomial.C_0]
      exact Ideal.zero_mem _
    rw [← h𝔔u, Ideal.mem_comap, halg, Polynomial.eval₂_C] at hC
    exact hC
  have hm𝔔 := H 𝔔 h𝔔m hq𝔔
  have hX : (X - Polynomial.C γ' : (ZS hR)[X]) ∈ 𝔭 := by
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
lemma charpolyAt_eq_of (v : HeightOneSpectrum (Risch.GC.K.OC C)) (c : Risch.GC.K.OC C) (p : F[X]) (hm : p.Monic) (hirr : Irreducible p)
    (hroot : p.eval₂ ((Ideal.Quotient.mk v.asIdeal).comp ((algebraMap F[X] (Risch.GC.K.OC C)).comp Polynomial.C))
      (Ideal.Quotient.mk v.asIdeal c) = 0) :
    Risch.AlgC.M4.charpolyAt C v c = p ^ (Module.finrank F (Risch.GC.K.OC C ⧸ v.asIdeal) / p.natDegree) := by
  have halg : algebraMap F (Risch.GC.K.OC C ⧸ v.asIdeal) =
      (Ideal.Quotient.mk v.asIdeal).comp ((algebraMap F[X] (Risch.GC.K.OC C)).comp Polynomial.C) := RingHom.ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply,
      show algebraMap F[X] (Risch.GC.K.OC C) (Polynomial.C r) = algebraMap F (Risch.GC.K.OC C) r from
        (IsScalarTower.algebraMap_apply F F[X] (Risch.GC.K.OC C) r).symm]
    exact (Ideal.Quotient.mk_algebraMap F _ _).symm
  have hμ : minpoly F (Ideal.Quotient.mk v.asIdeal c) = p :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [Polynomial.aeval_def, halg]; exact hroot) hm).symm
  unfold Risch.AlgC.M4.charpolyAt
  rw [hμ]

lemma placeDeg_eq_natDegree (v : HeightOneSpectrum (Risch.GC.K.OC C)) (c : Risch.GC.K.OC C) :
    placeDeg C (.inl v) = (Risch.AlgC.M4.charpolyAt C v c).natDegree := by
  rw [Risch.AlgC.M4.natDegree_charpolyAt]; rfl

end GenK

/-! ## S9b -/

section Main

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

include hR in
lemma redK_one' : redK R (1 : K[X]) = 1 := by
  have := redK_C_natCast hR 1; simpa using this

/-- **S9b (`checkI_charpolyAt hR`, review M-1).** If a finite place `P` reduces to `deg P` times one finite place `Ā`,
and `c ∈ O_(p)` has `c̄ − γ̄ ∈ Ā`, then `c`'s characteristic polynomial on `κ(P)` is `p`-integral and
`≡ (T − γ̄)^{deg P}` (check (i) at `P`). -/
theorem checkI_charpolyAt (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (wA : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C)))
    (hP : redPlaceK R C B Bi (.inl v) = (placeDeg C (.inl v) : ℤ) • Finsupp.single (.inl wA) 1)
    {u : Fin C.n → K[X]} (hu : ∀ i, IntP hR (u i)) (c : Risch.GC.K.OC C) (hc : (c : FF C) = LamF C B u)
    (γ : K) (hγ : pIntK R γ = true)
    (hcγ : ∀ z : Risch.GC.K.OC (redCurveK R C), (z : FF (redCurveK R C)) = LamK C (redCurveK R C) (redBasisK R B) u -
      algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (Polynomial.C γ)) → z ∈ wA.asIdeal) :
    Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.charpolyAt C v c) γ (placeDeg C (.inl v)) := by
  classical
  have hγZ : γ ∈ ZS hR := (isInt_iff_Zq hR γ).1 hγ
  set γ' : ZS hR := ⟨γ, hγZ⟩
  -- the affine lattice
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  have hf := KR.checkMaxAt_basis hmax.1.1
  have hint := isIntegral_of_checkMaxAt hmax.1.1
  have hI := IntP_m3 hR (goodRedC_integral hR hg).2.2.2.1
  obtain ⟨o, ho⟩ : ∃ o : Fin C.n → K[X], o = fun i : Fin C.n => if (i : ℕ) = 0 then (1 : K[X]) else 0 := ⟨_, rfl⟩
  obtain ⟨hoF, hoK⟩ := LamF_LamK_poly hR hA hg (1 : K[X])
  rw [← ho, map_one] at hoF
  rw [← ho, redK_one' hR, map_one] at hoK
  have hoI : ∀ i, IntP hR (o i) := fun i => by
    rw [ho]; dsimp only; split_ifs
    · exact fun k => by
        rw [Polynomial.coeff_one]; split_ifs
        · exact (ZS hR).one_mem
        · exact (ZS hR).zero_mem
    · exact IntP_zero
  obtain ⟨ιO, hιO⟩ : ∃ ι : latRing hR C B hf hI ⟨o, hoI, hoF⟩ →+* Risch.GC.K.OC C, ι = latToOC hR hint := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Ideal (latRing hR C B hf hI ⟨o, hoI, hoF⟩), J = v.asIdeal.comap ιO := ⟨_, rfl⟩
  -- the monic polynomial in `x` in `J` (S9a)
  obtain ⟨f, hfI, hfr, hfspan⟩ := exists_prim_gen hR v
  have haff : ∀ w : Risch.GC.K.InfPlace (redCurveK R C), redPlaceK R C B Bi (.inl v) (.inr w) = 0 := fun w => by
    rw [hP]; simp
  have hlc := lc_unit_of_affine hR hA hg v haff f hfspan hfI hfr
  have hlcZ : f.leadingCoeff ∈ ZS hR := hfI _
  have hlcσ : σS hR ⟨_, hlcZ⟩ ≠ 0 := by rw [← res_eq_σS hR ⟨_, hlcZ⟩]; exact hlc
  have hinvZ := inv_mem_Zq hR hlcZ hlcσ
  obtain ⟨f', hf'⟩ := lift_of_IntP hfI
  have hf'' : f'.map (ZS hR).subtype = f := hf'.symm
  obtain ⟨g, hgdef⟩ : ∃ g : (ZS hR)[X], g = Polynomial.C (⟨_, hinvZ⟩ : ZS hR) * f' := ⟨_, rfl⟩
  have hlc0 : f.leadingCoeff ≠ 0 := fun h => hfr (by rw [Polynomial.leadingCoeff_eq_zero.1 h, redK_zero hR])
  have hgm : g.Monic := by
    have hfl : ((f'.leadingCoeff : ZS hR) : K) = f.leadingCoeff := by
      rw [← hf'', Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]; rfl
    rw [hgdef, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    apply Subtype.ext
    simp only [Subring.coe_mul, OneMemClass.coe_one, hfl]
    exact inv_mul_cancel₀ hlc0
  have hzg : zqPoly hR g = Polynomial.C (f.leadingCoeff)⁻¹ * f := by
    rw [hgdef, zqPoly, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C, hf'']
    rfl
  have hgJ : latι hR g ∈ J := by
    rw [hJ, Ideal.mem_comap, hιO]
    have hmem : f ∈ v.asIdeal.under K[X] := by
      rw [← hfspan]; exact Ideal.mem_span_singleton_self _
    have h1 : zqPoly hR g ∈ v.asIdeal.under K[X] := by rw [hzg]; exact Ideal.mul_mem_left _ _ hmem
    have h2 : latToOC hR (hf := hf) (hI := hI) (ho := ⟨o, hoI, hoF⟩) hint (latι hR g) =
        algebraMap K[X] (Risch.GC.K.OC C) (zqPoly hR g) := Subtype.ext rfl
    rw [h2]; exact h1
  -- `M = Λ/J`, integral over `ℤ_(p)`, inside `κ(P)`
  have hintM := quot_isIntegralElem hR J g hgm hgJ
  letI : Field (Risch.GC.K.OC C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  obtain ⟨ιQ, hιQ⟩ : ∃ ιQ : K →+* Risch.GC.K.OC C ⧸ v.asIdeal,
      ιQ = (Ideal.Quotient.mk v.asIdeal).comp ((algebraMap K[X] (Risch.GC.K.OC C)).comp Polynomial.C) := ⟨_, rfl⟩
  have hJle : ∀ z ∈ J, ((Ideal.Quotient.mk v.asIdeal).comp ιO) z = 0 := fun z hz => by
    rw [hJ, Ideal.mem_comap] at hz
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hz
  obtain ⟨π, hπ⟩ : ∃ π : latRing hR C B hf hI ⟨o, hoI, hoF⟩ ⧸ J →+* Risch.GC.K.OC C ⧸ v.asIdeal,
      π = Ideal.Quotient.lift J ((Ideal.Quotient.mk v.asIdeal).comp ιO) hJle := ⟨_, rfl⟩
  have hπφ : π.comp (zqToQuot hR J) = ιQ.comp (ZS hR).subtype := RingHom.ext fun r => by
    rw [hπ, hιQ, RingHom.comp_apply, zqToQuot, RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    rw [hιO]
    change algebraMap K[X] (FF C) (zqPoly hR (Polynomial.C r)) = _
    simp [zqPoly]
  obtain ⟨zc, hzc⟩ : ∃ zc : latRing hR C B hf hI ⟨o, hoI, hoF⟩, (zc : FF C) = (c : FF C) :=
    ⟨⟨c, (mem_latRing hR (hf := hf) (hI := hI) (ho := ⟨o, hoI, hoF⟩)).2 ⟨u, hu, hc.symm⟩⟩, rfl⟩
  have hπm : π (Ideal.Quotient.mk J zc) = Ideal.Quotient.mk v.asIdeal c := by
    rw [hπ, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    congr 1
    apply Subtype.ext; rw [hιO]; exact hzc
  -- every maximal ideal of `M` over `p` contains `c − γ`
  have H : ∀ 𝔔 : Ideal (latRing hR C B hf hI ⟨o, hoI, hoF⟩ ⧸ J), 𝔔.IsMaximal →
      zqToQuot hR J ((R.p : ℕ) : ZS hR) ∈ 𝔔 → Ideal.Quotient.mk J zc - zqToQuot hR J γ' ∈ 𝔔 := by
    intro 𝔔 h𝔔 hq
    letI : Algebra (ZS hR) (latRing hR C B hf hI ⟨o, hoI, hoF⟩ ⧸ J) := (zqToQuot hR J).toAlgebra
    haveI : Algebra.IsIntegral (ZS hR) (latRing hR C B hf hI ⟨o, hoI, hoF⟩ ⧸ J) := ⟨hintM⟩
    obtain ⟨ρM, hρM⟩ := exists_hom_of_maxZq hR 𝔔 hq
    have hzγ : ((zc - latι hR (Polynomial.C γ') : latRing hR C B hf hI ⟨o, hoI, hoF⟩) : FF C) =
        LamF C B u - algebraMap K[X] (FF C) (Polynomial.C γ) := by
      rw [AddSubgroupClass.coe_sub, hzc, latι_coe hR, hc]; simp [zqPoly, γ']
    have hk := rho0_kills hR hA hg v wA hP hf hI o hoI hoF hoK hint (ρM.comp (Ideal.Quotient.mk J))
      (fun z hz => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (by rw [hJ, Ideal.mem_comap, hιO]; exact hz),
          map_zero])
      hu γ hγZ hcγ _ hzγ
    have hker : Ideal.Quotient.mk J zc - zqToQuot hR J γ' ∈ RingHom.ker ρM := by
      rw [RingHom.mem_ker]
      have : Ideal.Quotient.mk J zc - zqToQuot hR J γ' = Ideal.Quotient.mk J (zc - latι hR (Polynomial.C γ')) := by
        rw [map_sub]; rfl
      rw [this]; exact hk
    have hle : 𝔔 ≤ RingHom.ker ρM := fun z hz => hρM z hz
    have hne : RingHom.ker ρM ≠ ⊤ := RingHom.ker_ne_top ρM
    rw [← h𝔔.eq_of_le hne hle] at hker
    exact hker
  have hred := red_minpoly_eq hR ιQ (zqToQuot hR J) hintM π hπφ (Ideal.Quotient.mk J zc) γ' H
  rw [hπm] at hred
  -- the minimal polynomial over `ℤ_(p)` and over `K`
  letI : Algebra (ZS hR) (Risch.GC.K.OC C ⧸ v.asIdeal) := algZqK hR ιQ
  have halgZ : algebraMap (ZS hR) (Risch.GC.K.OC C ⧸ v.asIdeal) = π.comp (zqToQuot hR J) := by rw [hπφ]; rfl
  have hs : IsIntegral (ZS hR) (Ideal.Quotient.mk v.asIdeal c) := by
    obtain ⟨p, hpm, hp⟩ := hintM (Ideal.Quotient.mk J zc)
    refine ⟨p, hpm, ?_⟩
    rw [halgZ, ← hπm, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = minpoly (ZS hR) (Ideal.Quotient.mk v.asIdeal c) := ⟨_, rfl⟩
  rw [← hμ] at hred
  have hμm : μ.Monic := by rw [hμ]; exact minpoly.monic hs
  have hμirr : Irreducible μ := by rw [hμ]; exact minpoly.irreducible hs
  have hpm : (μ.map (algebraMap (ZS hR) K)).Monic := hμm.map _
  have hpirr : Irreducible (μ.map (algebraMap (ZS hR) K)) :=
    (hμm.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hμirr
  have hroot : (μ.map (algebraMap (ZS hR) K)).eval₂
      ((Ideal.Quotient.mk v.asIdeal).comp ((algebraMap K[X] (Risch.GC.K.OC C)).comp Polynomial.C))
      (Ideal.Quotient.mk v.asIdeal c) = 0 := by
    rw [← hιQ, Polynomial.eval₂_map]
    have : ιQ.comp (algebraMap (ZS hR) K) = algebraMap (ZS hR) (Risch.GC.K.OC C ⧸ v.asIdeal) := rfl
    rw [this, ← Polynomial.aeval_def, hμ]
    exact minpoly.aeval _ _
  have hch := charpolyAt_eq_of C v c _ hpm hpirr hroot
  have hdeg := placeDeg_eq_natDegree C v c
  rw [hch, natDegree_pow, hμm.natDegree_map] at hdeg
  refine ⟨fun i => ?_, ?_⟩
  · rw [hch, ← Polynomial.map_pow, Polynomial.coeff_map]
    exact (isInt_iff_Zq hR _).2 ((μ ^ _).coeff i).2
  · rw [hch, ← Polynomial.map_pow, show algebraMap (ZS hR) K = (ZS hR).subtype from rfl, resPoly_map hR,
      Polynomial.map_pow, hred, ← pow_mul, res_eq_σq hR hγZ, hdeg, mul_comm, hμm.natDegree_map]

end Main

end Risch.GC.C5c.OverK
