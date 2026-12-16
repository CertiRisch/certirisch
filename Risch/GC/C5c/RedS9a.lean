import Risch.GC.C5c.RedHomK

/-!
# ADR 0065 C5c-4, S9a (`lc_unit_of_affine`, review M-1 (a)): lying-over at infinity

Let `P` be a finite place with `x ∉ P`, `f` the primitive generator of `P ∩ ℚ[x]`, and `Q` the place `P` in the chart
at infinity. If `p ∣ lc f`, then `Λ∞ ∩ Q ∩ ℤ_(p)[t] ⊆ (p, t)` (`under_le_qX`: Gauss on `f`, since `f^rev(0) = lc f`), so a
prime of `Λ∞` lies over `(p, t)`. Its residue field is algebraic over `𝔽_p`, and the resulting map `Λ∞ → K̄`
extends to `Ō∞` (`rhoOrd`). Its kernel is a place of `C̄` at infinity containing `redIdealInf P`, so `redPlace P` has a
part at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)]

local notation "xI" => algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X

/-- **Gauss at infinity.** If `p ∣ lc f`, every `r ∈ ℤ_(p)[t]` vanishing at `P` (read in the chart at infinity) lies
in `(p, t)`. -/
lemma under_le_qX (v : HeightOneSpectrum (K.OC C)) (hx : xI ∉ v.asIdeal) (f : ℤ[X])
    (hf : Ideal.span {f.map (algebraMap ℤ ℚ)} = v.asIdeal.under ℚ[X]) (hprim : f.IsPrimitive)
    (hlc : (f.leadingCoeff : ZMod q) = 0) (r : (Zq q)[X])
    (hr : (infOfFin C v hx).valuation (FF C.atInf) (algebraMap ℚ[X] (FF C.atInf) (zqPoly q r)) < 1) :
    r ∈ Ideal.span {Polynomial.C ((q : ℕ) : Zq q), X} := by
  classical
  rw [Ideal.mem_span_pair]
  by_cases h0 : r.coeff 0 = 0
  · obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 h0
    exact ⟨0, s, by rw [hs, zero_mul, zero_add, mul_comm]⟩
  set N := r.natDegree
  set g : ℚ[X] := reflect N (zqPoly q r)
  have hzN : (zqPoly q r).natDegree = N := by
    rw [zqPoly, Polynomial.coe_mapRingHom]; exact Polynomial.natDegree_map_eq_of_injective Subtype.val_injective r
  have hgN : g.natDegree ≤ N := Polynomial.natDegree_reflect_le.trans (by rw [hzN]; omega)
  -- `g(x)` vanishes at `v`
  have hkey : algebraMap ℚ[X] (FF C.atInf) (zqPoly q r) = xF C.atInf ^ N * K.phiInf C (algebraMap ℚ[X] (FF C) g) := by
    rw [← alg_reflect_eq g hgN, Polynomial.reflect_reflect]
  have htv : (infOfFin C v hx).valuation (FF C.atInf) (xF C.atInf) = 1 := by
    rw [xF_atInf_eq, IsScalarTower.algebraMap_apply ℚ[X] (K.OC C.atInf) (FF C.atInf),
      HeightOneSpectrum.valuation_of_algebraMap, (infOfFin C v hx).intValuation_eq_one_iff.2 (t_not_mem_infOfFin v hx)]
  rw [hkey, map_mul, map_pow, htv, one_pow, one_mul, val_infOfFin, RingEquiv.symm_apply_apply,
    IsScalarTower.algebraMap_apply ℚ[X] (K.OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem] at hr
  have hgmem : g ∈ v.asIdeal.under ℚ[X] := hr
  rw [← hf, Ideal.mem_span_singleton] at hgmem
  -- clear denominators and apply Gauss over `ℤ`
  have hgI : IntP q g := IntP_reflect (IntP_zqPoly q r) N
  obtain ⟨M, hM, c, hc⟩ := exists_int_scale q (fun _ : Fin 1 => g) (fun _ => hgI)
  have hc0 : Polynomial.map (algebraMap ℤ ℚ) (c 0) = Polynomial.C (M : ℚ) * g := by
    rw [← hc 0, algebraMap_int_eq, Polynomial.coe_mapRingHom]
  have hdvd : f ∣ c 0 := hprim.dvd_of_fraction_map_dvd_fraction_map (by rw [hc0]; exact dvd_mul_of_dvd_right hgmem _)
  obtain ⟨h, hh⟩ := hdvd
  -- the coefficient of `x^N`
  have hgN' : g.coeff N = r.coeff 0 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, zqPoly, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map]
    rfl
  have hg0 : g ≠ 0 := fun h' => h0 (by
    have := congrArg (fun p => p.coeff N) h'; simp only [hgN', Polynomial.coeff_zero] at this
    exact Subtype.ext this)
  have hcN : ((c 0).coeff N : ℚ) = M * r.coeff 0 := by
    have := congrArg (fun p => p.coeff N) hc0
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, hgN'] at this
    rw [← this]; rfl
  have hfdeg : f.natDegree + h.natDegree = N := by
    have hcd : (c 0).natDegree = N := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hc0,
        Polynomial.natDegree_C_mul (by exact_mod_cast (fun h => hM (by rw [h, Nat.cast_zero])))]
      refine le_antisymm hgN (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hgN']; exact fun h' => h0 (Subtype.ext h')
    rw [← hcd, hh, Polynomial.natDegree_mul hprim.ne_zero (fun h' => by
      rw [h', mul_zero] at hh; rw [hh, Polynomial.coeff_zero, Int.cast_zero] at hcN
      exact h0 (Subtype.ext (by
        have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (fun h => hM (by rw [h, Nat.cast_zero]))
        exact (mul_eq_zero.1 hcN.symm).resolve_left hMq)))]
  have hlcN : (c 0).coeff N = f.leadingCoeff * h.leadingCoeff := by
    rw [hh, ← hfdeg, Polynomial.coeff_mul_degree_add_degree]
  have hqd : (q : ℤ) ∣ (c 0).coeff N := by
    rw [hlcN]; exact dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hlc) _
  -- so `r(0) ≡ 0 (mod p)`
  have hr0 : (((r.coeff 0 : Zq q) : ℚ) : ZMod q) = 0 := by
    have h1 : (((c 0).coeff N : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqd
    have h2 : ((((c 0).coeff N : ℤ) : ℚ) : ZMod q) = (((c 0).coeff N : ℤ) : ZMod q) := Rat.cast_intCast _
    rw [hcN] at h2
    rw [← h2] at h1
    have hMden : (((M : ℚ)).den : ZMod q) ≠ 0 := by simp
    rw [Rat.cast_mul_of_ne_zero hMden (r.coeff 0).2, Rat.cast_natCast] at h1
    exact (mul_eq_zero.1 h1).resolve_left hM
  have hdiv : ((r.coeff 0 : Zq q) : ℚ) / q ∈ Zq q := div_mem_Zq (r.coeff 0).2 hr0
  obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 (show (r - Polynomial.C (r.coeff 0)).coeff 0 = 0 by simp)
  refine ⟨Polynomial.C ⟨_, hdiv⟩, s, ?_⟩
  have hq0 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hCq : Polynomial.C (⟨_, hdiv⟩ : Zq q) * Polynomial.C ((q : ℕ) : Zq q) = Polynomial.C (r.coeff 0) := by
    rw [← Polynomial.C_mul]; congr 1; apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp
  rw [hCq, mul_comm s, ← hs]; ring

/-! ## The prime `(p, t)` and residue fields over it -/

/-- `r ↦ r(0) mod p`. -/
noncomputable def psiQX : (Zq q)[X] →+* ZMod q := (σq q).comp Polynomial.constantCoeff

lemma psiQX_surjective : Function.Surjective (psiQX q) := fun a => by
  refine ⟨Polynomial.C ((a.val : ℕ) : Zq q), ?_⟩
  rw [psiQX, RingHom.comp_apply, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero, map_natCast,
    ZMod.natCast_zmod_val]

lemma mem_qX_of {r : (Zq q)[X]} (hr : psiQX q r = 0) : r ∈ Ideal.span {Polynomial.C ((q : ℕ) : Zq q), X} := by
  rw [Ideal.mem_span_pair]
  have hr0 : (((r.coeff 0 : Zq q) : ℚ) : ZMod q) = 0 := by
    simp only [psiQX, RingHom.comp_apply, Polynomial.constantCoeff_apply] at hr
    exact hr
  have hdiv : ((r.coeff 0 : Zq q) : ℚ) / q ∈ Zq q := div_mem_Zq (r.coeff 0).2 hr0
  obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 (show (r - Polynomial.C (r.coeff 0)).coeff 0 = 0 by simp)
  refine ⟨Polynomial.C ⟨_, hdiv⟩, s, ?_⟩
  have hq0 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hCq : Polynomial.C (⟨_, hdiv⟩ : Zq q) * Polynomial.C ((q : ℕ) : Zq q) = Polynomial.C (r.coeff 0) := by
    rw [← Polynomial.C_mul]; congr 1; apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp
  rw [hCq, mul_comm s, ← hs]; ring

lemma ker_psiQX : RingHom.ker (psiQX q) = Ideal.span {Polynomial.C ((q : ℕ) : Zq q), X} := by
  refine le_antisymm (fun r hr => mem_qX_of q hr) ?_
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  · simp [psiQX]
  · simp [psiQX]

instance qX_isMaximal : (Ideal.span {Polynomial.C ((q : ℕ) : Zq q), (X : (Zq q)[X])}).IsMaximal := by
  rw [← ker_psiQX q]; exact RingHom.ker_isMaximal_of_surjective _ (psiQX_surjective q)

/-- **Residue fields over `(p, t)` embed in `K̄`.** For an integral `ℤ_(p)[t]`-algebra `S` and a prime `𝔔` of `S` over
`(p, t)`, a ring map `S → K̄` killing `𝔔`. -/
lemma exists_hom_of_over {S : Type*} [CommRing S] [Algebra (Zq q)[X] S] [Algebra.IsIntegral (Zq q)[X] S]
    (𝔔 : Ideal S) [𝔔.IsPrime] (h𝔔 : 𝔔.under (Zq q)[X] = Ideal.span {Polynomial.C ((q : ℕ) : Zq q), X}) :
    ∃ ρ : S →+* Kbar q, ∀ z ∈ 𝔔, ρ z = 0 := by
  classical
  have hmax : 𝔔.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (Zq q)[X] S)
    (Algebra.IsIntegral.isIntegral (R := (Zq q)[X]) (A := S)) 𝔔 (by
      change (𝔔.under (Zq q)[X]).IsMaximal; rw [h𝔔]; infer_instance)
  letI : Field (S ⧸ 𝔔) := Ideal.Quotient.field 𝔔
  set θ : (Zq q)[X] →+* S ⧸ 𝔔 := (Ideal.Quotient.mk 𝔔).comp (algebraMap (Zq q)[X] S)
  have hker : RingHom.ker (psiQX q) ≤ RingHom.ker θ := by
    rw [ker_psiQX, ← h𝔔]
    intro r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hr
  set ι : ZMod q →+* S ⧸ 𝔔 := (psiQX q).liftOfSurjective (psiQX_surjective q) ⟨θ, hker⟩
  have hι : ι.comp (psiQX q) = θ := (psiQX q).liftOfSurjective_comp (psiQX_surjective q) ⟨θ, hker⟩
  letI : Algebra (ZMod q) (S ⧸ 𝔔) := ι.toAlgebra
  have halg : Algebra.IsAlgebraic (ZMod q) (S ⧸ 𝔔) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := (Zq q)[X]) s
    refine IsIntegral.isAlgebraic ⟨p.map (psiQX q), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (ι.comp (psiQX q)) _ p = 0
    rw [hι, ← Polynomial.hom_eval₂, hp, map_zero]
  let L : (S ⧸ 𝔔) →ₐ[ZMod q] Kbar q := IsAlgClosed.lift
  exact ⟨L.toRingHom.comp (Ideal.Quotient.mk 𝔔), fun z hz => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hz]⟩

/-! ## From `Λ` and `Ō` to places -/

section Places

variable {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {hf : KR.BasisFacts D B c} {hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k))}
  {ho : ∃ o : Fin D.n → ℚ[X], (∀ i, IntP q (o i)) ∧ LamF D B o = 1}

lemma lat_isIntegral_elem (hint : ∀ j, IsIntegral ℚ[X] (B.elemR D j)) {z : FF D}
    (hz : z ∈ latRing q D B hf hI ho) : IsIntegral ℚ[X] z := by
  obtain ⟨v, -, rfl⟩ := hz
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (hint i)

/-- `Λ ⊆ O`. -/
noncomputable def latToOC (hint : ∀ j, IsIntegral ℚ[X] (B.elemR D j)) : latRing q D B hf hI ho →+* K.OC D where
  toFun z := ⟨z, lat_isIntegral_elem q hint z.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Places

section OrdPlaces

variable {D' : Curve (Kbar q)} [Fact (Irreducible D'.toPolyK)]
  {B' : OrderBasis (Kbar q)} {c' : MaxCert (Kbar q)}

lemma ord_le_OC (hf' : KR.BasisFacts D' B' c') (hint : ∀ j, IsIntegral (Kbar q)[X] (B'.elemR D' j))
    {z : FF D'} (hz : z ∈ KR.ord hf') : z ∈ K.OC D' := by
  have h1 : (KR.ord hf').toSubmodule ≤ (K.OC D').toSubmodule := by
    rw [KR.ord_toSubmodule, OrderBasis.spanR, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; exact hint j
  exact h1 hz

/-- **Lying-over from the order to `OC`.** Every prime of `ord` is the trace of a prime of `OC`. -/
lemma exists_prime_over_ord (hf' : KR.BasisFacts D' B' c') (hint : ∀ j, IsIntegral (Kbar q)[X] (B'.elemR D' j))
    (𝔪 : Ideal (KR.ord hf')) [𝔪.IsPrime] :
    ∃ 𝔐 : Ideal (K.OC D'), 𝔐.IsPrime ∧ ∀ (z : FF D') (hz : z ∈ KR.ord hf'),
      ((⟨z, hz⟩ : KR.ord hf') ∈ 𝔪 ↔ (⟨z, ord_le_OC q hf' hint hz⟩ : K.OC D') ∈ 𝔐) := by
  classical
  let ι : KR.ord hf' →+* K.OC D' :=
    { toFun := fun z => ⟨z, ord_le_OC q hf' hint z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (KR.ord hf') (K.OC D') := ι.toAlgebra
  have hι : ∀ z, algebraMap (KR.ord hf') (K.OC D') z = ι z := fun _ => rfl
  haveI : Algebra.IsIntegral (KR.ord hf') (K.OC D') := ⟨fun w => by
    have hw : IsIntegral (Kbar q)[X] (w : FF D') := w.2
    obtain ⟨p, hpm, hp⟩ := hw
    refine ⟨p.map (algebraMap (Kbar q)[X] (KR.ord hf')), hpm.map _, ?_⟩
    apply Subtype.ext
    rw [Polynomial.eval₂_map]
    have : (Polynomial.eval₂ ((algebraMap (KR.ord hf') (K.OC D')).comp (algebraMap (Kbar q)[X] (KR.ord hf'))) w p :
        K.OC D') = Polynomial.eval₂ (algebraMap (Kbar q)[X] (K.OC D')) w p := by
      congr 1
    rw [this]
    change ((Polynomial.aeval w p : K.OC D') : FF D') = 0
    rw [← Subalgebra.aeval_coe]; exact hp⟩
  have hker : (⊥ : Ideal (K.OC D')).under (KR.ord hf') ≤ 𝔪 := by
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_bot] at hz
    have : z = 0 := Subtype.ext (by have := congrArg Subtype.val hz; exact this)
    rw [this]; exact 𝔪.zero_mem
  obtain ⟨𝔐, -, h𝔐p, h𝔐u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔪 ⊥ hker
  refine ⟨𝔐, h𝔐p, fun z hz => ?_⟩
  rw [← h𝔐u, Ideal.mem_comap]
  rfl

end OrdPlaces

/-! ## S9a -/

/-- If `x` vanishes at `P`, the primitive generator of `P ∩ ℚ[x]` is `±x`. -/
lemma isUnit_lc_of_X_mem (v : HeightOneSpectrum (K.OC C)) (hx : xI ∈ v.asIdeal) (f : ℤ[X])
    (hf : Ideal.span {f.map (algebraMap ℤ ℚ)} = v.asIdeal.under ℚ[X]) (hprim : f.IsPrimitive) :
    IsUnit f.leadingCoeff := by
  classical
  have hXmem : (X : ℚ[X]) ∈ v.asIdeal.under ℚ[X] := hx
  rw [← hf, Ideal.mem_span_singleton] at hXmem
  obtain ⟨g, hg⟩ := hXmem
  have hnu : ¬ IsUnit (f.map (algebraMap ℤ ℚ)) := fun hu => by
    have : v.asIdeal.under ℚ[X] = ⊤ := by rw [← hf, Ideal.span_singleton_eq_top]; exact hu
    exact (Ideal.IsPrime.under ℚ[X] v.asIdeal).ne_top this
  have hgu : IsUnit g := (Polynomial.irreducible_X.isUnit_or_isUnit hg).resolve_left hnu
  obtain ⟨b, hb0, rfl⟩ := Polynomial.isUnit_iff.1 hgu
  have hfX : f.map (algebraMap ℤ ℚ) = Polynomial.C b⁻¹ * X := by
    have hb : (b : ℚ) ≠ 0 := hb0.ne_zero
    calc f.map (algebraMap ℤ ℚ) = f.map (algebraMap ℤ ℚ) * Polynomial.C b * Polynomial.C b⁻¹ := by
          rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb, Polynomial.C_1, mul_one]
      _ = Polynomial.C b⁻¹ * X := by rw [← hg, mul_comm]
  have hk : ∀ k, k ≠ 1 → f.coeff k = 0 := fun k hk => by
    have := congrArg (fun p => p.coeff k) hfX
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul_X, if_neg hk] at this
    exact (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero])
  have hf1 : f = Polynomial.C (f.coeff 1) * X := by
    ext k
    rw [Polynomial.coeff_C_mul_X]
    split_ifs with h
    · rw [h]
    · exact hk k h
  have hu : IsUnit (f.coeff 1) := hprim _ ⟨X, hf1⟩

  have hne : f.coeff 1 ≠ 0 := hu.ne_zero
  have hd1 : f.natDegree = 1 := by rw [hf1]; exact Polynomial.natDegree_C_mul_X _ hne
  have hlc1 : f.leadingCoeff = f.coeff 1 := by rw [Polynomial.leadingCoeff, hd1]
  rwa [hlc1]

variable {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

/-- **S9a (`lc_unit_of_affine`, review M-1 (a)).** If a finite place `P` reduces into the affine chart only, the
primitive generator of `P ∩ ℚ[x]` has a `p`-unit leading coefficient. -/
theorem lc_unit_of_affine (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C)) (haff : ∀ w : K.InfPlace Cb, redPlace q C B Bi (.inl v) (.inr w) = 0)
    (f : ℤ[X]) (hf : Ideal.span {f.map (algebraMap ℤ ℚ)} = v.asIdeal.under ℚ[X]) (hprim : f.IsPrimitive) :
    (f.leadingCoeff : ZMod q) ≠ 0 := by
  classical
  intro hlc
  by_cases hx : xI ∈ v.asIdeal
  · exact ((isUnit_lc_of_X_mem v hx f hf hprim).map (Int.castRingHom (ZMod q))).ne_zero hlc
  set Q := infOfFin C v hx
  obtain ⟨mc', mci', hA', hm, hone, hIone, -⟩ := red_cert_inf q hg
  have hI := IntP_m3 q (goodRedC_integral q hg).2.2.2.2.1
  have hn := redCurve_n q C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  have hfI := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA)
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  have hint := isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA)
  have hint' := isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA')
  obtain ⟨o, hoI, hoF, hoK⟩ := one_lattice hfI hf' hnI hone hIone
  have ho : ∃ o : Fin C.atInf.n → ℚ[X], (∀ i, IntP q (o i)) ∧ LamF C.atInf Bi o = 1 := ⟨o, hoI, hoF⟩
  haveI := lat_isIntegral q (hf := hfI) (hI := hI) (ho := ho)
  obtain ⟨ιO, hιO⟩ : ∃ ι : latRing q C.atInf Bi hfI hI ho →+* K.OC C.atInf,
      ι = latToOC q (hf := hfI) (hI := hI) (ho := ho) hint := ⟨_, rfl⟩
  have hιc : ∀ z, ((ιO z : K.OC C.atInf) : FF C.atInf) = (z : FF C.atInf) := fun z => by rw [hιO]; rfl
  obtain ⟨J, hJdef⟩ : ∃ J : Ideal (latRing q C.atInf Bi hfI hI ho), J = Q.asIdeal.comap ιO := ⟨_, rfl⟩
  have hJ : J.under (Zq q)[X] ≤ Ideal.span {Polynomial.C ((q : ℕ) : Zq q), X} := by
    intro r hr
    refine under_le_qX q v hx f hf hprim hlc r ?_
    have hmem : ιO (latι q r) ∈ Q.asIdeal := by
      have : latι q r ∈ J := hr
      rw [hJdef] at this; exact this
    have hc : ((ιO (latι q r) : K.OC C.atInf) : FF C.atInf) =
        algebraMap ℚ[X] (FF C.atInf) (zqPoly q r) := by rw [hιc]; rfl
    rw [← hc]
    exact (HeightOneSpectrum.valuation_of_algebraMap (K := FF C.atInf) Q _).trans_lt
      ((HeightOneSpectrum.intValuation_lt_one_iff_mem Q _).2 hmem)
  obtain ⟨𝔔, h𝔔J, h𝔔p, h𝔔u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ J hJ
  obtain ⟨ρ0, hρ0⟩ := exists_hom_of_over q 𝔔 h𝔔u
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rhoOrd q hf' hnI ρ0 hm o hoI hoF hoK := ⟨_, rfl⟩
  haveI : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨𝔐, h𝔐p, h𝔐⟩ := exists_prime_over_ord q hf' hint' (RingHom.ker ρ)
  -- `t̄ ∈ 𝔐`
  have hXv : ∀ j, IntP q (X * o j) := fun j => (IntP_X q).mul (hoI j)
  have hFX : LamF C.atInf Bi (fun j => X * o j) = algebraMap ℚ[X] (FF C.atInf) X := by
    rw [LamF_smul, hoF, mul_one]
  have hKX : LamK C.atInf (Cb).atInf (redBasis q Bi) (fun j => X * o j) = algebraMap (Kbar q)[X] (FF (Cb).atInf) X := by
    rw [LamK_C_mul hnI _ (IntP_X q) o hoI, hoK, mul_one, redK_X]
  have hXord : LamK C.atInf (Cb).atInf (redBasis q Bi) (fun j => X * o j) ∈ KR.ord hf' := by
    rw [hKX]; exact (KR.ord hf').algebraMap_mem X
  have hρX : ρ ⟨_, hXord⟩ = 0 := by
    have e := rhoOrd_LamK_of q hf' hnI ρ0 hm o hoI hoF hoK hXv hXord (latι q X) (by rw [latι_coe, hFX]; simp [zqPoly])
    rw [← hρ] at e
    rw [e]
    refine hρ0 _ ?_
    have hXP : (X : (Zq q)[X]) ∈ 𝔔.under (Zq q)[X] := by rw [h𝔔u]; exact Ideal.subset_span (by simp)
    exact hXP
  have htM : (⟨_, ord_le_OC q hf' hint' hXord⟩ : K.OC (Cb).atInf) ∈ 𝔐 := (h𝔐 _ hXord).1 hρX
  -- `redIdealInf ≤ 𝔐`
  have hle : redIdealInf q C Bi (.inl v) ≤ 𝔐 := by
    rw [redIdealInf, Ideal.span_le]
    rintro y ⟨c, hc, hy⟩
    obtain ⟨u, hu⟩ : ∃ u : Fin C.atInf.n → ℚ[X], u = fun i => Polynomial.mapRingHom (Int.castRingHom ℚ) (c i) :=
      ⟨_, rfl⟩
    have huI : ∀ i, IntP q (u i) := fun i => by rw [hu]; exact IntP_intCast (c i)
    have hyK : (y : FF (Cb).atInf) = LamK C.atInf (Cb).atInf (redBasis q Bi) u := by rw [hy, latKi_eq_LamK, hu]
    have hcu : K.Place.val C (.inl v) ((K.phiInf C).symm (LamF C.atInf Bi u)) < 1 := by
      rw [hu]; exact hc
    have hyord : LamK C.atInf (Cb).atInf (redBasis q Bi) u ∈ KR.ord hf' :=
      LamK_mem_ord q hf' hnI u
    have hρy : ρ ⟨_, hyord⟩ = 0 := by
      obtain ⟨zL, hzL⟩ : ∃ zL : latRing q C.atInf Bi hfI hI ho, (zL : FF C.atInf) = LamF C.atInf Bi u :=
        ⟨⟨_, (mem_latRing q (hf := hfI) (hI := hI) (ho := ho)).2 ⟨u, huI, rfl⟩⟩, rfl⟩
      have e := rhoOrd_LamK_of q hf' hnI ρ0 hm o hoI hoF hoK huI hyord zL hzL
      rw [← hρ] at e
      rw [e]
      refine hρ0 _ (h𝔔J ?_)
      rw [hJdef, Ideal.mem_comap]
      have hQ : Q.valuation (FF C.atInf) ((ιO zL : K.OC C.atInf) : FF C.atInf) < 1 := by
        rw [hιc, hzL, val_infOfFin]; exact hcu
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem Q _).1
        ((HeightOneSpectrum.valuation_of_algebraMap (K := FF C.atInf) Q _).symm.trans_lt hQ)
    have hyeq : y = ⟨LamK C.atInf (Cb).atInf (redBasis q Bi) u, ord_le_OC q hf' hint' hyord⟩ := Subtype.ext hyK
    rw [hyeq]
    exact (h𝔐 _ hyord).1 hρy
  -- `𝔐` is a place at infinity of `C̄` in `redIdealInf`'s factors
  have hM0 : 𝔐 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at htM
    have := congrArg Subtype.val htM
    simp only [ZeroMemClass.coe_zero] at this
    rw [hKX] at this
    exact algebraMap_poly_ne_zero (C := (Cb).atInf) Polynomial.X_ne_zero this
  set w : HeightOneSpectrum (K.OC (Cb).atInf) := ⟨𝔐, h𝔐p, hM0⟩
  have hwt : algebraMap (Kbar q)[X] (K.OC (Cb).atInf) X ∈ w.asIdeal := by
    have : (⟨_, ord_le_OC q hf' hint' hXord⟩ : K.OC (Cb).atInf) = algebraMap (Kbar q)[X] (K.OC (Cb).atInf) X :=
      Subtype.ext (show LamK C.atInf (Cb).atInf (redBasis q Bi) (fun j => X * o j) =
        algebraMap (Kbar q)[X] (FF (Cb).atInf) X from hKX)
    rw [← this]; exact htM
  have hPQ : placeOf C Q = .inl v := by
    unfold placeOf; rw [dif_neg (t_not_mem_infOfFin v hx), finOfInf_infOfFin]
  have hne : redIdealInf q C Bi (.inl v) ≠ ⊥ := by rw [← hPQ]; exact redIdealInf_ne_bot q hA hg Q
  have hcount : 0 < Multiset.count w.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (redIdealInf q C Bi (.inl v))) := by
    obtain ⟨r, hr, hra⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible (Ideal.dvd_iff_le.2 hle)
    rw [associated_iff_eq.1 hra]
    exact Multiset.count_pos.2 hr
  have hval := haff (⟨w, hwt⟩ : K.InfPlace Cb)
  have hc := redPlace_placeOf_inr (Bi := Bi) q B Q (⟨w, hwt⟩ : K.InfPlace Cb)
  rw [hPQ] at hc
  rw [hc] at hval
  have h0 : ((Multiset.count w.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (redIdealInf q C Bi (.inl v)))) : ℤ) = 0 := hval
  omega

end Risch.GC.C5c
