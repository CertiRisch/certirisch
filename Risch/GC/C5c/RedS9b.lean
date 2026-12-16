import Risch.GC.C5c.RedS9a

/-!
# ADR 0065 C5c-4, S9b (`checkI_charpolyAt`, review M-1 (a)–(b)): check (i) per place

For a finite place `P` with `redPlace P = deg P · Ā` and `c ∈ O_(p)` with `c̄ − γ̄ ∈ Ā`:
* `M = Λ/(Λ ∩ P)` is finite over `ℤ_(p)` (S9a: the generator of `P ∩ ℚ[x]` has a unit leading coefficient);
* every maximal ideal of `M` over `p` maps to a place of `C̄` containing `redIdeal P`, hence to `Ā`, so `c − γ` lies
  in all of them and is nilpotent mod `p`;
* `c`'s characteristic polynomial on `κ(P)` is that of `c` on the free `ℤ_(p)`-module `M`, so it is `p`-integral and
  `≡ (T − γ̄)^{deg P}`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma ker_σq_le {r : Zq q} (hr : σq q r = 0) : ∃ s : Zq q, r = ((q : ℕ) : Zq q) * s := by
  have hdiv : (r : ℚ) / q ∈ Zq q := div_mem_Zq r.2 hr
  refine ⟨⟨_, hdiv⟩, Subtype.ext ?_⟩
  have hq0 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp

lemma σq_surjective : Function.Surjective (σq q) := fun a =>
  ⟨((a.val : ℕ) : Zq q), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- **Residue fields over `p` embed in `K̄`.** For an integral `ℤ_(p)`-algebra `S` and a maximal ideal `𝔔` containing
`p`, a ring map `S → K̄` killing `𝔔`. -/
lemma exists_hom_of_maxZq {S : Type*} [CommRing S] [Algebra (Zq q) S] [Algebra.IsIntegral (Zq q) S]
    (𝔔 : Ideal S) [𝔔.IsMaximal] (hq : algebraMap (Zq q) S ((q : ℕ) : Zq q) ∈ 𝔔) :
    ∃ ρ : S →+* Kbar q, ∀ z ∈ 𝔔, ρ z = 0 := by
  classical
  letI : Field (S ⧸ 𝔔) := Ideal.Quotient.field 𝔔
  set θ : Zq q →+* S ⧸ 𝔔 := (Ideal.Quotient.mk 𝔔).comp (algebraMap (Zq q) S)
  have hker : RingHom.ker (σq q) ≤ RingHom.ker θ := by
    intro r hr
    obtain ⟨s, rfl⟩ := ker_σq_le q hr
    rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact 𝔔.mul_mem_right _ hq
  set ι : ZMod q →+* S ⧸ 𝔔 := (σq q).liftOfSurjective (σq_surjective q) ⟨θ, hker⟩
  have hι : ι.comp (σq q) = θ := (σq q).liftOfSurjective_comp (σq_surjective q) ⟨θ, hker⟩
  letI : Algebra (ZMod q) (S ⧸ 𝔔) := ι.toAlgebra
  have halg : Algebra.IsAlgebraic (ZMod q) (S ⧸ 𝔔) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := Zq q) s
    refine IsIntegral.isAlgebraic ⟨p.map (σq q), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (ι.comp (σq q)) _ p = 0
    rw [hι, ← Polynomial.hom_eval₂, hp, map_zero]
  let L : (S ⧸ 𝔔) →ₐ[ZMod q] Kbar q := IsAlgClosed.lift
  exact ⟨L.toRingHom.comp (Ideal.Quotient.mk 𝔔), fun z hz => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hz]⟩

/-! ## `Realizes` and `ℤ_(p)` -/

section Bridge

variable {R : DegOnePrime ℚ} [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]}

lemma σ_eq_cast (σ : ℚ →+* ℚ_[R.p]) (a : ℚ) : σ a = (a : ℚ_[R.p]) := by
  rw [RingHom.ext_rat σ (Rat.castHom ℚ_[R.p])]; rfl

lemma norm_le_one_iff_Zq (a : ℚ) : ‖(a : ℚ_[R.p])‖ ≤ 1 ↔ a ∈ Zq R.p := by
  rw [mem_Zq, Ne, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h hd
    have hnum : ((a.num : ℤ) : ℚ_[R.p]) = (a : ℚ_[R.p]) * ((a.den : ℤ) : ℚ_[R.p]) := by
      have := congrArg (fun r : ℚ => (r : ℚ_[R.p])) (Rat.mul_den_eq_num a)
      push_cast at this ⊢; exact this.symm
    have hden : ‖((a.den : ℤ) : ℚ_[R.p])‖ < 1 := Padic.norm_intCast_lt_one_iff.2 (by exact_mod_cast hd)
    have hlt : ‖((a.num : ℤ) : ℚ_[R.p])‖ < 1 := by
      rw [hnum, norm_mul]
      calc ‖(a : ℚ_[R.p])‖ * ‖((a.den : ℤ) : ℚ_[R.p])‖ ≤ 1 * ‖((a.den : ℤ) : ℚ_[R.p])‖ := by gcongr
        _ < 1 := by rw [one_mul]; exact hden
    have hdn : (R.p : ℤ) ∣ a.num := Padic.norm_intCast_lt_one_iff.1 hlt
    have hcop := a.reduced
    have : R.p ∣ a.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.2 hdn
    have h1 : R.p ∣ 1 := by
      have := Nat.dvd_gcd this hd
      rwa [Nat.Coprime.gcd_eq_one hcop] at this
    exact (Fact.out : R.p.Prime).one_lt.ne' (Nat.dvd_one.1 h1)
  · exact fun h => Padic.norm_rat_le_one h

lemma isInt_iff_Zq (hR : R.Realizes σ) (a : ℚ) : R.isInt a = true ↔ a ∈ Zq R.p := by
  rw [hR.isInt_iff, σ_eq_cast, norm_le_one_iff_Zq]

/-- `ℤ_(p) → ℤ_p`. -/
noncomputable def zqToZp : Zq R.p →+* ℤ_[R.p] where
  toFun r := ⟨(r : ℚ_[R.p]), (norm_le_one_iff_Zq (r : ℚ)).2 r.2⟩
  map_one' := by ext; simp
  map_mul' a b := PadicInt.ext (by simp only [Subring.coe_mul, Rat.cast_mul]; rfl)
  map_zero' := by ext; simp
  map_add' a b := PadicInt.ext (by simp only [Subring.coe_add, Rat.cast_add]; rfl)

lemma res_eq_σq (hR : R.Realizes σ) {a : ℚ} (ha : a ∈ Zq R.p) : R.res a = σq R.p ⟨a, ha⟩ := by
  haveI := isLocalization_Zq R.p
  have hring : (PadicInt.toZMod).comp (zqToZp (R := R)) = σq R.p :=
    IsLocalization.ringHom_ext (Ideal.span {(R.p : ℤ)}).primeCompl (RingHom.ext_int _ _)
  have h1 := hR.res_eq a (by rw [σ_eq_cast]; exact (norm_le_one_iff_Zq a).2 ha)
  rw [← h1, ← hring, RingHom.comp_apply]
  congr 1
  exact PadicInt.ext (σ_eq_cast σ a)

end Bridge

/-! ## The primitive generator of `P ∩ ℚ[x]` -/

section Gen

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)]

lemma exists_prim_gen (v : HeightOneSpectrum (K.OC C)) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ Ideal.span {f.map (algebraMap ℤ ℚ)} = v.asIdeal.under ℚ[X] := by
  classical
  set μ : ℚ[X] := genUnder v.asIdeal
  have hμ0 : μ ≠ 0 := genUnder_ne_zero v.asIdeal v.ne_bot
  obtain ⟨b, hb, hgb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) μ
  set g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) μ
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hgb
    exact smul_ne_zero (by exact_mod_cast hb0) hμ0 hgb.symm
  have hc0 : g.content ≠ 0 := by rwa [Ne, Polynomial.content_eq_zero_iff]
  have h1 : Polynomial.C (algebraMap ℤ ℚ g.content) * g.primPart.map (algebraMap ℤ ℚ) = b • μ := by
    rw [← hgb, ← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart]
  have hcq : algebraMap ℤ ℚ g.content ≠ 0 := by simpa using hc0
  have hbq : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hb0
  refine ⟨g.primPart, Polynomial.isPrimitive_primPart g, ?_⟩
  have h2 : g.primPart.map (algebraMap ℤ ℚ) = Polynomial.C (((b : ℤ) : ℚ) / algebraMap ℤ ℚ g.content) * μ := by
    have h3 : Polynomial.C (algebraMap ℤ ℚ g.content) * g.primPart.map (algebraMap ℤ ℚ) =
        Polynomial.C (algebraMap ℤ ℚ g.content) * (Polynomial.C (((b : ℤ) : ℚ) / algebraMap ℤ ℚ g.content) * μ) := by
      rw [h1, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hcq, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.2 hcq) h3
  rw [h2, ← span_genUnder, Ideal.span_singleton_mul_left_unit]
  exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (div_ne_zero hbq hcq))

end Gen

/-! ## `M = Λ/(Λ ∩ P)` is integral over `ℤ_(p)` -/

section Integral

variable {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {hf : KR.BasisFacts D B c} {hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k))}
  {ho : ∃ o : Fin D.n → ℚ[X], (∀ i, IntP q (o i)) ∧ LamF D B o = 1}

/-- `ℤ_(p) → Λ/J`. -/
noncomputable def zqToQuot (J : Ideal (latRing q D B hf hI ho)) : Zq q →+* latRing q D B hf hI ho ⧸ J :=
  (Ideal.Quotient.mk J).comp ((latι q).comp Polynomial.C)

lemma quot_poly_eq (J : Ideal (latRing q D B hf hI ho)) (r : (Zq q)[X]) :
    Ideal.Quotient.mk J (latι q r) = Polynomial.eval₂ (zqToQuot q J) (Ideal.Quotient.mk J (latι q X)) r := by
  have : (Ideal.Quotient.mk J).comp (latι q) =
      Polynomial.eval₂RingHom (zqToQuot q J) (Ideal.Quotient.mk J (latι q X)) :=
    Polynomial.ringHom_ext (fun a => by simp [zqToQuot]) (by simp)
  exact congrArg (fun f => f r) this

/-- **`M` is integral over `ℤ_(p)`** when `P ∩ ℤ_(p)[x]` contains a monic polynomial. -/
lemma quot_isIntegralElem (J : Ideal (latRing q D B hf hI ho)) (g : (Zq q)[X]) (hgm : g.Monic)
    (hgJ : latι q g ∈ J) (s : latRing q D B hf hI ho ⧸ J) : (zqToQuot q J).IsIntegralElem s := by
  classical
  letI : Algebra (Zq q) (latRing q D B hf hI ho ⧸ J) := (zqToQuot q J).toAlgebra
  set ξ := Ideal.Quotient.mk J (latι q X)
  have hξ : IsIntegral (Zq q) ξ := ⟨g, hgm, by
    change Polynomial.eval₂ (zqToQuot q J) ξ g = 0
    rw [← quot_poly_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hgJ⟩
  set T := integralClosure (Zq q) (latRing q D B hf hI ho ⧸ J)
  have hpolyT : ∀ r : (Zq q)[X], Ideal.Quotient.mk J (latι q r) ∈ T := fun r => by
    rw [quot_poly_eq]
    change Polynomial.aeval ξ r ∈ T
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hξ) (Polynomial.aeval_mem_adjoin_singleton _ _)
  obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective s
  haveI := lat_isIntegral q (hf := hf) (hI := hI) (ho := ho)
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := (Zq q)[X]) l
  let φ : (Zq q)[X] →+* T :=
    { toFun := fun r => ⟨_, hpolyT r⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hlT : IsIntegral T (Ideal.Quotient.mk J l) := ⟨p.map φ, hpm.map _, by
    rw [Polynomial.eval₂_map]
    have : (algebraMap T (latRing q D B hf hI ho ⧸ J)).comp φ = (Ideal.Quotient.mk J).comp (latι q) :=
      RingHom.ext fun r => rfl
    rw [this, ← Polynomial.hom_eval₂]
    have hp' : Polynomial.eval₂ (latι q) l p = 0 := hp
    rw [hp', map_zero]⟩
  exact isIntegral_trans (R := Zq q) (A := T) _ hlT

end Integral

/-! ## Every ring map `Λ → K̄` killing `Λ ∩ P` sends `c` to `γ̄` -/

section Kill

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

theorem rho0_kills (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C)) (wA : HeightOneSpectrum (K.OC Cb))
    (hP : redPlace q C B Bi (.inl v) = (placeDeg C (.inl v) : ℤ) • Finsupp.single (.inl wA) 1)
    (hf : KR.BasisFacts C B mc) (hI : ∀ i j k : ℕ, IntP q (tp (m3 mc i j k)))
    (o : Fin C.n → ℚ[X]) (hoI : ∀ i, IntP q (o i)) (hoF : LamF C B o = 1)
    (hoK : LamK C Cb (redBasis q B) o = 1) (hint : ∀ j, IsIntegral ℚ[X] (B.elemR C j))
    (ρ0 : latRing q C B hf hI ⟨o, hoI, hoF⟩ →+* Kbar q)
    (hJ : ∀ z, latToOC q hint z ∈ v.asIdeal → ρ0 z = 0)
    {u : Fin C.n → ℚ[X]} (hu : ∀ i, IntP q (u i)) (γ : ℚ) (hγ : γ ∈ Zq q)
    (hcγ : ∀ z : K.OC Cb, (z : FF Cb) = LamK C Cb (redBasis q B) u -
      algebraMap (Kbar q)[X] (FF Cb) (redK q (Polynomial.C γ)) → z ∈ wA.asIdeal)
    (z : latRing q C B hf hI ⟨o, hoI, hoF⟩) (hz : (z : FF C) = LamF C B u - algebraMap ℚ[X] (FF C) (Polynomial.C γ)) :
    ρ0 z = 0 := by
  classical
  obtain ⟨mc', ⟨mci', hA'⟩, hm⟩ := red_cert q hg
  have hn := redCurve_n q C hg
  have hmax' := accept_checkMax hA'
  simp only [checkMax, Bool.and_eq_true] at hmax'
  have hf' := KR.checkMaxAt_basis hmax'.1.1
  have hint' := isIntegral_of_checkMaxAt hmax'.1.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rhoOrd q hf' hn ρ0 hm o hoI hoF hoK := ⟨_, rfl⟩
  haveI : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨𝔐, h𝔐p, h𝔐⟩ := exists_prime_over_ord q hf' hint' (RingHom.ker ρ)
  -- `redIdeal P ≤ 𝔐`
  have hle : redIdeal q C B (.inl v) ≤ 𝔐 := by
    rw [redIdeal, Ideal.span_le]
    rintro y ⟨c, hc, hy⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin C.n → ℚ[X], w = fun i => Polynomial.mapRingHom (Int.castRingHom ℚ) (c i) := ⟨_, rfl⟩
    have hwI : ∀ i, IntP q (w i) := fun i => by rw [hw]; exact IntP_intCast (c i)
    have hyK : (y : FF Cb) = LamK C Cb (redBasis q B) w := by rw [hy, latK_eq_LamK, hw]
    have hcw : K.Place.val C (.inl v) (LamF C B w) < 1 := by
      rw [hw]; exact hc
    have hyord : LamK C Cb (redBasis q B) w ∈ KR.ord hf' := LamK_mem_ord q hf' hn w
    have hρy : ρ ⟨_, hyord⟩ = 0 := by
      obtain ⟨zL, hzL⟩ : ∃ zL : latRing q C B hf hI ⟨o, hoI, hoF⟩, (zL : FF C) = LamF C B w :=
        ⟨⟨_, (mem_latRing q (hf := hf) (hI := hI) (ho := ⟨o, hoI, hoF⟩)).2 ⟨w, hwI, rfl⟩⟩, rfl⟩
      have e := rhoOrd_LamK_of q hf' hn ρ0 hm o hoI hoF hoK hwI hyord zL hzL
      rw [← hρ] at e
      rw [e]
      refine hJ _ ?_
      have hv : v.valuation (FF C) ((latToOC q hint zL : K.OC C) : FF C) < 1 := by
        change v.valuation (FF C) (zL : FF C) < 1
        rw [hzL]; exact hcw
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v _).1
        ((HeightOneSpectrum.valuation_of_algebraMap (K := FF C) v _).symm.trans_lt hv)
    have hyeq : y = ⟨LamK C Cb (redBasis q B) w, ord_le_OC q hf' hint' hyord⟩ := Subtype.ext hyK
    rw [hyeq]
    exact (h𝔐 _ hyord).1 hρy
  have hne := redIdeal_ne_bot q hA hg v
  have hM0 : 𝔐 ≠ ⊥ := fun h => hne (le_bot_iff.1 (h ▸ hle))
  set w : HeightOneSpectrum (K.OC Cb) := ⟨𝔐, h𝔐p, hM0⟩
  have hcount : 0 < Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdeal q C B (.inl v))) := by
    obtain ⟨r, hr, hra⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible (Ideal.dvd_iff_le.2 hle)
    rw [associated_iff_eq.1 hra]
    exact Multiset.count_pos.2 hr
  have hwA : w = wA := by
    have h1 := redPlace_inl_inl q (B := B) (Bi := Bi) v w
    rw [hP] at h1
    by_contra hne'
    have : (Finsupp.single (Sum.inl wA : K.Place Cb) (1 : ℤ)) (Sum.inl w) = 0 :=
      Finsupp.single_eq_of_ne (fun h => hne' (Sum.inl_injective h))
    rw [Finsupp.smul_apply, this, smul_zero] at h1
    omega
  -- `c − γ`
  set g : ℚ[X] := -Polynomial.C γ
  have hgI : IntP q g := (IntP_C q hγ).neg
  obtain ⟨e, he⟩ : ∃ e : Fin C.n → ℚ[X], e = fun i : Fin C.n => if (i : ℕ) = 0 then g else 0 := ⟨_, rfl⟩
  have heI : ∀ i, IntP q (e i) := fun i => by
    rw [he]; dsimp only; split_ifs
    · exact hgI
    · exact IntP_zero
  obtain ⟨heF, heK⟩ := LamF_LamK_poly q hA hg g
  rw [← he] at heF heK
  obtain ⟨u', hu'⟩ : ∃ u' : Fin C.n → ℚ[X], u' = fun i => u i + e i := ⟨_, rfl⟩
  have hu'I : ∀ i, IntP q (u' i) := fun i => by rw [hu']; exact (hu i).add (heI i)
  have hF : LamF C B u' = LamF C B u - algebraMap ℚ[X] (FF C) (Polynomial.C γ) := by
    rw [hu', show (fun i => u i + e i) = u + e from rfl, LamF_add, heF, map_neg, sub_eq_add_neg]
  have hK : LamK C Cb (redBasis q B) u' = LamK C Cb (redBasis q B) u -
      algebraMap (Kbar q)[X] (FF Cb) (redK q (Polynomial.C γ)) := by
    have : LamK C Cb (redBasis q B) u' = LamK C Cb (redBasis q B) u + LamK C Cb (redBasis q B) e := by
      rw [LamK_eq hn, LamK_eq hn, LamK_eq hn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu']
      dsimp only
      rw [redK_add (hu i) (heI i), map_add, add_mul]
    rw [this, heK, redK_neg q (IntP_C q hγ), map_neg, sub_eq_add_neg]
  have hord : LamK C Cb (redBasis q B) u' ∈ KR.ord hf' := LamK_mem_ord q hf' hn u'
  have hmemA : (⟨LamK C Cb (redBasis q B) u', ord_le_OC q hf' hint' hord⟩ : K.OC Cb) ∈ 𝔐 := by
    have := hcγ ⟨_, ord_le_OC q hf' hint' hord⟩ hK
    rw [← hwA] at this; exact this
  have hker := (h𝔐 _ hord).2 hmemA
  rw [RingHom.mem_ker] at hker
  have e := rhoOrd_LamK_of q hf' hn ρ0 hm o hoI hoF hoK hu'I hord z (by rw [hz, hF])
  rw [← hρ] at e
  rw [← e]; exact hker
end Kill

end Risch.GC.C5c
