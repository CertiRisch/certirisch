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

end Risch.GC.C5c
