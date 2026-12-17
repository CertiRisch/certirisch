import Risch.GC.C5c.RedS9b
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS9a

/-!
# ADR 0065 C5c-4, S9b (`checkI_charpolyAt`, review M-1 (a)–(b)): check (i) per place

For a finite place `P` with `redPlaceK P = deg P · Ā` and `c ∈ O_(p)` with `c̄ − γ̄ ∈ Ā`:
* `M = Λ/(Λ ∩ P)` is finite over `ℤ_(p)` (S9a: the generator of `P ∩ K[x]` has a unit leading coefficient);
* every maximal ideal of `M` over `p` maps to a place of `C̄` containing `redIdealK P`, hence to `Ā`, so `c − γ` lies
  in all of them and is nilpotent mod `p`;
* `c`'s characteristic polynomial on `κ(P)` is that of `c` on the free `ℤ_(p)`-module `M`, so it is `p`-integral and
  `≡ (T − γ̄)^{deg P}`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

local notation "tp" => CPolynomial.toPoly

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

lemma ker_σq_le {r : ZS hR} (hr : σS hR r = 0) : ∃ s : ZS hR, r = ((R.p : ℕ) : ZS hR) * s := by
  have hdiv : (r : K) / R.p ∈ ZS hR := div_mem_Zq r.2 (by rw [res_eq_σS hR r]; exact hr)
  refine ⟨⟨_, hdiv⟩, Subtype.ext ?_⟩
  have hq0 : ((R.p : ℕ) : K) ≠ 0 := by exact_mod_cast (Fact.out : R.p.Prime).ne_zero
  simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp

lemma σq_surjective : Function.Surjective (σS hR) := fun a =>
  ⟨((a.val : ℕ) : ZS hR), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- **Residue fields over `p` embed in `K̄`.** For an integral `ℤ_(p)`-algebra `S` and a maximal ideal `𝔔` containing
`p`, a ring map `S → K̄` killing `𝔔`. -/
lemma exists_hom_of_maxZq {S : Type*} [CommRing S] [Algebra (ZS hR) S] [Algebra.IsIntegral (ZS hR) S]
    (𝔔 : Ideal S) [𝔔.IsMaximal] (hq : algebraMap (ZS hR) S ((R.p : ℕ) : ZS hR) ∈ 𝔔) :
    ∃ ρ : S →+* Kbar R.p, ∀ z ∈ 𝔔, ρ z = 0 := by
  classical
  letI : Field (S ⧸ 𝔔) := Ideal.Quotient.field 𝔔
  set θ : ZS hR →+* S ⧸ 𝔔 := (Ideal.Quotient.mk 𝔔).comp (algebraMap (ZS hR) S)
  have hker : RingHom.ker (σS hR) ≤ RingHom.ker θ := by
    intro r hr
    obtain ⟨s, rfl⟩ := ker_σq_le hR hr
    rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact 𝔔.mul_mem_right _ hq
  set ι : ZMod R.p →+* S ⧸ 𝔔 := (σS hR).liftOfSurjective (σq_surjective hR) ⟨θ, hker⟩
  have hι : ι.comp (σS hR) = θ := (σS hR).liftOfSurjective_comp (σq_surjective hR) ⟨θ, hker⟩
  letI : Algebra (ZMod R.p) (S ⧸ 𝔔) := ι.toAlgebra
  have halg : Algebra.IsAlgebraic (ZMod R.p) (S ⧸ 𝔔) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := ZS hR) s
    refine IsIntegral.isAlgebraic ⟨p.map (σS hR), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (ι.comp (σS hR)) _ p = 0
    rw [hι, ← Polynomial.hom_eval₂, hp, map_zero]
  let L : (S ⧸ 𝔔) →ₐ[ZMod R.p] Kbar R.p := IsAlgClosed.lift
  exact ⟨L.toRingHom.comp (Ideal.Quotient.mk 𝔔), fun z hz => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hz]⟩

/-! ## `Realizes` and `ℤ_(p)` -/

section Bridge

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}

/-- Over `K` the bridge is `SDVR`'s: `S` is defined through `σ`. -/
lemma isInt_iff_Zq (hR : R.Realizes σ) (a : K) : R.isInt a = true ↔ a ∈ ZS hR := isInt_iff_ZS hR a

lemma res_eq_σq (hR : R.Realizes σ) {a : K} (ha : a ∈ ZS hR) : R.res a = σS hR ⟨a, ha⟩ := res_eq_σS hR ⟨a, ha⟩

end Bridge

/-! ## The primitive generator of `P ∩ K[x]` -/

section Gen

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- The primitive generator of `P ∩ K[x]`: `R`-integral with nonzero reduction (over ℚ, primitive over `ℤ`). -/
lemma exists_prim_gen {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∃ f : K[X], IntP hR f ∧ redK R f ≠ 0 ∧ Ideal.span {f} = v.asIdeal.under K[X] := by
  classical
  set μ : K[X] := genUnder v.asIdeal
  have hμ0 : μ ≠ 0 := genUnder_ne_zero v.asIdeal v.ne_bot
  obtain ⟨u, hu0, hint, hred⟩ := exists_unit_content hR μ hμ0
  refine ⟨Polynomial.C u * μ, hint, hred, ?_⟩
  rw [← span_genUnder, Ideal.span_singleton_mul_left_unit (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hu0))]

end Gen

/-! ## `M = Λ/(Λ ∩ P)` is integral over `ℤ_(p)` -/

section Integral

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] {B : OrderBasis K} {c : MaxCert K}
  {hf : KR.BasisFacts D B c} {hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k))}
  {ho : ∃ o : Fin D.n → K[X], (∀ i, IntP hR (o i)) ∧ LamF D B o = 1}

/-- `ℤ_(p) → Λ/J`. -/
noncomputable def zqToQuot (J : Ideal (latRing hR D B hf hI ho)) : ZS hR →+* latRing hR D B hf hI ho ⧸ J :=
  (Ideal.Quotient.mk J).comp ((latι hR).comp Polynomial.C)

lemma quot_poly_eq (J : Ideal (latRing hR D B hf hI ho)) (r : (ZS hR)[X]) :
    Ideal.Quotient.mk J (latι hR r) = Polynomial.eval₂ (zqToQuot hR J) (Ideal.Quotient.mk J (latι hR X)) r := by
  have : (Ideal.Quotient.mk J).comp (latι hR) =
      Polynomial.eval₂RingHom (zqToQuot hR J) (Ideal.Quotient.mk J (latι hR X)) :=
    Polynomial.ringHom_ext (fun a => by simp [zqToQuot]) (by simp)
  exact congrArg (fun f => f r) this

/-- **`M` is integral over `ℤ_(p)`** when `P ∩ ℤ_(p)[x]` contains a monic polynomial. -/
lemma quot_isIntegralElem (J : Ideal (latRing hR D B hf hI ho)) (g : (ZS hR)[X]) (hgm : g.Monic)
    (hgJ : latι hR g ∈ J) (s : latRing hR D B hf hI ho ⧸ J) : (zqToQuot hR J).IsIntegralElem s := by
  classical
  letI : Algebra (ZS hR) (latRing hR D B hf hI ho ⧸ J) := (zqToQuot hR J).toAlgebra
  set ξ := Ideal.Quotient.mk J (latι hR X)
  have hξ : IsIntegral (ZS hR) ξ := ⟨g, hgm, by
    change Polynomial.eval₂ (zqToQuot hR J) ξ g = 0
    rw [← quot_poly_eq hR, Ideal.Quotient.eq_zero_iff_mem]; exact hgJ⟩
  set T := integralClosure (ZS hR) (latRing hR D B hf hI ho ⧸ J)
  have hpolyT : ∀ r : (ZS hR)[X], Ideal.Quotient.mk J (latι hR r) ∈ T := fun r => by
    rw [quot_poly_eq hR]
    change Polynomial.aeval ξ r ∈ T
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hξ) (Polynomial.aeval_mem_adjoin_singleton _ _)
  obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective s
  haveI := lat_isIntegral hR (hf := hf) (hI := hI) (ho := ho)
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := (ZS hR)[X]) l
  let φ : (ZS hR)[X] →+* T :=
    { toFun := fun r => ⟨_, hpolyT r⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hlT : IsIntegral T (Ideal.Quotient.mk J l) := ⟨p.map φ, hpm.map _, by
    rw [Polynomial.eval₂_map]
    have : (algebraMap T (latRing hR D B hf hI ho ⧸ J)).comp φ = (Ideal.Quotient.mk J).comp (latι hR) :=
      RingHom.ext fun r => rfl
    rw [this, ← Polynomial.hom_eval₂]
    have hp' : Polynomial.eval₂ (latι hR) l p = 0 := hp
    rw [hp', map_zero]⟩
  exact isIntegral_trans (R := ZS hR) (A := T) _ hlT

end Integral

/-! ## Every ring map `Λ → K̄` killing `Λ ∩ P` sends `c` to `γ̄` -/

section Kill

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

local notation "Cb" => redCurveK R C

theorem rho0_kills (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (wA : HeightOneSpectrum (Risch.GC.K.OC Cb))
    (hP : redPlaceK R C B Bi (.inl v) = (placeDeg C (.inl v) : ℤ) • Finsupp.single (.inl wA) 1)
    (hf : KR.BasisFacts C B mc) (hI : ∀ i j k : ℕ, IntP hR (tp (m3 mc i j k)))
    (o : Fin C.n → K[X]) (hoI : ∀ i, IntP hR (o i)) (hoF : LamF C B o = 1)
    (hoK : LamK C Cb (redBasisK R B) o = 1) (hint : ∀ j, IsIntegral K[X] (B.elemR C j))
    (ρ0 : latRing hR C B hf hI ⟨o, hoI, hoF⟩ →+* Kbar R.p)
    (hJ : ∀ z, latToOC hR hint z ∈ v.asIdeal → ρ0 z = 0)
    {u : Fin C.n → K[X]} (hu : ∀ i, IntP hR (u i)) (γ : K) (hγ : γ ∈ ZS hR)
    (hcγ : ∀ z : Risch.GC.K.OC Cb, (z : FF Cb) = LamK C Cb (redBasisK R B) u -
      algebraMap (Kbar R.p)[X] (FF Cb) (redK R (Polynomial.C γ)) → z ∈ wA.asIdeal)
    (z : latRing hR C B hf hI ⟨o, hoI, hoF⟩) (hz : (z : FF C) = LamF C B u - algebraMap K[X] (FF C) (Polynomial.C γ)) :
    ρ0 z = 0 := by
  classical
  obtain ⟨mc', ⟨mci', hA'⟩, hm⟩ := red_cert hR hg
  have hn := redCurveK_n R C hg
  have hmax' := accept_checkMax hA'
  simp only [checkMax, Bool.and_eq_true] at hmax'
  have hf' := KR.checkMaxAt_basis hmax'.1.1
  have hint' := isIntegral_of_checkMaxAt hmax'.1.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rhoOrd hR hf' hn ρ0 hm o hoI hoF hoK := ⟨_, rfl⟩
  haveI : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨𝔐, h𝔐p, h𝔐⟩ := exists_prime_over_ord hf' hint' (RingHom.ker ρ)
  -- `redIdealK P ≤ 𝔐`
  have hle : redIdealK R C B (.inl v) ≤ 𝔐 := by
    rw [redIdealK, Ideal.span_le]
    rintro y ⟨c, hcI, hc, hy⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin C.n → K[X], w = c := ⟨_, rfl⟩
    have hwI : ∀ i, IntP hR (w i) := fun i k => by rw [hw]; exact (isInt_iff_ZS hR _).1 (hcI i k)
    have hyK : (y : FF Cb) = LamK C Cb (redBasisK R B) w := by rw [hy, latK_eq_LamK, hw]
    have hcw : Risch.GC.K.Place.val C (.inl v) (LamF C B w) < 1 := by
      rw [hw]; exact hc
    have hyord : LamK C Cb (redBasisK R B) w ∈ KR.ord hf' := LamK_mem_ord hf' hn w
    have hρy : ρ ⟨_, hyord⟩ = 0 := by
      obtain ⟨zL, hzL⟩ : ∃ zL : latRing hR C B hf hI ⟨o, hoI, hoF⟩, (zL : FF C) = LamF C B w :=
        ⟨⟨_, (mem_latRing hR (hf := hf) (hI := hI) (ho := ⟨o, hoI, hoF⟩)).2 ⟨w, hwI, rfl⟩⟩, rfl⟩
      have e := rhoOrd_LamK_of hR hf' hn ρ0 hm o hoI hoF hoK hwI hyord zL hzL
      rw [← hρ] at e
      rw [e]
      refine hJ _ ?_
      have hv : v.valuation (FF C) ((latToOC hR hint zL : Risch.GC.K.OC C) : FF C) < 1 := by
        change v.valuation (FF C) (zL : FF C) < 1
        rw [hzL]; exact hcw
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v _).1
        ((HeightOneSpectrum.valuation_of_algebraMap (K := FF C) v _).symm.trans_lt hv)
    have hyeq : y = ⟨LamK C Cb (redBasisK R B) w, ord_le_OC hf' hint' hyord⟩ := Subtype.ext hyK
    rw [hyeq]
    exact (h𝔐 _ hyord).1 hρy
  have hne := redIdeal_ne_bot hR hA hg v
  have hM0 : 𝔐 ≠ ⊥ := fun h => hne (le_bot_iff.1 (h ▸ hle))
  set w : HeightOneSpectrum (Risch.GC.K.OC Cb) := ⟨𝔐, h𝔐p, hM0⟩
  have hcount : 0 < Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealK R C B (.inl v))) := by
    obtain ⟨r, hr, hra⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible (Ideal.dvd_iff_le.2 hle)
    rw [associated_iff_eq.1 hra]
    exact Multiset.count_pos.2 hr
  have hwA : w = wA := by
    have h1 := redPlace_inl_inl (B := B) (Bi := Bi) v w
    rw [hP] at h1
    by_contra hne'
    have : (Finsupp.single (Sum.inl wA : Risch.GC.K.Place Cb) (1 : ℤ)) (Sum.inl w) = 0 :=
      Finsupp.single_eq_of_ne (fun h => hne' (Sum.inl_injective h))
    rw [Finsupp.smul_apply, this, smul_zero] at h1
    omega
  -- `c − γ`
  set g : K[X] := -Polynomial.C γ
  have hgI : IntP hR g := (IntP_C hR hγ).neg
  obtain ⟨e, he⟩ : ∃ e : Fin C.n → K[X], e = fun i : Fin C.n => if (i : ℕ) = 0 then g else 0 := ⟨_, rfl⟩
  have heI : ∀ i, IntP hR (e i) := fun i => by
    rw [he]; dsimp only; split_ifs
    · exact hgI
    · exact IntP_zero
  obtain ⟨heF, heK⟩ := LamF_LamK_poly hR hA hg g
  rw [← he] at heF heK
  obtain ⟨u', hu'⟩ : ∃ u' : Fin C.n → K[X], u' = fun i => u i + e i := ⟨_, rfl⟩
  have hu'I : ∀ i, IntP hR (u' i) := fun i => by rw [hu']; exact (hu i).add (heI i)
  have hF : LamF C B u' = LamF C B u - algebraMap K[X] (FF C) (Polynomial.C γ) := by
    rw [hu', show (fun i => u i + e i) = u + e from rfl, LamF_add, heF, map_neg, sub_eq_add_neg]
  have hK : LamK C Cb (redBasisK R B) u' = LamK C Cb (redBasisK R B) u -
      algebraMap (Kbar R.p)[X] (FF Cb) (redK R (Polynomial.C γ)) := by
    have : LamK C Cb (redBasisK R B) u' = LamK C Cb (redBasisK R B) u + LamK C Cb (redBasisK R B) e := by
      rw [LamK_eq hn, LamK_eq hn, LamK_eq hn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu']
      dsimp only
      rw [redK_add (hu i) (heI i), map_add, add_mul]
    rw [this, heK, redK_neg hR (IntP_C hR hγ), map_neg, sub_eq_add_neg]
  have hord : LamK C Cb (redBasisK R B) u' ∈ KR.ord hf' := LamK_mem_ord hf' hn u'
  have hmemA : (⟨LamK C Cb (redBasisK R B) u', ord_le_OC hf' hint' hord⟩ : Risch.GC.K.OC Cb) ∈ 𝔐 := by
    have := hcγ ⟨_, ord_le_OC hf' hint' hord⟩ hK
    rw [← hwA] at this; exact this
  have hker := (h𝔐 _ hord).2 hmemA
  rw [RingHom.mem_ker] at hker
  have e := rhoOrd_LamK_of hR hf' hn ρ0 hm o hoI hoF hoK hu'I hord z (by rw [hz, hF])
  rw [← hρ] at e
  rw [← e]; exact hker
end Kill

end Risch.GC.C5c.OverK
