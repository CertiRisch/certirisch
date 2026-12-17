import Risch.GC.C5c.RedS9a
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedHomK

/-!
# ADR 0065 C5c-4, S9a (`lc_unit_of_affine hR`, review M-1 (a)): lying-over hR at infinity

Let `P` be a finite place with `x ∉ P`, `f` the primitive generator of `P ∩ K[x]`, and `Q` the place `P` in the chart
at infinity. If `p ∣ lc f`, then `Λ∞ ∩ Q ∩ ℤ_(p)[t] ⊆ (p, t)` (`under_le_qX hR`: Gauss on `f`, since `f^rev(0) = lc f`), so a
prime of `Λ∞` lies over hR `(p, t)`. Its residue field is algebraic over hR `𝔽_p`, and the resulting map `Λ∞ → K̄`
extends to `Ō∞` (`rhoOrd`). Its kernel is a place of `C̄` at infinity containing `redIdealInfK P`, so `redPlaceK P` has a
part at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

local notation "tp" => CPolynomial.toPoly

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "xI" => algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X

lemma res_mul_of_mem {a b : K} (ha : a ∈ ZS hR) (hb : b ∈ ZS hR) : R.res (a * b) = R.res a * R.res b := by
  rw [res_eq_σS hR ⟨_, (ZS hR).mul_mem ha hb⟩, res_eq_σS hR ⟨a, ha⟩, res_eq_σS hR ⟨b, hb⟩, ← map_mul]; rfl

/-- **Gauss's lemma over `S`, by reduction.** If `f` is `R`-integral with nonzero reduction (primitive) and `g = f·h`
is `R`-integral, so is `h`. (Over ℚ this was `IsPrimitive.dvd_of_fraction_map_dvd_fraction_map` over hR `ℤ`.) -/
lemma gauss_IntP {f g h : K[X]} (hfI : IntP hR f) (hfr : redK R f ≠ 0) (hgI : IntP hR g) (hh : g = f * h) :
    IntP hR h := by
  classical
  by_contra hnot
  have hh0 : h ≠ 0 := fun h0 => hnot (by rw [h0]; exact IntP_zero)
  obtain ⟨j, hj, hjmax⟩ := h.support.exists_max_image (fun i => ‖σ (h.coeff i)‖) (Polynomial.support_nonempty.2 hh0)
  have hp1 : (0 : ℝ) < R.p := by linarith [one_lt_p (R := R)]
  have hbig : 1 < ‖σ (h.coeff j)‖ := by
    by_contra hle
    apply hnot; intro k
    by_cases hk : k ∈ h.support
    · exact (mem_ZS hR).2 ((hjmax k hk).trans (not_lt.1 hle))
    · rw [Polynomial.notMem_support_iff.1 hk]; exact (ZS hR).zero_mem
  have hy0 : σ (h.coeff j) ≠ 0 := (map_ne_zero σ).2 (Polynomial.mem_support_iff.1 hj)
  set v := (σ (h.coeff j)).valuation
  have hnj : ‖σ (h.coeff j)‖ = (R.p : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hy0
  have hv : v < 0 := by
    rw [hnj] at hbig
    have := (one_lt_zpow_iff_right₀ (one_lt_p (R := R))).1 hbig
    linarith
  set u : K := (R.p : K) ^ (-v)
  have hpv : ‖σ u‖ = (R.p : ℝ) ^ v := by
    rw [map_zpow₀, norm_zpow, map_natCast, Padic.norm_p, inv_zpow', neg_neg]
  have hh'I : IntP hR (Polynomial.C u * h) := fun k => by
    rw [Polynomial.coeff_C_mul, mem_ZS hR, map_mul, norm_mul, hpv]
    by_cases hk : k ∈ h.support
    · calc (R.p : ℝ) ^ v * ‖σ (h.coeff k)‖ ≤ (R.p : ℝ) ^ v * ‖σ (h.coeff j)‖ :=
            mul_le_mul_of_nonneg_left (hjmax k hk) (zpow_nonneg hp1.le _)
        _ = 1 := by rw [hnj, ← zpow_add₀ hp1.ne', add_neg_cancel, zpow_zero]
    · rw [Polynomial.notMem_support_iff.1 hk, map_zero, norm_zero, mul_zero]; exact zero_le_one
  have hnorm1 : ‖σ ((Polynomial.C u * h).coeff j)‖ = 1 := by
    rw [Polynomial.coeff_C_mul, map_mul, norm_mul, hpv, hnj, ← zpow_add₀ hp1.ne', add_neg_cancel, zpow_zero]
  have hh'r : redK R (Polynomial.C u * h) ≠ 0 := by
    intro h0
    have hc := congrArg (Polynomial.coeff · j) h0
    simp only [Polynomial.coeff_zero] at hc
    rw [coeff_redK hR, map_eq_zero_iff _ (algebraMap (ZMod R.p) (Kbar R.p)).injective] at hc
    have hmem : (Polynomial.C u * h).coeff j ∈ ZS hR := (mem_ZS hR).2 hnorm1.le
    have hlt := (σS_eq_zero_iff hR ⟨_, hmem⟩).1 (by rw [← res_eq_σS hR ⟨_, hmem⟩]; exact hc)
    change ‖σ ((Polynomial.C u * h).coeff j)‖ < 1 at hlt
    rw [hnorm1] at hlt
    exact lt_irrefl _ hlt
  have hult : ‖σ u‖ < 1 := by rw [hpv]; exact zpow_lt_one_of_neg₀ (one_lt_p (R := R)) hv
  have huS : u ∈ ZS hR := (mem_ZS hR).2 hult.le
  have huI : IntP hR (Polynomial.C u) := fun k => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact huS
    · exact (ZS hR).zero_mem
  have hur : redK R (Polynomial.C u) = 0 := by
    ext k
    rw [coeff_redK hR, Polynomial.coeff_C, Polynomial.coeff_zero]
    split_ifs
    · rw [res_eq_σS hR ⟨u, huS⟩, (σS_eq_zero_iff hR ⟨u, huS⟩).2 hult, map_zero]
    · rw [res_zero hR, map_zero]
  have h1 : redK R (Polynomial.C u * g) = 0 := by rw [redK_mul huI hgI, hur, zero_mul]
  have h2 : redK R (Polynomial.C u * g) = redK R f * redK R (Polynomial.C u * h) := by
    rw [hh, mul_left_comm, redK_mul hfI hh'I]
  rw [h2] at h1
  exact mul_ne_zero hfr hh'r h1

/-- **Gauss at infinity.** If `p ∣ lc f`, every `r ∈ ℤ_(p)[t]` vanishing at `P` (read in the chart at infinity) lies
in `(p, t)`. -/
lemma under_le_qX (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hx : xI ∉ v.asIdeal) (f : K[X])
    (hf : Ideal.span {f} = v.asIdeal.under K[X]) (hfI : IntP hR f) (hfr : redK R f ≠ 0)
    (hlc : R.res f.leadingCoeff = 0) (r : (ZS hR)[X])
    (hr : (infOfFin C v hx).valuation (FF C.atInf) (algebraMap K[X] (FF C.atInf) (zqPoly hR r)) < 1) :
    r ∈ Ideal.span {Polynomial.C ((R.p : ℕ) : ZS hR), X} := by
  classical
  rw [Ideal.mem_span_pair]
  by_cases h0 : r.coeff 0 = 0
  · obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 h0
    exact ⟨0, s, by rw [hs, zero_mul, zero_add, mul_comm]⟩
  set N := r.natDegree
  set g : K[X] := reflect N (zqPoly hR r)
  have hzN : (zqPoly hR r).natDegree = N := by
    rw [zqPoly, Polynomial.coe_mapRingHom]; exact Polynomial.natDegree_map_eq_of_injective Subtype.val_injective r
  have hgN : g.natDegree ≤ N := Polynomial.natDegree_reflect_le.trans (by rw [hzN]; omega)
  have hkey : algebraMap K[X] (FF C.atInf) (zqPoly hR r) =
      xF C.atInf ^ N * Risch.GC.K.phiInf C (algebraMap K[X] (FF C) g) := by
    rw [← alg_reflect_eq g hgN, Polynomial.reflect_reflect]
  have htv : (infOfFin C v hx).valuation (FF C.atInf) (xF C.atInf) = 1 := by
    rw [xF_atInf_eq, IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C.atInf) (FF C.atInf),
      HeightOneSpectrum.valuation_of_algebraMap, (infOfFin C v hx).intValuation_eq_one_iff.2 (t_not_mem_infOfFin v hx)]
  rw [hkey, map_mul, map_pow, htv, one_pow, one_mul, val_infOfFin, RingEquiv.symm_apply_apply,
    IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem] at hr
  have hgmem : g ∈ v.asIdeal.under K[X] := hr
  rw [← hf, Ideal.mem_span_singleton] at hgmem
  obtain ⟨h, hh⟩ := hgmem
  have hgI : IntP hR g := IntP_reflect (IntP_zqPoly hR r) N
  have hhI : IntP hR h := gauss_IntP hR hfI hfr hgI hh
  have hgN' : g.coeff N = r.coeff 0 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, zqPoly, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map]
    rfl
  have hf0 : f ≠ 0 := fun h' => hfr (by rw [h', redK_zero hR])
  have hh0 : h ≠ 0 := fun h' => h0 (Subtype.ext (by
    have := congrArg (fun p => p.coeff N) hh
    simp only [h', mul_zero, Polynomial.coeff_zero, hgN'] at this
    exact this))
  have hfdeg : f.natDegree + h.natDegree = N := by
    have hgd : g.natDegree = N :=
      le_antisymm hgN (Polynomial.le_natDegree_of_ne_zero (by rw [hgN']; exact fun h' => h0 (Subtype.ext h')))
    rw [← hgd, hh, Polynomial.natDegree_mul hf0 hh0]
  have hlcN : g.coeff N = f.leadingCoeff * h.leadingCoeff := by
    rw [hh, ← hfdeg, Polynomial.coeff_mul_degree_add_degree]
  have hr0 : R.res ((r.coeff 0 : ZS hR) : K) = 0 := by
    have hfl : f.leadingCoeff ∈ ZS hR := hfI _
    have hhl : h.leadingCoeff ∈ ZS hR := hhI _
    rw [← hgN', hlcN, res_mul_of_mem hR hfl hhl, hlc, zero_mul]
  have hdiv : ((r.coeff 0 : ZS hR) : K) / R.p ∈ ZS hR := div_mem_Zq (r.coeff 0).2 hr0
  obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 (show (r - Polynomial.C (r.coeff 0)).coeff 0 = 0 by simp)
  refine ⟨Polynomial.C ⟨_, hdiv⟩, s, ?_⟩
  have hq0 : ((R.p : ℕ) : K) ≠ 0 := by exact_mod_cast (Fact.out : R.p.Prime).ne_zero
  have hCq : Polynomial.C (⟨_, hdiv⟩ : ZS hR) * Polynomial.C ((R.p : ℕ) : ZS hR) = Polynomial.C (r.coeff 0) := by
    rw [← Polynomial.C_mul]; congr 1; apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp
  rw [hCq, mul_comm s, ← hs]; ring

/-! ## The prime `(p, t)` and residue fields over hR it -/

/-- `r ↦ r(0) mod p`. -/
noncomputable def psiQX : (ZS hR)[X] →+* ZMod R.p := (σS hR).comp Polynomial.constantCoeff

lemma psiQX_surjective : Function.Surjective (psiQX hR) := fun a => by
  refine ⟨Polynomial.C ((a.val : ℕ) : ZS hR), ?_⟩
  rw [psiQX, RingHom.comp_apply, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero, map_natCast,
    ZMod.natCast_zmod_val]

lemma mem_qX_of {r : (ZS hR)[X]} (hr : psiQX hR r = 0) : r ∈ Ideal.span {Polynomial.C ((R.p : ℕ) : ZS hR), X} := by
  rw [Ideal.mem_span_pair]
  have hr0 : R.res ((r.coeff 0 : ZS hR) : K) = 0 := by
    simp only [psiQX, RingHom.comp_apply, Polynomial.constantCoeff_apply] at hr
    rw [res_eq_σS hR (r.coeff 0)]; exact hr
  have hdiv : ((r.coeff 0 : ZS hR) : K) / R.p ∈ ZS hR := div_mem_Zq (r.coeff 0).2 hr0
  obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.2 (show (r - Polynomial.C (r.coeff 0)).coeff 0 = 0 by simp)
  refine ⟨Polynomial.C ⟨_, hdiv⟩, s, ?_⟩
  have hq0 : ((R.p : ℕ) : K) ≠ 0 := by exact_mod_cast (Fact.out : R.p.Prime).ne_zero
  have hCq : Polynomial.C (⟨_, hdiv⟩ : ZS hR) * Polynomial.C ((R.p : ℕ) : ZS hR) = Polynomial.C (r.coeff 0) := by
    rw [← Polynomial.C_mul]; congr 1; apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_natCast]; field_simp
  rw [hCq, mul_comm s, ← hs]; ring

lemma ker_psiQX : RingHom.ker (psiQX hR) = Ideal.span {Polynomial.C ((R.p : ℕ) : ZS hR), X} := by
  refine le_antisymm (fun r hr => mem_qX_of hR hr) ?_
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  · simp [psiQX]
  · simp [psiQX]

instance qX_isMaximal : (Ideal.span {Polynomial.C ((R.p : ℕ) : ZS hR), (X : (ZS hR)[X])}).IsMaximal := by
  rw [← ker_psiQX hR]; exact RingHom.ker_isMaximal_of_surjective _ (psiQX_surjective hR)

/-- **Residue fields over hR `(p, t)` embed in `K̄`.** For an integral `ℤ_(p)[t]`-algebra `S` and a prime `𝔔` of `S` over hR
`(p, t)`, a ring map `S → K̄` killing `𝔔`. -/
lemma exists_hom_of_over {S : Type*} [CommRing S] [Algebra (ZS hR)[X] S] [Algebra.IsIntegral (ZS hR)[X] S]
    (𝔔 : Ideal S) [𝔔.IsPrime] (h𝔔 : 𝔔.under (ZS hR)[X] = Ideal.span {Polynomial.C ((R.p : ℕ) : ZS hR), X}) :
    ∃ ρ : S →+* Kbar R.p, ∀ z ∈ 𝔔, ρ z = 0 := by
  classical
  have hmax : 𝔔.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (ZS hR)[X] S)
    (Algebra.IsIntegral.isIntegral (R := (ZS hR)[X]) (A := S)) 𝔔 (by
      change (𝔔.under (ZS hR)[X]).IsMaximal; rw [h𝔔]; infer_instance)
  letI : Field (S ⧸ 𝔔) := Ideal.Quotient.field 𝔔
  set θ : (ZS hR)[X] →+* S ⧸ 𝔔 := (Ideal.Quotient.mk 𝔔).comp (algebraMap (ZS hR)[X] S)
  have hker : RingHom.ker (psiQX hR) ≤ RingHom.ker θ := by
    rw [ker_psiQX hR, ← h𝔔]
    intro r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hr
  set ι : ZMod R.p →+* S ⧸ 𝔔 := (psiQX hR).liftOfSurjective (psiQX_surjective hR) ⟨θ, hker⟩
  have hι : ι.comp (psiQX hR) = θ := (psiQX hR).liftOfSurjective_comp (psiQX_surjective hR) ⟨θ, hker⟩
  letI : Algebra (ZMod R.p) (S ⧸ 𝔔) := ι.toAlgebra
  have halg : Algebra.IsAlgebraic (ZMod R.p) (S ⧸ 𝔔) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := (ZS hR)[X]) s
    refine IsIntegral.isAlgebraic ⟨p.map (psiQX hR), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (ι.comp (psiQX hR)) _ p = 0
    rw [hι, ← Polynomial.hom_eval₂, hp, map_zero]
  let L : (S ⧸ 𝔔) →ₐ[ZMod R.p] Kbar R.p := IsAlgClosed.lift
  exact ⟨L.toRingHom.comp (Ideal.Quotient.mk 𝔔), fun z hz => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hz]⟩

/-! ## From `Λ` and `Ō` to places -/

section Places

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] {B : OrderBasis K} {c : MaxCert K}
  {hf : KR.BasisFacts D B c} {hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k))}
  {ho : ∃ o : Fin D.n → K[X], (∀ i, IntP hR (o i)) ∧ LamF D B o = 1}

lemma lat_isIntegral_elem (hint : ∀ j, IsIntegral K[X] (B.elemR D j)) {z : FF D}
    (hz : z ∈ latRing hR D B hf hI ho) : IsIntegral K[X] z := by
  obtain ⟨v, -, rfl⟩ := hz
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (hint i)

/-- `Λ ⊆ O`. -/
noncomputable def latToOC (hint : ∀ j, IsIntegral K[X] (B.elemR D j)) : latRing hR D B hf hI ho →+* Risch.GC.K.OC D where
  toFun z := ⟨z, lat_isIntegral_elem hR hint z.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Places

section OrdPlaces

variable {D' : Curve (Kbar R.p)} [Fact (Irreducible D'.toPolyK)]
  {B' : OrderBasis (Kbar R.p)} {c' : MaxCert (Kbar R.p)}

lemma ord_le_OC (hf' : KR.BasisFacts D' B' c') (hint : ∀ j, IsIntegral (Kbar R.p)[X] (B'.elemR D' j))
    {z : FF D'} (hz : z ∈ KR.ord hf') : z ∈ Risch.GC.K.OC D' := by
  have h1 : (KR.ord hf').toSubmodule ≤ (Risch.GC.K.OC D').toSubmodule := by
    rw [KR.ord_toSubmodule, OrderBasis.spanR, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; exact hint j
  exact h1 hz

/-- **Lying-over hR from the order to `OC`.** Every prime of `ord` is the trace of a prime of `OC`. -/
lemma exists_prime_over_ord (hf' : KR.BasisFacts D' B' c') (hint : ∀ j, IsIntegral (Kbar R.p)[X] (B'.elemR D' j))
    (𝔪 : Ideal (KR.ord hf')) [𝔪.IsPrime] :
    ∃ 𝔐 : Ideal (Risch.GC.K.OC D'), 𝔐.IsPrime ∧ ∀ (z : FF D') (hz : z ∈ KR.ord hf'),
      ((⟨z, hz⟩ : KR.ord hf') ∈ 𝔪 ↔ (⟨z, ord_le_OC hf' hint hz⟩ : Risch.GC.K.OC D') ∈ 𝔐) := by
  classical
  let ι : KR.ord hf' →+* Risch.GC.K.OC D' :=
    { toFun := fun z => ⟨z, ord_le_OC hf' hint z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (KR.ord hf') (Risch.GC.K.OC D') := ι.toAlgebra
  have hι : ∀ z, algebraMap (KR.ord hf') (Risch.GC.K.OC D') z = ι z := fun _ => rfl
  haveI : Algebra.IsIntegral (KR.ord hf') (Risch.GC.K.OC D') := ⟨fun w => by
    have hw : IsIntegral (Kbar R.p)[X] (w : FF D') := w.2
    obtain ⟨p, hpm, hp⟩ := hw
    refine ⟨p.map (algebraMap (Kbar R.p)[X] (KR.ord hf')), hpm.map _, ?_⟩
    apply Subtype.ext
    rw [Polynomial.eval₂_map]
    have : (Polynomial.eval₂ ((algebraMap (KR.ord hf') (Risch.GC.K.OC D')).comp (algebraMap (Kbar R.p)[X] (KR.ord hf'))) w p :
        Risch.GC.K.OC D') = Polynomial.eval₂ (algebraMap (Kbar R.p)[X] (Risch.GC.K.OC D')) w p := by
      congr 1
    rw [this]
    change ((Polynomial.aeval w p : Risch.GC.K.OC D') : FF D') = 0
    rw [← Subalgebra.aeval_coe]; exact hp⟩
  have hker : (⊥ : Ideal (Risch.GC.K.OC D')).under (KR.ord hf') ≤ 𝔪 := by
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

include hR in
/-- If `x` vanishes at `P`, the primitive generator of `P ∩ K[x]` is `c·x`, and `c` reduces to a nonzero residue. -/
lemma isUnit_lc_of_X_mem (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hx : xI ∈ v.asIdeal) (f : K[X])
    (hf : Ideal.span {f} = v.asIdeal.under K[X]) (hfr : redK R f ≠ 0) :
    R.res f.leadingCoeff ≠ 0 := by
  classical
  have hXmem : (X : K[X]) ∈ v.asIdeal.under K[X] := hx
  rw [← hf, Ideal.mem_span_singleton] at hXmem
  obtain ⟨g, hg⟩ := hXmem
  have hnu : ¬ IsUnit f := fun hu => by
    have : v.asIdeal.under K[X] = ⊤ := by rw [← hf, Ideal.span_singleton_eq_top]; exact hu
    exact (Ideal.IsPrime.under K[X] v.asIdeal).ne_top this
  have hgu : IsUnit g := (Polynomial.irreducible_X.isUnit_or_isUnit hg).resolve_left hnu
  obtain ⟨b, hb0, rfl⟩ := Polynomial.isUnit_iff.1 hgu
  have hb : (b : K) ≠ 0 := hb0.ne_zero
  have hfX : f = Polynomial.C b⁻¹ * X := by
    calc f = f * Polynomial.C b * Polynomial.C b⁻¹ := by
          rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb, Polynomial.C_1, mul_one]
      _ = Polynomial.C b⁻¹ * X := by rw [← hg, mul_comm]
  have hd1 : f.natDegree = 1 := by rw [hfX]; exact Polynomial.natDegree_C_mul_X _ (inv_ne_zero hb)
  intro hlc
  apply hfr
  ext k
  rw [coeff_redK hR, Polynomial.coeff_zero]
  by_cases hk : k = 1
  · subst hk; rw [show f.coeff 1 = f.leadingCoeff by rw [Polynomial.leadingCoeff, hd1], hlc, map_zero]
  · rw [show f.coeff k = 0 by rw [hfX, Polynomial.coeff_C_mul_X, if_neg hk], res_zero hR, map_zero]

variable {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

local notation "Cb" => redCurveK R C

/-- **S9a (`lc_unit_of_affine hR`, review M-1 (a)).** If a finite place `P` reduces into the affine chart only, the
primitive generator of `P ∩ K[x]` has a `p`-unit leading coefficient. -/
theorem lc_unit_of_affine (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (haff : ∀ w : Risch.GC.K.InfPlace Cb, redPlaceK R C B Bi (.inl v) (.inr w) = 0)
    (f : K[X]) (hf : Ideal.span {f} = v.asIdeal.under K[X]) (hfInt : IntP hR f) (hfr : redK R f ≠ 0) :
    R.res f.leadingCoeff ≠ 0 := by
  classical
  intro hlc
  by_cases hx : xI ∈ v.asIdeal
  · exact isUnit_lc_of_X_mem hR v hx f hf hfr hlc
  set Q := infOfFin C v hx
  obtain ⟨mc', mci', hA', hm, hone, hIone, -⟩ := red_cert_inf hR hg
  have hI := IntP_m3 hR (goodRedC_integral hR hg).2.2.2.2.1
  have hn := redCurveK_n R C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  have hfI := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA)
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  have hint := isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA)
  have hint' := isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA')
  obtain ⟨o, hoI, hoF, hoK⟩ := one_lattice hfI hf' hnI hone hIone
  have ho : ∃ o : Fin C.atInf.n → K[X], (∀ i, IntP hR (o i)) ∧ LamF C.atInf Bi o = 1 := ⟨o, hoI, hoF⟩
  haveI := lat_isIntegral hR (hf := hfI) (hI := hI) (ho := ho)
  obtain ⟨ιO, hιO⟩ : ∃ ι : latRing hR C.atInf Bi hfI hI ho →+* Risch.GC.K.OC C.atInf,
      ι = latToOC hR (hf := hfI) (hI := hI) (ho := ho) hint := ⟨_, rfl⟩
  have hιc : ∀ z, ((ιO z : Risch.GC.K.OC C.atInf) : FF C.atInf) = (z : FF C.atInf) := fun z => by rw [hιO]; rfl
  obtain ⟨J, hJdef⟩ : ∃ J : Ideal (latRing hR C.atInf Bi hfI hI ho), J = Q.asIdeal.comap ιO := ⟨_, rfl⟩
  have hJ : J.under (ZS hR)[X] ≤ Ideal.span {Polynomial.C ((R.p : ℕ) : ZS hR), X} := by
    intro r hr
    refine under_le_qX hR v hx f hf hfInt hfr hlc r ?_
    have hmem : ιO (latι hR r) ∈ Q.asIdeal := by
      have : latι hR r ∈ J := hr
      rw [hJdef] at this; exact this
    have hc : ((ιO (latι hR r) : Risch.GC.K.OC C.atInf) : FF C.atInf) =
        algebraMap K[X] (FF C.atInf) (zqPoly hR r) := by rw [hιc]; rfl
    rw [← hc]
    exact (HeightOneSpectrum.valuation_of_algebraMap (K := FF C.atInf) Q _).trans_lt
      ((HeightOneSpectrum.intValuation_lt_one_iff_mem Q _).2 hmem)
  obtain ⟨𝔔, h𝔔J, h𝔔p, h𝔔u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ J hJ
  obtain ⟨ρ0, hρ0⟩ := exists_hom_of_over hR 𝔔 h𝔔u
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rhoOrd hR hf' hnI ρ0 hm o hoI hoF hoK := ⟨_, rfl⟩
  haveI : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨𝔐, h𝔐p, h𝔐⟩ := exists_prime_over_ord hf' hint' (RingHom.ker ρ)
  -- `t̄ ∈ 𝔐`
  have hXv : ∀ j, IntP hR (X * o j) := fun j => (IntP_X hR).mul (hoI j)
  have hFX : LamF C.atInf Bi (fun j => X * o j) = algebraMap K[X] (FF C.atInf) X := by
    rw [LamF_smul, hoF, mul_one]
  have hKX : LamK C.atInf (Cb).atInf (redBasisK R Bi) (fun j => X * o j) = algebraMap (Kbar R.p)[X] (FF (Cb).atInf) X := by
    rw [LamK_C_mul hnI _ (IntP_X hR) o hoI, hoK, mul_one, redK_X hR]
  have hXord : LamK C.atInf (Cb).atInf (redBasisK R Bi) (fun j => X * o j) ∈ KR.ord hf' := by
    rw [hKX]; exact (KR.ord hf').algebraMap_mem X
  have hρX : ρ ⟨_, hXord⟩ = 0 := by
    have e := rhoOrd_LamK_of hR hf' hnI ρ0 hm o hoI hoF hoK hXv hXord (latι hR X) (by rw [latι_coe hR, hFX]; simp [zqPoly])
    rw [← hρ] at e
    rw [e]
    refine hρ0 _ ?_
    have hXP : (X : (ZS hR)[X]) ∈ 𝔔.under (ZS hR)[X] := by rw [h𝔔u]; exact Ideal.subset_span (by simp)
    exact hXP
  have htM : (⟨_, ord_le_OC hf' hint' hXord⟩ : Risch.GC.K.OC (Cb).atInf) ∈ 𝔐 := (h𝔐 _ hXord).1 hρX
  -- `redIdealInfK ≤ 𝔐`
  have hle : redIdealInfK R C Bi (.inl v) ≤ 𝔐 := by
    rw [redIdealInfK, Ideal.span_le]
    rintro y ⟨c, hcI, hc, hy⟩
    obtain ⟨u, hu⟩ : ∃ u : Fin C.atInf.n → K[X], u = c := ⟨_, rfl⟩
    have huI : ∀ i, IntP hR (u i) := fun i k => by rw [hu]; exact (isInt_iff_ZS hR _).1 (hcI i k)
    have hyK : (y : FF (Cb).atInf) = LamK C.atInf (Cb).atInf (redBasisK R Bi) u := by rw [hy, latKi_eq_LamK, hu]
    have hcu : Risch.GC.K.Place.val C (.inl v) ((Risch.GC.K.phiInf C).symm (LamF C.atInf Bi u)) < 1 := by
      rw [hu]; exact hc
    have hyord : LamK C.atInf (Cb).atInf (redBasisK R Bi) u ∈ KR.ord hf' :=
      LamK_mem_ord hf' hnI u
    have hρy : ρ ⟨_, hyord⟩ = 0 := by
      obtain ⟨zL, hzL⟩ : ∃ zL : latRing hR C.atInf Bi hfI hI ho, (zL : FF C.atInf) = LamF C.atInf Bi u :=
        ⟨⟨_, (mem_latRing hR (hf := hfI) (hI := hI) (ho := ho)).2 ⟨u, huI, rfl⟩⟩, rfl⟩
      have e := rhoOrd_LamK_of hR hf' hnI ρ0 hm o hoI hoF hoK huI hyord zL hzL
      rw [← hρ] at e
      rw [e]
      refine hρ0 _ (h𝔔J ?_)
      rw [hJdef, Ideal.mem_comap]
      have hQ : Q.valuation (FF C.atInf) ((ιO zL : Risch.GC.K.OC C.atInf) : FF C.atInf) < 1 := by
        rw [hιc, hzL, val_infOfFin]; exact hcu
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem Q _).1
        ((HeightOneSpectrum.valuation_of_algebraMap (K := FF C.atInf) Q _).symm.trans_lt hQ)
    have hyeq : y = ⟨LamK C.atInf (Cb).atInf (redBasisK R Bi) u, ord_le_OC hf' hint' hyord⟩ := Subtype.ext hyK
    rw [hyeq]
    exact (h𝔐 _ hyord).1 hρy
  -- `𝔐` is a place at infinity of `C̄` in `redIdealInfK`'s factors
  have hM0 : 𝔐 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at htM
    have := congrArg Subtype.val htM
    simp only [ZeroMemClass.coe_zero] at this
    rw [hKX] at this
    exact algebraMap_poly_ne_zero (C := (Cb).atInf) Polynomial.X_ne_zero this
  set w : HeightOneSpectrum (Risch.GC.K.OC (Cb).atInf) := ⟨𝔐, h𝔐p, hM0⟩
  have hwt : algebraMap (Kbar R.p)[X] (Risch.GC.K.OC (Cb).atInf) X ∈ w.asIdeal := by
    have : (⟨_, ord_le_OC hf' hint' hXord⟩ : Risch.GC.K.OC (Cb).atInf) = algebraMap (Kbar R.p)[X] (Risch.GC.K.OC (Cb).atInf) X :=
      Subtype.ext (show LamK C.atInf (Cb).atInf (redBasisK R Bi) (fun j => X * o j) =
        algebraMap (Kbar R.p)[X] (FF (Cb).atInf) X from hKX)
    rw [← this]; exact htM
  have hPQ : placeOf C Q = .inl v := by
    unfold placeOf; rw [dif_neg (t_not_mem_infOfFin v hx), finOfInf_infOfFin]
  have hne : redIdealInfK R C Bi (.inl v) ≠ ⊥ := by rw [← hPQ]; exact redIdealInf_ne_bot hR hA hg Q
  have hcount : 0 < Multiset.count w.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (redIdealInfK R C Bi (.inl v))) := by
    obtain ⟨r, hr, hra⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible (Ideal.dvd_iff_le.2 hle)
    rw [associated_iff_eq.1 hra]
    exact Multiset.count_pos.2 hr
  have hval := haff (⟨w, hwt⟩ : Risch.GC.K.InfPlace Cb)
  have hc := redPlace_placeOf_inr (Bi := Bi) B Q (⟨w, hwt⟩ : Risch.GC.K.InfPlace Cb)
  rw [hPQ] at hc
  rw [hc] at hval
  have h0 : ((Multiset.count w.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (redIdealInfK R C Bi (.inl v)))) : ℤ) = 0 := hval
  omega

end Risch.GC.C5c.OverK
