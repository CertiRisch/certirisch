import Risch.G5.K.S5Disc
import Risch.G5.K.Gauss
import Risch.G5.Base.S5Prep

/-!
# K0-3 step 5: ADR 0038 P4 over `K`: Lemma S′ (`lemmaS5_ofσ`)

`main`'s `lemmaS5_of` over `K`. Its `p`-adic readings are the service's at `R` (`goodRed5K R`,
`baseOKK R`, `discAllK R`; the conclusion `pIntK R`, `pZeroK R`), so it says which embedding by
`R.Realizes σ₀` (class σ (kind 1)); the proof reads `ℚ → ℚ_p` through `σ₀` throughout (`main`'s
route, unchanged: `psi_inR`, `gauss_norm`, `sheet0_vanish`, `sheet_vanish`, `shift_small`, `inf_wdeg`,
`coords_final`). The constant `c₀` is in `K`. `main`'s `checkSupp` form `lemmaS5` is not reached by
(a) and is not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Risch.GCInt CompPoly IsDedekindDomain Polynomial
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

-- `hDA` and `hN` are part of `main`'s statement but not needed by this proof.
set_option linter.unusedVariables false in
/-- **P4 (Lemma S′) over `K`.** Under the disc checks at the service prime `R` (realized by `σ₀`), if
`N·X` is principal with `div φ = N·X`, then `φ` reduces to a nonzero constant mod `p`: for some
`c₀ ∈ Kˣ`, `ψ = (x − x_A)^{Nd}·φ/c₀` lies in `R` with `R`-integral coordinates `b`,
`b₀ ≡ (x − x_A)^{Nd}` and `b_k ≡ 0` for `k ≥ 1`. -/
theorem lemmaS5_ofσ (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5K K W)
    (f : Poly K) (hf : Risch.GC.K.superF inp.C = some f)
    (hsupp : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1)
    (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
    (hp : goodRed5K R inp.C.n f c.gw = true)
    (hA : baseOKK R (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.A = true)
    (hE : Risch.GC.K.checkMults (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAllK R (ratPtK (baseWK inp c)).1 (ratPtK (baseWK inp c)).2
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E) (hDA : G5.notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Risch.GC.K.Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
      (G5.xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : Risch.GC.K.PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : K) (b : Fin inp.C.n → Polynomial K), c₀ ≠ 0 ∧
      InRK inp.C ((xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C (ratPtK (baseWK inp c)).1)) ^
        (N * (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E).toNat) * φ *
          algebraMap (RatFunc K) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pIntK R ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZeroK R ((b j -
        (Polynomial.X - Polynomial.C (ratPtK (baseWK inp c)).1) ^
          (N * (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZeroK R ((b j).coeff i) = true) := by
  classical
  -- the prime
  have hp' := hp
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hp2, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpr : R.p.Prime := Fact.out
  have hn : 2 ≤ inp.C.n := two_le_n_of_superFK hf
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  have hpn0 : ¬ R.p ∣ inp.C.n := by
    intro hdv
    have hle := Nat.le_of_dvd (by omega) hdv
    rcases Nat.lt_or_ge R.p inp.C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : R.p = inp.C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hnU : IsUnit ((inp.C.n : ℕ) : ℤ_[R.p]) := by
    rw [PadicInt.isUnit_iff]
    have h1 := PadicInt.norm_le_one (inp.C.n : ℤ_[R.p])
    have h2 : ¬ ‖((inp.C.n : ℤ) : ℤ_[R.p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hpn0
    push_cast at h2
    exact le_antisymm h1 (not_lt.1 h2)
  -- `E`'s checks
  obtain ⟨hE0l, hEinf, hE0, hdiscE⟩ := discAll_specK hE hdisc
  have hEi : ∀ x ∈ c.E.inf, 0 ≤ x := fun x hx => (hEinf x hx).ge
  -- the base point
  obtain ⟨hA1, hA2, hμ1, he1, hpi, hpu⟩ := baseOK_boundsK inp R hA
  have hw' := baseW_eqK inp c hA1 hA2
  set xA := (ratPtK (baseWK inp c)).1 with hxAdef
  set yA := (ratPtK (baseWK inp c)).2 with hyAdef
  set s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext with hs'
  have hB_basis := hsupp.fin
  have hfib := hsupp.fibs
  have hmax := hB_basis
  have hfwA : checkFibreK S inp.C inp.B s'.fins[c.A.1] = true := hfib _ (List.getElem_mem hA1)
  obtain ⟨vA, εA, hεA, -, huniq, -, -⟩ :=
    Risch.GC.K.fibre_place inp.B inp.mc hmax s'.fins[c.A.1] hfwA ⟨c.A.2, hA2⟩
  have hvA : Risch.GC.K.PlaceIs inp.C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := (huniq vA).2 rfl
  have pcA : Risch.GC.K.PlaceCheck S inp.C inp.B s'.fins[c.A.1].π s'.fins[c.A.1].places[c.A.2] :=
    (placeCheck_of_supp_ofK inp.C inp.B inp.mc inp.Bi inp.mci s' hsupp _ (List.getElem_mem hA1) _
      (List.getElem_mem hA2)).2.2
  have : Fact (Irreducible (CPolynomial.toPoly s'.fins[c.A.1].places[c.A.2].μ)) :=
    ⟨S.sound _ _ pcA.μIrr⟩
  have hfy : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA := by
    rw [hxAdef, hyAdef, hw']; exact ratPt_eqK hεA f hf pcA hμ1
  have hπA : CPolynomial.toPoly s'.fins[c.A.1].π = X - Polynomial.C xA := by
    rw [pi_baseK pcA hμ1, hxAdef, hw']
  have hyA1 : ‖σ₀ yA‖ = 1 := by
    rw [← norm_embσ]; exact norm_eq_one_of_pUnitσ R hR _ hpu
  have hy0 : yA ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hyA1; exact zero_ne_one hyA1
  have hxA1 : ‖σ₀ xA‖ ≤ 1 := norm_rat_le_one_of_pIntσ R hR _ hpi
  obtain ⟨Y₀, hY₀, hY₀0⟩ := exists_Y0σ σ₀ inp.C f xA yA hy0 (by omega) hfy
  obtain ⟨ζ, hζ⟩ := G5.exists_primitiveRoot_padic (p := R.p) inp.C.n (by omega) hmod
  -- `ψ` and its coordinates
  set Kc := N * (degEK s' c.E).toNat with hKdef
  obtain ⟨b₀, hb₀⟩ := psi_inR_ofK inp c f hf hsupp R hp hA hE hE0l hEi hd N Y φ hY hφ
  set t := xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C xA) with htdef
  set ψ := t ^ Kc * φ with hψdef
  have ht0 : t ≠ 0 := by
    rw [htdef, xF_sub_eq'K, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF inp.C)]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (FF inp.C)).injective).2
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (X_sub_C_ne_zero xA))
  have hψ0 : ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) hφ.1
  have hbne : ∃ j, b₀ j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hψ0
    rw [hb₀]
    simp [h]
  obtain ⟨c₁, hc₁, hint₁, hunit₁⟩ := gauss_normσ σ₀ b₀ hbne
  set b₁ : Fin inp.C.n → K[X] := fun j => Polynomial.C c₁⁻¹ * b₀ j with hb₁def
  have hcoef₁ : ∀ j i, (b₁ j).coeff i = c₁⁻¹ * (b₀ j).coeff i := fun j i => coeff_C_mul _
  set z := ψ * algebraMap (RatFunc K) (FF inp.C) (RatFunc.C c₁⁻¹) with hzdef
  have hscaleR : ∀ (a : K) (g : K[X]), algebraMap (RatFunc K) (FF inp.C)
      (algebraMap K[X] (RatFunc K) (Polynomial.C a * g)) = algebraMap (RatFunc K) (FF inp.C)
        (algebraMap K[X] (RatFunc K) g) * algebraMap (RatFunc K) (FF inp.C) (RatFunc.C a) := by
    intro a g
    rw [map_mul, map_mul, RatFunc.algebraMap_C, mul_comm]
  have hz : InRK inp.C z b₁ := by
    rw [InRK] at hb₀ ⊢
    rw [hzdef, hb₀, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb₁def]
    simp only []
    rw [hscaleR]; ring
  have hint₁' : ∀ j i, ‖σ₀ ((b₁ j).coeff i)‖ ≤ 1 := fun j i => by
    rw [hcoef₁]; exact hint₁ j i
  have hunit₁' : ∃ j i, ‖σ₀ ((b₁ j).coeff i)‖ = 1 := by
    obtain ⟨j, i, h⟩ := hunit₁; exact ⟨j, i, by rw [hcoef₁]; exact h⟩
  have hb₁ : ∀ j i, pIntK R ((b₁ j).coeff i) = true := fun j i => pInt_of_normσ R hR _ (hint₁' j i)
  -- the valuations of `z` are those of `ψ`
  have hvz : ∀ v, Risch.GC.K.Place.val inp.C (.inl v) z = Risch.GC.K.Place.val inp.C (.inl v) ψ := by
    intro v
    change v.valuation (FF inp.C) (ψ * _) = v.valuation (FF inp.C) ψ
    rw [map_mul]
    change _ * Risch.GC.K.Place.val inp.C (.inl v) _ = _
    rw [val_inl_ratCastK inp.C v _ (inv_ne_zero hc₁), mul_one]
  have hvzw : ∀ w, Risch.GC.K.Place.val inp.C (.inr w) z = Risch.GC.K.Place.val inp.C (.inr w) ψ := by
    intro w
    rw [← vInf_applyK, ← vInf_applyK, hzdef, map_mul, vInf_applyK inp.C w (algebraMap _ _ _),
      val_inr_ratCastK inp.C w _ (inv_ne_zero hc₁), mul_one]
  -- sheet `0`
  have hval0 : ∀ v : HeightOneSpectrum (Risch.GC.K.OC inp.C), Risch.GC.K.Place.val inp.C (.inl v) z ≤
      WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun inp.C s' c.E (.inl v))) := fun v => by
    rw [hvz]; exact psi_val_le_ofK inp c hsupp R hA hE hE0l hEi hd N Y φ hY hφ v
  have hS0 := sheet0_vanish_ofσ R hR inp.C f hf c.gw hp inp.B inp.mc inp.Bi inp.mci s' hsupp c.E hE
    hE0 xA yA hpu hdiscE Y₀ hY₀ hY₀0 b₁ hb₁ z hz N hval0
  have hdK : ((Kc : ℕ) : ℤ) = N * degEK s' c.E := by
    rw [hKdef]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
  -- the sheets `r ≠ 0`
  have hk : ∀ v : HeightOneSpectrum (Risch.GC.K.OC inp.C), v ≠ vA →
      algebraMap K[X] (Risch.GC.K.OC inp.C) (X - Polynomial.C xA) ∈ v.asIdeal →
      Risch.GC.K.Place.val inp.C (.inl v) z ≤ WithZero.exp (-(Kc : ℤ)) := by
    intro v hv hx
    rw [hvz]
    exact psi_val_sisterK inp xA Kc φ v
      (phi_val_le_one_ofK inp c hsupp hE hE0l hEi hA1 hA2 vA hvA N Y φ hY hφ v hv) hx
  have hratA : ratPtK (s'.fins[c.A.1].places.get ⟨c.A.2, hA2⟩) = (xA, yA) := by
    rw [hxAdef, hyAdef, hw']; rfl
  have hall : ∀ r < inp.C.n, ∀ i < Kc, ‖PowerSeries.coeff i
      (sheetExpσ σ₀ xA (PowerSeries.C (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) * Y₀) b₁)‖ < 1 := by
    intro r hr i hi
    rcases Nat.eq_zero_or_pos r with h0 | hr0
    · subst h0
      rw [pow_zero, map_one, one_mul]
      exact hS0 i (by rw [← hdK]; exact_mod_cast hi)
    · have hun : (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) ^ inp.C.n = 1 := by
        rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have hu1 : algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r ≠ 1 := by
        rw [← map_pow]
        intro h1
        have : ζ ^ r = 1 :=
          FaithfulSMul.algebraMap_injective ℤ_[R.p] ℚ_[R.p] (h1.trans (map_one _).symm)
        have := Nat.le_of_dvd hr0 ((hζ.pow_eq_one_iff_dvd r).1 this)
        omega
      rw [sheet_vanish_ofσ inp.C f hf c.gw hgw inp.B inp.mc hB_basis s'.fins[c.A.1] hfwA xA yA hπA
        ⟨c.A.2, hA2⟩ hμ1 hratA vA hvA σ₀ hyA1 Y₀ hY₀ hY₀0 _ hun hu1 b₁ z hz Kc hk i hi, norm_zero]
      exact one_pos
  -- separate the sheets
  have hY₀i : G5.IntPS Y₀ :=
    (intPS_sheetExpσ R hR inp.C f hf c.gw hp xA yA hpu Y₀ hY₀ hY₀0 b₁ hb₁).2.1
  have hYu : ‖PowerSeries.constantCoeff Y₀‖ = 1 := by rw [hY₀0]; exact hyA1
  have hshift := shift_smallσ σ₀ inp.C.n hnU ζ hζ xA hxA1 Y₀ hY₀i hYu b₁ hint₁' Kc hall
  -- infinity
  obtain ⟨w⟩ := exists_infPlace_ofK hsupp (by omega)
  have hvinf : Risch.GC.K.Place.val inp.C (.inr w) z ≤
      Risch.GC.K.Place.val inp.C (.inr w) (xF inp.C) ^ Kc := by
    rw [hvzw, psi_val_inf_ofK inp c hsupp hE hEinf N Y φ hY hφ xA Kc w]
  have hdeg := inf_wdegK inp.C f hf hgcd w b₁ z hz Kc hvinf
  -- the coordinates mod `p`
  obtain ⟨u, hu0, hpI, hp0, hp1⟩ :=
    coords_finalσ R hR b₁ xA hxA1 Kc f.natDegree hdf hint₁' hunit₁' hshift hdeg
  refine ⟨c₁ * u, fun j => Polynomial.C u⁻¹ * b₁ j, mul_ne_zero hc₁ hu0, ?_, hpI, hp0, hp1⟩
  rw [InRK] at hz ⊢
  have : ψ * algebraMap (RatFunc K) (FF inp.C) (RatFunc.C (c₁ * u)⁻¹) =
      z * algebraMap (RatFunc K) (FF inp.C) (RatFunc.C u⁻¹) := by
    rw [hzdef, mul_inv, map_mul, map_mul]; ring
  rw [this, hz, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hb₁def, map_mul, RatFunc.algebraMap_C]
  ring

end Risch.G5.K
