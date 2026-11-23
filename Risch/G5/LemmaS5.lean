import Risch.G5.S5Disc

/-!
# ADR 0038 P4: Lemma S′ (`lemmaS5`)

The signed-off statement (Appendix A), proved verbatim. Route (proof-internal; no statement
change): `ψ = (x − x_A)^{Nd}·φ ∈ R` (`psi_inR`), Gauss-normalized (`gauss_norm`); on sheet `0` its
first `Nd` coefficients are small (`sheet0_vanish`), on the sheets `r ≠ 0` they vanish
(`sheet_vanish`, the sister places by `psi_val_sister`); separating the sheets
(`shift_small`) every `b_j(x_A + t)` is small below `t^{Nd}`; at infinity
`n·deg b_j + j·deg f ≤ nNd` (`inf_wdeg`, `psi_val_inf`); so `b_j ≡ 0` for `j ≥ 1` and
`b₀ ≡ u·(x − x_A)^{Nd}` with `u` a `p`-unit (`coords_final`).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

-- `hDA` and `hN` are part of the signed-off statement but not needed by this proof.
set_option linter.unusedVariables false in
/-- **P4 (Lemma S′).** Under the disc checks (check (i), good reduction, the base point, the gcd;
**not** the rank check), if `N·X` is principal with `div φ = N·X`, then `φ` reduces to a nonzero
constant mod `p`: for some `c₀ ∈ ℚˣ`, `ψ = (x − x_A)^{Nd}·φ/c₀` lies in `R` with `p`-integral
coordinates `b`, `b₀ ≡ (x − x_A)^{Nd}` and `b_k ≡ 0 (mod p)` for `k ≥ 1`. -/
theorem lemmaS5_of (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (f : PQ)
    (hf : superF inp.C = some f)
    (hsupp : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1) (hp : goodRed5 c.p inp.C.n f c.gw = true)
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAll c.p (ratPt (baseW inp c)).1 (ratPt (baseW inp c)).2 (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin inp.C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InR inp.C ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pInt c.p ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZero c.p ((b j -
        (Polynomial.X - Polynomial.C (ratPt (baseW inp c)).1) ^
          (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by
  classical
  -- the prime
  have hp' := hp
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hp2⟩, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have : Fact c.p.Prime := ⟨hpr⟩
  have hn : 2 ≤ inp.C.n := two_le_n_of_superF hf
  have hdf : 1 ≤ f.natDegree := by
    by_contra h0
    rw [show f.natDegree = 0 by omega, Nat.gcd_zero_right] at hgcd
    omega
  have hpn0 : ¬ c.p ∣ inp.C.n := by
    intro hdv
    have hle := Nat.le_of_dvd (by omega) hdv
    rcases Nat.lt_or_ge c.p inp.C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : c.p = inp.C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hnU : IsUnit ((inp.C.n : ℕ) : ℤ_[c.p]) := by
    rw [PadicInt.isUnit_iff]
    have h1 := PadicInt.norm_le_one (inp.C.n : ℤ_[c.p])
    have h2 : ¬ ‖((inp.C.n : ℤ) : ℤ_[c.p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hpn0
    push_cast at h2
    exact le_antisymm h1 (not_lt.1 h2)
  -- `E`'s checks
  obtain ⟨hE0l, hEinf, hE0, hdiscE⟩ := discAll_spec hE hdisc
  have hEi : ∀ x ∈ c.E.inf, 0 ≤ x := fun x hx => (hEinf x hx).ge
  -- the base point
  obtain ⟨hA1, hA2, hμ1, he1, hpi, hpu⟩ := baseOK_bounds inp hA
  have hw' := baseW_eq inp c hA1 hA2
  set xA := (ratPt (baseW inp c)).1 with hxAdef
  set yA := (ratPt (baseW inp c)).2 with hyAdef
  set s' := extS (repS inp.s c.rep) c.ext with hs'
  have hB_basis := hsupp.fin
  have hB_span := hsupp.span
  have hfib := hsupp.fibs
  have hmax := hB_basis
  have hfwA : checkFibre inp.C inp.B s'.fins[c.A.1] = true := hfib _ (List.getElem_mem hA1)
  obtain ⟨vA, εA, hεA, -, huniq, -, -⟩ := fibre_place inp.B inp.mc hmax s'.fins[c.A.1] hfwA ⟨c.A.2, hA2⟩
  have hvA : PlaceIs inp.C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := (huniq vA).2 rfl
  have pcA : PlaceCheck inp.C inp.B s'.fins[c.A.1].π s'.fins[c.A.1].places[c.A.2] :=
    (placeCheck_of_supp_of inp.C inp.B inp.mc inp.Bi inp.mci s' hsupp _ (List.getElem_mem hA1) _
      (List.getElem_mem hA2)).2.2
  have : Fact (Irreducible (CPolynomial.toPoly s'.fins[c.A.1].places[c.A.2].μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pcA.μIrr⟩
  have hfy : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA := by
    rw [hxAdef, hyAdef, hw']; exact ratPt_eq hεA f hf pcA hμ1
  have hπA : CPolynomial.toPoly s'.fins[c.A.1].π = X - Polynomial.C xA := by
    rw [pi_base pcA hμ1, hxAdef, hw']
  have hyA1 : ‖((yA : ℚ) : ℚ_[c.p])‖ = 1 := by
    rw [← norm_algebraMap_rat (p := c.p)]; exact norm_eq_one_of_pUnit _ hpu
  have hy0 : yA ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero, norm_zero] at hyA1; exact zero_ne_one hyA1
  have hxA1 : ‖((xA : ℚ) : ℚ_[c.p])‖ ≤ 1 := norm_rat_le_one_of_pInt _ hpi
  obtain ⟨Y₀, hY₀, hY₀0⟩ := exists_Y0 (p := c.p) inp.C f xA yA hy0 (by omega) hfy
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_padic (p := c.p) inp.C.n (by omega) hmod
  -- `ψ` and its coordinates
  set K := N * (degE s' c.E).toNat with hKdef
  obtain ⟨b₀, hb₀⟩ := psi_inR_of inp c f hf hsupp hp hA hE hE0l hEi hd N Y φ hY hφ
  set t := xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C xA) with htdef
  set ψ := t ^ K * φ with hψdef
  have ht0 : t ≠ 0 := by
    rw [htdef, xF_sub_eq', IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C)]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) (FF inp.C)).injective).2
      ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 (X_sub_C_ne_zero xA))
  have hψ0 : ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) hφ.1
  have hbne : ∃ j, b₀ j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hψ0
    rw [hb₀]
    simp [h]
  obtain ⟨c₁, hc₁, hint₁, hunit₁⟩ := gauss_norm (p := c.p) b₀ hbne
  set b₁ : Fin inp.C.n → ℚ[X] := fun j => Polynomial.C c₁⁻¹ * b₀ j with hb₁def
  have hcoef₁ : ∀ j i, (b₁ j).coeff i = c₁⁻¹ * (b₀ j).coeff i := fun j i => coeff_C_mul _
  set z := ψ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₁⁻¹) with hzdef
  have hscaleR : ∀ (a : ℚ) (g : ℚ[X]), algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C a * g)) = algebraMap (RatFunc ℚ) (FF inp.C)
        (algebraMap ℚ[X] (RatFunc ℚ) g) * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C a) := by
    intro a g
    rw [map_mul, map_mul, RatFunc.algebraMap_C, mul_comm]
  have hz : InR inp.C z b₁ := by
    rw [InR] at hb₀ ⊢
    rw [hzdef, hb₀, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb₁def]
    simp only []
    rw [hscaleR]; ring
  have hint₁' : ∀ j i, ‖(((b₁ j).coeff i : ℚ) : ℚ_[c.p])‖ ≤ 1 := fun j i => by
    rw [hcoef₁]; exact hint₁ j i
  have hunit₁' : ∃ j i, ‖(((b₁ j).coeff i : ℚ) : ℚ_[c.p])‖ = 1 := by
    obtain ⟨j, i, h⟩ := hunit₁; exact ⟨j, i, by rw [hcoef₁]; exact h⟩
  have hb₁ : ∀ j i, pInt c.p ((b₁ j).coeff i) = true := fun j i => pInt_of_norm _ (hint₁' j i)
  -- the valuations of `z` are those of `ψ`
  have hvz : ∀ v, Place.val inp.C (.inl v) z = Place.val inp.C (.inl v) ψ := by
    intro v
    change v.valuation (FF inp.C) (ψ * _) = v.valuation (FF inp.C) ψ
    rw [map_mul]
    change _ * Place.val inp.C (.inl v) _ = _
    rw [val_inl_ratCast inp.C v _ (inv_ne_zero hc₁), mul_one]
  have hvzw : ∀ w, Place.val inp.C (.inr w) z = Place.val inp.C (.inr w) ψ := by
    intro w
    rw [← vInf_apply, ← vInf_apply, hzdef, map_mul, vInf_apply inp.C w (algebraMap _ _ _),
      val_inr_ratCast inp.C w _ (inv_ne_zero hc₁), mul_one]
  -- sheet `0`
  have hval0 : ∀ v : HeightOneSpectrum (OC inp.C), Place.val inp.C (.inl v) z ≤
      WithZero.exp (-((N : ℤ) * wdivFun inp.C s' c.E (.inl v))) := fun v => by
    rw [hvz]; exact psi_val_le_of inp c hsupp hA hE hE0l hEi hd N Y φ hY hφ v
  have hS0 := sheet0_vanish_of inp.C f hf c.gw hp inp.B inp.mc inp.Bi inp.mci s' hsupp c.E hE hE0 xA yA
    hpu hdiscE Y₀ hY₀ hY₀0 b₁ hb₁ z hz N hval0
  have hdK : ((K : ℕ) : ℤ) = N * degE s' c.E := by
    rw [hKdef]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
  -- the sheets `r ≠ 0`
  have hk : ∀ v : HeightOneSpectrum (OC inp.C), v ≠ vA →
      algebraMap ℚ[X] (OC inp.C) (X - Polynomial.C xA) ∈ v.asIdeal →
      Place.val inp.C (.inl v) z ≤ WithZero.exp (-(K : ℤ)) := by
    intro v hv hx
    rw [hvz]
    exact psi_val_sister inp xA K φ v
      (phi_val_le_one_of inp c hsupp hE hE0l hEi hA1 hA2 vA hvA N Y φ hY hφ v hv) hx
  have hratA : ratPt (s'.fins[c.A.1].places.get ⟨c.A.2, hA2⟩) = (xA, yA) := by
    rw [hxAdef, hyAdef, hw']; rfl
  have hall : ∀ r < inp.C.n, ∀ i < K, ‖PowerSeries.coeff i
      (sheetExp xA (PowerSeries.C (algebraMap ℤ_[c.p] ℚ_[c.p] ζ ^ r) * Y₀) b₁)‖ < 1 := by
    intro r hr i hi
    rcases Nat.eq_zero_or_pos r with h0 | hr0
    · subst h0
      rw [pow_zero, map_one, one_mul]
      exact hS0 i (by rw [← hdK]; exact_mod_cast hi)
    · have hun : (algebraMap ℤ_[c.p] ℚ_[c.p] ζ ^ r) ^ inp.C.n = 1 := by
        rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have hu1 : algebraMap ℤ_[c.p] ℚ_[c.p] ζ ^ r ≠ 1 := by
        rw [← map_pow]
        intro h1
        have : ζ ^ r = 1 := FaithfulSMul.algebraMap_injective ℤ_[c.p] ℚ_[c.p] (h1.trans (map_one _).symm)
        have := Nat.le_of_dvd hr0 ((hζ.pow_eq_one_iff_dvd r).1 this)
        omega
      rw [sheet_vanish_of inp.C f hf c.gw hgw inp.B inp.mc hB_basis s'.fins[c.A.1] hfwA xA yA hπA
        ⟨c.A.2, hA2⟩ hμ1 hratA vA hvA hyA1 Y₀ hY₀ hY₀0 _ hun hu1 b₁ z hz K hk i hi, norm_zero]
      exact one_pos
  -- separate the sheets
  have hY₀i : IntPS Y₀ := (intPS_sheetExp inp.C f hf c.gw hp xA yA hpu Y₀ hY₀ hY₀0 b₁ hb₁).2.1
  have hYu : ‖PowerSeries.constantCoeff Y₀‖ = 1 := by rw [hY₀0]; exact hyA1
  have hshift := shift_small inp.C.n hnU ζ hζ xA hxA1 Y₀ hY₀i hYu b₁ hint₁' K hall
  -- infinity
  obtain ⟨w⟩ := exists_infPlace_of hsupp (by omega)
  have hvinf : Place.val inp.C (.inr w) z ≤ Place.val inp.C (.inr w) (xF inp.C) ^ K := by
    rw [hvzw, psi_val_inf_of inp c hsupp hE hEinf N Y φ hY hφ xA K w]
  have hdeg := inf_wdeg inp.C f hf hgcd w b₁ z hz K hvinf
  -- the coordinates mod `p`
  obtain ⟨u, hu0, hpI, hp0, hp1⟩ :=
    coords_final (p := c.p) b₁ xA hxA1 K f.natDegree hdf hint₁' hunit₁' hshift hdeg
  refine ⟨c₁ * u, fun j => Polynomial.C u⁻¹ * b₁ j, mul_ne_zero hc₁ hu0, ?_, hpI, hp0, hp1⟩
  rw [InR] at hz ⊢
  have : ψ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (c₁ * u)⁻¹) =
      z * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C u⁻¹) := by
    rw [hzdef, mul_inv, map_mul, map_mul]; ring
  rw [this, hz, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hb₁def, map_mul, RatFunc.algebraMap_C]
  ring

theorem lemmaS5 (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (f : PQ)
    (hf : superF inp.C = some f)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true)
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1) (hp : goodRed5 c.p inp.C.n f c.gw = true)
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAll c.p (ratPt (baseW inp c)).1 (ratPt (baseW inp c)).2 (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin inp.C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InR inp.C ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pInt c.p ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZero c.p ((b j -
        (Polynomial.X - Polynomial.C (ratPt (baseW inp c)).1) ^
          (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by
  classical
  exact lemmaS5_of (hsupp := checkSupp_facts _ hsupp) (inp := inp) (c := c) (f := f) (hf := hf) (hgcd := hgcd) (hp := hp) (hA := hA) (hE := hE) (hdisc := hdisc) (hd := hd) (hDA := hDA) (N := N) (hN := hN) (Y := Y) (φ := φ) (hY := hY) (hφ := hφ)

end Risch.G5
