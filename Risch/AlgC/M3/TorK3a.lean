import Risch.AlgC.M2.CertR
import Risch.AlgC.M3.InfWdeg3

/-!
# ADR 0060 stage S4: Theorem K′ on K1 without `gcd = 1` (for the `torsion_iff_red_*3` texts)

Milestone 2's route-(b) soundness chain with the single-place bound at infinity replaced by M3-S7
`inf_wdegK_all` (the pole bound at **every** place at infinity; cyclic-specific through `weight_le_inf3`, which
reads `yⁿ = T`):

* `qk_degK3` (S1's degree bound), `res_sheetσ3` (the residue step), `lemmaS5_ofσ3` (Lemma S′, stated place by
  place at infinity): milestone 2's proofs with `hgcd` dropped and `deg f ≥ 1` as a hypothesis;
* `kprime5_ofR3` (Theorem K′): milestone 2's with the checker's conjuncts as hypotheses (no `discRank5RestR`,
  whose body checks `gcd = 1`).

No new definition: the certificate data `KCert5K` is milestone 2's (proof-internal), and no checker body is read.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Risch.GCInt CompPoly IsDedekindDomain Polynomial Valued
open Risch.AlgC (IrrCertSystem)
open Risch.G5 (IntPS liftZ map_liftZ mem_max_iff norm_ι holoIdx mem_holoIdx)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Deg

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **S1's degree bound on K1** (the pole bound at every place at infinity, M3-S7). -/
theorem qk_degK3 (f : Poly K) (hf : Risch.GC.K.superF C = some f) (Q : K[X][X]) (xA : K) (Kc : ℕ)
    (hzv : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) (toFFK C (AdjoinRoot.mk C.toPoly Q)) ≤
      Risch.GC.K.Place.val C (.inr w) (xF C) ^ Kc)
    (k : ℕ) (i j : ℕ) (hj : j < C.n) (hij : C.n * i + C.n + 1 ≤ j * f.natDegree) :
    Polynomial.natDegree ((X : K[X]) ^ i *
        coordsK C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ Kc)) ^ k) ⟨j, hj⟩) < k * Kc - 1 ∨
      (X : K[X]) ^ i * coordsK C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ Kc)) ^ k) ⟨j, hj⟩ = 0 := by
  set Qk := (Q - Polynomial.C ((X - Polynomial.C xA) ^ Kc)) ^ k
  set c := coordsK C Qk ⟨j, hj⟩
  by_cases hc : c = 0
  · right; rw [hc, mul_zero]
  left
  have ht : toFFK C (AdjoinRoot.mk C.toPoly (Polynomial.C ((X - Polynomial.C xA) ^ Kc))) =
      algebraMap K[X] (FF C) ((X - Polynomial.C xA) ^ Kc) := toFF_CK C _
  have hval : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) (toFFK C (AdjoinRoot.mk C.toPoly Qk)) ≤
      Risch.GC.K.Place.val C (.inr w) (xF C) ^ (k * Kc) := by
    intro w
    have hzv := hzv w
    have htv : vInf C w (algebraMap K[X] (FF C) ((X - Polynomial.C xA) ^ Kc)) = vInf C w (xF C) ^ Kc := by
      rw [map_pow, map_pow, vInf_polyK C w _ (X_sub_C_ne_zero xA), natDegree_X_sub_C, pow_one]

    have hQk : toFFK C (AdjoinRoot.mk C.toPoly Qk) =
        (toFFK C (AdjoinRoot.mk C.toPoly Q) - algebraMap K[X] (FF C) ((X - Polynomial.C xA) ^ Kc)) ^ k := by
      rw [← ht]; simp only [Qk, map_pow, map_sub]
    rw [hQk, ← vInf_applyK, ← vInf_applyK, map_pow, mul_comm, pow_mul]
    rw [← vInf_applyK, ← vInf_applyK] at hzv
    refine pow_le_pow_left₀ zero_le ?_ k
    refine le_trans (Valuation.map_sub _ _ _) (max_le hzv ?_)
    rw [htv]
  have hdeg := Risch.AlgC.M3.inf_wdegK_all C f hf (coordsK C Qk) _ (inR_coordsK C f hf Qk) (k * Kc) hval ⟨j, hj⟩ hc
  rw [natDegree_X_pow_mul _ hc]
  have hn : 0 < C.n := by omega
  have h1 : C.n * (c.natDegree + i + 1) < C.n * (k * Kc) := by
    have : C.n * (c.natDegree + i + 1) = C.n * c.natDegree + (C.n * i + C.n) := by ring
    rw [this]
    have hd' : C.n * c.natDegree + j * f.natDegree ≤ C.n * (k * Kc) := hdeg
    omega
  have h2 := Nat.lt_of_mul_lt_mul_left h1
  omega


end Deg

section Sound

variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

/-- `res_stepσ` with `qk_degK`'s degree bound, on the coordinates `b` of `Q`. -/
lemma res_sheetσ3 {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (ζ : ℚ_[p])
    (hζ : IsPrimitiveRoot ζ C.n) (xA : K) (Y₀ Yinv : PowerSeries ℚ_[p])
    (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA) (hYi : Y₀ * Yinv = 1) (Q : K[X][X]) (Kc : ℕ) (hK : 1 ≤ Kc)
    (hsheet : ∀ r, 0 < r → r < C.n → ∀ i < Kc, PowerSeries.coeff i
      (sheetHomσ C σ₀ f hf xA (PowerSeries.C (ζ ^ r) * Y₀)
        (branch_powσ C σ₀ f xA Y₀ hY _
          (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]))
        (AdjoinRoot.mk C.toPoly Q)) = 0)
    (hzv : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr w) (toFFK C (AdjoinRoot.mk C.toPoly Q)) ≤
      Risch.GC.K.Place.val C (.inr w) (xF C) ^ Kc)
    (i j : ℕ) (hj : j < C.n) (hij : C.n * i + C.n + 1 ≤ j * f.natDegree) (k : ℕ) (hk : 1 ≤ k)
    (b : Fin C.n → K[X])
    (hS0 : sheetHomσ C σ₀ f hf xA Y₀ hY (AdjoinRoot.mk C.toPoly Q) = sheetExpσ σ₀ xA Y₀ b) :
    PowerSeries.coeff (k * Kc - 1) (shHomσ σ₀ xA ((X : K[X]) ^ i) * Yinv ^ j *
      (sheetExpσ σ₀ xA Y₀ b - PowerSeries.X ^ Kc) ^ k) = 0 := by
  rw [← hS0]
  exact res_stepσ C σ₀ f hf ζ hζ xA Y₀ Yinv hY hYi Q Kc hK hsheet i j hj k hk
    (qk_degK3 C f hf Q xA Kc hzv k i j hj hij)



-- `hDA` and `hN` are part of `main`'s statement but not needed by this proof.
set_option linter.unusedVariables false in
/-- **P4 (Lemma S′) over `K`.** Under the disc checks at the service prime `R` (realized by `σ₀`), if
`N·X` is principal with `div φ = N·X`, then `φ` reduces to a nonzero constant mod `p`: for some
`c₀ ∈ Kˣ`, `ψ = (x − x_A)^{Nd}·φ/c₀` lies in `R` with `R`-integral coordinates `b`,
`b₀ ≡ (x − x_A)^{Nd}` and `b_k ≡ 0` for `k ≥ 1`. -/
theorem lemmaS5_ofσ3 (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5K K W)
    (f : Poly K) (hf : Risch.GC.K.superF inp.C = some f)
    (hsupp : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (hdf : 1 ≤ f.natDegree)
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
  -- infinity: the pole bound at every place at infinity (M3-S7, cyclic-specific through `weight_le_inf3`)
  have hvinf : ∀ w : Risch.GC.K.InfPlace inp.C, Risch.GC.K.Place.val inp.C (.inr w) z ≤
      Risch.GC.K.Place.val inp.C (.inr w) (xF inp.C) ^ Kc := fun w => by
    rw [hvzw, psi_val_inf_ofK inp c hsupp hE hEinf N Y φ hY hφ xA Kc w]
  have hdeg := Risch.AlgC.M3.inf_wdegK_all inp.C f hf b₁ z hz Kc hvinf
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

/-- **G5-S1 (Theorem K′) over `K`, route (b).** If the disc and rank checks pass, no positive
multiple of `X = E − d·A` is principal. -/
theorem kprime5_ofR3 (R : DegOnePrime K) [hRpr : Fact R.p.Prime] (σ₀ : K →+* ℚ_[R.p]) (hR : R.Realizes σ₀) (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)]
    (c : KCert5K K W)
    (hs' : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (f : Poly K) (hfC : Risch.GC.K.superF inp.C = some f) (hdf : 1 ≤ f.natDegree)
    (hp : goodRed5K R inp.C.n f c.gw = true) (hA : baseOKK R (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.A = true)
    (hE : Risch.GC.K.checkMults (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAllK R (ratPtK (baseWK inp c)).1 (ratPtK (baseWK inp c)).2 (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E) (hDA : G5.notDA c.E c.A = true)
    (hL : leftInvPK R c.L (taylorMK inp.C.n f (ratPtK (baseWK inp c)).1 (ratPtK (baseWK inp c)).2
      (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E).toNat) (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E).toNat = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (Risch.GC.K.repS inp.s c.rep) c.ext)
        (G5.xMults c.E c.A (degEK (extSK (Risch.GC.K.repS inp.s c.rep) c.ext) c.E)) P) ∧
        Risch.GC.K.PrincipalRel inp.C Y 0 a := by
  classical
  rintro ⟨Y, φ, hY, hφ⟩
  -- the service prime and its embedding (proof-internal)
  have hsupp := hs'
  -- Lemma S′
  obtain ⟨c₀, b, hc₀, hb, hbint, hb0, hb1⟩ :=
    lemmaS5_ofσ3 inp c f hfC hsupp hdf R hR hp hA hE hdisc hd hDA N hN Y φ hY hφ
  -- the prime
  have hp' := hp
  simp only [goodRed5K, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp'
  obtain ⟨⟨⟨⟨⟨⟨hp2, hmod⟩, -⟩, -⟩, -⟩, -⟩, hgw⟩ := hp'
  have hpr : R.p.Prime := Fact.out
  have hn : 2 ≤ inp.C.n := two_le_n_of_superFK hfC
  -- `E`'s checks
  obtain ⟨hE0l, hEinf, hE0, hdiscE⟩ := discAll_specK hE hdisc
  have hEi : ∀ x ∈ c.E.inf, 0 ≤ x := fun x hx => (hEinf x hx).ge
  -- the base point
  obtain ⟨hA1, hA2, hμ1, he1, hpi, hpu⟩ := baseOK_boundsK inp R hA
  have hw' := baseW_eqK inp c hA1 hA2
  set xA := (ratPtK (baseWK inp c)).1 with hxAdef
  set yA := (ratPtK (baseWK inp c)).2 with hyAdef
  set s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext with hs'
  have hB := hsupp.fin
  have hfib := hsupp.fibs
  have hdist := hsupp.dist
  have hmax := hB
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
    rw [hxAdef, hyAdef, hw']; exact ratPt_eqK hεA f hfC pcA hμ1
  have hπA : CPolynomial.toPoly s'.fins[c.A.1].π = X - Polynomial.C xA := by
    rw [pi_baseK pcA hμ1, hxAdef, hw']
  have hratA : ratPtK (s'.fins[c.A.1].places.get ⟨c.A.2, hA2⟩) = (xA, yA) := by
    rw [hxAdef, hyAdef, hw']; rfl
  have hyA1 : ‖σ₀ yA‖ = 1 := by
    rw [← norm_embσ]; exact norm_eq_one_of_pUnitσ R hR _ hpu
  have hy0 : yA ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hyA1; exact zero_ne_one hyA1
  have hxA1 : ‖σ₀ xA‖ ≤ 1 := norm_rat_le_one_of_pIntσ R hR _ hpi
  obtain ⟨Y₀, hY₀, hY₀0⟩ := exists_Y0σ σ₀ inp.C f xA yA hy0 (by omega) hfy
  have hY₀c : PowerSeries.constantCoeff Y₀ ≠ 0 := by rw [hY₀0]; exact (map_ne_zero σ₀).2 hy0
  set Yinv := Y₀⁻¹ with hYinvdef
  have hYi : Y₀ * Yinv = 1 := PowerSeries.mul_inv_cancel _ hY₀c
  obtain ⟨ζ, hζ⟩ := G5.exists_primitiveRoot_padic (p := R.p) inp.C.n (by omega) hmod
  have hζq : IsPrimitiveRoot (algebraMap ℤ_[R.p] ℚ_[R.p] ζ) inp.C.n :=
    hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
  -- `ψ`, `z = ψ/c₀`
  set Kc := N * (degEK s' c.E).toNat with hKdef
  set t := xF inp.C - algebraMap (RatFunc K) (FF inp.C) (RatFunc.C xA) with htdef
  set ψ := t ^ Kc * φ with hψdef
  set z := ψ * algebraMap (RatFunc K) (FF inp.C) (RatFunc.C c₀⁻¹) with hzdef
  have hvz : ∀ v, Risch.GC.K.Place.val inp.C (.inl v) z = Risch.GC.K.Place.val inp.C (.inl v) ψ := by
    intro v
    change v.valuation (FF inp.C) (ψ * _) = v.valuation (FF inp.C) ψ
    rw [map_mul]
    change _ * Risch.GC.K.Place.val inp.C (.inl v) _ = _
    rw [val_inl_ratCastK inp.C v _ (inv_ne_zero hc₀), mul_one]
  have hvzw : ∀ w, Risch.GC.K.Place.val inp.C (.inr w) z = Risch.GC.K.Place.val inp.C (.inr w) ψ := by
    intro w
    rw [← vInf_applyK, ← vInf_applyK, hzdef, map_mul, vInf_applyK inp.C w (algebraMap _ _ _),
      val_inr_ratCastK inp.C w _ (inv_ne_zero hc₀), mul_one]
  -- `Q` with `toFFK Q = z`
  set Q : K[X][X] := ∑ j : Fin inp.C.n, Polynomial.C (b j) * X ^ (j : ℕ) with hQdef
  have hcoords : coordsK inp.C Q = b := coords_ofFnK inp.C f hfC b
  have hQz : toFFK inp.C (AdjoinRoot.mk inp.C.toPoly Q) = z := by
    have h1 := inR_coordsK inp.C f hfC Q
    rw [hcoords] at h1
    rw [InRK] at h1 hb
    rw [h1, ← hb]
  -- sheet expansions
  have hS0 : sheetHomσ inp.C σ₀ f hfC xA Y₀ hY₀ (AdjoinRoot.mk inp.C.toPoly Q) =
      sheetExpσ σ₀ xA Y₀ b := by
    rw [← sheetExp_coordsσ, hcoords]
  obtain ⟨-, hY₀int, hSint⟩ := intPS_sheetExpσ R hR inp.C f hfC c.gw hp xA yA hpu Y₀ hY₀ hY₀0 b hbint
  have hval0 : ∀ v : HeightOneSpectrum (Risch.GC.K.OC inp.C), Risch.GC.K.Place.val inp.C (.inl v) z ≤
      WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun inp.C s' c.E (.inl v))) := fun v => by
    rw [hvz]; exact psi_val_le_ofK inp c hsupp R hA hE hE0l hEi hd N Y φ hY hφ v
  -- sheet `0`: `W`
  obtain ⟨W', hWd, hWdeg, hWdiv, hWX⟩ := sheet0_div_ofσ R hR inp.C f hfC c.gw hp inp.B inp.mc inp.Bi
    inp.mci s' hsupp c.E hE hE0 xA yA hpu hdiscE Y₀ hY₀ hY₀0 b hbint z hb N hval0 hSint
  have hWnat : W'.natDegree = (degEK s' c.E).toNat := by
    have : ((W'.natDegree : ℕ) : ℤ) = ((degEK s' c.E).toNat : ℤ) := by
      rw [hWdeg, Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  have hKW : N * W'.natDegree = Kc := by rw [hWnat]
  have hsmall0 : ∀ k, PowerSeries.coeff k (liftZ _ hSint - PowerSeries.X ^ (N * W'.natDegree)) ∈
      IsLocalRing.maximalIdeal ℤ_[R.p] := by
    intro k
    rw [mem_max_iff, ← norm_ι, ← PowerSeries.coeff_map, map_sub, map_liftZ, map_pow,
      PowerSeries.map_X, hKW]
    exact sheet_sub_smallσ R hR xA hxA1 Y₀ hY₀int b Kc hb0 hb1 (by omega) k
  obtain ⟨hU, hUinv, G₁, hUU, hSU, hG₁⟩ := G5.unit_split (liftZ _ hSint) W' hWd N hWdiv hsmall0
  -- `Y⁻¹` is integral
  have hYinvint : IntPS Yinv := G5.intPS_inv_of_unit Y₀ Yinv hY₀int (by rw [hY₀0]; exact hyA1) hYi
  -- the discs, one per row of the holomorphic basis
  set rows := holoIdx inp.C.n f.natDegree with hrows
  set ω : Fin rows.length → PowerSeries ℚ_[R.p] := fun j =>
    shHomσ σ₀ xA ((X : K[X]) ^ rows[j].1) * Yinv ^ rows[j].2 with hωdef
  have hωint : ∀ j, IntPS (ω j) := by
    intro j
    refine G5.IntPS.mul (shHom_intσ σ₀ _ (fun i => ?_) _ hxA1) (hYinvint.pow _)
    rw [coeff_X_pow]; split_ifs <;> simp
  let δ : Fin rows.length → Risch.Jac.Padic.Disc R.p := fun j => G5.disc5 (ω j) W' N hU hUinv G₁
  have hδ : ∀ j, (δ j).Hyp := fun j =>
    G5.disc5_hyp (ω j) (hωint j) W' hWd N (liftZ _ hSint) hU hUinv G₁ hUU hSU hG₁
  -- the residue hypotheses
  have hsheet : ∀ r, 0 < r → r < inp.C.n → ∀ i < Kc, PowerSeries.coeff i
      (sheetHomσ inp.C σ₀ f hfC xA (PowerSeries.C (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) * Y₀)
        (branch_powσ inp.C σ₀ f xA Y₀ hY₀ _
          (by rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]))
        (AdjoinRoot.mk inp.C.toPoly Q)) = 0 := by
    intro r hr0 hr i hi
    rw [← sheetExp_coordsσ, hcoords]
    have hun : (algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r) ^ inp.C.n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]
    have hu1 : algebraMap ℤ_[R.p] ℚ_[R.p] ζ ^ r ≠ 1 := by
      intro h1
      have := Nat.le_of_dvd hr0 ((hζq.pow_eq_one_iff_dvd r).1 h1)
      omega
    refine sheet_vanish_ofσ inp.C f hfC c.gw hgw inp.B inp.mc hB s'.fins[c.A.1] hfwA xA yA hπA
      ⟨c.A.2, hA2⟩ hμ1 hratA vA hvA σ₀ hyA1 Y₀ hY₀ hY₀0 _ hun hu1 b z hb Kc ?_ i hi
    intro v hv hx
    rw [hvz]
    exact psi_val_sisterK inp xA Kc φ v
      (phi_val_le_one_ofK inp c hsupp hE hE0l hEi hA1 hA2 vA hvA N Y φ hY hφ v hv) hx
  have hzv : ∀ w : Risch.GC.K.InfPlace inp.C,
      Risch.GC.K.Place.val inp.C (.inr w) (toFFK inp.C (AdjoinRoot.mk inp.C.toPoly Q)) ≤
      Risch.GC.K.Place.val inp.C (.inr w) (xF inp.C) ^ Kc := fun w => by
    rw [hQz, hvzw, psi_val_inf_ofK inp c hsupp hE hEinf N Y φ hY hφ xA Kc w]
  have hW1 : 1 ≤ W'.natDegree := by rw [hWnat]; omega
  have hKpos : 1 ≤ Kc := by rw [← hKW]; exact Nat.mul_pos hN hW1
  have hres : ∀ j k, 1 ≤ k →
      Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0 := by
    intro j k hk
    have hmem : (rows[j].1, rows[j].2) ∈ holoIdx inp.C.n f.natDegree := List.getElem_mem j.2
    obtain ⟨hj1, hjn, hij⟩ := mem_holoIdx hmem
    exact G5.res5 (ω j) W' N Kc hKW hKpos hU hUinv G₁ _ hSint hG₁ k hk
      (res_sheetσ3 σ₀ inp.C f hfC _ hζq xA Y₀ Yinv hY₀ hYi Q Kc hKpos hsheet hzv rows[j].1
        rows[j].2 hjn hij k hk b hS0)
  -- the rank
  have hrank : ∀ x : Fin W'.natDegree → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
      ∃ j, ‖∑ k : Fin W'.natDegree, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1 :=
    rank5σ R hR inp.C.n (by omega) f xA yA hy0 Y₀ Yinv hY₀ hY₀0 hYi c.L W'.natDegree
      (by rw [hWnat]; exact hL)
  -- `W = t^d`
  have hWX' := G5.disc_kernel5 (p := R.p) (by exact hp2) δ hδ (fun j => rfl)
    (G5.dist_of_isDist hWd) rfl hN (fun j => rfl) (fun j => rfl) hres hrank
  have hπall := hWX hWX'
  -- so every place of `E` is `A`
  exact all_at_base_ofσ R hR inp.C f hfC c.gw hp inp.B inp.mc hB s' c.E hE c.A hA1 hA2 hfwA xA yA
    hpu hπA hμ1 hratA hdist hdiscE hπall hDA


end Sound

end Risch.G5.K
