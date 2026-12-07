import Risch.AlgC.M3.BridgeExists3
import Risch.G5.K.RedDeg

/-!
# ADR 0060 stage S4: the points over a place at infinity (D-S3b at `∞` on the K1 model)

For any `σ : K →+* Ck` (`Ck` algebraically closed, characteristic `0`):

* `branch_at_root`: at a root `u` of `R^σ` (`R = Yᵍ − lc f`, M3-D34b) the producer's branch meets
  M3-S13 (`infDatumK1_spec`, `f ≠ 0`);
* `over_inr_exists`, `over_inr_unique`: `u` lies over exactly one place at infinity (`branch_place`,
  `branch_overPl`);
* `log_val_x_of_over`: at that place `log v(x) = e = n / g`.

For a witnessed place `w` at infinity (`PlaceIs`, residue map `resW : OC(∞) → K[θ]/(μ)`), `q_w`, the
minimal polynomial over `K` of `resW(z₀)`, has the points over `w` as the roots of `q_w^σ`, and
`deg q_w ≤ deg μ` (`overInf_iff_q`). Counting the roots of `R^σ` by place, `Σ deg q_w = g`; the fibre
check's `Σ e·deg μ = n` with `e = n/g` gives `Σ deg μ = g`; so `deg q_w = deg μ` at every listed place
(`overPlσ3_card_inf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly IsDedekindDomain Risch.AlgC.M1

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

section Branch

variable {f : Poly K} (hf : Risch.GC.K.superF C = some f) (hf0 : f ≠ 0) (σ : K →+* Ck)

include hf hf0 in
/-- **The producer's branch at a root of `R^σ`**, with M3-S13's facts in the form `branch_overPl` reads. -/
theorem branch_at_root (u : Ck) (hu : ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map σ).IsRoot u) :
    ∃ (X Y : LaurentSeries Ck) (_hX : Risch.Hyp.IsTransc X)
      (_hY : Y ^ C.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) X),
      X.orderTop = ((-((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ) ∧
      (Y ^ (zExpK1 C.n f.natDegree).1 * (X ^ (zExpK1 C.n f.natDegree).2)⁻¹).orderTop = 0 ∧
      (Y ^ (zExpK1 C.n f.natDegree).1 * (X ^ (zExpK1 C.n f.natDegree).2)⁻¹).coeff 0 = u ∧
      ∃ α β : ℕ, (Y ^ α * (X ^ β)⁻¹).orderTop = 1 := by
  obtain ⟨hV, -, -⟩ := superF_validK hf
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have htp0 : CPolynomial.toPoly f ≠ 0 := fun h =>
    hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  set F := (CPolynomial.toPoly f).map σ with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 htp0
  have hFd : F.natDegree = f.natDegree := by
    rw [hF, natDegree_map_eq_of_injective σ.injective, CPolynomial.natDegree_toPoly]
  have hnK : (C.n : Ck) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
  obtain ⟨he, -, -, hpt⟩ := infDatumK1_spec C.n F hnK hF0
  have h1 : (infDatumK1 C.n F).R = ((infDatumK1 C.n (CPolynomial.toPoly f)).R).map σ := by
    show X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff = _
    rw [show (infDatumK1 C.n (CPolynomial.toPoly f)).R =
      X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff from rfl,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hF,
      natDegree_map_eq_of_injective σ.injective, leadingCoeff_map_of_injective σ.injective]
  have hR' : (infDatumK1 C.n F).R.IsRoot u := by rw [h1]; exact hu
  obtain ⟨hcurve, hXo, hzo, hzv, hunif⟩ := hpt u hR'
  have heK : (infDatumK1 C.n F).e = C.n / Nat.gcd C.n f.natDegree := by
    show C.n / Nat.gcd C.n F.natDegree = _; rw [hFd]
  have hab : (infDatumK1 C.n F).a = (zExpK1 C.n f.natDegree).1 ∧
      (infDatumK1 C.n F).b = (zExpK1 C.n f.natDegree).2 := by
    show (zExpK1 C.n F.natDegree).1 = _ ∧ (zExpK1 C.n F.natDegree).2 = _; rw [hFd]; exact ⟨rfl, rfl⟩
  rw [heK] at hXo
  rw [hab.1, hab.2] at hzo hzv
  have hX : Risch.Hyp.IsTransc ((infDatumK1 C.n F).br u).1 :=
    isTransc_of_neg (by exact_mod_cast he.trans_eq heK) hXo
  have hY : ((infDatumK1 C.n F).br u).2 ^ C.n = (CPolynomial.toPoly f).eval₂
      ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) ((infDatumK1 C.n F).br u).1 := by
    rw [hcurve, hF, Polynomial.eval₂_map]
  exact ⟨_, _, hX, hY, hXo, hzo, hzv, hunif⟩

include hf hf0 in
/-- A root of `R^σ` lies over some place at infinity. -/
theorem over_inr_exists (u : Ck) (hu : ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map σ).IsRoot u) :
    ∃ w : Risch.GC.K.InfPlace C, OverPlσ3 σ C f (.inr w) (.inr u) := by
  obtain ⟨X, Y, hX, hY, hXo, hzo, hzv, hunif⟩ := branch_at_root hf hf0 σ u hu
  obtain ⟨w, hw⟩ := branch_overPl_exists hf σ X Y hX hY u hXo hzo hzv hunif
  exact ⟨w, hu, hw⟩

include hf hf0 in
/-- A point `.inr u` lies over at most one place at infinity. -/
theorem over_inr_unique (u : Ck) (w w' : Risch.GC.K.InfPlace C) (h : OverPlσ3 σ C f (.inr w) (.inr u))
    (h' : OverPlσ3 σ C f (.inr w') (.inr u)) : w = w' := by
  obtain ⟨X, Y, hX, hY, hXo, hzo, hzv, hunif⟩ := branch_at_root hf hf0 σ u h.1
  apply infPlace_eq_of_log
  intro a ha
  have e1 := branch_overPl hf hf0 σ X Y hX hY u hXo hzo hzv hunif w h.2 a ha
  have e2 := branch_overPl hf hf0 σ X Y hX hY u hXo hzo hzv hunif w' h'.2 a ha
  rw [e1] at e2
  omega

include hf hf0 in
/-- At a place at infinity with a point over it, `log v(x) = e = n / g`. -/
theorem log_val_x_of_over (u : Ck) (w : Risch.GC.K.InfPlace C) (h : OverPlσ3 σ C f (.inr w) (.inr u)) :
    WithZero.log (Risch.GC.K.Place.val C (.inr w) (xF C)) = ((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) := by
  obtain ⟨X, Y, hX, hY, hXo, hzo, hzv, hunif⟩ := branch_at_root hf hf0 σ u h.1
  have e1 := branch_overPl hf hf0 σ X Y hX hY u hXo hzo hzv hunif w h.2 (xF C) (Risch.GC.K.xF_ne_zero C)
  rw [branchEmb_x] at e1
  have hX0 : X ≠ 0 := by intro h0; rw [h0, HahnSeries.orderTop_zero] at hXo; exact WithTop.top_ne_coe hXo
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX0] at hXo
  have hXo' : X.order = -((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) := by exact_mod_cast hXo
  omega

end Branch

section Z0

variable {f : Poly K} (hf : Risch.GC.K.superF C = some f)

/-- `z₀` in `OC(C at ∞)`. -/
noncomputable def z0OC : Risch.GC.K.OC C.atInf := ⟨Risch.GC.K.phiInf C (z0FK C f), z0FK_integral hf⟩

include hf in
/-- `z₀ᵍ = rev f(t)` at infinity. -/
lemma z0_pow_g : Risch.GC.K.phiInf C (z0FK C f) ^ Nat.gcd C.n f.natDegree =
    algebraMap K[X] (FF C.atInf) (CPolynomial.toPoly f).reverse := by
  obtain ⟨hg, heg, -, hrg, -, -, -, -⟩ := infK_arith hf
  have hx0 : xF C.atInf ≠ 0 := Risch.GC.K.xF_ne_zero _
  have hyn := Risch.G5.K.yF_pow_nK C.atInf (superF_atInfK hf)
  rw [show C.atInf.n = C.n from rfl, (atInfK_U hf).1] at hyn
  rw [phiInf_z0FK hf, mul_pow, ← pow_mul, inv_pow, ← pow_mul, heg, hrg, hyn, Risch.GC.K.xF_eq_algebraMap,
    ← map_pow, map_mul, mul_comm, ← mul_assoc]
  rw [inv_mul_cancel₀ (by rw [map_pow, ← Risch.GC.K.xF_eq_algebraMap]; exact pow_ne_zero _ hx0), one_mul]

include hf in
/-- `R(z₀) ∈ w` at every place at infinity (`z₀ᵍ − lc f = rev f(t) − lc f ∈ t·OC`). -/
lemma aeval_R_mem (w : Risch.GC.K.InfPlace C) :
    Polynomial.aeval (z0OC hf) (infDatumK1 C.n (CPolynomial.toPoly f)).R ∈ w.1.asIdeal := by
  have hdvd : (X : K[X]) ∣ (CPolynomial.toPoly f).reverse - Polynomial.C (CPolynomial.toPoly f).leadingCoeff := by
    rw [Polynomial.X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_reverse, sub_self]
  obtain ⟨V, hV⟩ := hdvd
  have heq : Polynomial.aeval (z0OC hf) (infDatumK1 C.n (CPolynomial.toPoly f)).R =
      algebraMap K[X] (Risch.GC.K.OC C.atInf) X * algebraMap K[X] (Risch.GC.K.OC C.atInf) V := by
    apply Subtype.ext
    rw [← map_mul, ← hV]
    show (Polynomial.aeval (z0OC hf) (X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree -
      Polynomial.C (CPolynomial.toPoly f).leadingCoeff) : FF C.atInf) = _
    rw [map_sub, map_pow, aeval_X, aeval_C, ← CPolynomial.natDegree_toPoly]
    push_cast
    rw [show ((z0OC hf : Risch.GC.K.OC C.atInf) : FF C.atInf) = Risch.GC.K.phiInf C (z0FK C f) from rfl,
      z0_pow_g hf, IsScalarTower.algebraMap_apply K K[X] (FF C.atInf), Polynomial.algebraMap_eq]
  rw [heq]
  exact Ideal.mul_mem_right _ _ w.2

/-- The valuation criterion at infinity: `v_w(P(z₀)) < 1 ↔ P(z₀) ∈ w`. -/
lemma val_aeval_lt_iff (w : Risch.GC.K.InfPlace C) (P : K[X]) :
    Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (z0FK C f) P) < 1 ↔
      Polynomial.aeval (z0OC hf) P ∈ w.1.asIdeal := by
  have hρ : algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf) (Polynomial.aeval (z0OC hf) P) =
      Risch.GC.K.phiInf C (Polynomial.aeval (z0FK C f) P) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, phiInf_eval₂K, Polynomial.hom_eval₂]
    congr 1
  show w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (Polynomial.aeval (z0FK C f) P)) < 1 ↔ _
  rw [← hρ]
  exact w.1.valuation_lt_one_iff_mem _

end Z0

section Listed

open Risch.AlgC (IrrCertSystem)

variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {Bi : OrderBasis K} {π : Poly K}
  {wi : Risch.GC.K.PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly wi.μ))]
  {ε : FF C.atInf →+* LaurentSeries (Risch.GC.K.Kμ wi.μ)} (hε : Risch.GC.K.IsExpansion C.atInf wi (RingEquiv.refl _) ε)
  (pc : Risch.GC.K.PlaceCheck S C.atInf Bi π wi)
  {f : Poly K} (hf : Risch.GC.K.superF C = some f)

/-- A witnessed place's ideal is the kernel of its residue map. -/
lemma placeW_eq_of_val (w : Risch.GC.K.InfPlace C) (hval : Risch.GC.K.IsPlaceValuation C.atInf ε w.1.asIdeal) :
    w.1.asIdeal = Risch.GC.K.placeW hε := by
  ext z
  have h1 := hval z 1
  rw [pow_one] at h1
  rw [h1, ← Risch.GC.K.mem_comap_pow_iff ε (Risch.GC.K.rhoW wi) (Risch.GC.K.eps_algebraMap hε) z 1,
    pow_one]; rfl

include pc in
/-- The residue map commutes with `aeval` over `K`. -/
lemma resW_aeval (z : Risch.GC.K.OC C.atInf) (P : K[X]) :
    Risch.GC.K.resW hε (Polynomial.aeval z P) = Polynomial.aeval (Risch.GC.K.resW hε z) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  ext a
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC C.atInf), Polynomial.algebraMap_eq,
    Risch.GC.K.resW_C hε pc a]

instance : FiniteDimensional K (Risch.GC.K.Kμ wi.μ) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (CPolynomial.toPoly wi.μ)).ne_zero).finite

/-- `q_w`: the minimal polynomial over `K` of the residue of `z₀`. -/
noncomputable abbrev qW : K[X] := minpoly K (Risch.GC.K.resW hε (z0OC hf))

/-- `deg q_w ≤ deg μ`. -/
lemma qW_natDegree_le : (qW hε hf).natDegree ≤ wi.μ.natDegree := by
  have h := minpoly.natDegree_le (A := K) (Risch.GC.K.resW hε (z0OC hf))
  rwa [(AdjoinRoot.powerBasis (Fact.out : Irreducible (CPolynomial.toPoly wi.μ)).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, ← CPolynomial.natDegree_toPoly] at h

lemma qW_monic : (qW hε hf).Monic := minpoly.monic (IsIntegral.of_finite K _)

lemma qW_irreducible : Irreducible (qW hε hf) := minpoly.irreducible (IsIntegral.of_finite K _)

include pc in
/-- `P(z₀) ∈ w ↔ q_w ∣ P`. -/
lemma mem_iff_qW_dvd (w : Risch.GC.K.InfPlace C) (hw : w.1.asIdeal = Risch.GC.K.placeW hε) (P : K[X]) :
    Polynomial.aeval (z0OC hf) P ∈ w.1.asIdeal ↔ qW hε hf ∣ P := by
  rw [hw, ← Risch.GC.K.ker_resW hε, RingHom.mem_ker, resW_aeval hε pc, minpoly.dvd_iff]

include pc in
/-- **The points over a witnessed place at infinity are the roots of `q_w^σ`.** -/
theorem overInf_iff_qW (σ : K →+* Ck) (w : Risch.GC.K.InfPlace C) (hw : w.1.asIdeal = Risch.GC.K.placeW hε)
    (u : Ck) : OverPlσ3 σ C f (.inr w) (.inr u) ↔ (qW hε hf).eval₂ σ u = 0 := by
  constructor
  · rintro ⟨-, h⟩
    exact h _ ((val_aeval_lt_iff hf w _).2 ((mem_iff_qW_dvd hε pc hf w hw _).2 dvd_rfl))
  · intro hu
    have hdvd : ∀ P : K[X], qW hε hf ∣ P → P.eval₂ σ u = 0 := by
      rintro P ⟨Q, rfl⟩
      rw [eval₂_mul, hu, zero_mul]
    refine ⟨?_, fun P hP => hdvd P ((mem_iff_qW_dvd hε pc hf w hw P).1 ((val_aeval_lt_iff hf w P).1 hP))⟩
    rw [IsRoot, eval_map]
    exact hdvd _ ((mem_iff_qW_dvd hε pc hf w hw _).1 (aeval_R_mem hf w))

end Listed

section ListedVal

open Risch.AlgC (IrrCertSystem)

variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {Bi : OrderBasis K} {π : Poly K}
  {wi : Risch.GC.K.PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly wi.μ))]
  {ε : FF C.atInf →+* LaurentSeries (Risch.GC.K.Kμ wi.μ)} (hε : Risch.GC.K.IsExpansion C.atInf wi (RingEquiv.refl _) ε)
  (pc : Risch.GC.K.PlaceCheck S C.atInf Bi π wi)

include hε pc in
/-- At a witnessed place at infinity (`π = X`), `log v(x) = e` (the witness's ramification; D-S3c's
`inf_e_eq_n_of`, without `gcd = 1`). -/
lemma log_val_x_listed (hX : CPolynomial.toPoly π = X) (w : Risch.GC.K.InfPlace C)
    (hbr : ∀ (z : FF C) (k : ℤ), Risch.GC.K.Place.val C (.inr w) z ≤ WithZero.exp k ↔
      (((-k : ℤ)) : WithTop ℤ) ≤ (ε (Risch.GC.K.phiInf C z)).orderTop) :
    WithZero.log (Risch.GC.K.Place.val C (.inr w) (xF C)) = (wi.e : ℤ) := by
  have hdvd := Risch.GC.K.X_pow_dvd_rho_pi pc
  rw [hX] at hdvd
  have hord : (Risch.GC.K.rhoW wi X).order = (wi.e : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨fun h0 => ?_, fun j hj => PowerSeries.X_pow_dvd_iff.1 ((hdvd wi.e).2 le_rfl) j hj⟩
    have : PowerSeries.X ^ (wi.e + 1) ∣ Risch.GC.K.rhoW wi X := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      rcases Nat.lt_or_ge j wi.e with h | h
      · exact PowerSeries.X_pow_dvd_iff.1 ((hdvd wi.e).2 le_rfl) j h
      · rw [show j = wi.e by omega]; exact h0
    have := (hdvd (wi.e + 1)).1 this; omega
  have hεt : (ε (algebraMap K[X] (FF C.atInf) X)).orderTop = ((wi.e : ℕ) : ℤ) := by
    rw [Risch.GC.K.eps_algebraMap hε, Risch.GC.K.orderTop_ofPS hord]
  have hne : ε (algebraMap K[X] (FF C.atInf) X) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hεt; exact WithTop.top_ne_coe hεt
  have hxt : xF C.atInf = algebraMap K[X] (FF C.atInf) X := by
    rw [Risch.G5.K.xF_atInf_eqK, ← IsScalarTower.algebraMap_apply]
  have hinv : (ε (Risch.GC.K.phiInf C (xF C))).orderTop = ((-((wi.e : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [Risch.GC.K.phiInf_xF, map_inv₀, hxt]
    exact Risch.G5.K.orderTop_inv_laurent _ hne _ hεt
  have hval : ∀ k : ℤ, Risch.GC.K.Place.val C (.inr w) (xF C) ≤ WithZero.exp k ↔ (wi.e : ℤ) ≤ k := by
    intro k
    rw [hbr, hinv, WithTop.coe_le_coe]; omega
  have hV0 : Risch.GC.K.Place.val C (.inr w) (xF C) ≠ 0 := by
    show w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (xF C)) ≠ 0
    exact (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 (Risch.GC.K.xF_ne_zero C))
  set L := WithZero.log (Risch.GC.K.Place.val C (.inr w) (xF C))
  have hVL : Risch.GC.K.Place.val C (.inr w) (xF C) = WithZero.exp L := (WithZero.exp_log hV0).symm
  have h1 := (hval L).1 (le_of_eq hVL)
  have h2 : ¬ (wi.e : ℤ) ≤ L - 1 := fun h => by
    have := (hval (L - 1)).2 h
    rw [hVL, WithZero.exp_le_exp] at this; omega
  omega

end ListedVal

section Count

open Risch.AlgC (IrrCertSystem)

variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

/-- **D-S3b at infinity on the K1 model.** The points over a witnessed place at infinity number
`deg μ` (no `gcd(n, deg f) = 1`). -/
theorem overPlσ3_card_inf (σ : K →+* Ck) {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : Risch.GC.K.GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (i : ℕ) (hi : i < s.inf.places.length)
    (w : Risch.GC.K.InfPlace C) (hw : Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal) :
    {P : PtK3 Ck | OverPlσ3 σ C f (.inr w) P}.Finite ∧
      {P : PtK3 Ck | OverPlσ3 σ C f (.inr w) P}.ncard = (s.inf.places[i]).μ.natDegree := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgw
    exact zero_ne_one hgw
  have htp0 : CPolynomial.toPoly f ≠ 0 := fun h =>
    hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  obtain ⟨hg, heg, -, -, he, -, -, -⟩ := infK_arith hf
  have hfi := hs.fibInf
  have hX : CPolynomial.toPoly s.inf.π = X := by rw [hs.piInf, Risch.GC.pXK, CPolynomial.X_toPoly]
  have pcs : ∀ j : Fin s.inf.places.length, Risch.GC.K.PlaceCheck S C.atInf Bi s.inf.π (s.inf.places.get j) :=
    fun j => Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hfi).1 _ (List.get_mem _ _))
  have instF : ∀ j : Fin s.inf.places.length, Fact (Irreducible (CPolynomial.toPoly (s.inf.places.get j).μ)) :=
    fun j => ⟨S.sound _ _ (pcs j).μIrr⟩
  choose wj εj hεj hpvj huniqj hbrj using fun j : Fin s.inf.places.length =>
    Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hfi j
  set q : Fin s.inf.places.length → K[X] := fun j => haveI := instF j; qW (hεj j) hf with hq
  have hiff : ∀ j u, OverPlσ3 σ C f (.inr (wj j)) (.inr u) ↔ (q j).eval₂ σ u = 0 := fun j u => by
    have := instF j
    exact overInf_iff_qW (hεj j) (pcs j) hf σ (wj j) (placeW_eq_of_val (hεj j) (wj j) (hpvj j)) u
  have hdeg : ∀ j, (q j).natDegree ≤ (s.inf.places.get j).μ.natDegree := fun j => by
    have := instF j; exact qW_natDegree_le (hεj j) hf
  have hirr : ∀ j, Irreducible (q j) := fun j => by have := instF j; exact qW_irreducible (hεj j) hf
  -- the roots of `q_j^σ`
  set Rj : Fin s.inf.places.length → Finset Ck := fun j => ((q j).map σ).roots.toFinset with hRj
  have hqm0 : ∀ j, (q j).map σ ≠ 0 := fun j => (Polynomial.map_ne_zero_iff σ.injective).2 (hirr j).ne_zero
  have hmemR : ∀ j u, u ∈ Rj j ↔ (q j).eval₂ σ u = 0 := fun j u => by
    rw [hRj, Multiset.mem_toFinset, mem_roots (hqm0 j), IsRoot, eval_map]
  have hcardR : ∀ j, (Rj j).card = (q j).natDegree := fun j => by
    rw [hRj, Multiset.toFinset_card_of_nodup (nodup_roots ((hirr j).separable.map)),
      IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  -- the roots of `R^σ`
  set Rp := (infDatumK1 C.n (CPolynomial.toPoly f)).R with hRp
  have hRp' : Rp = X ^ Nat.gcd C.n f.natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff := by
    rw [hRp, CPolynomial.natDegree_toPoly]; rfl
  have hlc : (CPolynomial.toPoly f).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 htp0
  have hsepR : Rp.Separable := by
    rw [hRp']; exact separable_X_pow_sub_C _ (by exact_mod_cast hg.ne') hlc
  have hRm0 : Rp.map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hsepR.ne_zero
  set Rt : Finset Ck := (Rp.map σ).roots.toFinset with hRt
  have hmemRt : ∀ u, u ∈ Rt ↔ (Rp.map σ).IsRoot u := fun u => by
    rw [hRt, Multiset.mem_toFinset, mem_roots hRm0]
  have hcardRt : Rt.card = Nat.gcd C.n f.natDegree := by
    rw [hRt, Multiset.toFinset_card_of_nodup (nodup_roots hsepR.map), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, hRp', natDegree_X_pow_sub_C]
  -- each root lies over exactly one listed place
  have hover : ∀ j u, u ∈ Rj j → OverPlσ3 σ C f (.inr (wj j)) (.inr u) := fun j u hu =>
    (hiff j u).2 ((hmemR j u).1 hu)
  have hbU : Rt = Finset.univ.biUnion Rj := by
    ext u
    rw [Finset.mem_biUnion]
    constructor
    · intro hu
      obtain ⟨w', hw'⟩ := over_inr_exists hf hf0 σ u ((hmemRt u).1 hu)
      obtain ⟨k, hk, hPk⟩ := Risch.GC.K.inf_listed_of C hs w'
      have hwk : w' = wj ⟨k, hk⟩ := (huniqj ⟨k, hk⟩ w').1 hPk
      subst hwk
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, (hmemR _ u).2 ((hiff _ u).1 hw')⟩
    · rintro ⟨j, -, hu⟩
      exact (hmemRt u).2 (hover j u hu).1
  have hdisj : (↑(Finset.univ : Finset (Fin s.inf.places.length)) : Set _).PairwiseDisjoint Rj := by
    intro j _ k _ hjk
    refine Finset.disjoint_left.2 fun u hj hk => ?_
    have heq := over_inr_unique hf hf0 σ u (wj j) (wj k) (hover j u hj) (hover k u hk)
    have h1 : Risch.GC.K.PlaceIs C.atInf (s.inf.places.get j) (wj j).1.asIdeal := (huniqj j (wj j)).2 rfl
    have h2 : Risch.GC.K.PlaceIs C.atInf (s.inf.places.get k) (wj j).1.asIdeal := (huniqj k (wj j)).2 heq
    exact Risch.GC.K.placeIs_inj hs.inf s.inf hfi hjk h1 h2
  have hsumq : ∑ j, (q j).natDegree = Nat.gcd C.n f.natDegree := by
    rw [← hcardRt, hbU, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun j _ => (hcardR j).symm
  -- `e_j = n / g`
  have hej : ∀ j, (s.inf.places.get j).e = C.n / Nat.gcd C.n f.natDegree := fun j => by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root ((q j).map σ) (by
      rw [degree_map, degree_eq_natDegree (hirr j).ne_zero]
      exact_mod_cast (hirr j).natDegree_pos.ne')
    have h1 := log_val_x_of_over hf hf0 σ u (wj j) (hover j u ((hmemR j u).2 (by rwa [IsRoot, eval_map] at hu)))
    have := instF j
    have h2 := log_val_x_listed (hεj j) (pcs j) hX (wj j) (hbrj j)
    rw [h1] at h2
    exact_mod_cast h2.symm
  -- the fibre check: `Σ e·deg μ = n`
  have hlist : ∀ g : Risch.GC.K.PlaceWK K W → ℕ,
      (s.inf.places.map g).sum = ∑ j : Fin s.inf.places.length, g (s.inf.places.get j) := by
    intro g
    conv_lhs => rw [← List.ofFn_get s.inf.places]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hπd : s.inf.π.natDegree = 1 := by
    rw [hs.piInf, Risch.GC.pXK, CPolynomial.natDegree_toPoly, CPolynomial.X_toPoly, natDegree_X]
  have hfib := (Risch.GC.K.checkFibre_spec hfi).2.1
  rw [hlist, hπd] at hfib
  simp only [Nat.div_one, hej] at hfib
  rw [← Finset.mul_sum] at hfib
  have hsumμ : ∑ j, (s.inf.places.get j).μ.natDegree = Nat.gcd C.n f.natDegree := by
    apply Nat.eq_of_mul_eq_mul_left he
    rw [hfib, heg]; rfl
  have hall := (Finset.sum_eq_sum_iff_of_le fun j _ => hdeg j).1 (hsumq.trans hsumμ.symm)
  -- the place `w`
  have hwi : w = wj ⟨i, hi⟩ := (huniqj ⟨i, hi⟩ w).1 hw
  subst hwi
  have hset : {P : PtK3 Ck | OverPlσ3 σ C f (.inr (wj ⟨i, hi⟩)) P} =
      ↑((Rj ⟨i, hi⟩).image (Sum.inr : Ck → PtK3 Ck)) := by
    ext P
    rw [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image]
    rcases P with ⟨ξ, η⟩ | u
    · simp [OverPlσ3]
    · rw [hiff, ← hmemR]
      constructor
      · intro h; exact ⟨u, h, rfl⟩
      · rintro ⟨u', h, hu'⟩; cases hu'; exact h
  refine ⟨by rw [hset]; exact Finset.finite_toSet _, ?_⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Sum.inr_injective, hcardR,
    hall _ (Finset.mem_univ _)]
  rfl

end Count

section Exists

/-- **Every place at infinity has a point over it** (any `σ : K →+* Ck`): a root of `q^σ`, `q` the
minimal polynomial over `K` of `z̄₀` in the residue field `OC/w` (finite over `K`). -/
theorem exists_over_inr (σ : K →+* Ck) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (w : Risch.GC.K.InfPlace C) : ∃ u : Ck, OverPlσ3 σ C f (.inr w) (.inr u) := by
  classical
  have hmaxw := w.1.isMaximal
  letI : Field (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC C.atInf) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC C.atInf) inferInstance inferInstance
  have hfin : Module.Finite K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal)
  set mk := Ideal.Quotient.mkₐ K w.1.asIdeal
  set ζ := mk (z0OC hf)
  have hζ : IsIntegral K ζ := IsIntegral.of_finite K ζ
  have hdvd : ∀ P : K[X], Polynomial.aeval (z0OC hf) P ∈ w.1.asIdeal ↔ minpoly K ζ ∣ P := by
    intro P
    rw [minpoly.dvd_iff, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K,
      ← Polynomial.aeval_algHom_apply]
  have hdeg : (minpoly K ζ).map σ ≠ 0 ∧ ((minpoly K ζ).map σ).degree ≠ 0 := by
    refine ⟨(Polynomial.map_ne_zero_iff σ.injective).2 (minpoly.ne_zero hζ), ?_⟩
    rw [degree_map, degree_eq_natDegree (minpoly.ne_zero hζ)]
    exact_mod_cast (minpoly.natDegree_pos hζ).ne'
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ hdeg.2
  rw [IsRoot, eval_map] at hu
  have hP : ∀ P : K[X], minpoly K ζ ∣ P → P.eval₂ σ u = 0 := by
    rintro P ⟨Q, rfl⟩
    rw [eval₂_mul, hu, zero_mul]
  refine ⟨u, ?_, fun P hv => hP P ((hdvd P).1 ((val_aeval_lt_iff hf w P).1 hv))⟩
  rw [IsRoot, eval_map]
  exact hP _ ((hdvd _).1 (aeval_R_mem hf w))

/-- **The points over a place at infinity are the roots of `q^σ`**, `q` monic irreducible over `K`
dividing `R` (the minimal polynomial of `z̄₀` in `OC/w`). -/
theorem overInf_iff_minpoly (σ : K →+* Ck) {f : Poly K} (hf : Risch.GC.K.superF C = some f)
    (w : Risch.GC.K.InfPlace C) :
    ∃ q : K[X], q.Monic ∧ Irreducible q ∧ q ∣ (infDatumK1 C.n (CPolynomial.toPoly f)).R ∧
      ∀ u : Ck, OverPlσ3 σ C f (.inr w) (.inr u) ↔ q.eval₂ σ u = 0 := by
  classical
  have hmaxw := w.1.isMaximal
  letI : Field (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC C.atInf) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC C.atInf) inferInstance inferInstance
  have hfin : Module.Finite K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal)
  set mk := Ideal.Quotient.mkₐ K w.1.asIdeal
  set ζ := mk (z0OC hf)
  have hζ : IsIntegral K ζ := IsIntegral.of_finite K ζ
  have hdvd : ∀ P : K[X], Polynomial.aeval (z0OC hf) P ∈ w.1.asIdeal ↔ minpoly K ζ ∣ P := by
    intro P
    rw [minpoly.dvd_iff, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K,
      ← Polynomial.aeval_algHom_apply]
  have hP : ∀ (u : Ck), (minpoly K ζ).eval₂ σ u = 0 → ∀ P : K[X], minpoly K ζ ∣ P → P.eval₂ σ u = 0 := by
    rintro u hu P ⟨Q, rfl⟩
    rw [eval₂_mul, hu, zero_mul]
  have hR := (hdvd _).1 (aeval_R_mem hf w)
  refine ⟨minpoly K ζ, minpoly.monic hζ, minpoly.irreducible hζ, hR, fun u => ⟨fun h => ?_, fun hu => ?_⟩⟩
  · exact h.2 _ ((val_aeval_lt_iff hf w _).2 ((hdvd _).2 dvd_rfl))
  · refine ⟨?_, fun P hv => hP u hu P ((hdvd P).1 ((val_aeval_lt_iff hf w P).1 hv))⟩
    rw [IsRoot, eval_map]
    exact hP u hu _ hR

end Exists

end Risch.AlgC.M3
