import Risch.GC.C5c.RedTors
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedL7
import Risch.GC.C6.C5c.LeftInv

/-!
# ADR 0065 C5c-4, L7: the assembly of `torsion_iff_red_C`, given L4 on `C̄` (`torsion_of_L4 hR`)

TorsionP's outline:
1. L2: `N·D ∼ E − d·A`, `E ≥ 0` reduced along `A`, `1 ≤ d ≤ g` (`exists_reducedC_deg`), or `N·D` principal;
2. S10 and L3: `redPlaceK A = Ā` and `Ē ∼ d·Ā` (`redPlace_rational hR`, `redDiv_rel hR`);
3. L6 and L4: a left inverse at `d` (`leftInv_take`) and `Ē = d·Ā` (the hypothesis `hL4`, discharged by
   `eq_dA_red`);
4. L5: `E` affine and check (i) for `x` and `θ` (`checkI_of_redDiv`);
5. T1 (`ckPrime_K`): `k·(E − d·A)` is not principal, though `k·(E − d·A) ∼ k·N·D ∼ 0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Rel

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

lemma relC_trans {F G H : Risch.GC.K.Divisor C} {a b : FF C} (ha : Risch.GC.K.PrincipalRel C F G a)
    (hb : Risch.GC.K.PrincipalRel C G H b) : Risch.GC.K.PrincipalRel C F H (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, fun p => by
    rw [Risch.GC.K.Place.val_mul, ha.2 p, hb.2 p, ← WithZero.exp_add]; congr 1; ring⟩

lemma relC_nsmul {F G : Risch.GC.K.Divisor C} {a : FF C} (ha : Risch.GC.K.PrincipalRel C F G a) (k : ℕ) :
    Risch.GC.K.PrincipalRel C (k • F) (k • G) (a ^ k) :=
  ⟨pow_ne_zero _ ha.1, fun p => by
    rw [val_pow, ha.2 p, ← WithZero.exp_nsmul]; congr 1
    simp only [Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul]; ring⟩

lemma relC_sub_zero {F G : Risch.GC.K.Divisor C} {a : FF C} (ha : Risch.GC.K.PrincipalRel C F G a) : Risch.GC.K.PrincipalRel C (F - G) 0 a :=
  ⟨ha.1, fun v => by rw [ha.2 v]; congr 1; simp⟩

end Rel

section Assembly

lemma redDiv_nonneg' {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    {E : Risch.GC.K.Divisor C} (hE : 0 ≤ E) : 0 ≤ redDivK R C B Bi E := fun Q => by
  rw [redDiv_apply]
  exact Finset.sum_nonneg fun P _ => mul_nonneg (hE P) (redPlace_nonneg P Q)

/-- **L7, given L4 on `C̄`.** The torsion theorem's argument, with `Ē = d·Ā` supplied by `hL4` (discharged by
`eq_dA_red` in `torsion_iff_red_C`). -/
theorem torsion_of_L4 (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : goodRedCK R C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (Lg : List (List K)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurveK R C),
      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ)
    (hL4 : ∀ wA : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C)),
      redPlaceK R C B Bi (.inl vA) = Finsupp.single (.inl wA) 1 →
      ∀ (d : ℕ) (L : List (List K)), Risch.GC.K.leftInvPK R L (taylorCK C.n mc xA a δ d) d = true →
      ∀ E : Risch.GC.K.Divisor (redCurveK R C), 0 ≤ E → ∀ φ : FF (redCurveK R C),
      Risch.GC.K.PrincipalRel (redCurveK R C) E ((d : ℤ) • Finsupp.single (.inl wA) 1) φ →
      E = (d : ℤ) • Finsupp.single (.inl wA) 1) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩; exact ⟨N, hN, φ, hφ⟩
  rintro ⟨k, hk, a₁, hka⟩
  by_contra hNo
  push Not at hNo
  have hxZ : xA ∈ ZS hR := (isInt_iff_Zq hR xA).1 hxA
  -- `deg A = 1`
  have hA1 : placeDeg C (.inl vA) = 1 := by
    refine placeDeg_eq_one_of_surj C vA fun z => ?_
    obtain ⟨u, hu⟩ := exists_LamF hA z.2
    refine ⟨∑ i : Fin C.n, (u i).eval xA * a.getD i 0, LamF_sub_value_mem hA vA hvA u _ ?_⟩
    rw [AddSubgroupClass.coe_sub, ← hu]; rfl
  -- L2
  have hdegN : Divisor.deg C (N • D) = 0 := by rw [deg_nsmul, hdeg, mul_zero]
  rcases exists_reducedC_deg hA (.inl vA) hA1 (N • D) hdegN with ⟨a₀, ha₀⟩ | ⟨E, d, a₀, hEred, hd1, hdg, hEdeg, hprin⟩
  · exact hNo a₀ ha₀
  have hE0 : 0 ≤ E := hEred.1
  -- S10, L3
  obtain ⟨wA, hwA, -⟩ := redPlace_rational hR hA hgood vA hA1 hxZ hvA.1
  have hwA1 : placeDeg (redCurveK R C) (.inl wA) = 1 := by
    have := deg_redPlace_eq hR hA hgood (.inl vA)
    rw [hwA, deg_single, one_mul, hA1] at this; exact_mod_cast this
  obtain ⟨φb, hφb⟩ := redDiv_rel hR hA hgood vA wA hwA D E d N a₀ hprin hred
  -- L6, L4
  have hLd := leftInv_take R C.n mc xA a δ Lg hLg d hdg
  have hEb := hL4 wA hwA d _ hLd _ (redDiv_nonneg' hR hE0) φb hφb
  -- L5 for `x`
  obtain ⟨ux, hux⟩ : ∃ ux : Fin C.n → K[X], ux = fun i : Fin C.n => if (i : ℕ) = 0 then (X : K[X]) else 0 :=
    ⟨_, rfl⟩
  have huxI : ∀ i, IntP hR (ux i) := fun i => by
    rw [hux]; dsimp only; split_ifs
    · exact IntP_X hR
    · exact IntP_zero
  obtain ⟨hxF, -⟩ := LamF_LamK_poly hR hA hgood (X : K[X])
  rw [← hux] at hxF
  have hcx : ((Risch.AlgC.M4.xOC C : Risch.GC.K.OC C) : FF C) = LamF C B ux := by rw [hxF]; rfl
  have hvx : ∀ z : Risch.GC.K.OC C, (z : FF C) = LamF C B ux - algebraMap K[X] (FF C) (Polynomial.C xA) → z ∈ vA.asIdeal :=
    fun z hz => by
      have : z = algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) := by
        apply Subtype.ext; rw [hz, hxF, map_sub]; rfl
      rw [this]; exact hvA.1
  have hcγx := red_mem_wA hR hA hgood vA wA hwA huxI xA hxZ hvx
  obtain ⟨hEaff, hix⟩ := checkI_of_redDiv R σ hR hA hgood wA hwA1 E hE0 d hEb huxI (Risch.AlgC.M4.xOC C) hcx xA
    hxA hcγx
  -- L5 for `θ`
  have hθint := theta_int R σ hR xA a ε θ η hsep
  have hθZ : ∀ i k, (tp (lget θ i)).coeff k ∈ ZS hR := fun i k => (mem_ZS hR).2 (hθint i k)
  obtain ⟨uθ, huθ⟩ : ∃ uθ : Fin C.n → K[X], uθ = fun i : Fin C.n => tp (lget θ i) := ⟨_, rfl⟩
  have huθI : ∀ i, IntP hR (uθ i) := fun i k => by rw [huθ]; exact hθZ i k
  have hcθ : (θO : FF C) = LamF C B uθ := by rw [hθO, huθ]; rfl
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have ha' : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1 := fun i => (hR.isInt_iff _).1 (ha i)
  have hγθ : Risch.GC.K.pIntK R (thetaAK C.n xA θ a) = true :=
    (hR.isInt_iff _).2 (norm_thetaA_le R σ hR xA hxA' a ha' θ hθint)
  have hγθZ : thetaAK C.n xA θ a ∈ ZS hR := (isInt_iff_Zq hR _).1 hγθ
  have hval : thetaAK C.n xA θ a = ∑ i : Fin C.n, (uθ i).eval xA * a.getD i 0 := by
    rw [thetaAK, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => (lget θ i).eval xA * a.getD i 0), huθ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CompPoly.CPolynomial.eval_toPoly]
  have hvθ : ∀ z : Risch.GC.K.OC C, (z : FF C) = LamF C B uθ - algebraMap K[X] (FF C) (Polynomial.C (thetaAK C.n xA θ a)) →
      z ∈ vA.asIdeal := fun z hz => LamF_sub_value_mem hA vA hvA uθ z (by rw [hz, hval])
  have hcγθ := red_mem_wA hR hA hgood vA wA hwA huθI _ hγθZ hvθ
  obtain ⟨-, hiθ⟩ := checkI_of_redDiv R σ hR hA hgood wA hwA1 E hE0 d hEb huθI θO hcθ _ hγθ hcγθ
  -- `E ≠ d·A`
  have hDA : E ≠ d • Finsupp.single (.inl vA) 1 := by
    intro h
    have h1 := congrArg (fun F => F (.inl vA)) h
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one] at h1
    rw [hEred.apply_eq_zero] at h1
    omega
  -- T1
  have hT1 := ckPrime_K C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd1 θ θO hθO η hsep
    hix hiθ hDA (Lg.take d) hLd k hk
  apply hT1
  have h1 := relC_nsmul hprin k
  have h2 := relC_nsmul hka N
  rw [smul_zero] at h2
  rw [show k • (N • D) = N • (k • D) by rw [smul_smul, smul_smul, mul_comm]] at h1
  have hEr : E - (d : ℤ) • Finsupp.single (.inl vA) (1 : ℤ) = E - d • Finsupp.single (.inl vA) 1 := by
    rw [natCast_zsmul]
  rw [hEr] at h1
  exact ⟨_, relC_trans (Risch.GC.K.rel_symm h1) h2⟩

end Assembly

end Risch.GC.C5c.OverK
