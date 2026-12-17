import Risch.GC.C6.C5c.Torsion
import Risch.GC.C6.C5b.OfQ
import Risch.GC.C5c.Torsion

/-!
# ADR 0065 C6b-P3: `torsion_iff_red_C` from `torsion_iff_red_C_K` at `K = ℚ` (§23.3, §24.3)

The bridge (§24.3):
* `redDivZ`: C5c-D4 (the `ℤ[x]`-lattice reduction) with the reduced curve and bases as parameters, so that C5c's
  `redDiv R.p C B Bi` is `redDivZ` at `redCurve R.p C`, `redBasis R.p B`, `redBasis R.p Bi` (`redDiv_eq_Z`, `rfl`);
* `redIdealK_eq_Z`, `redIdealInfK_eq_Z`: at `K = ℚ`, the `S[x]`-lattice ideals (C6-7c-D4) equal the `ℤ[x]`-lattice
  ones, on the same reduced curve. `⊇`: integer vectors are `R`-integral. `⊆`: an `R`-integral vector times an
  integer `M` prime to `p` is an integer vector (C5c's `exists_int_scale`); `M` does not change `Place.val`, and it
  reduces to a unit. This is the semantic check of D-C67c-1 at ℚ;
* `redCurveK R C = redCurve R.p C` (and the bases), from C6-7b's `redRatK_ofRealizes`;
* the transport of `hred` along these equalities (`hred_transport`: all instance arguments are propositions).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.C5c Risch.GC.C6 IsDedekindDomain Polynomial Classical

local notation "tp" => CPolynomial.toPoly

/-! ## C5c-D4 with the reduced curve and bases as parameters -/

section Z

variable {p : ℕ} [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis ℚ)
  (Y : Curve (Kbar p)) [Fact (Irreducible Y.toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF Y)]
  (B' Bi' : OrderBasis (Kbar p))

local notation "ιK" => Polynomial.mapRingHom (Int.castRingHom (Kbar p))

noncomputable def latKZ (c : Fin C.n → Polynomial ℤ) : FF Y :=
  ∑ i : Fin C.n, if h : (i : ℕ) < Y.n then
    algebraMap (Polynomial (Kbar p)) (FF Y) (ιK (c i)) * B'.elemR Y ⟨i, h⟩ else 0

noncomputable def latKZi (c : Fin C.atInf.n → Polynomial ℤ) : FF Y.atInf :=
  ∑ i : Fin C.atInf.n, if h : (i : ℕ) < Y.atInf.n then
    algebraMap (Polynomial (Kbar p)) (FF Y.atInf) (ιK (c i)) * Bi'.elemR Y.atInf ⟨i, h⟩ else 0

noncomputable def redIdealZ (P : Risch.GC.K.Place C) : Ideal (Risch.GC.K.OC Y) :=
  Ideal.span {u | ∃ c, Risch.GC.K.Place.val C P (latQ C B c) < 1 ∧ (u : FF Y) = latKZ C Y B' c}

noncomputable def redIdealInfZ (P : Risch.GC.K.Place C) : Ideal (Risch.GC.K.OC Y.atInf) :=
  Ideal.span {u | ∃ c, Risch.GC.K.Place.val C P ((Risch.GC.K.phiInf C).symm (latQi C Bi c)) < 1 ∧
    (u : FF Y.atInf) = latKZi C Y Bi' c}

noncomputable def redPlaceZ (P : Risch.GC.K.Place C) : Risch.GC.K.Divisor Y :=
  match P with
  | .inl v => factorsFin Y (redIdealZ C B Y B' (.inl v)) +
      if algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) Polynomial.X ∈ v.asIdeal then 0
      else factorsInf Y (redIdealInfZ C Bi Y Bi' (.inl v))
  | .inr w => factorsInf Y (redIdealInfZ C Bi Y Bi' (.inr w))

noncomputable def redDivZ (E : Risch.GC.K.Divisor C) : Risch.GC.K.Divisor Y :=
  E.sum fun P m => m • redPlaceZ C B Bi Y B' Bi' P

end Z

/-- C5c-D4 is `redDivZ` at C5c's reduced curve and bases. -/
lemma redDiv_eq_Z (p : ℕ) [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis ℚ)
    [Fact (Irreducible (redCurve p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C))]
    (E : Risch.GC.K.Divisor C) :
    redDiv p C B Bi E = redDivZ C B Bi (redCurve p C) (redBasis p B) (redBasis p Bi) E := rfl

/-- **The transport.** Along equal reduced curves and bases, `redDivZ`-principality moves (every instance argument
is a proposition). -/
lemma hred_transport {p : ℕ} [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis ℚ)
    {Y₁ Y₂ : Curve (Kbar p)} (hY : Y₁ = Y₂) [Fact (Irreducible Y₁.toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar p)) (FF Y₁)] [Fact (Irreducible Y₂.toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar p)) (FF Y₂)] {B₁ B₂ Bi₁ Bi₂ : OrderBasis (Kbar p)} (hB : B₁ = B₂)
    (hBi : Bi₁ = Bi₂) (D : Risch.GC.K.Divisor C) (N : ℕ)
    (h : ∃ φ : FF Y₂, Risch.GC.K.PrincipalRel Y₂ (N • redDivZ C B Bi Y₂ B₂ Bi₂ D) 0 φ) :
    ∃ φ : FF Y₁, Risch.GC.K.PrincipalRel Y₁ (N • redDivZ C B Bi Y₁ B₁ Bi₁ D) 0 φ := by
  subst hY hB hBi
  exact h

/-! ## At `K = ℚ`: the `S[x]`-lattice ideals are the `ℤ[x]`-lattice ones -/

section OfQ

variable (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]} (hR : R.Realizes σ)
  {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

local notation "Y" => redCurveK R C

include hR in
lemma latKZ_eq (c : Fin C.n → Polynomial ℤ) :
    latKZ C Y (redBasisK R B) c = latKK R C B (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) := by
  unfold latKZ latKK
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [← redK_intCast hR (c i)]; rfl
  · rfl

include hR in
lemma latKZi_eq (c : Fin C.atInf.n → Polynomial ℤ) :
    latKZi C Y (redBasisK R Bi) c = latKKi R C Bi (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) := by
  unfold latKZi latKKi
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [← redK_intCast hR (c i)]; rfl
  · rfl

include hR in
lemma intK_intCast {n : ℕ} (c : Fin n → Polynomial ℤ) :
    IntK R (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) := fun j k => by
  rw [isInt_iff_ZS hR]; exact IntP_intCast (hR := hR) (c j) k

lemma natCast_C_eq (M : ℕ) : (Polynomial.C (M : ℚ)) = (M : Polynomial ℚ) := by simp

include hR in
/-- **D-C67c-1 at ℚ (affine chart).** -/
theorem redIdealK_eq_Z (hg : goodRedCK R C B mc Bi mci δ = true) (P : Risch.GC.K.Place C) :
    redIdealK R C B P = redIdealZ C B Y (redBasisK R B) P := by
  have hn : (redCurveK R C).n = C.n := redCurveK_n R C hg
  apply le_antisymm
  · rw [redIdealK, Ideal.span_le]
    rintro u ⟨c, hcI, hval, hu⟩
    have hcZq : ∀ j, Risch.GC.C5c.IntP R.p (c j) := fun j k => (Risch.GC.C5c.isInt_iff_Zq hR _).1 (hcI j k)
    have hIc : ∀ j, IntP hR (c j) := fun j k => (isInt_iff_ZS hR _).1 (hcI j k)
    obtain ⟨M, hM, cZ, hcZ⟩ := Risch.GC.C5c.exists_int_scale R.p c hcZq
    have hM0 : M ≠ 0 := fun h => hM (by rw [h, Nat.cast_zero])
    have hQ : latQ C B cZ = (M : FF C) * latQK C B c := by
      rw [show latQ C B cZ = LamF C B (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (cZ j)) from rfl]
      simp only [hcZ]
      rw [LamF_smul, natCast_C_eq, map_natCast]; rfl
    have hK : latKZ C Y (redBasisK R B) cZ =
        algebraMap (Kbar R.p)[X] (FF Y) (Polynomial.C (M : Kbar R.p)) * latKK R C B c := by
      rw [latKZ_eq R hR]
      simp only [hcZ]
      rw [show latKK R C B (fun j => Polynomial.C (M : ℚ) * c j) =
          LamK C Y (redBasisK R B) (fun j => Polynomial.C (M : ℚ) * c j) from rfl,
        LamK_C_mul hn _ (IntP_C_natCast hR M) c hIc, redK_C_natCast hR M]
      rfl
    have hMK : ((M : ℕ) : Kbar R.p) ≠ 0 := natCast_Kbar_ne hM
    set m : Risch.GC.K.OC Y := algebraMap (Kbar R.p)[X] (Risch.GC.K.OC Y) (Polynomial.C (M : Kbar R.p))
    have hmem : m * u ∈ redIdealZ C B Y (redBasisK R B) P := by
      refine Submodule.subset_span ⟨cZ, ?_, ?_⟩
      · rw [hQ, Risch.GC.K.Place.val_mul, place_val_natCast hM0, one_mul]; exact hval
      · rw [hK, ← hu]; rfl
    have hu' : u = algebraMap (Kbar R.p)[X] (Risch.GC.K.OC Y) (Polynomial.C (M : Kbar R.p)⁻¹) * (m * u) := by
      rw [← mul_assoc, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hMK, Polynomial.C_1, map_one, one_mul]
    rw [hu']; exact Ideal.mul_mem_left _ _ hmem
  · rw [redIdealZ, Ideal.span_le]
    rintro u ⟨c, hval, hu⟩
    refine Submodule.subset_span ⟨_, intK_intCast R hR c, hval, ?_⟩
    rw [hu, latKZ_eq R hR]

include hR in
/-- **D-C67c-1 at ℚ (chart at infinity).** -/
theorem redIdealInfK_eq_Z (hg : goodRedCK R C B mc Bi mci δ = true) (P : Risch.GC.K.Place C) :
    redIdealInfK R C Bi P = redIdealInfZ C Bi Y (redBasisK R Bi) P := by
  have hn : (redCurveK R C).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, redCurveK_n R C hg]
  apply le_antisymm
  · rw [redIdealInfK, Ideal.span_le]
    rintro u ⟨c, hcI, hval, hu⟩
    have hcZq : ∀ j, Risch.GC.C5c.IntP R.p (c j) := fun j k => (Risch.GC.C5c.isInt_iff_Zq hR _).1 (hcI j k)
    have hIc : ∀ j, IntP hR (c j) := fun j k => (isInt_iff_ZS hR _).1 (hcI j k)
    obtain ⟨M, hM, cZ, hcZ⟩ := Risch.GC.C5c.exists_int_scale R.p c hcZq
    have hM0 : M ≠ 0 := fun h => hM (by rw [h, Nat.cast_zero])
    have hQ : latQi C Bi cZ = (M : FF C.atInf) * latQKi C Bi c := by
      rw [show latQi C Bi cZ = LamF C.atInf Bi (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (cZ j)) from rfl]
      simp only [hcZ]
      rw [LamF_smul, natCast_C_eq, map_natCast]; rfl
    have hK : latKZi C Y (redBasisK R Bi) cZ =
        algebraMap (Kbar R.p)[X] (FF (Y).atInf) (Polynomial.C (M : Kbar R.p)) * latKKi R C Bi c := by
      rw [latKZi_eq R hR]
      simp only [hcZ]
      rw [show latKKi R C Bi (fun j => Polynomial.C (M : ℚ) * c j) =
          LamK C.atInf (Y).atInf (redBasisK R Bi) (fun j => Polynomial.C (M : ℚ) * c j) from rfl,
        LamK_C_mul hn _ (IntP_C_natCast hR M) c hIc, redK_C_natCast hR M]
      rfl
    have hMK : ((M : ℕ) : Kbar R.p) ≠ 0 := natCast_Kbar_ne hM
    set m : Risch.GC.K.OC (Y).atInf := algebraMap (Kbar R.p)[X] (Risch.GC.K.OC (Y).atInf) (Polynomial.C (M : Kbar R.p))
    have hmem : m * u ∈ redIdealInfZ C Bi Y (redBasisK R Bi) P := by
      refine Submodule.subset_span ⟨cZ, ?_, ?_⟩
      · rw [hQ, map_mul, map_natCast, Risch.GC.K.Place.val_mul, place_val_natCast hM0, one_mul]; exact hval
      · rw [hK, ← hu]; rfl
    have hu' : u = algebraMap (Kbar R.p)[X] (Risch.GC.K.OC (Y).atInf) (Polynomial.C (M : Kbar R.p)⁻¹) * (m * u) := by
      rw [← mul_assoc, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hMK, Polynomial.C_1, map_one, one_mul]
    rw [hu']; exact Ideal.mul_mem_left _ _ hmem
  · rw [redIdealInfZ, Ideal.span_le]
    rintro u ⟨c, hval, hu⟩
    refine Submodule.subset_span ⟨_, intK_intCast R hR c, hval, ?_⟩
    rw [hu, latKZi_eq R hR]

include hR in
theorem redDivK_eq_Z (hg : goodRedCK R C B mc Bi mci δ = true) (E : Risch.GC.K.Divisor C) :
    redDivK R C B Bi E = redDivZ C B Bi Y (redBasisK R B) (redBasisK R Bi) E := by
  have hP : ∀ P, redPlaceK R C B Bi P = redPlaceZ C B Bi Y (redBasisK R B) (redBasisK R Bi) P := fun P => by
    rcases P with v | w
    · simp only [redPlaceK, redPlaceZ, redIdealK_eq_Z R hR hg, redIdealInfK_eq_Z R hR hg]
    · simp only [redPlaceK, redPlaceZ, redIdealInfK_eq_Z R hR hg]
  unfold redDivK redDivZ
  simp only [hP]

include hR in
lemma redCK_ofRealizes (C : Curve ℚ) : redCK R C = Risch.GC.C5.redC R.p C := by
  have hf : redRatK R = Risch.GC.C5.redRat R.p := funext (Risch.GC.C5b.OverK.redRatK_ofRealizes R hR)
  have hP : redPK R = Risch.GC.C5.redP R.p := by funext a; simp only [redPK, Risch.GC.C5.redP, hf]
  have hL : redLK R = Risch.GC.C5.redL R.p := by funext l; simp only [redLK, Risch.GC.C5.redL, hP]
  simp only [redCK, Risch.GC.C5.redC, hL]

include hR in
lemma redBK_ofRealizes (B : OrderBasis ℚ) : redBK R B = Risch.GC.C5.redB R.p B := by
  have hf : redRatK R = Risch.GC.C5.redRat R.p := funext (Risch.GC.C5b.OverK.redRatK_ofRealizes R hR)
  have hP : redPK R = Risch.GC.C5.redP R.p := by funext a; simp only [redPK, Risch.GC.C5.redP, hf]
  have hL : redLK R = Risch.GC.C5.redL R.p := by funext l; simp only [redLK, Risch.GC.C5.redL, hP]
  have hM : redMK R = Risch.GC.C5.redM R.p := by funext m; simp only [redMK, Risch.GC.C5.redM, hL]
  simp only [redBK, Risch.GC.C5.redB, hL, hM]

include hR in
lemma redCurveK_ofRealizes (C : Curve ℚ) : redCurveK R C = redCurve R.p C := by
  unfold redCurveK redCurve; rw [redCK_ofRealizes R hR]
  generalize Risch.GC.C5.redC R.p C = o
  cases o <;> rfl

include hR in
lemma redBasisK_ofRealizes (B : OrderBasis ℚ) : redBasisK R B = redBasis R.p B := by
  unfold redBasisK redBasis; rw [redBK_ofRealizes R hR]
  generalize Risch.GC.C5.redB R.p B = o
  cases o <;> rfl

end OfQ

end Risch.GC.C5c.OverK

namespace Risch.GC.C5c

open Risch CompPoly Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.C5c IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **C6b-P3 (`torsion_iff_red_C_ofK`).** `torsion_iff_red_C`'s text, from `torsion_iff_red_C_K` at `K = ℚ`. -/
theorem torsion_iff_red_C_ofK (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : goodRedC R.p C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurve R.p C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurve R.p C),
      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  have hgood' : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true :=
    (Risch.GC.C5b.OverK.goodRedCK_ofRealizes R hR C B mc Bi mci δ).trans hgood
  have hvA' : Risch.GC.C5b.OverK.IsPlaceAK C B vA xA a := by
    obtain ⟨h1, h2⟩ := hvA
    refine ⟨h1, fun i z hz => h2 i z ?_⟩
    rw [hz, eq_ratCast (algebraMap ℚ (FF C))]
    congr 1
    apply eq_ratCast
  haveI : Fact (Irreducible (OverK.redCurveK R C).toPolyK) := ⟨OverK.fact_redCurveK R C hgood'⟩
  haveI := OverK.sep_redCurveK R C hgood'
  have hredK : ∃ φ : FF (OverK.redCurveK R C),
      Risch.GC.K.PrincipalRel (OverK.redCurveK R C) (N • OverK.redDivK R C B Bi D) 0 φ := by
    rw [OverK.redDivK_eq_Z R hR hgood' D]
    rw [OverK.redDiv_eq_Z] at hred
    exact OverK.hred_transport C B Bi (OverK.redCurveK_ofRealizes R hR C) (OverK.redBasisK_ofRealizes R hR B)
      (OverK.redBasisK_ofRealizes R hR Bi) D N hred
  exact OverK.torsion_iff_red_C_K C hn hl hA R σ hR hp2 hgood' xA a hPA hxA ha hD vA hvA' ε hε θ θO hθO η hsep Lg hLg
    D hdeg N hN hredK

example : type_of% @torsion_iff_red_C_ofK = type_of% @torsion_iff_red_C := rfl

end Risch.GC.C5c
