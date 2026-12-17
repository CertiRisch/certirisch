import Risch.GC.C5c.RedA
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS10

/-!
# ADR 0065 C5c-4, L7's steps (§19.26): `red_mem_wA hR` and `redDiv_rel hR`

* `redIdeal_mem_of_vec hR`: a `p`-integral lattice element vanishing at a finite place gives an element of `redIdealK`
  (a unit constant times its reduction);
* `red_mem_wA hR`: with `redPlaceK A = Ā`, `c − γ ∈ A` reduces to `c̄ − γ̄ ∈ Ā`;
* `redDiv_rel hR`: `Ē ∼ d·Ā`, from L3, the hypothesis `N·D̄ ∼ 0` and S10.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C

/-- A `p`-integral lattice element vanishing at a finite place gives an element of `redIdealK`. -/
lemma redIdeal_mem_of_vec (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) {u : Fin C.n → K[X]} (hu : ∀ i, IntP hR (u i))
    (hvan : v.valuation (FF C) (LamF C B u) < 1) :
    ∃ y ∈ redIdealK R C B (.inl v), ∃ c : Kbar R.p, c ≠ 0 ∧
      (y : FF Cb) = algebraMap (Kbar R.p)[X] (FF Cb) (Polynomial.C c) * LamK C Cb (redBasisK R B) u := by
  classical
  have hn := redCurveK_n R C hg
  have hfI := (fun (mc' mci' : MaxCert (Kbar R.p)) (hA' : AC.checkAccept Cb (redBasisK R B) mc' (redBasisK R Bi) mci' δ = true) =>
    KR.checkMaxAt_basis (by
      have := accept_checkMax hA'; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1))
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  obtain ⟨y, hy⟩ : ∃ y : Risch.GC.K.OC Cb, (y : FF Cb) = latKK R C B u :=
    ⟨⟨latKK R C B u, LamK_isIntegral (hfI mc' mci' hA') hn u⟩, rfl⟩
  refine ⟨y, Submodule.subset_span ⟨u, fun i k => (isInt_iff_ZS hR _).2 (hu i k), hvan, hy⟩, 1, one_ne_zero, ?_⟩
  rw [hy, Polynomial.C_1, map_one, one_mul]; rfl

/-- With `redPlaceK A = Ā`, `redIdealK A ⊆ Ā`. -/
lemma redIdeal_le_of_single (v : HeightOneSpectrum (Risch.GC.K.OC C)) (w : HeightOneSpectrum (Risch.GC.K.OC Cb))
    (hw : redPlaceK R C B Bi (.inl v) = Finsupp.single (.inl w) 1) : redIdealK R C B (.inl v) ≤ w.asIdeal := by
  classical
  have hcount : 0 < Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdealK R C B (.inl v))) := by
    have := congrArg (fun E => E (.inl w)) hw
    simp only [Finsupp.single_eq_same] at this
    rw [redPlace_inl_inl] at this; omega
  exact Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.count_pos.1 hcount))

lemma redK_neg {r : K[X]} (hr : IntP hR r) : redK R (-r) = -redK R r := by
  have h := redK_add hr hr.neg
  rw [add_neg_cancel, redK_zero hR] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- **L7-a (`red_mem_wA hR`).** -/
theorem red_mem_wA (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (wA : HeightOneSpectrum (Risch.GC.K.OC Cb))
    (hwA : redPlaceK R C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    {u : Fin C.n → K[X]} (hu : ∀ i, IntP hR (u i)) (γ : K) (hγ : γ ∈ ZS hR)
    (hvA : ∀ z : Risch.GC.K.OC C, (z : FF C) = LamF C B u - algebraMap K[X] (FF C) (Polynomial.C γ) → z ∈ vA.asIdeal) :
    ∀ z : Risch.GC.K.OC Cb, (z : FF Cb) = LamK C Cb (redBasisK R B) u -
      algebraMap (Kbar R.p)[X] (FF Cb) (redK R (Polynomial.C γ)) → z ∈ wA.asIdeal := by
  classical
  intro z hz
  have hn := redCurveK_n R C hg
  set g : K[X] := -Polynomial.C γ
  have hgI : IntP hR g := (IntP_C hR hγ).neg
  set e : Fin C.n → K[X] := fun i => if (i : ℕ) = 0 then g else 0
  have heI : ∀ i, IntP hR (e i) := fun i => by
    simp only [e]; split_ifs
    · exact hgI
    · exact IntP_zero
  obtain ⟨heF, heK⟩ := LamF_LamK_poly hR hA hg g
  set u' : Fin C.n → K[X] := fun i => u i + e i
  have hu' : ∀ i, IntP hR (u' i) := fun i => (hu i).add (heI i)
  have hF : LamF C B u' = LamF C B u - algebraMap K[X] (FF C) (Polynomial.C γ) := by
    have : LamF C B u' = LamF C B u + LamF C B e := by
      simp only [LamF, u', map_add, add_mul, Finset.sum_add_distrib]
    rw [this, heF, map_neg, sub_eq_add_neg]
  have hK : LamK C Cb (redBasisK R B) u' = LamK C Cb (redBasisK R B) u -
      algebraMap (Kbar R.p)[X] (FF Cb) (redK R (Polynomial.C γ)) := by
    have : LamK C Cb (redBasisK R B) u' = LamK C Cb (redBasisK R B) u + LamK C Cb (redBasisK R B) e := by
      rw [LamK_eq hn, LamK_eq hn, LamK_eq hn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u']
      rw [redK_add (hu i) (heI i), map_add, add_mul]
    rw [this, heK, redK_neg hR (IntP_C hR hγ), map_neg, sub_eq_add_neg]
  -- `LamF u'` vanishes at `A`
  obtain ⟨z0, hz0⟩ : ∃ z0 : Risch.GC.K.OC C, (z0 : FF C) = LamF C B u' :=
    ⟨⟨LamF C B u', LamF_isIntegral hA u'⟩, rfl⟩
  have hz0A : z0 ∈ vA.asIdeal := hvA z0 (by rw [hz0, hF])
  have hvan : vA.valuation (FF C) (LamF C B u') < 1 := by
    rw [← hz0]
    exact (val_le_exp_neg_one vA hz0A).trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  obtain ⟨y, hy, c, hc, hyr⟩ := redIdeal_mem_of_vec hR hA hg vA hu' hvan
  have hyw : y ∈ wA.asIdeal := redIdeal_le_of_single vA wA hwA hy
  have hyz : y = algebraMap (Kbar R.p)[X] (Risch.GC.K.OC Cb) (Polynomial.C c) * z := by
    apply Subtype.ext
    rw [hyr, hK, ← hz, Subalgebra.coe_mul, IsScalarTower.algebraMap_apply (Kbar R.p)[X] (Risch.GC.K.OC Cb) (FF Cb)]
    rfl
  rw [hyz] at hyw
  refine (wA.isPrime.mem_or_mem hyw).resolve_left fun hCw => wA.isPrime.ne_top ?_
  exact Ideal.eq_top_of_isUnit_mem _ hCw (IsUnit.map _ (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hc)))

lemma rel_sub_zero' {D : Curve K} [Fact (Irreducible D.toPolyK)] {X Y : Risch.GC.K.Divisor D} {a : FF D}
    (h : Risch.GC.K.PrincipalRel D X Y a) : Risch.GC.K.PrincipalRel D (X - Y) 0 a :=
  ⟨h.1, fun v => by rw [h.2 v]; congr 1; simp⟩

include hR in
/-- **L7-b (`redDiv_rel hR`).** `Ē ∼ d·Ā`. -/
theorem redDiv_rel (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (wA : HeightOneSpectrum (Risch.GC.K.OC Cb))
    (hwA : redPlaceK R C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    (D E : Risch.GC.K.Divisor C) (d N : ℕ) (a : FF C)
    (hprin : Risch.GC.K.PrincipalRel C (N • D) (E - (d : ℤ) • Finsupp.single (.inl vA) 1) a)
    (hred : ∃ φ : FF Cb, Risch.GC.K.PrincipalRel Cb (N • redDivK R C B Bi D) 0 φ) :
    ∃ φ : FF Cb, Risch.GC.K.PrincipalRel Cb (redDivK R C B Bi E) ((d : ℤ) • Finsupp.single (.inl wA) 1) φ := by
  obtain ⟨φ1, h1⟩ := redDiv_principal hR hA hg (rel_sub_zero' hprin)
  obtain ⟨φ2, h2⟩ := hred
  refine ⟨φ2 * φ1⁻¹, mul_ne_zero h2.1 (inv_ne_zero h1.1), fun P => ?_⟩
  rw [Risch.GC.K.Place.val_mul, val_inv, h1.2 P, h2.2 P, ← WithZero.exp_neg, ← WithZero.exp_add]
  congr 1
  rw [redDiv_sub, redDiv_sub, redDiv_nsmul, redDiv_zsmul, redDiv_single, hwA]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

end Risch.GC.C5c.OverK
