import Risch.GC.C5c.RedS10

/-!
# ADR 0065 C5c-4, L7's steps (§19.26): `red_mem_wA` and `redDiv_rel`

* `redIdeal_mem_of_vec`: a `p`-integral lattice element vanishing at a finite place gives an element of `redIdeal`
  (a unit constant times its reduction);
* `red_mem_wA`: with `redPlace A = Ā`, `c − γ ∈ A` reduces to `c̄ − γ̄ ∈ Ā`;
* `redDiv_rel`: `Ē ∼ d·Ā`, from L3, the hypothesis `N·D̄ ∼ 0` and S10.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

/-- A `p`-integral lattice element vanishing at a finite place gives an element of `redIdeal`. -/
lemma redIdeal_mem_of_vec (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C)) {u : Fin C.n → ℚ[X]} (hu : ∀ i, IntP q (u i))
    (hvan : v.valuation (FF C) (LamF C B u) < 1) :
    ∃ y ∈ redIdeal q C B (.inl v), ∃ c : Kbar q, c ≠ 0 ∧
      (y : FF Cb) = algebraMap (Kbar q)[X] (FF Cb) (Polynomial.C c) * LamK C Cb (redBasis q B) u := by
  classical
  have hn := redCurve_n q C hg
  obtain ⟨M, hM, c, hc⟩ := exists_int_scale q u hu
  have hM0 : M ≠ 0 := fun h => hM (by rw [h, Nat.cast_zero])
  have hQ : latQ C B c = (M : FF C) * LamF C B u := by
    rw [show latQ C B c = LamF C B (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) from rfl]
    simp only [hc]
    rw [LamF_smul, algebraMap_C_rat, Rat.cast_natCast]
  have hK : latK q C B c = algebraMap (Kbar q)[X] (FF Cb) (Polynomial.C (M : Kbar q)) * LamK C Cb (redBasis q B) u := by
    rw [latK_eq_LamK]
    simp only [hc]
    rw [LamK_C_mul hn _ (IntP_C_natCast q M) u hu, redK_C_natCast q M]
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hfI := KR.checkMaxAt_basis (by
    have := accept_checkMax hA'; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  obtain ⟨y, hy⟩ : ∃ y : K.OC Cb, (y : FF Cb) = latK q C B c :=
    ⟨⟨latK q C B c, by rw [hK]; exact isIntegral_algebraMap.mul (LamK_isIntegral hfI hn u)⟩, rfl⟩
  refine ⟨y, Submodule.subset_span ⟨c, ?_, hy⟩, M, natCast_Kbar_ne q hM, by rw [hy, hK]⟩
  rw [hQ, Place.val_mul, place_val_natCast hM0, one_mul]
  exact hvan

/-- With `redPlace A = Ā`, `redIdeal A ⊆ Ā`. -/
lemma redIdeal_le_of_single (v : HeightOneSpectrum (K.OC C)) (w : HeightOneSpectrum (K.OC Cb))
    (hw : redPlace q C B Bi (.inl v) = Finsupp.single (.inl w) 1) : redIdeal q C B (.inl v) ≤ w.asIdeal := by
  classical
  have hcount : 0 < Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (redIdeal q C B (.inl v))) := by
    have := congrArg (fun E => E (.inl w)) hw
    simp only [Finsupp.single_eq_same] at this
    rw [redPlace_inl_inl] at this; omega
  exact Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.count_pos.1 hcount))

lemma redK_neg {r : ℚ[X]} (hr : IntP q r) : redK q (-r) = -redK q r := by
  have h := redK_add hr hr.neg
  rw [add_neg_cancel, redK_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- **L7-a (`red_mem_wA`).** -/
theorem red_mem_wA (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (vA : HeightOneSpectrum (K.OC C)) (wA : HeightOneSpectrum (K.OC Cb))
    (hwA : redPlace q C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    {u : Fin C.n → ℚ[X]} (hu : ∀ i, IntP q (u i)) (γ : ℚ) (hγ : γ ∈ Zq q)
    (hvA : ∀ z : K.OC C, (z : FF C) = LamF C B u - algebraMap ℚ[X] (FF C) (Polynomial.C γ) → z ∈ vA.asIdeal) :
    ∀ z : K.OC Cb, (z : FF Cb) = LamK C Cb (redBasis q B) u -
      algebraMap (Kbar q)[X] (FF Cb) (redK q (Polynomial.C γ)) → z ∈ wA.asIdeal := by
  classical
  intro z hz
  have hn := redCurve_n q C hg
  set g : ℚ[X] := -Polynomial.C γ
  have hgI : IntP q g := (IntP_C q hγ).neg
  set e : Fin C.n → ℚ[X] := fun i => if (i : ℕ) = 0 then g else 0
  have heI : ∀ i, IntP q (e i) := fun i => by
    simp only [e]; split_ifs
    · exact hgI
    · exact IntP_zero
  obtain ⟨heF, heK⟩ := LamF_LamK_poly q hA hg g
  set u' : Fin C.n → ℚ[X] := fun i => u i + e i
  have hu' : ∀ i, IntP q (u' i) := fun i => (hu i).add (heI i)
  have hF : LamF C B u' = LamF C B u - algebraMap ℚ[X] (FF C) (Polynomial.C γ) := by
    have : LamF C B u' = LamF C B u + LamF C B e := by
      simp only [LamF, u', map_add, add_mul, Finset.sum_add_distrib]
    rw [this, heF, map_neg, sub_eq_add_neg]
  have hK : LamK C Cb (redBasis q B) u' = LamK C Cb (redBasis q B) u -
      algebraMap (Kbar q)[X] (FF Cb) (redK q (Polynomial.C γ)) := by
    have : LamK C Cb (redBasis q B) u' = LamK C Cb (redBasis q B) u + LamK C Cb (redBasis q B) e := by
      rw [LamK_eq hn, LamK_eq hn, LamK_eq hn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u']
      rw [redK_add (hu i) (heI i), map_add, add_mul]
    rw [this, heK, redK_neg q (IntP_C q hγ), map_neg, sub_eq_add_neg]
  -- `LamF u'` vanishes at `A`
  obtain ⟨z0, hz0⟩ : ∃ z0 : K.OC C, (z0 : FF C) = LamF C B u' :=
    ⟨⟨LamF C B u', LamF_isIntegral hA u'⟩, rfl⟩
  have hz0A : z0 ∈ vA.asIdeal := hvA z0 (by rw [hz0, hF])
  have hvan : vA.valuation (FF C) (LamF C B u') < 1 := by
    rw [← hz0]
    exact (val_le_exp_neg_one vA hz0A).trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  obtain ⟨y, hy, c, hc, hyr⟩ := redIdeal_mem_of_vec q hA hg vA hu' hvan
  have hyw : y ∈ wA.asIdeal := redIdeal_le_of_single q vA wA hwA hy
  have hyz : y = algebraMap (Kbar q)[X] (K.OC Cb) (Polynomial.C c) * z := by
    apply Subtype.ext
    rw [hyr, hK, ← hz, Subalgebra.coe_mul, IsScalarTower.algebraMap_apply (Kbar q)[X] (K.OC Cb) (FF Cb)]
    rfl
  rw [hyz] at hyw
  refine (wA.isPrime.mem_or_mem hyw).resolve_left fun hCw => wA.isPrime.ne_top ?_
  exact Ideal.eq_top_of_isUnit_mem _ hCw (IsUnit.map _ (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hc)))

lemma rel_sub_zero' {D : Curve ℚ} [Fact (Irreducible D.toPolyK)] {X Y : K.Divisor D} {a : FF D}
    (h : K.PrincipalRel D X Y a) : K.PrincipalRel D (X - Y) 0 a :=
  ⟨h.1, fun v => by rw [h.2 v]; congr 1; simp⟩

/-- **L7-b (`redDiv_rel`).** `Ē ∼ d·Ā`. -/
theorem redDiv_rel (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (vA : HeightOneSpectrum (K.OC C)) (wA : HeightOneSpectrum (K.OC Cb))
    (hwA : redPlace q C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    (D E : K.Divisor C) (d N : ℕ) (a : FF C)
    (hprin : K.PrincipalRel C (N • D) (E - (d : ℤ) • Finsupp.single (.inl vA) 1) a)
    (hred : ∃ φ : FF Cb, K.PrincipalRel Cb (N • redDiv q C B Bi D) 0 φ) :
    ∃ φ : FF Cb, K.PrincipalRel Cb (redDiv q C B Bi E) ((d : ℤ) • Finsupp.single (.inl wA) 1) φ := by
  obtain ⟨φ1, h1⟩ := redDiv_principal q hA hg (rel_sub_zero' hprin)
  obtain ⟨φ2, h2⟩ := hred
  refine ⟨φ2 * φ1⁻¹, mul_ne_zero h2.1 (inv_ne_zero h1.1), fun P => ?_⟩
  rw [K.Place.val_mul, val_inv, h1.2 P, h2.2 P, ← WithZero.exp_neg, ← WithZero.exp_add]
  congr 1
  rw [redDiv_sub, redDiv_sub, redDiv_nsmul, redDiv_zsmul, redDiv_single, hwA]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

end Risch.GC.C5c
