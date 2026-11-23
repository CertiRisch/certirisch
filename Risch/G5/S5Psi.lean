import Risch.G5.Gauss

/-!
# ADR 0038 P4, part 20: `ψ` at the sister places and at infinity

For `ψ = (x − x_A)^{Nd}·φ` with `div φ = N·(E − d·A)`:
* `phi_val_le_one`: `ord_v φ ≥ 0` at every finite `v ≠ v_A`;
* `psi_val_sister`: `ord_v ψ ≥ Nd` at every finite `v ≠ v_A` over `x_A`;
* `psi_val_inf`: `v_w(ψ) = v_w(x)^{Nd}` at every infinite place (`E` is zero at infinity);
* `exists_infPlace`: an infinite place exists.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

omit [Fact (Irreducible inp.C.toPolyK)] in
/-- The base place in `getElem` form. -/
lemma baseW_eq (c : KCert5) (hA1 : c.A.1 < (extS (repS inp.s c.rep) c.ext).fins.length)
    (hA2 : c.A.2 < (extS (repS inp.s c.rep) c.ext).fins[c.A.1].places.length) :
    baseW inp c = (extS (repS inp.s c.rep) c.ext).fins[c.A.1].places[c.A.2] := by
  rw [baseW, List.getD_eq_getElem _ _ hA1, List.getD_eq_getElem _ _ hA2]

omit [Fact (Irreducible inp.C.toPolyK)] in
lemma baseOK_bounds {p : ℕ} {c : KCert5} (hA : baseOK p (extS (repS inp.s c.rep) c.ext) c.A = true) :
    ∃ (hA1 : c.A.1 < (extS (repS inp.s c.rep) c.ext).fins.length)
      (hA2 : c.A.2 < (extS (repS inp.s c.rep) c.ext).fins[c.A.1].places.length),
      ((extS (repS inp.s c.rep) c.ext).fins[c.A.1].places[c.A.2]).μ.natDegree = 1 ∧
      ((extS (repS inp.s c.rep) c.ext).fins[c.A.1].places[c.A.2]).e = 1 ∧
      pInt p (ratPt (baseW inp c)).1 = true ∧ pUnit p (ratPt (baseW inp c)).2 = true := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
  obtain ⟨⟨hA1, hA2⟩, ⟨⟨hμ1, he1⟩, hpi⟩, hpu⟩ := hA
  rw [List.getD_eq_getElem _ _ hA1] at hA2 hμ1 he1
  rw [List.getD_eq_getElem _ _ hA2] at hμ1 he1
  exact ⟨hA1, hA2, hμ1, he1, hpi, hpu⟩

/-- **`ord_v φ ≥ 0` away from `A`.** -/
theorem phi_val_le_one_of (c : KCert5)
    (hsupp : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hE0 : ∀ l ∈ c.E.fin, ∀ x ∈ l, 0 ≤ x) (hEi : ∀ x ∈ c.E.inf, 0 ≤ x)
    (hA1 : c.A.1 < (extS (repS inp.s c.rep) c.ext).fins.length)
    (hA2 : c.A.2 < (extS (repS inp.s c.rep) c.ext).fins[c.A.1].places.length)
    (vA : HeightOneSpectrum (OC inp.C))
    (hvA : PlaceIs inp.C (extS (repS inp.s c.rep) c.ext).fins[c.A.1].places[c.A.2] vA.asIdeal)
    (N : ℕ) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) (v : HeightOneSpectrum (OC inp.C)) (hv : v ≠ vA) :
    Place.val inp.C (.inl v) φ ≤ 1 := by
  classical
  rw [hφ.2 (.inl v), Finsupp.coe_zero, Pi.zero_apply, zero_sub, hY]
  simp only []
  rw [wdivFun_xMults_of inp.C hsupp hE c.A hA1 hA2 (degE (extS (repS inp.s c.rep) c.ext) c.E) vA hvA,
    Finsupp.single_eq_of_ne (fun h => hv (Sum.inl_injective h)), mul_zero, sub_zero, ← WithZero.exp_zero,
    WithZero.exp_le_exp]
  have := wdivFun_nonneg inp.C (s := extS (repS inp.s c.rep) c.ext) hE0 hEi (.inl v : Place inp.C)
  nlinarith

theorem phi_val_le_one (c : KCert5)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hE0 : ∀ l ∈ c.E.fin, ∀ x ∈ l, 0 ≤ x) (hEi : ∀ x ∈ c.E.inf, 0 ≤ x)
    (hA1 : c.A.1 < (extS (repS inp.s c.rep) c.ext).fins.length)
    (hA2 : c.A.2 < (extS (repS inp.s c.rep) c.ext).fins[c.A.1].places.length)
    (vA : HeightOneSpectrum (OC inp.C))
    (hvA : PlaceIs inp.C (extS (repS inp.s c.rep) c.ext).fins[c.A.1].places[c.A.2] vA.asIdeal)
    (N : ℕ) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) (v : HeightOneSpectrum (OC inp.C)) (hv : v ≠ vA) :
    Place.val inp.C (.inl v) φ ≤ 1 := by
  classical
  exact phi_val_le_one_of (hsupp := checkSupp_facts _ hsupp) (c := c) (hE := hE) (hE0 := hE0) (hEi := hEi) (hA1 := hA1) (hA2 := hA2) (vA := vA) (hvA := hvA) (N := N) (Y := Y) (φ := φ) (hY := hY) (hφ := hφ) (v := v) (hv := hv)

/-- **`ord_v ψ ≥ Nd` at the sister places.** -/
theorem psi_val_sister (xA : ℚ) (K : ℕ) (φ : FF inp.C) (v : HeightOneSpectrum (OC inp.C))
    (hφ : Place.val inp.C (.inl v) φ ≤ 1)
    (hx : algebraMap ℚ[X] (OC inp.C) (X - Polynomial.C xA) ∈ v.asIdeal) :
    Place.val inp.C (.inl v)
      ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C xA)) ^ K * φ) ≤
      WithZero.exp (-(K : ℤ)) := by
  change v.valuation (FF inp.C) _ ≤ _
  change v.valuation (FF inp.C) φ ≤ 1 at hφ
  rw [map_mul, map_pow, xF_sub_eq]
  have ht := le_exp_neg_one ((v.valuation_lt_one_iff_mem (K := FF inp.C) _).2 hx)
  calc v.valuation (FF inp.C) _ ^ K * v.valuation (FF inp.C) φ
      ≤ WithZero.exp (-1) ^ K * 1 := mul_le_mul' (pow_le_pow_left₀ zero_le ht K) hφ
    _ = WithZero.exp (-(K : ℤ)) := by
      rw [mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]

/-- **`v_w(ψ) = v_w(x)^{Nd}` at infinity.** -/
theorem psi_val_inf_of (c : KCert5)
    (hsupp : SuppFacts inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext))
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true) (hEinf : ∀ x ∈ c.E.inf, x = 0)
    (N : ℕ) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) (xA : ℚ) (K : ℕ) (w : InfPlace inp.C) :
    Place.val inp.C (.inr w)
      ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C xA)) ^ K * φ) =
      Place.val inp.C (.inr w) (xF inp.C) ^ K := by
  have hφw : Place.val inp.C (.inr w) φ = 1 := by
    rw [hφ.2 (.inr w), Finsupp.coe_zero, Pi.zero_apply, zero_sub, hY]
    simp only []
    obtain ⟨i, hi, hPl⟩ := inf_listed_of inp.C hsupp w
    rw [wdivFun_inr_of inp.C hsupp (checkMults_xMults hE _ _) i hi w hPl]
    have : (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)).inf = c.E.inf := rfl
    rw [this]
    have h0 : c.E.inf.getD i 0 = 0 := by
      by_cases hl : i < c.E.inf.length
      · rw [List.getD_eq_getElem _ _ hl]; exact hEinf _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]
    rw [h0, mul_zero, neg_zero, WithZero.exp_zero]
  rw [← vInf_apply, ← vInf_apply] at *
  rw [map_mul, map_pow, hφw, mul_one, xF_sub_eq',
    vInf_poly inp.C w _ (X_sub_C_ne_zero xA), natDegree_X_sub_C, pow_one]

theorem psi_val_inf (c : KCert5)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true) (hEinf : ∀ x ∈ c.E.inf, x = 0)
    (N : ℕ) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) (xA : ℚ) (K : ℕ) (w : InfPlace inp.C) :
    Place.val inp.C (.inr w)
      ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C xA)) ^ K * φ) =
      Place.val inp.C (.inr w) (xF inp.C) ^ K := by
  classical
  exact psi_val_inf_of (hsupp := checkSupp_facts _ hsupp) (c := c) (hE := hE) (hEinf := hEinf) (N := N) (Y := Y) (φ := φ) (hY := hY) (hφ := hφ) (xA := xA) (K := K) (w := w)

/-- **An infinite place exists.** -/
lemma exists_infPlace_of {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {s : WSupp} (hsupp : SuppFacts C B mc Bi mci s)
    (hn : 1 ≤ C.n) : Nonempty (InfPlace C) := by
  have hBi_basis := hsupp.inf
  have hfi := hsupp.fibInf
  have hπ := hsupp.piInf
  have hsum := (checkFibre_spec hfi).2.1
  have hne : 0 < s.inf.places.length := by
    rcases Nat.eq_zero_or_pos s.inf.places.length with h | h
    · rw [List.length_eq_zero_iff.1 h] at hsum
      simp only [List.map_nil, List.sum_nil] at hsum
      have : C.atInf.n = C.n := rfl
      omega
    · exact h
  obtain ⟨v, -, -, -, -, -, hmem⟩ := fibre_place Bi mci (hBi_basis) s.inf hfi ⟨0, hne⟩
  rw [hπ, pX, CPolynomial.X_toPoly] at hmem
  exact ⟨⟨v, hmem⟩⟩

lemma exists_infPlace {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {s : WSupp} (hsupp : checkSupp C B mc Bi mci s = true)
    (hn : 1 ≤ C.n) : Nonempty (InfPlace C) := by
  classical
  apply exists_infPlace_of (hsupp := checkSupp_facts C hsupp) <;> assumption

end Risch.G5
