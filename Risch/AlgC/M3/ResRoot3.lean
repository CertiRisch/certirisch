import Risch.AlgC.M3.RInfSpec3
import Risch.AlgC.M2.RB.ResRoot

/-!
# ADR 0060 stage S3: M3-S5 `res_root3` (M2-S21′ on K1)

At a finite place: milestone 2's argument (`up_decomp_of`, `DPlace.res_fin_of`, `cval_resPoly_pt_of`,
generalized in place from `superM1` to their inputs). At a place over `∞`: M3-S4 (`rInf_spec`).
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5

local notation "tp" => CPolynomial.toPoly
local notation "mC" => Polynomial.map (algebraMap ℚ _)

/-- On K1, `T` is squarefree. -/
lemma squarefree_of_kumSqf {C : Curve} (h : kumSqf C = true) :
    ∃ f, superF C = some f ∧ Squarefree (tp f) := by
  unfold kumSqf at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true] at h
    refine ⟨T, rfl, ?_⟩
    have hb := CPolynomial.normXgcd_bezout T (CPolynomial.derivative T) 0
    simp only [CPolynomial.Bezout] at hb
    have hsq := h.1
    unfold sqfreeQ at hsq
    rw [beq_iff_eq] at hsq
    refine squarefree_of_bezout T ⟨(CPolynomial.normXgcd T (CPolynomial.derivative T)).2.1,
      (CPolynomial.normXgcd T (CPolynomial.derivative T)).2.2⟩ ?_
    exact (hb.symm.trans hsq :)

/-- **M3-S5 (M2-S21′ on K1).** Every residue of the `y^{≥1}` part, at every `DPlace`, is `e·z` with
`z = 0`, a root of `R(Z)` (finite places) or a root of `R∞(Z)` (places at infinity). -/
theorem res_root3 {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ∃ (e : ℕ) (z : Ck), 1 ≤ e ∧ p.res (R.gVal - g0Val R) = (e : Ck) * z ∧
      (z = 0 ∨ cval z (resPoly (upper (red inp))) = 0 ∨ cval z (rInf (upper (red inp))) = 0) := by
  classical
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  swap
  · -- a place over `∞`: M3-S4
    have hord : (p.φ R.x).order < 0 := by
      have hx0 : p.φ R.x ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hx; exact WithTop.top_ne_coe hx
      have := (HahnSeries.order_eq_orderTop_of_ne_zero hx0).trans hx
      have : (p.φ R.x).order = -e := by exact_mod_cast this
      omega
    obtain ⟨e', z, he', hres, hroot⟩ := rInf_spec hk hd hlen R p hord
    exact ⟨e', z, he', hres, Or.inr (Or.inr hroot)⟩
  -- a finite place: milestone 2's argument
  set J := red inp with hJ
  have hkJ : kumSqf J.C = true := hk
  have hdJ : J.den ≠ 0 := hd
  have hlenJ : J.num.length ≤ J.C.n := length_red inp
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  have hTJ : superF J.C = some T := hT
  -- the residue of `inp` is that of `red inp`
  have hg0 : g0Val R.toRed = g0Val R := by
    show R.vx ((yreduce inp.C.n inp.C.low inp.num).getD 0 0) / R.vx inp.den =
      R.vx (inp.num.getD 0 0) / R.vx inp.den
    congr 2
    have h0 : inp.num.length - inp.C.n = 0 := by omega
    simp only [yreduce, h0, List.range_zero, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  have hval : R.gVal - g0Val R = R.toRed.gVal - g0Val R.toRed := by
    rw [gVal_red_of hT R (R.deg3 hk), hg0]
  rw [hval]
  set R' := R.toRed
  have hdeg' : Module.finrank (IntermediateField.adjoin Ck {R'.x}) L = J.C.n := R.deg3 hk
  have hh := checkHerm_hermOf_of hTJ hsq (by omega) (gOf J) hdJ
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDrs : (Polynomial.map (algebraMap ℚ Ck) (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  obtain ⟨hup, -⟩ := up_decomp_of hTJ hsq (by omega) hdJ hlenJ R' hdeg'
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add]
  obtain ⟨-, hYn⟩ := DPlace.y_reg_of R' hdeg' p hTJ hx
  rw [DPlace.res_fin_of R' hdeg' p hTJ hx he hse _ _ hDrs]
  lift e to ℕ using (by omega)
  split_ifs with hroot
  · refine ⟨e, gAt (algebraMap ℚ Ck) J.C.n (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
      ((p.φ R'.x).coeff 0) ((p.φ R'.y).coeff 0) / (mC (tp (hermOf J.C (gOf J)).r.d)).derivative.eval
      ((p.φ R'.x).coeff 0), by exact_mod_cast he, by rw [Int.cast_natCast, mul_div_assoc]; rfl, Or.inr (Or.inl ?_)⟩
    have hmem : (p.φ R'.y).coeff 0 ∈ ((X ^ J.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval
        ((p.φ R'.x).coeff 0)) : Ck[X]).roots) := by
      rw [mem_roots (X_pow_sub_C_ne_zero (show 0 < J.C.n from by have : J.C.n = inp.C.n := rfl; omega) _)]
      simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
      exact sub_eq_zero.2 hYn
    exact cval_resPoly_pt_of hTJ hsq (by omega) hdJ ((mem_roots hDrs.ne_zero).2 hroot) hmem
  · exact ⟨1, 0, le_rfl, by simp, Or.inl rfl⟩

end Risch.AlgC.M3
