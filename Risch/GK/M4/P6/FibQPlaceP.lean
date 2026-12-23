import Risch.AlgC.M4.P6.FibQPlaceP
import Risch.GK.M4.P6.FibQAuxP

/-!
# ADR 0065 GK group 3 (over a field `K`): the places over `π = x − a` pass `checkPlaceK`

Ported from `Risch/AlgC/M4/P6/FibQPlaceP.lean` (ADR 0065 §28.49, route R), with a constant field `K` for `ℚ` and any
`F : FactorSystem K` for `factorQ`; same proofs (`F.spec` for `factorQ_spec`). Reused generic twins:
`checkPlaceK_placeP`, `bivCoordP`, `Risch.GC.K.ev*`. The ℚ file is unchanged. Its original description follows.

`checkPlace_placeQP`: for a factor `(g, e)` of `F(a, Y)` (`factorQ`), `placeQP`'s witness passes `checkPlaceK`, from
`checkPlaceK_placeP`: the residue point is `(a, −g₀)` over `μ = π` when `g` is linear, `(a, z)` over `μ = g` otherwise;
`e` is the exact multiplicity (`mult_of_factors`); `F_x ≠ 0` when `e ≥ 2` (`LocSmooth`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K
open Risch.AlgC.M4.P6 (checkPlaceK_placeP bivCoordP)
open Risch.AlgC (IrrCertSystem FactorSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

section Facts

variable (D : Curve K) [Fact (Irreducible D.toPolyK)]

lemma coeff_tp_fibAtQ_n (a : K) : (tp (fibAtQ D a)).coeff D.n = 1 := by
  rw [tp_fibAtQ, finsetSum_coeff, Finset.sum_eq_single D.n (fun b _ hb => by rw [coeff_C_mul_X_pow, if_neg (Ne.symm hb)])
    (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h), coeff_C_mul_X_pow, if_pos rfl,
    Risch.GC.K.coefA, if_pos rfl, CPolynomial.toPoly_one, eval_one]

lemma natDegree_tp_fibAtQ (a : K) : (tp (fibAtQ D a)).natDegree = D.n := by
  apply le_antisymm
  · rw [tp_fibAtQ]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hi; omega
  · exact le_natDegree_of_ne_zero (by rw [coeff_tp_fibAtQ_n]; exact one_ne_zero)

lemma fibAtQ_ne_zero (a : K) : fibAtQ D a ≠ 0 := fun h => by
  have := coeff_tp_fibAtQ_n D a; rw [h, CPolynomial.toPoly_zero, coeff_zero] at this; exact zero_ne_one this

/-- `F`'s factorization, in `K[X]`. -/
lemma tp_factorQ (F : FactorSystem K) (f : (Poly K)) (hf : f ≠ 0) :
    tp f = Polynomial.C f.leadingCoeff * ((F.factor f).map fun ge => tp ge.1 ^ ge.2).prod := by
  have h := (F.spec f hf).1
  conv_lhs => rw [← h]
  rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
  congr 1
  have : ∀ l : List ((Poly K) × ℕ), tp (l.map fun qe => qe.1 ^ qe.2).prod = (l.map fun ge => tp ge.1 ^ ge.2).prod :=
    fun l => by
      induction l with
      | nil => simp [CPolynomial.toPoly_one]
      | cons x l ih => rw [List.map_cons, List.prod_cons, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, ih]; rfl
  exact this _

lemma lc_ne_zero (f : (Poly K)) (hf : f ≠ 0) : f.leadingCoeff ≠ 0 := by
  rw [CPolynomial.leadingCoeff_toPoly]
  exact leadingCoeff_ne_zero.2 (fun h => hf (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])))

end Facts

/-- `ev` of a constant. -/
lemma ev_pCQ (μ : (Poly K)) (q : K) : Risch.GC.K.ev μ (pCK q) = algebraMap K (Risch.GC.K.Kμ μ) q := Risch.GC.K.ev_pC μ q

/-- At `μ = π = x − a`, `x ↦ a`. -/
lemma ev_pX_lin {π : (Poly K)} (hπ : tp π = X - Polynomial.C (-π.coeff 0)) :
    Risch.GC.K.ev π pXK = algebraMap K (Risch.GC.K.Kμ π) (-π.coeff 0) := by
  have h : Risch.GC.K.ev π (pXK - pCK (-π.coeff 0)) = 0 := by
    rw [Risch.GC.K.ev_apply, AdjoinRoot.mk_eq_zero, CPolynomial.toPoly_sub,
      show tp (pXK : (Poly K)) = X from CPolynomial.X_toPoly, show tp (pCK (-π.coeff 0)) = Polynomial.C (-π.coeff 0) from
        CPolynomial.C_toPoly _, ← hπ]
  rw [map_sub, sub_eq_zero, ev_pCQ] at h
  exact h

/-- `g(z) = 0` at the root of `μ = g`. -/
lemma eval_root_self (g : (Poly K)) [Fact (Irreducible (tp g))] :
    ((tp g).map (algebraMap K (Risch.GC.K.Kμ g))).eval (Risch.GC.K.ev g pXK) = 0 := by
  rw [Risch.GC.K.ev_apply, show tp (pXK : (Poly K)) = X from CPolynomial.X_toPoly, AdjoinRoot.mk_X, eval_map]
  exact AdjoinRoot.eval₂_root _

/-- The uniformizer `g(x, y)` with constant coefficients: `G(a₀, ·) = g` when `deg g < n`. -/
lemma bivCoordP_coordsQ {E : Type} [Field E] [Algebra K E] (n : ℕ) (g : (Poly K)) (hg : g.natDegree < n) (a₀ : E) :
    ((bivCoordP n (Risch.GK.M1.coordsQ n g)).map (mapRingHom (algebraMap K E))).map (evalRingHom a₀) =
      (tp g).map (algebraMap K E) := by
  ext k
  rw [coeff_map, coeff_map, bivCoordP, finsetSum_coeff, coeff_map]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single k (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 hk) h), coeff_monomial, if_pos rfl, Risch.GK.M1.coordsQ,
      Risch.GC.K.lget_map_range _ hk, show tp (pCK (g.coeff k)) = Polynomial.C (g.coeff k) from CPolynomial.C_toPoly _]
    simp only [Polynomial.map_C, coe_mapRingHom, coe_evalRingHom, eval_C, Polynomial.eval_map]
    rw [← CPolynomial.coeff_toPoly]
  · rw [Finset.sum_eq_zero fun b hb => by rw [coeff_monomial, if_neg]; rintro rfl; exact hk (Finset.mem_range.1 hb)]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega)]
    simp

/-- `ev μ pXK` is the root. -/
lemma ev_pX_root (μ : (Poly K)) : Risch.GC.K.ev μ pXK = AdjoinRoot.root (tp μ) := by
  rw [Risch.GC.K.ev_apply, show tp (pXK : (Poly K)) = X from CPolynomial.X_toPoly, AdjoinRoot.mk_X]

/-- A simple root of a separable `g` over `K`, mapped. -/
lemma deriv_ne_of_sep {E : Type} [Field E] [Algebra K E] (g : (Poly K)) (hg : Irreducible (tp g)) (η : E)
    (h : ((tp g).map (algebraMap K E)).eval η = 0) : (derivative ((tp g).map (algebraMap K E))).eval η ≠ 0 := by
  rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
  rw [Polynomial.eval_map, ← Polynomial.aeval_def] at h
  exact hg.separable.aeval_derivative_ne_zero h

/-- **The places over `π = x − a` pass `checkPlaceK`.** -/
theorem checkPlace_placeQP (F : FactorSystem K) (S : IrrCertSystem K W) (D : Curve K) [Fact (Irreducible D.toPolyK)]
    (hn : 2 ≤ D.n) (π : (Poly K)) (hloc : LocSmooth D π)
    (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (hπ1 : π.natDegree ≤ 1) (N : ℕ)
    (ge : (Poly K) × ℕ) (hge : ge ∈ F.factor (fibAtQ D (-π.coeff 0))) :
    checkPlaceK S D (powBK D.n) π (placeQP S D π N ge) = true ∧ N ≤ (placeQP S D π N ge).ys.length := by
  classical
  obtain ⟨hlin, -⟩ := Risch.GK.M1.toPoly_lin hπm hπirr hπ1
  set a := -π.coeff 0 with ha
  have hf0 := fibAtQ_ne_zero D a
  obtain ⟨-, hnd, hgs⟩ := F.spec _ hf0
  have hfac := tp_factorQ F _ hf0
  obtain ⟨hgm, hgirr, he1⟩ := hgs ge hge
  have hgs' : ∀ g ∈ F.factor (fibAtQ D a), g.1.leadingCoeff = 1 ∧ Irreducible (tp g.1) :=
    fun g hg => ⟨(hgs g hg).1, (hgs g hg).2.1⟩
  have hlc := lc_ne_zero _ hf0
  have hdegg : 2 ≤ ge.2 → ge.1.natDegree < D.n := by
    intro he2
    have hdvd : tp ge.1 ^ ge.2 ∣ tp (fibAtQ D a) := by
      rw [hfac]
      exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.2 ⟨ge, hge, rfl⟩)) _
    have h1 := natDegree_le_of_dvd hdvd (fun h => hf0 (CPolynomial.toPoly_injective (by
      rw [h, CPolynomial.toPoly_zero])))
    rw [natDegree_pow, natDegree_tp_fibAtQ] at h1
    have h2 := hgirr.natDegree_pos
    rw [CPolynomial.natDegree_toPoly]
    nlinarith
  have hnr : ∀ (μ : (Poly K)) (r : List (Poly K)) (b₀ : Risch.GC.K.Kμ μ), N ≤ N := fun _ _ _ => le_rfl
  clear hnr
  unfold placeQP
  split_ifs with hl
  · -- a linear factor: `μ = π`
    haveI : Fact (Irreducible (tp π)) := ⟨hπirr⟩
    obtain ⟨hglin, -⟩ := Risch.GK.M1.toPoly_lin hgm hgirr hl
    have ha₀ : Risch.GC.K.ev π pXK = algebraMap K (Risch.GC.K.Kμ π) a := ev_pX_lin hlin
    have hb₀ : Risch.GC.K.ev π (pCK (-ge.1.coeff 0)) = algebraMap K (Risch.GC.K.Kμ π) (-ge.1.coeff 0) := ev_pCQ _ _
    have hroot : ((tp ge.1).map (algebraMap K (Risch.GC.K.Kμ π))).eval
        (algebraMap K (Risch.GC.K.Kμ π) (-ge.1.coeff 0)) = 0 := by
      rw [hglin]; simp
    have hmul := mult_of_factors (E := Risch.GC.K.Kμ π) (fibAtQ D a) _ hlc _ hfac hnd hgs' ge hge _ hroot
    rw [← fibAtQ_map D π a] at hmul
    refine checkPlaceK_placeP S D π π pXK (pCK (-ge.1.coeff 0)) ge.2 N _ _ hπm hπirr hπm he1 (by omega)
      (by rw [ha₀, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
        show (tp π).eval a = 0 by rw [hlin]; simp [ha], map_zero]) (by rw [ha₀, hb₀]; exact hmul.1) (by rw [ha₀, hb₀]; exact hmul.2)
      (fun he2 => by
        rw [ha₀, hb₀]
        refine hloc π inferInstance _ _ (by rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
          show (tp π).eval a = 0 by rw [hlin]; simp [ha], map_zero]) ?_ ?_
        · have := hmul.1 0 (by omega); rwa [taylor_coeff_zero] at this
        · have := hmul.1 1 (by omega); rwa [taylor_coeff_one] at this)
      (fun h => by simp [unifP, h]) (fun he2 => ?_) ?_
    · rw [unifP, if_neg (by omega), bivCoordP_coordsQ _ _ (hdegg he2), hb₀]
      exact ⟨hroot, deriv_ne_of_sep _ hgirr _ hroot⟩
    · rw [Finset.sum_eq_single 0 (fun b hb hb0 => by
        rw [Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hb), if_neg hb0, CPolynomial.toPoly_zero, map_zero,
          zero_mul]) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
        Risch.GC.K.lget_map_range _ (by omega), if_pos rfl, pow_zero, mul_one,
        show tp (pXK : (Poly K)) = X from CPolynomial.X_toPoly, aeval_X, ev_pX_root]
  · -- a factor of degree `≥ 2`: `μ = g`
    haveI : Fact (Irreducible (tp ge.1)) := ⟨hgirr⟩
    have ha₀ : Risch.GC.K.ev ge.1 (pCK a) = algebraMap K (Risch.GC.K.Kμ ge.1) a := ev_pCQ _ _
    have hroot := eval_root_self ge.1
    have hmul := mult_of_factors (E := Risch.GC.K.Kμ ge.1) (fibAtQ D a) _ hlc _ hfac hnd hgs' ge hge _ hroot
    rw [← fibAtQ_map D ge.1 a] at hmul
    refine checkPlaceK_placeP S D π ge.1 (pCK a) pXK ge.2 N _ _ hπm hπirr hgm he1 (by omega)
      (by rw [ha₀, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
        show (tp π).eval a = 0 by rw [hlin]; simp [ha], map_zero]) (by rw [ha₀]; exact hmul.1) (by rw [ha₀]; exact hmul.2)
      (fun he2 => by
        rw [ha₀]
        refine hloc ge.1 inferInstance _ _ (by rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
          show (tp π).eval a = 0 by rw [hlin]; simp [ha], map_zero]) ?_ ?_
        · have := hmul.1 0 (by omega); rwa [taylor_coeff_zero] at this
        · have := hmul.1 1 (by omega); rwa [taylor_coeff_one] at this)
      (fun h => by simp [unifP, h]) (fun he2 => ?_) ?_
    · rw [unifP, if_neg (by omega), bivCoordP_coordsQ _ _ (hdegg he2)]
      exact ⟨hroot, deriv_ne_of_sep _ hgirr _ hroot⟩
    · rw [Finset.sum_eq_single 1 (fun b hb hb0 => by
        rw [Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hb), if_neg hb0, CPolynomial.toPoly_zero, map_zero,
          zero_mul]) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
        Risch.GC.K.lget_map_range _ (by omega), if_pos rfl, pow_one, CPolynomial.toPoly_one, map_one, one_mul,
        ev_pX_root]

end Risch.GK.M4.P6
