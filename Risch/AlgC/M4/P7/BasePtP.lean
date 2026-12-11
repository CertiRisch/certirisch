import Risch.AlgC.M4.P7.PrimeExtP
import Risch.AlgC.M4.P7.WronskiExists
import Risch.Fac.ZCertComplete

/-!
# ADR 0062 P7-D4 (D): base points (`basePtP`, `xAP`; §2.28.22, signed off §2.28.23)

- `basePtP C`: a rational point `(x₀, y₀)`, `x₀` among the first five `zOrder` values and `Y − y₀` a factor of
  `F(x₀, Y)`, passing `ptTestQ` (H6 over `ℚ`, on `C`, `F_y ≠ 0`, `det M_g ≠ 0`), as `basePt3`.
- `xAP C`: the least `x₀` in `zOrder` passing `nonWeierP`, with the factor `φ = baseFactorP C x₀` (linear if there is
  one); when `deg φ ≥ 2` the point is `(x₀, Y)` over `NF(φ)` (`extTestP`). Termination is P7-S3
  (`xAP_exists`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2 Risch.NumField
  Risch.AlgC

/-- `F(x₀, Y)` is separable over `ℚ` (a Bézout pair of the fibre and its derivative). -/
def fibSepQ (C : Curve ℚ) (x₀ : ℚ) : Bool :=
  (Risch.Run.gcdWit (fibK C x₀) (CPolynomial.derivative (fibK C x₀))).g == 1

/-- The base-point test at a rational point: H6, on `C`, `F_y ≠ 0`, `det M_g ≠ 0`. -/
def ptTestQ (C : Curve ℚ) (x₀ y₀ : ℚ) : Bool :=
  fibSepQ C x₀ && evalK (csC C) x₀ y₀ == 0 && evalK (csD (csC C)) x₀ y₀ != 0 &&
    detK (taylorPK C x₀ y₀ ((C.n - 1) * (C.n - 2) / 2)) != 0

/-- **P7-D4 `basePtP`.** A rational base point among the first five `zOrder` abscissas, as `basePt3`. -/
def basePtP (C : Curve ℚ) : Option (ℚ × ℚ) :=
  ((List.range 5).map fun k => ((zOrder k : ℤ) : ℚ)).findSome? fun x₀ =>
    ((factorQ (fibK C x₀)).map (·.1)).findSome? fun φ =>
      if φ.natDegree = 1 ∧ ptTestQ C x₀ (-φ.coeff 0) = true then some (x₀, -φ.coeff 0) else none

/-- The chosen factor of `F(x₀, Y)`: linear if there is one, else the first. -/
def baseFactorP (C : Curve ℚ) (x₀ : ℚ) : PQ :=
  match ((factorQ (fibK C x₀)).map (·.1)).find? (fun φ => φ.natDegree == 1) with
  | some φ => φ
  | none => ((factorQ (fibK C x₀)).map (·.1)).headD 1

/-- The base-point test at `(x₀, Y)` over `NF(φ)`: `F_y ≠ 0`, `det M_g ≠ 0`. -/
def extTestP (C : Curve ℚ) (x₀ : ℚ) (φ : PQ) : Bool :=
  if h : 2 ≤ φ.natDegree ∧ checkIrrZ φ (zcertOf φ) = true then
    haveI := fact_irreducible_of_checkIrrZ φ h.1 (zcertOf φ) h.2
    evalK (csD (csC (curveK (nfParams φ h.1) C))) (x₀ : NF (nfParams φ h.1)) NF.gen != 0 &&
      detK (taylorPK (curveK (nfParams φ h.1) C) (x₀ : NF (nfParams φ h.1)) NF.gen
        ((C.n - 1) * (C.n - 2) / 2)) != 0
  else false

/-- The test at an abscissa `x₀`. -/
def nonWeierP (C : Curve ℚ) (x₀ : ℚ) : Bool :=
  fibSepQ C x₀ &&
    if (baseFactorP C x₀).natDegree = 1 then ptTestQ C x₀ (-(baseFactorP C x₀).coeff 0)
    else extTestP C x₀ (baseFactorP C x₀)

/-- **P7-D4 `xAP`.** The least abscissa in `zOrder` passing `nonWeierP`, with its factor. -/
def xAP (C : Curve ℚ) (hex : ∃ k, nonWeierP C ((zOrder k : ℤ) : ℚ) = true) : ℤ × PQ :=
  (zOrder (Nat.find hex), baseFactorP C ((zOrder (Nat.find hex) : ℤ) : ℚ))

section Sound

/-- A `gcdWit` with `g = 1` gives coprime inputs. -/
lemma coprime_of_gcdWit {K : Type} [Field K] [DecidableEq K] (a b : Poly K) (h : (Risch.Run.gcdWit a b).g = 1) :
    IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b) := by
  obtain ⟨hchk, -⟩ := Risch.Run.gcdWit_check a b
  simp only [Risch.Run.GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hid := congrArg CPolynomial.toPoly hchk.2
  rw [h, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_one] at hid
  exact ⟨_, _, hid⟩

theorem fibSepQ_sound (C : Curve ℚ) (x₀ : ℚ) (h : fibSepQ C x₀ = true) : (fibre C x₀).Separable := by
  simp only [fibSepQ, beq_iff_eq] at h
  have := coprime_of_gcdWit _ _ h
  rwa [CPolynomial.derivative_toPoly, toPoly_fibK] at this

theorem ptTestQ_sound (C : Curve ℚ) (x₀ y₀ : ℚ) (h : ptTestQ C x₀ y₀ = true) :
    evalAt C.toPoly x₀ y₀ = 0 ∧ (fibre C x₀).Separable ∧ evalAt (derivative C.toPoly) x₀ y₀ ≠ 0 ∧
      detK (taylorP C x₀ y₀ ((C.n - 1) * (C.n - 2) / 2)) ≠ 0 := by
  simp only [ptTestQ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hs, hA⟩, hFy⟩, hdet⟩ := h
  rw [evalK_eq, bivL_csC] at hA
  rw [evalK_eq, bivL_csD, bivL_csC] at hFy
  rw [taylorPK_eq C x₀ y₀ hA hFy] at hdet
  exact ⟨hA, fibSepQ_sound C x₀ hs, hFy, hdet⟩

theorem basePtP_sound (C : Curve ℚ) (x₀ y₀ : ℚ) (h : basePtP C = some (x₀, y₀)) : ptTestQ C x₀ y₀ = true := by
  obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨φ, -, hφ⟩ := List.exists_of_findSome?_eq_some hx
  split_ifs at hφ with hc
  cases hφ
  exact hc.2

/-- A listed factor divides. -/
lemma dvd_of_mem_factorQ {g φ : PQ} (hg : g ≠ 0) (hφ : φ ∈ (factorQ g).map (·.1)) :
    CPolynomial.toPoly φ ∣ CPolynomial.toPoly g := by
  obtain ⟨hexp, -, hfac⟩ := factorQ_spec g hg
  obtain ⟨⟨q, e⟩, hqe, rfl⟩ := List.mem_map.1 hφ
  have he : 1 ≤ e := (hfac _ hqe).2.2
  rw [← hexp, expandF, CPolynomial.toPoly_mul]
  refine Dvd.dvd.mul_left ?_ _
  have h1 : CPolynomial.toPoly q ∣ CPolynomial.toPoly (q ^ e) := by
    rw [CPolynomial.toPoly_pow]; exact dvd_pow_self _ (by omega)
  refine h1.trans ?_
  rw [← CPolynomial.ringEquiv_apply, ← CPolynomial.ringEquiv_apply, map_list_prod]
  exact List.dvd_prod (List.mem_map.2 ⟨q ^ e, List.mem_map.2 ⟨(q, e), hqe, rfl⟩, rfl⟩)

lemma fibre_curveMap {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : ℚ →+* K') (C : Curve ℚ) (x₀ : ℚ) :
    fibre (curveMap ι C) (ι x₀) = (fibre C x₀).map ι := by
  rw [fibre, fibre, toPoly_curveMapQ, Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext q
  · simp
  · simp

/-- **The extension test's facts** at `A = (x₀, Y)` over `NF(φ)`. -/
theorem extTestP_sound (C : Curve ℚ) (x₀ : ℚ) (φ : PQ) (hfib0 : fibK C x₀ ≠ 0)
    (hmem : φ ∈ (factorQ (fibK C x₀)).map (·.1)) (hsep : (fibre C x₀).Separable)
    (h2 : 2 ≤ φ.natDegree) (hc : checkIrrZ φ (zcertOf φ) = true) (ht : extTestP C x₀ φ = true) :
    haveI := fact_irreducible_of_checkIrrZ φ h2 (zcertOf φ) hc
    evalAt (curveK (nfParams φ h2) C).toPoly (x₀ : NF (nfParams φ h2)) NF.gen = 0 ∧
      (fibre (curveK (nfParams φ h2) C) (x₀ : NF (nfParams φ h2))).Separable ∧
      evalAt (derivative (curveK (nfParams φ h2) C).toPoly) (x₀ : NF (nfParams φ h2)) NF.gen ≠ 0 ∧
      detK (taylorP (curveK (nfParams φ h2) C) (x₀ : NF (nfParams φ h2)) NF.gen ((C.n - 1) * (C.n - 2) / 2)) ≠ 0 := by
  have := fact_irreducible_of_checkIrrZ φ h2 (zcertOf φ) hc
  set P := nfParams φ h2
  have hφm : φ.leadingCoeff = 1 := by
    obtain ⟨-, -, hfac⟩ := factorQ_spec _ hfib0
    obtain ⟨⟨q, e⟩, hqe, rfl⟩ := List.mem_map.1 hmem
    exact (hfac _ hqe).1
  have hx : ((x₀ : ℚ) : NF P) = algebraMap ℚ (NF P) x₀ := (map_ratCast _ _).symm
  have hfibK : fibre (curveK P C) (x₀ : NF P) = (fibre C x₀).map (algebraMap ℚ (NF P)) := by
    rw [hx]; exact fibre_curveMap _ C x₀
  have hA : evalAt (curveK P C).toPoly (x₀ : NF P) NF.gen = 0 := by
    have hd := dvd_of_mem_factorQ hfib0 hmem
    rw [toPoly_fibK] at hd
    obtain ⟨q, hq⟩ := hd
    show (fibre (curveK P C) (x₀ : NF P)).eval NF.gen = 0
    rw [hfibK, hq, Polynomial.map_mul, eval_mul, eval_map, ← aeval_def, ← nfParams_poly φ h2 hφm,
      aeval_gen_NF, zero_mul]
  have hsep' : (fibre (curveK P C) (x₀ : NF P)).Separable := by rw [hfibK]; exact hsep.map
  unfold extTestP at ht
  rw [dif_pos ⟨h2, hc⟩] at ht
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
  obtain ⟨hFy, hdet⟩ := ht
  rw [evalK_eq, bivL_csD, bivL_csC] at hFy
  rw [taylorPK_eq _ _ _ hA hFy] at hdet
  exact ⟨hA, hsep', hFy, hdet⟩

end Sound

section Exists

lemma curveMap_rat_id (C : Curve ℚ) : curveMap (RingHom.id ℚ) C = C := by
  obtain ⟨n, low⟩ := C
  simp only [curveMap, Curve.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id low]
  refine List.map_congr_left fun q _ => CPolynomial.toPoly_injective ?_
  rw [CPolynomial.toPoly_mapRingHom, Polynomial.map_id]
  rfl

lemma baseChange_eq_curveMap (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve ℚ) :
    C.baseChange K = curveMap (algebraMap ℚ K) C := by
  rw [Curve.baseChange, curveMap, RingHom.ext_rat (Rat.castHom K) (algebraMap ℚ K)]

lemma baseChange_rat (C : Curve ℚ) : C.baseChange ℚ = C := by
  rw [baseChange_eq_curveMap, show algebraMap ℚ ℚ = RingHom.id ℚ from RingHom.ext_rat _ _, curveMap_rat_id]

lemma fibre_monic_deg (C : Curve ℚ) (x₀ : ℚ) : (fibre C x₀).Monic ∧ (fibre C x₀).natDegree = C.n := by
  have hm := Risch.GC.K.toPoly_monic C
  refine ⟨hm.map _, ?_⟩
  rw [fibre, hm.natDegree_map, Risch.G5.K.natDegree_toPolyK C]

lemma factorQ_ne_nil (g : PQ) (hg0 : g ≠ 0) (hdeg : 1 ≤ (CPolynomial.toPoly g).natDegree) : factorQ g ≠ [] := by
  intro h
  obtain ⟨hexp, -, -⟩ := factorQ_spec g hg0
  rw [h, expandF, List.map_nil, List.prod_nil, mul_one] at hexp
  rw [← hexp, CPolynomial.C_toPoly, natDegree_C] at hdeg
  omega

lemma baseFactorP_mem (C : Curve ℚ) (x₀ : ℚ) (hne : factorQ (fibK C x₀) ≠ []) :
    baseFactorP C x₀ ∈ (factorQ (fibK C x₀)).map (·.1) := by
  unfold baseFactorP
  split
  · rename_i φ h; exact List.mem_of_find?_eq_some h
  · cases hL : factorQ (fibK C x₀) with
    | nil => exact absurd hL hne
    | cons a l => simp

/-- **Termination of `xAP` (from P7-S3).** -/
theorem xAP_exists (C : Curve ℚ) (hC : ClassP C) : ∃ k, nonWeierP C ((zOrder k : ℤ) : ℚ) = true := by
  classical
  obtain ⟨R, hR0, hgood⟩ := exists_nonWeierP C hC
  obtain ⟨z, hz⟩ : ∃ z : ℤ, R.eval (z : ℚ) ≠ 0 := by
    by_contra h
    push Not at h
    exact hR0 (Polynomial.eq_zero_of_infinite_isRoot R
      (Set.infinite_of_injective_forall_mem (f := fun z : ℤ => (z : ℚ)) Int.cast_injective fun z => h z))
  obtain ⟨k, hk⟩ := Risch.AlgC.M2.exists_zOrder_eq z
  refine ⟨k, ?_⟩
  rw [hk]
  set x₀ : ℚ := (z : ℚ) with hx₀
  obtain ⟨hfm, hfd⟩ := fibre_monic_deg C x₀
  have hn3 : 3 ≤ C.n := hC.1.1
  have hfib0 : fibK C x₀ ≠ 0 := fun h => hfm.ne_zero (by rw [← toPoly_fibK, h, CPolynomial.toPoly_zero])
  have hne := factorQ_ne_nil _ hfib0 (by rw [toPoly_fibK, hfd]; omega)
  have hmem := baseFactorP_mem C x₀ hne
  set φ := baseFactorP C x₀ with hφdef
  obtain ⟨hφm, hφirr⟩ : φ.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly φ) := by
    obtain ⟨-, -, hfac⟩ := factorQ_spec _ hfib0
    obtain ⟨⟨q, e⟩, hqe, hq⟩ := List.mem_map.1 hmem
    rw [← hq]; exact ⟨(hfac _ hqe).1, (hfac _ hqe).2.1⟩
  have hdvd := dvd_of_mem_factorQ hfib0 hmem
  rw [toPoly_fibK] at hdvd
  have hφmon : (CPolynomial.toPoly φ).Monic := by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hφm]
  have hsepOf : ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K],
      (fibre (C.baseChange K) (x₀ : K)).Separable → fibSepQ C x₀ = true := fun K _ _ _ hs => by
    have hfibK : fibre (C.baseChange K) (x₀ : K) = (fibre C x₀).map (algebraMap ℚ K) := by
      rw [baseChange_eq_curveMap, show ((x₀ : ℚ) : K) = algebraMap ℚ K x₀ from (map_ratCast _ _).symm]
      exact fibre_curveMap _ C x₀
    rw [hfibK] at hs
    have hsQ := (separable_map (algebraMap ℚ K)).1 hs
    unfold fibSepQ
    rw [gcdWit_g_eq_one _ _ (Or.inl hfib0) (by rw [CPolynomial.derivative_toPoly, toPoly_fibK]; exact hsQ)]
    rfl
  unfold nonWeierP
  by_cases h1 : φ.natDegree = 1
  · set y₀ := -φ.coeff 0 with hy₀
    have hroot : (CPolynomial.toPoly φ).eval y₀ = 0 := by
      have h1' : (CPolynomial.toPoly φ).natDegree = 1 := by rw [← CPolynomial.natDegree_toPoly]; exact h1
      rw [hφmon.eq_X_add_C h1', eval_add, eval_X, eval_C, hy₀, CPolynomial.coeff_toPoly]
      ring
    have hA : evalAt C.toPoly x₀ y₀ = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      show (fibre C x₀).eval y₀ = 0
      rw [hq, eval_mul, hroot, zero_mul]
    have hA' : evalAt (C.baseChange ℚ).toPoly ((x₀ : ℚ) : ℚ) y₀ = 0 := by
      simp only [baseChange_rat, Rat.cast_id]; exact hA
    obtain ⟨hFy, hsep, hdet⟩ := hgood x₀ hz ℚ y₀ hA'
    have hfs := hsepOf ℚ hsep
    simp only [baseChange_rat, Rat.cast_id] at hFy hdet
    have hpt : ptTestQ C x₀ y₀ = true := by
      simp only [ptTestQ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨hfs, ?_⟩, ?_⟩, ?_⟩
      · rw [evalK_eq, bivL_csC]; exact hA
      · rw [evalK_eq, bivL_csD, bivL_csC]; exact hFy
      · rw [taylorPK_eq C x₀ y₀ hA hFy]; exact hdet
    rw [hfs, if_pos h1, Bool.true_and]
    exact hpt
  · have h2 : 2 ≤ φ.natDegree := by
      have := hφirr.natDegree_pos
      rw [← CPolynomial.natDegree_toPoly] at this
      omega
    have hc := zcertOf_complete φ hφm hφirr
    haveI := fact_irreducible_of_checkIrrZ φ h2 (zcertOf φ) hc
    set P := nfParams φ h2
    have hx : ((x₀ : ℚ) : NF P) = algebraMap ℚ (NF P) x₀ := (map_ratCast _ _).symm
    have hA : evalAt (C.baseChange (NF P)).toPoly (x₀ : NF P) NF.gen = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      show (fibre (C.baseChange (NF P)) (x₀ : NF P)).eval NF.gen = 0
      rw [baseChange_eq_curveMap, hx, fibre_curveMap, hq, Polynomial.map_mul, eval_mul, eval_map, ← aeval_def,
        ← nfParams_poly φ h2 hφm, aeval_gen_NF, zero_mul]
    obtain ⟨hFy, hsep, hdet⟩ := hgood x₀ hz (NF P) NF.gen hA
    have hfs := hsepOf (NF P) hsep
    rw [baseChange_eq_curveMap] at hA hFy hdet
    rw [hfs, if_neg h1, Bool.true_and]
    unfold extTestP
    rw [dif_pos ⟨h2, hc⟩]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨?_, ?_⟩
    · rw [evalK_eq, bivL_csD, bivL_csC]; exact hFy
    · rw [taylorPK_eq _ _ _ hA hFy]; exact hdet

end Exists

end Risch.AlgC.M4.P7
