import Risch.AlgC.M2.RB.SupportNKDefs
import Risch.AlgC.M2.RB.PrinKInfVal
import Risch.AlgC.M2.RB.ResDivKDeg

/-!
# ADR 0058 part B, B3: `supportNK`'s descent to ℚ (towards M2-S11Ka/b)

`descendC` recovers `C₀` from `C₀.baseChange (NF P)` (`descendC_bc`), and `minPolyQ` recovers the ℚ
fibre polynomial `π₀` from any monic irreducible factor `πj` of `π₀` over `NF P` (`minPolyQ_eq`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear Risch.NumField Polynomial Matrix

local notation "tp" => CPolynomial.toPoly

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

lemma crdK_ratCast_zero (q : ℚ) : crdK P (q : NF P) 0 = q := by
  have hd : 0 < P.d := by have := P.two_le; omega
  rw [crdK, dif_pos hd, ratCast_eq_ofRat]
  simp [NF.ofRat, NF.coord, NF.ofCoord, CompPoly.Extension.Ext.coeff_ofFn]

lemma coeff_mapP_NF (q : PQ) (i : ℕ) : (mapP (K := NF P) q).coeff i = ((q.coeff i : ℚ) : NF P) := by
  rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, ebc_toPoly_mapP, Polynomial.coeff_map]; rfl

lemma sum_monomials (q : PQ) :
    ((List.range (q.natDegree + 1)).map fun i => pC (q.coeff i) * pX ^ i).sum = q := by
  apply CPolynomial.toPoly_injective
  rw [Risch.GC.toPoly_list_sum, List.map_map]
  conv_rhs => rw [(tp q).as_sum_range_C_mul_X_pow]
  rw [← CPolynomial.natDegree_toPoly, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pC, pX, CPolynomial.C_toPoly, CPolynomial.X_toPoly,
    CPolynomial.coeff_toPoly]

lemma descendP_mapP (q : PQ) : descendP P (mapP q) = q := by
  unfold descendP
  rw [natDegree_mapP]
  conv_rhs => rw [← sum_monomials q]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [coeff_mapP_NF, crdK_ratCast_zero]

lemma descendC_bc (C₀ : Curve) : descendC P (C₀.baseChange (NF P)) = C₀ := by
  cases C₀ with
  | mk n low =>
    simp only [descendC, Curve.baseChange, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id low]
    refine List.map_congr_left fun q _ => ?_
    exact descendP_mapP P q

/-! ## `minPolyQ` -/

section MinPoly

variable (πj : Poly (NF P))

/-- The remainder's coordinates, indexed `r = i·d + k`. -/
noncomputable def remR (g : PQ) (r : ℕ) : ℚ := crdK P ((nred πj (mapP g)).coeff (r / P.d)) (r % P.d)

lemma remCoords_getD (g : PQ) (r : ℕ) (hr : r < πj.natDegree * P.d) :
    (remCoords P πj g).getD r 0 = remR P πj g r := by
  have hd : 0 < P.d := by have := P.two_le; omega
  unfold remCoords remR
  rw [M1.flatMap_range_map P.d hd (fun i k => crdK P ((nred πj (mapP g)).coeff i) k) πj.natDegree,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]

lemma length_remCoords (g : PQ) : (remCoords P πj g).length = πj.natDegree * P.d := by
  simp [remCoords, List.length_flatMap]

variable {πj}
variable (hπm : (tp πj).Monic)
include hπm

lemma toPoly_nred_K (a : Poly (NF P)) : tp (nred πj a) = tp a %ₘ tp πj := by
  rw [nred, Risch.GC.toPoly_mod_monic hπm, Polynomial.mod_def, hπm.leadingCoeff, inv_one, Polynomial.C_1,
    mul_one]

lemma nred_add_K (a b : Poly (NF P)) : nred πj (a + b) = nred πj a + nred πj b := by
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_add, toPoly_nred_K P hπm, toPoly_nred_K P hπm, toPoly_nred_K P hπm,
    CPolynomial.toPoly_add, Polynomial.add_modByMonic]

lemma remR_add (g h : PQ) (r : ℕ) : remR P πj (g + h) r = remR P πj g r + remR P πj h r := by
  unfold remR
  rw [map_add, nred_add_K P hπm, CPolynomial.coeff_toPoly, CPolynomial.toPoly_add, Polynomial.coeff_add,
    ← CPolynomial.coeff_toPoly, ← CPolynomial.coeff_toPoly, crdK_add]

lemma remR_smul (c : ℚ) (g : PQ) (r : ℕ) : remR P πj (pC c * g) r = c * remR P πj g r := by
  unfold remR
  have h1 : nred πj (mapP (pC c * g)) = pCK (c : NF P) * nred πj (mapP g) := by
    apply CPolynomial.toPoly_injective
    rw [map_mul, toPoly_nred_K P hπm, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, toPoly_nred_K P hπm,
      show tp (mapP (K := NF P) (pC c)) = Polynomial.C (c : NF P) by
        rw [ebc_toPoly_mapP, pC, CPolynomial.C_toPoly, Polynomial.map_C]; rfl,
      pCK, CPolynomial.C_toPoly, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [h1, CPolynomial.coeff_toPoly, CPolynomial.toPoly_mul, pCK, CPolynomial.C_toPoly, Polynomial.coeff_C_mul,
    ← CPolynomial.coeff_toPoly, crdK_ratMul]

lemma remR_zero_iff (g : PQ) : (∀ r < πj.natDegree * P.d, remR P πj g r = 0) ↔ tp πj ∣ tp (mapP g) := by
  have hd : 0 < P.d := by have := P.two_le; omega
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hπm, ← toPoly_nred_K P hπm]
  constructor
  · intro h
    have hz : nred πj (mapP g) = 0 := by
      apply CPolynomial.toPoly_injective
      rw [CPolynomial.toPoly_zero]
      ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < πj.natDegree
      · rw [← CPolynomial.coeff_toPoly]
        apply NF.eq_zero_of_coord
        funext k
        have := h (i * P.d + k) (by nlinarith [k.2])
        unfold remR at this
        rw [show (i * P.d + k) / P.d = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt k.2, zero_add],
          show (i * P.d + k) % P.d = k by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2], crdK, dif_pos k.2] at this
        exact this
      · rw [toPoly_nred_K P hπm]
        by_cases h1 : tp πj = 1
        · rw [h1, Polynomial.modByMonic_one, Polynomial.coeff_zero]
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have := Polynomial.natDegree_modByMonic_lt (tp (mapP (K := NF P) g)) hπm h1
        rw [← CPolynomial.natDegree_toPoly] at this
        omega
    rw [hz, CPolynomial.toPoly_zero]
  · intro h r _
    have hz : nred πj (mapP g) = 0 := CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero])
    rw [remR, hz, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero, crdK_zero]

omit hπm in
lemma toPoly_monicOf (d : ℕ) (x : ℕ → ℚ) :
    tp (monicOf d x) = X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (x i) * X ^ i := by
  unfold monicOf
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_pow, pX, CPolynomial.X_toPoly, Risch.GC.toPoly_list_sum,
    List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Function.comp_apply]
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pC, CPolynomial.C_toPoly, CPolynomial.X_toPoly]

omit hπm in
lemma monicOf_monic (d : ℕ) (x : ℕ → ℚ) : (tp (monicOf d x)).Monic ∧ (tp (monicOf d x)).natDegree = d := by
  rw [toPoly_monicOf]
  have hlt : (∑ i ∈ Finset.range d, Polynomial.C (x i) * X ^ i).degree < (X ^ d : ℚ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.1 hi)
  exact ⟨(Polynomial.monic_X_pow d).add_of_left hlt,
    by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩

omit hπm in
lemma monicOf_coeffs (g : PQ) (hg : (tp g).Monic) : monicOf g.natDegree (fun i => g.coeff i) = g := by
  apply CPolynomial.toPoly_injective
  rw [toPoly_monicOf]
  conv_rhs => rw [(tp g).as_sum_range_C_mul_X_pow]
  rw [← CPolynomial.natDegree_toPoly, Finset.sum_range_succ, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [CPolynomial.coeff_toPoly]
  · rw [CPolynomial.natDegree_toPoly, hg.coeff_natDegree, Polynomial.C_1, one_mul]

lemma remR_sum (d : ℕ) (x : ℕ → ℚ) (r : ℕ) :
    remR P πj (((List.range d).map fun i => pC (x i) * pX ^ i).sum) r =
      ∑ i ∈ Finset.range d, x i * remR P πj (pX ^ i) r := by
  induction d with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero, Finset.sum_empty]
    unfold remR
    rw [map_zero, show nred πj (0 : Poly (NF P)) = 0 from CPolynomial.toPoly_injective (by
      rw [toPoly_nred_K P hπm, CPolynomial.toPoly_zero, Polynomial.zero_modByMonic]),
      CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero, crdK_zero]
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, remR_add P hπm, ih, Finset.sum_range_succ]
    simp [remR_smul P hπm]

lemma remR_monicOf (d : ℕ) (x : ℕ → ℚ) (r : ℕ) :
    remR P πj (monicOf d x) r = remR P πj (pX ^ d) r + ∑ i ∈ Finset.range d, x i * remR P πj (pX ^ i) r := by
  unfold monicOf
  rw [remR_add P hπm, remR_sum P hπm]

lemma minPolyAt_some {d : ℕ} {g : PQ} (h : minPolyAt P πj d = some g) :
    (tp g).Monic ∧ (tp g).natDegree = d ∧ tp πj ∣ tp (mapP g) := by
  unfold minPolyAt at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  rename_i x hx
  rw [Option.some_inj] at h
  subst h
  refine ⟨(monicOf_monic d _).1, (monicOf_monic d _).2, (remR_zero_iff P hπm _).1 fun r hr => ?_⟩
  have hA := congrFun ((M1.solveF_cases _ _ _ _).1 x hx) ⟨r, hr⟩
  simp only [Matrix.mulVec, dotProduct] at hA
  rw [remR_monicOf P hπm, ← remCoords_getD P πj _ r hr]
  have hsum : ∑ i ∈ Finset.range d, (if h : i < d then x ⟨i, h⟩ else 0) * remR P πj (pX ^ i) r =
      ∑ c : Fin d, (remCoords P πj (pX ^ (c : ℕ))).getD r 0 * x c := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < d then x ⟨i, h⟩ else 0) * remR P πj (pX ^ i) r)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [c.2, dite_true, Fin.eta]
    rw [remCoords_getD P πj _ r hr, mul_comm]
  rw [hsum, hA]
  ring

lemma minPolyAt_isSome {d : ℕ} (g : PQ) (hg : (tp g).Monic) (hdeg : g.natDegree = d)
    (hdvd : tp πj ∣ tp (mapP g)) : (minPolyAt P πj d).isSome := by
  unfold minPolyAt
  simp only
  split
  · rename_i y hy
    exfalso
    obtain ⟨hyA, hyb⟩ := (M1.solveF_cases _ _ _ _).2 y hy
    set x0 : Fin d → ℚ := fun c => g.coeff c
    have hx0 : ((fun (r : Fin (πj.natDegree * P.d)) (c : Fin d) => (remCoords P πj (pX ^ (c : ℕ))).getD r 0 :
        Matrix (Fin (πj.natDegree * P.d)) (Fin d) ℚ)) *ᵥ x0 =
        fun (r : Fin (πj.natDegree * P.d)) => -((remCoords P πj (pX ^ d)).getD r 0) := by
      funext r
      have hz := (remR_zero_iff P hπm g).2 hdvd r r.2
      rw [← monicOf_coeffs g hg, hdeg, remR_monicOf P hπm] at hz
      simp only [Matrix.mulVec, dotProduct]
      rw [remCoords_getD P πj _ r r.2]
      rw [← Fin.sum_univ_eq_sum_range (fun i => g.coeff i * remR P πj (pX ^ i) r)] at hz
      have : ∑ c : Fin d, (remCoords P πj (pX ^ (c : ℕ))).getD r 0 * x0 c =
          ∑ c : Fin d, g.coeff c * remR P πj (pX ^ (c : ℕ)) r :=
        Finset.sum_congr rfl fun c _ => by rw [remCoords_getD P πj _ r r.2, mul_comm]
      rw [this]; linarith
    apply hyb
    rw [← hx0]
    refine (Matrix.dotProduct_mulVec _ _ _).trans ?_
    refine (congrArg (· ⬝ᵥ x0) hyA).trans ?_
    exact zero_dotProduct _
  · rfl

omit hπm in
lemma pi0_dvd {π₀ : PQ} (hπ₀ : Irreducible (tp π₀)) (hπj : Irreducible (tp πj))
    (hj0 : tp πj ∣ tp (mapP π₀)) {g : PQ} (hdvd : tp πj ∣ tp (mapP g)) : tp π₀ ∣ tp g := by
  by_contra h
  obtain ⟨a, b, hab⟩ := (hπ₀.coprime_iff_not_dvd).2 h
  have hab' := congrArg (Polynomial.map (Rat.castHom (NF P))) hab
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one, ← ebc_toPoly_mapP,
    ← ebc_toPoly_mapP] at hab'
  have h1 : tp πj ∣ 1 := by
    rw [← hab']; exact dvd_add (dvd_mul_of_dvd_right hj0 _) (dvd_mul_of_dvd_right hdvd _)
  exact hπj.not_isUnit (isUnit_of_dvd_one h1)

/-- A nonzero rational multiple of `πj` of degree at most `deg πj · [Kᵢ : ℚ]`. -/
lemma exists_low_multiple :
    ∃ g : PQ, tp g ≠ 0 ∧ g.natDegree ≤ πj.natDegree * P.d ∧ tp πj ∣ tp (mapP g) := by
  classical
  set D := πj.natDegree * P.d
  let v : Fin (D + 1) → (Fin D → ℚ) := fun i r => remR P πj (pX ^ (i : ℕ)) r
  have hni : ¬ LinearIndependent ℚ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hni
  set c' : ℕ → ℚ := fun i => if h : i < D + 1 then c ⟨i, h⟩ else 0
  set g := ((List.range (D + 1)).map fun i => pC (c' i) * pX ^ i).sum with hg
  have htp : tp g = ∑ i ∈ Finset.range (D + 1), Polynomial.C (c' i) * X ^ i := by
    rw [hg, Risch.GC.toPoly_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pC, CPolynomial.C_toPoly, pX, CPolynomial.X_toPoly]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (Polynomial.coeff · (i0 : ℕ)) htp
    simp only [h0, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at this
    rw [Finset.sum_eq_single (i0 : ℕ)] at this
    · simp [c'] at this; exact hi0 (this (by omega)).symm
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 i0.2) h
  · rw [CPolynomial.natDegree_toPoly, htp]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hi; omega)
  · refine (remR_zero_iff P hπm g).1 fun r hr => ?_
    rw [hg, remR_sum P hπm]
    have := congrFun hc ⟨r, hr⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
    rw [← this, ← Fin.sum_univ_eq_sum_range (fun i => c' i * remR P πj (pX ^ i) r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c', dif_pos i.2, Fin.eta]

omit hπm in
lemma headD_filterMap_range {α : Type*} (f : ℕ → Option α) (k : ℕ) (a x : α)
    (hlow : ∀ d < k, f d = none) (hk : f k = some a) : ∀ N, k < N → ((List.range N).filterMap f).headD x = a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    rw [List.range_succ, List.filterMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · have ih := headD_filterMap_range f k a x hlow hk N h'
      have hne : (List.range N).filterMap f ≠ [] := by
        intro h0
        have : a ∈ (List.range N).filterMap f := List.mem_filterMap.2 ⟨k, List.mem_range.2 h', hk⟩
        rw [h0] at this; exact List.not_mem_nil this
      obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hne
      rw [hbl] at ih ⊢
      exact ih
    · have hnil : (List.range k).filterMap f = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro d hd; exact hlow d (List.mem_range.1 hd)
      rw [hnil, List.nil_append]
      simp [hk]

/-- **`minPolyQ` recovers the ℚ fibre polynomial** from any monic irreducible factor over `NF P`. -/
theorem minPolyQ_eq {π₀ : PQ} (hπ₀m : (tp π₀).Monic) (hπ₀ : Irreducible (tp π₀))
    (hπj : Irreducible (tp πj)) (hj0 : tp πj ∣ tp (mapP π₀)) : minPolyQ P πj = π₀ := by
  set d₀ := π₀.natDegree
  have hd₀ : 1 ≤ d₀ := by
    show 1 ≤ π₀.natDegree
    rw [CPolynomial.natDegree_toPoly]; exact hπ₀.natDegree_pos
  -- any answer is a monic multiple of `π₀`
  have hans : ∀ d g, minPolyAt P πj d = some g → d₀ ≤ d ∧ (d = d₀ → g = π₀) := by
    intro d g h
    obtain ⟨hgm, hgd, hgdvd⟩ := minPolyAt_some P hπm h
    have hdv := pi0_dvd P hπ₀ hπj hj0 hgdvd
    have hg0 : tp g ≠ 0 := hgm.ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hdv hg0
    rw [hgd, ← CPolynomial.natDegree_toPoly] at hle
    refine ⟨hle, fun hdd => ?_⟩
    apply CPolynomial.toPoly_injective
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hπ₀m hgm hdv (by
      rw [hgd, hdd]; exact (CPolynomial.natDegree_toPoly π₀).le))
  obtain ⟨g', hg'0, hg'd, hg'dvd⟩ := exists_low_multiple P hπm
  have hd₀D : d₀ ≤ πj.natDegree * P.d := by
    have := Polynomial.natDegree_le_of_dvd (pi0_dvd P hπ₀ hπj hj0 hg'dvd) hg'0
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly] at this
    omega
  have hsome := minPolyAt_isSome P hπm π₀ hπ₀m rfl hj0
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hsome
  have hgπ := (hans d₀ g hg).2 rfl
  subst hgπ
  rw [minPolyQ_eq_headD]
  refine headD_filterMap_range (fun d => minPolyAt P πj (d + 1)) (d₀ - 1) _ pX (fun d hd => ?_)
    (by rw [Nat.sub_add_cancel hd₀]; exact hg) _ (by omega)
  cases h : minPolyAt P πj (d + 1) with
  | none => rfl
  | some g'' => have := (hans _ _ h).1; omega

end MinPoly

end Risch.AlgC.M2
