import Risch.AlgC.M1.PrinRep

/-!
# ADR 0054 stage M1e: a principal divisor gives a nonzero kernel (M1-S11 completeness, part 1)

For `D = div a` on a checked support, `δ·a` (`δ = Π π^{A}`, `prinOf`'s clearing denominator) is
integral, its coordinates lie within the degree bounds (the order at infinity), and its orders at
the listed places meet the conditions. So it gives a nonzero vector in the kernel of `prinOf`'s
matrix (`prinOf_kernel_ne`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain Matrix

local notation "tp" => CPolynomial.toPoly

/-- `prinOf`'s clearing exponents. -/
def aexpOf (s : WSupp) (mD : Mults) : List ℕ := (s.fins.zip mD.fin).map fun fd => clearExp fd.1 fd.2

lemma aexpOf_length {s : WSupp} {mD : Mults} (hm : checkMults s mD = true) :
    (aexpOf s mD).length = s.fins.length := by
  obtain ⟨h1, -, -⟩ := checkMults_spec hm
  simp [aexpOf, h1]

lemma aexpOf_getD {s : WSupp} {mD : Mults} (hm : checkMults s mD = true) (k : ℕ) (hk : k < s.fins.length) :
    (aexpOf s mD).getD k 0 = clearExp s.fins[k] (mD.fin.getD k []) := by
  obtain ⟨h1, -, -⟩ := checkMults_spec hm
  rw [List.getD_eq_getElem _ _ (by rw [aexpOf_length hm]; exact hk),
    List.getD_eq_getElem _ _ (by omega : k < mD.fin.length)]
  simp [aexpOf]

section
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- The number of conditions is `e·A + d` (nonnegative by `clearExp_ge`). -/
lemma tW_eq (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults) (hm : checkMults s mD = true)
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) :
    (tW s mD k i : ℤ) = (((s.fins[k].places[i]).e * (aexpOf s mD).getD k 0 : ℕ) : ℤ) +
      (mD.fin.getD k []).getD i 0 := by
  have hF := checkSuppP_facts hs
  obtain ⟨-, h2, -⟩ := checkMults_spec hm
  have pcw := placeCheck_of ((checkFibre_spec (hF.fibs _ (List.getElem_mem hk))).1 _ (List.getElem_mem hi))
  have hdl := h2 k hk
  have hmem : (s.fins[k].places[i], (mD.fin.getD k []).getD i 0) ∈ s.fins[k].places.zip (mD.fin.getD k []) := by
    refine List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip, hdl]; omega, ?_⟩
    rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega : i < (mD.fin.getD k []).length)]
  have hge := clearExp_ge s.fins[k] (mD.fin.getD k []) _ hmem pcw.e_pos
  simp only at hge
  rw [tW, aexpOf_getD hm k hk, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
  have h0 : (0 : ℤ) ≤ ((clearExp s.fins[k] (mD.fin.getD k []) * (s.fins[k].places[i]).e : ℕ) : ℤ) +
      (mD.fin.getD k []).getD i 0 := by push_cast; linarith
  rw [Int.toNat_of_nonneg h0]
  push_cast; ring

/-- A place is listed or no witness names it. -/
lemma listed_or (s : WSupp) (v : HeightOneSpectrum (OC C)) :
    (∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
      PlaceIs C (s.fins[k].places[i]) v.asIdeal) ∨
    ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal := by
  classical
  by_cases h : ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
      PlaceIs C (s.fins[k].places[i]) v.asIdeal
  · exact Or.inl h
  · refine Or.inr fun fw hfw w hw hP => h ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨k, hk, i, hi, hP⟩

/-- The place at infinity: the unique infinite place, named by the support's one witness. -/
lemma inf_setup (hS : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true)
    (hi0 : 0 < s.inf.places.length) [Fact (Irreducible (tp (s.inf.places[0]).μ))] :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+* LaurentSeries (Kμ (s.inf.places[0]).μ)),
      IsExpansion C.atInf (s.inf.places[0]) (RingEquiv.refl _) ε ∧ (∀ w' : InfPlace C, w' = w) ∧
      PlaceIs C.atInf (s.inf.places[0]) w.1.asIdeal ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  have hF := checkSuppP_facts hs
  obtain ⟨w, ε, hε, -, huniq, hbr⟩ := val_bridge_inf_of C (biInf C) (mcInf C) hF.inf s.inf hF.piInf hF.fibInf
    ⟨0, hi0⟩
  obtain ⟨T, st, tt, hT, hgw, -⟩ := superM1_data hS
  obtain ⟨T', hT', -, -, hgcd, -⟩ := infData_facts hS
  have hTT : T' = T := Option.some.inj (hT'.symm.trans hT)
  subst hTT
  exact ⟨w, ε, hε, fun w' => infPlace_unique C T' hT hgcd ⟨st, tt⟩ hgw w' w, (huniq w).2 rfl, hbr⟩

lemma val_a_eq (s : WSupp) (mD : Mults) (E : Divisor C) (a : FF C) (hE : ⇑E = wdivFun C s mD)
    (ha : PrincipalRel C E 0 a) (P : Place C) : Place.val C P a = WithZero.exp (-wdivFun C s mD P) := by
  rw [ha.2 P, ← hE]; simp

lemma vecL_ne_zero_iff (u : List PQ) (h : vecL (powB C.n) C u ≠ 0) : ∃ k < C.n, lget u k ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  rw [vecL_powB]
  exact Finset.sum_eq_zero fun k hk => by rw [hno k (Finset.mem_range.1 hk), CPolynomial.toPoly_zero, map_zero, zero_mul]

lemma combU_congr (n : ℕ) (us : List (ℕ × ℕ)) (v v' : ℕ → ℚ) (h : ∀ c < us.length, v c = v' c) :
    combU n us v = combU n us v' := by
  unfold combU
  exact List.foldl_ext _ _ _ fun acc c hc => by rw [h c (List.mem_range.1 hc)]

/-- **A principal divisor gives a nonzero kernel vector.** -/
theorem prinOf_kernel_ne (hS : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults)
    (hm : checkMults s mD = true) (hp : precPFin s mD = true) (E : Divisor C) (a : FF C)
    (hE : ⇑E = wdivFun C s mD) (ha : PrincipalRel C E 0 a) :
    ∃ x : Fin (unknowns C.n ((superF C).getD 0).natDegree (piPow (s.fins.map (·.π)) (aexpOf s mD)).natDegree
        (mD.inf.getD 0 0)).length → ℚ,
      prinMat C s mD _ *ᵥ x = 0 ∧ x ≠ 0 := by
  classical
  have hF := checkSuppP_facts hs
  set δ := piPow (s.fins.map (·.π)) (aexpOf s mD) with hδdef
  set dinf := mD.inf.getD 0 0 with hdinf
  set us := unknowns C.n ((superF C).getD 0).natDegree δ.natDegree dinf with hus
  have hlenA := aexpOf_length hm
  have hδ : tp δ ≠ 0 := toPoly_piPow_ne_zero hF.fin s.fins hF.fibs _
  have hδA : ιA (tp δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  set z0 := ιA (tp δ) * a with hz0
  have hz00 : z0 ≠ 0 := mul_ne_zero hδA ha.1
  -- `z0` is integral
  have hint : ∀ v : HeightOneSpectrum (OC C), v.valuation (FF C) z0 ≤ 1 := by
    intro v
    rw [hz0, Valuation.map_mul]
    rcases listed_or s v with ⟨k, hk, i, hi, hv⟩ | hun
    · have h1 := val_piPow_listed hS s hs k hk i hi (aexpOf s mD) hlenA v hv
      have h2 := val_a_eq s mD E a hE ha (.inl v)
      rw [wdivFun_inl_of C hF hm k hk i hi v hv] at h2
      have h3 := tW_eq s hs mD hm k hk i hi
      simp only [Place.val] at h1 h2
      rw [h1, h2, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    · have h2 := val_a_eq s mD E a hE ha (.inl v)
      rw [wdivFun_inl_zero C v hun] at h2
      simp only [Place.val, neg_zero, WithZero.exp_zero] at h2
      rw [h2, mul_one]
      exact val_poly_le_one v _
  have hzint : z0 ∈ integralClosure (Polynomial ℚ) (FF C) := by
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) z0 hint
    rw [← hy]; exact y.2
  obtain ⟨u0, -, hu0⟩ := exists_coords_powB C hS z0 hzint
  have hu0ne := vecL_ne_zero_iff u0 (by rw [hu0]; exact hz00)
  -- the degree bounds
  have hi0 : 0 < s.inf.places.length := by rw [inf_len_one C hS s hs]; exact Nat.one_pos
  have pci : PlaceCheck C.atInf (biInf C) pX (s.inf.places[0]) := by
    have := placeCheck_of ((checkFibre_spec hF.fibInf).1 _ (List.getElem_mem hi0)); rwa [hF.piInf] at this
  have : Fact (Irreducible (tp (s.inf.places[0]).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pci.μIrr⟩
  obtain ⟨w, ε, hε, -, hPw, hbr⟩ := inf_setup hS s hs hi0
  have hdeg := (degBnd_iff C hS s hs 0 hi0 δ hδ u0 hu0ne ε hε dinf).1 (by
    rw [hu0, hz0, mul_div_cancel_left₀ _ hδA, ← neg_neg dinf, ← hbr, val_a_eq s mD E a hE ha,
      wdivFun_inr_of C hF hm 0 hi0 w hPw])
  have hdeg' : ∀ k < C.n, tp (lget u0 k) ≠ 0 → ((tp (lget u0 k)).natDegree : ℤ) ≤
      degBnd C.n ((superF C).getD 0).natDegree δ.natDegree dinf k := fun k hk h0 => by
    rw [← CPolynomial.natDegree_toPoly]
    exact hdeg k hk fun h => h0 (by rw [h, CPolynomial.toPoly_zero])
  -- the vector
  set x0 : ℕ → ℚ := fun c => (tp (lget u0 (us.getD c (0, 0)).1)).coeff (us.getD c (0, 0)).2 with hx0
  have hrep := combU_coeffs (n := C.n) (m := ((superF C).getD 0).natDegree) (dδ := δ.natDegree)
    (dinf := dinf) u0 hdeg'
  have hvec : vecL (powB C.n) C (combU C.n us x0) = z0 := by
    rw [← hu0, vecL_powB, vecL_powB]
    exact Finset.sum_congr rfl fun k hk => by rw [hrep k (Finset.mem_range.1 hk)]
  refine ⟨fun c => x0 c, ?_, ?_⟩
  · funext r
    rw [mulVec_prinMat hS s hs mD hp, Pi.zero_apply,
      combU_congr C.n us _ x0 fun c hc => by simp [extV, hc]]
    refine (condAll_zero_iff hS s hs mD hm hp _).2 (fun k hk i hi v hv => ?_) r
    rw [hvec, hz0]
    have h1 := val_piPow_listed hS s hs k hk i hi (aexpOf s mD) hlenA v hv
    have h2 := val_a_eq s mD E a hE ha (.inl v)
    rw [wdivFun_inl_of C hF hm k hk i hi v hv] at h2
    have h3 := tW_eq s hs mD hm k hk i hi
    simp only [Place.val] at h1 h2 ⊢
    rw [Valuation.map_mul, h1, h2, ← WithZero.exp_add, WithZero.exp_le_exp]
    omega
  · intro h0
    apply hz00
    rw [← hvec, vecL_powB]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hzero : tp (lget (combU C.n us x0) k) = 0 := by
      ext j
      rw [coeff_combU C.n us x0 k j (Finset.mem_range.1 hk), coeff_zero]
      refine Finset.sum_eq_zero fun c hc => ?_
      have := congrFun h0 ⟨c, Finset.mem_range.1 hc⟩
      simp only [Pi.zero_apply] at this
      simp [this]
    rw [hzero, map_zero, zero_mul]

end

end Risch.AlgC.M1
