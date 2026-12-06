import Risch.AlgC.M3.GCertG1Alg
import Risch.AlgC.M3.ResDivSupp3
import Risch.AlgC.M3.PrinCleared3
import Risch.AlgC.M3.PrinHlen3
import Risch.AlgC.M3.InfPrec3
import Risch.AlgC.M3.NonWeier3

/-!
# ADR 0060 stage S5b2: `gcertOf3`'s reads, semantically (§11ak steps 2–3, §11an)

`inL D b`: `b` meets `D` at every place at infinity. A column read `xⁱ vⱼ` passes `memCol` iff `inL` holds
(`memCol_iff_inL`), given the band precision, and the precision holds whenever every column's exponent is valid
(`prec_of_valid`, the precision invariant of §11an).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-! ### The fibre at infinity at precision `P` -/

lemma fibreInfAt3_place {C : Curve} {P : ℕ} {w : PlaceW} (hw : w ∈ (fibreInfAt3 C P).places) :
    w.e = (infData3 C).e ∧ w.ys.length = max (infN3 (infData3 C)) P := by
  simp only [fibreInfAt3, List.mem_map] at hw
  obtain ⟨q, -, rfl⟩ := hw
  unfold infWq3
  split_ifs <;> exact ⟨rfl, infW3_ys_length _ _ _ _ _⟩

/-! ### Membership at infinity -/

section InL

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- `b` meets `D` at every place at infinity. -/
def inL (D : Divisor C) (b : FF C) : Prop := ∀ w : InfPlace C, Place.val C (.inr w) b ≤ WithZero.exp (D (.inr w))

lemma inL_zero (D : Divisor C) : inL D 0 := fun w => by simp [Place.val]

lemma inL_add {D : Divisor C} {a b : FF C} (ha : inL D a) (hb : inL D b) : inL D (a + b) := fun w => by
  simp only [Place.val, map_add] at ha hb ⊢
  exact Valuation.map_add_le _ (ha w) (hb w)

lemma val_inr_ratCast (w : InfPlace C) (q : ℚ) : Place.val C (.inr w) (q : FF C) ≤ 1 := by
  simp only [Place.val, map_ratCast]
  rw [show (q : FF C.atInf) = algebraMap (OC C.atInf) (FF C.atInf)
      (algebraMap (Polynomial ℚ) (OC C.atInf) (Polynomial.C q)) by
    rw [← IsScalarTower.algebraMap_apply, Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply ℚ ℚ[X],
      eq_ratCast]]
  exact HeightOneSpectrum.valuation_le_one _ _

lemma inL_smul {D : Divisor C} {b : FF C} (hb : inL D b) (q : ℚ) : inL D ((q : FF C) * b) := fun w => by
  have h1 := val_inr_ratCast w q
  simp only [Place.val, map_mul] at hb h1 ⊢
  calc _ = w.1.valuation (FF C.atInf) (phiInf C (q : FF C)) * w.1.valuation (FF C.atInf) (phiInf C b) := rfl
    _ ≤ 1 * WithZero.exp (D (.inr w)) := mul_le_mul' h1 (hb w)
    _ = _ := one_mul _

lemma inL_sum {D : Divisor C} {ι : Type*} (s : Finset ι) (f : ι → FF C) (h : ∀ i ∈ s, inL D (f i)) :
    inL D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inL_zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inL_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `x⁻¹` is integral at every place at infinity. -/
lemma val_inr_xpow_le (w : InfPlace C) (k : ℕ) : Place.val C (.inr w) ((xF C ^ k)⁻¹) ≤ 1 := by
  simp only [Place.val, map_inv₀, map_pow, phiInf_xF, inv_pow, inv_inv]
  rw [show xF C.atInf = algebraMap (OC C.atInf) (FF C.atInf) (algebraMap (Polynomial ℚ) (OC C.atInf) X) by
    rw [← IsScalarTower.algebraMap_apply, xF, IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf),
      RatFunc.algebraMap_X]]
  exact pow_le_one₀ zero_le (HeightOneSpectrum.valuation_le_one w.1 _)

lemma val_inr_mul (w : InfPlace C) (a b : FF C) :
    Place.val C (.inr w) (a * b) = Place.val C (.inr w) a * Place.val C (.inr w) b := by
  show w.1.valuation (FF C.atInf) (phiInf C (a * b)) = w.1.valuation (FF C.atInf) (phiInf C a) *
    w.1.valuation (FF C.atInf) (phiInf C b)
  rw [map_mul, map_mul]

lemma inL_xpow_mono {D : Divisor C} {b : FF C} {i i' : ℤ} (hi : i' ≤ i) (h : inL D (xF C ^ i * b)) :
    inL D (xF C ^ i' * b) := fun w => by
  have hx : xF C ≠ 0 := xF_ne_zero C
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i = i' + k := ⟨(i - i').toNat, by omega⟩
  have e : xF C ^ i' * b = (xF C ^ k)⁻¹ * (xF C ^ i * b) := by
    calc xF C ^ i' * b = (xF C ^ k)⁻¹ * (xF C ^ k * (xF C ^ i' * b)) :=
          (inv_mul_cancel_left₀ (pow_ne_zero k hx) _).symm
      _ = _ := by rw [hk, zpow_add₀ hx, zpow_natCast, mul_comm (xF C ^ i') (xF C ^ k), mul_assoc]
  rw [e, val_inr_mul]
  calc _ ≤ 1 * WithZero.exp (D (.inr w)) := mul_le_mul' (val_inr_xpow_le w k) (h w)
    _ = _ := one_mul _

end InL

/-! ### The listed places and `inL` -/

section Listed

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {W : FibreW} {mD : Mults}
  (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩) (hm : checkMults ⟨[], W⟩ mD = true)
  {D : Divisor C} (hD : ⇑D = wdivFun C ⟨[], W⟩ mD)

include hs hm hD in
/-- The listed form of `inL` (as `memCol_iff` states it). -/
lemma listed_iff (b : FF C) :
    (∀ k (hk : k < W.places.length) (v : HeightOneSpectrum (OC C.atInf)),
      PlaceIs C.atInf (W.places.get ⟨k, hk⟩) v.asIdeal →
        v.valuation (FF C.atInf) (phiInf C b) ≤ WithZero.exp (mD.inf.getD k 0)) ↔ inL D b := by
  constructor
  · intro h w
    obtain ⟨i, hi, hP⟩ := inf_listed_of C hs w
    have := h i hi w.1 hP
    rw [hD, wdivFun_inr_of C hs hm i hi w hP]
    exact this
  · intro h k hk v hv
    obtain ⟨w, -, -, -, huniq, -⟩ := val_bridge_inf_of C (biInf C) (mcInf C) hs.inf W hs.piInf hs.fibInf ⟨k, hk⟩
    obtain ⟨v₀, -, -, -, hu0, -, -⟩ := fibre_place (biInf C) (mcInf C) hs.inf W hs.fibInf ⟨k, hk⟩
    have hw : PlaceIs C.atInf (W.places.get ⟨k, hk⟩) w.1.asIdeal := (huniq w).2 rfl
    have e : v = w.1 := ((hu0 v).1 hv).trans ((hu0 w.1).1 hw).symm
    subst e
    have := h w
    rw [hD, wdivFun_inr_of C hs hm k hk w hw] at this
    exact this

include hs hm hD in
/-- **The column read, semantically.** -/
lemma memCol_iff_inL (N : Mat) (d : List ℤ) (hd : d.length = C.n) (j : ℕ) (hj : j < C.n) (i : ℤ)
    (hprec : ∀ k (hk : k < W.places.length), ((W.places.get ⟨k, hk⟩).e : ℤ) *
      (infCoords C (powB C.n) N 1 (d.set j i)).1 - mD.inf.getD k 0 + (W.places.get ⟨k, hk⟩).e ≤
        (W.places.get ⟨k, hk⟩).ys.length) :
    memCol C W mD.inf N d j i = true ↔ inL D (colElt C N j i) := by
  have hms : mD.inf.length = W.places.length := by
    simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
  rw [memCol_iff hs.fin hs.inf W hs.fibInf hs.piInf mD.inf hms N d hd j hj i hprec]
  exact listed_iff hs hm hD _

include hs in
/-- The sound direction needs no precision. -/
lemma inL_of_memCol (hm : checkMults ⟨[], W⟩ mD = true) (hD : ⇑D = wdivFun C ⟨[], W⟩ mD) (N : Mat) (d : List ℤ)
    (hd : d.length = C.n) (j : ℕ) (hj : j < C.n) (i : ℤ) (h : memCol C W mD.inf N d j i = true) :
    inL D (colElt C N j i) := by
  refine (listed_iff hs hm hD _).1 fun k hk v hv => ?_
  have hδ : CPolynomial.toPoly (1 : PQ) ≠ 0 := by rw [CPolynomial.toPoly_one]; exact one_ne_zero
  have hQ : CPolynomial.toPoly ((1 : PQ) * denExcept (powB C.n) C.n C.n) ≠ 0 := by
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_one, one_mul]; exact toPoly_denAll_ne_zero hs.fin
  have hid := phiInf_basis C hs.fin N 1 hδ (d.set j i) j hj
  have hdj : (d.set j i).getD j 0 = i := by simp [List.getD_eq_getElem?_getD, hd, hj]
  rw [hdj, CPolynomial.toPoly_one, map_one, div_one] at hid
  obtain ⟨v₀, ε, hε, -, huniq, hval, -⟩ := fibre_place (biInf C) (mcInf C) hs.inf W hs.fibInf ⟨k, hk⟩
  have pc : PlaceCheck C.atInf (biInf C) pX (W.places.get ⟨k, hk⟩) := by
    have := placeCheck_of ((checkFibre_spec hs.fibInf).1 (W.places.get ⟨k, hk⟩) (List.get_mem _ _))
    rwa [hs.piInf] at this
  have : Fact (Irreducible (CPolynomial.toPoly (W.places.get ⟨k, hk⟩).μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm : (CPolynomial.toPoly (W.places.get ⟨k, hk⟩).μ).Monic := monic_of_checkIrrQZ pc.μIrr
  unfold memCol at h
  rw [List.all_eq_true] at h
  have hms : mD.inf.length = W.places.length := by
    simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
  have hmem : (W.places.get ⟨k, hk⟩, mD.inf.getD k 0) ∈ W.places.zip mD.inf := by
    rw [List.mem_iff_getElem]
    refine ⟨k, by simp [hms, hk], ?_⟩
    simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hms ▸ hk : k < mD.inf.length)]
  have h1 := ord_of_memInfQ hμm hε pc _ _ _ _ (coeff_zero_recip _ hQ) hid (h _ hmem)
  rw [(huniq v).1 hv, hval]
  exact h1

end Listed

/-! ### The places at infinity: multiplicity and `x`'s value -/

section Inf

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {W : FibreW} {mD : Mults}
  (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩) (hm : checkMults ⟨[], W⟩ mD = true)
  {D : Divisor C} (hD : ⇑D = wdivFun C ⟨[], W⟩ mD)

include hs hm hD in
/-- Every place at infinity is listed; `D` is its multiplicity and `x` has value `exp e` there. -/
lemma inf_data (w : InfPlace C) : ∃ k, ∃ hk : k < W.places.length,
    D (.inr w) = mD.inf.getD k 0 ∧ Place.val C (.inr w) (xF C) = WithZero.exp ((W.places.get ⟨k, hk⟩).e : ℤ) := by
  obtain ⟨k, hk, hP⟩ := inf_listed_of C hs w
  refine ⟨k, hk, by rw [hD]; exact wdivFun_inr_of C hs hm k hk w hP, ?_⟩
  obtain ⟨w', ε, hε, -, huniq, hbr⟩ := val_bridge_inf_of C (biInf C) (mcInf C) hs.inf W hs.piInf hs.fibInf ⟨k, hk⟩
  have hww : w = w' := (huniq w).1 hP
  subst hww
  have pc : PlaceCheck C.atInf (biInf C) pX (W.places.get ⟨k, hk⟩) := by
    have := placeCheck_of ((checkFibre_spec hs.fibInf).1 (W.places.get ⟨k, hk⟩) (List.get_mem _ _))
    rwa [hs.piInf] at this
  have : Fact (Irreducible (CPolynomial.toPoly (W.places.get ⟨k, hk⟩).μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hx := ord_phi_x hε pc
  have := val_eq_of_bridge (x := Place.val C (.inr w) (xF C)) (t := -((W.places.get ⟨k, hk⟩).e : ℤ))
    (fun k' => by rw [hbr, hx])
  rw [this, neg_neg]

end Inf

/-! ### The precision invariant (§11an) -/

section Prec

/-- A `foldl max` of naturals from `0` is bounded by any `B ≥ 0` bounding every term. -/
lemma foldl_maxN_le (l : List ℕ) (g : ℕ → ℕ) (B : ℤ) (hB : 0 ≤ B) (h : ∀ i ∈ l, (g i : ℤ) ≤ B) :
    ((l.foldl (fun a i => max a (g i)) 0 : ℕ) : ℤ) ≤ B := by
  have := foldl_max_le l g 0 B.toNat (Nat.zero_le _) (fun i hi => by have := h i hi; omega)
  omega

/-- `foldl max` over integers from the head. -/
lemma foldl_maxZ_le (l : List ℤ) (a B : ℤ) (ha : a ≤ B) (h : ∀ x ∈ l, x ≤ B) : l.foldl max a ≤ B :=
  foldl_max_le l id a B ha h

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {W : FibreW} {mD : Mults}
  (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩) (hm : checkMults ⟨[], W⟩ mD = true)
  {D : Divisor C} (hD : ⇑D = wdivFun C ⟨[], W⟩ mD)

include hs hm hD in
/-- **The weight bound for a valid read** (`inf_wdeg_int3` with `c = M − e·a`): if `xᵃ v` meets `D` at infinity, every
place at infinity has index `e`, and `D ≤ M` there, then `n·deg uᵢ + i·deg T ≤ g·(M − e·a)`. -/
lemma weight_of_valid {f : PQ} (hf : superF C = some f) (hd1 : 1 ≤ f.natDegree) {e : ℕ}
    (he : ∀ w ∈ W.places, w.e = e) {M : ℤ} (hM : ∀ k < W.places.length, mD.inf.getD k 0 ≤ M)
    (u : List PQ) (hu0 : vecL (powB C.n) C u ≠ 0) (a : ℤ) (hv : inL D (xF C ^ a * vecL (powB C.n) C u)) :
    0 ≤ M - e * a ∧ ∀ i < C.n, lget u i ≠ 0 →
      ((C.n * (lget u i).natDegree + i * f.natDegree : ℕ) : ℤ) ≤ Nat.gcd C.n f.natDegree * (M - e * a) := by
  refine inf_wdeg_int3 hf hd1 u hu0 (M - e * a) fun w0 => ?_
  rw [Risch.K0.Wrap.placeVal_eq]
  let w : InfPlace C := w0
  change Place.val C (.inr w) (vecL (powB C.n) C u) ≤ _
  obtain ⟨k, hk, hDk, hx⟩ := inf_data hs hm hD w
  rw [he _ (List.get_mem _ _)] at hx
  have h1 := hv w
  rw [val_inr_mul, hDk] at h1
  have hxa : Place.val C (.inr w) (xF C ^ a) = WithZero.exp (e * a) := by
    show w.1.valuation (FF C.atInf) (phiInf C (xF C ^ a)) = _
    rw [map_zpow₀, map_zpow₀]
    change (Place.val C (.inr w) (xF C)) ^ a = _
    rw [hx, ← WithZero.exp_zsmul, smul_eq_mul, mul_comm]
  rw [hxa] at h1
  have h2 : WithZero.exp ((e : ℤ) * a) * Place.val C (.inr w) (vecL (powB C.n) C u) ≤
      WithZero.exp ((e : ℤ) * a) * WithZero.exp (M - e * a) := by
    rw [← WithZero.exp_add, show (e : ℤ) * a + (M - e * a) = M by ring]
    exact h1.trans (WithZero.exp_le_exp.2 (hM k hk))
  have key : ∀ y : WithZero (Multiplicative ℤ),
      y = WithZero.exp (-((e : ℤ) * a)) * (WithZero.exp ((e : ℤ) * a) * y) := fun y => by
    rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
  rw [key (Place.val C (.inr w) _), key (WithZero.exp (M - e * a))]
  exact mul_le_mul_right h2 _

omit [Fact (Irreducible C.toPolyK)] in
lemma le_foldl_max (l : List ℤ) (a : ℤ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max a y)
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

omit [Fact (Irreducible C.toPolyK)] in
lemma infData3_e {f : PQ} (hf : superF C = some f) : (infData3 C).e = C.n / Nat.gcd C.n f.natDegree := by
  unfold infData3; rw [hf]

omit [Fact (Irreducible C.toPolyK)] in
/-- One coordinate's term in `infCoords`' shift, for a valid exponent (the arithmetic of §11an). -/
lemma term_le (n dT E : ℕ) (hn : 0 < n) (M : ℤ) (hM0 : 0 ≤ M) (e : ℕ) (he0 : 0 < e)
    (hge : Nat.gcd n dT * e = n) (a : ℤ) (hc0 : 0 ≤ M - e * a) (i : ℕ) (hi : i < n) (dg : ℕ)
    (hz : dg = 0 ∨ ((n * dg + i * dT : ℕ) : ℤ) ≤ Nat.gcd n dT * (M - e * a)) :
    (dg : ℤ) + E * i + a ≤ infReadK' n dT E 0 (-((M.toNat + e : ℕ) : ℤ)) + M / e := by
  have hMe : M / e ≥ 0 := Int.ediv_nonneg hM0 (by omega)
  have haM : a ≤ M / e := by rw [Int.le_ediv_iff_mul_le (by omega)]; linarith
  have hK0 : ((E * (n - 1) : ℕ) : ℤ) ≤ infReadK' n dT E 0 (-((M.toNat + e : ℕ) : ℤ)) := le_max_right _ _
  have hEi : (E : ℤ) * i ≤ ((E * (n - 1) : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  rcases hz with h0 | hw'
  · rw [h0, Nat.cast_zero, zero_add]; linarith
  · set g := Nat.gcd n dT
    set β := ((g : ℤ) * M - dT * i) / n with hβ
    have hgn : (g : ℤ) * e = n := by exact_mod_cast hge
    have hdeg : (dg : ℤ) + a ≤ β := by
      rw [hβ, Int.le_ediv_iff_mul_le (by omega)]
      push_cast at hw'
      nlinarith
    have hb : (((n * 0 : ℕ) : ℤ) - g * (-((M.toNat + e : ℕ) : ℤ)) - dT * i) / n = β + 1 := by
      rw [hβ, show (((n * 0 : ℕ) : ℤ) - g * (-((M.toNat + e : ℕ) : ℤ)) - dT * i) =
        ((g : ℤ) * M - dT * i) + 1 * n by push_cast; rw [Int.toNat_of_nonneg hM0]; linarith]
      exact Int.add_mul_ediv_right _ _ (by omega)
    by_cases hb0 : 0 ≤ β + 1
    · have := infReadK_ge n dT E 0 (-((M.toNat + e : ℕ) : ℤ)) i hi (by rw [hb]; exact hb0)
      rw [hb] at this
      have h3 : β + 1 + E * i ≤ infReadK' n dT E 0 (-((M.toNat + e : ℕ) : ℤ)) := this.trans (le_max_left _ _)
      linarith
    · linarith

omit [Fact (Irreducible C.toPolyK)] in
lemma foldl_congr_mem {α β : Type*} (l : List β) (f g : α → β → α) (a : α) (h : ∀ a, ∀ x ∈ l, f a x = g a x) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [h a x (by simp)]
    exact ih _ fun a y hy => h a y (by simp [hy])

omit [Fact (Irreducible C.toPolyK)] in
/-- `infCoords`' shift is at most `R` when every term `deg uᵢ + E·i + dⱼ` is. -/
lemma infCoords_fst_le (N : Mat) (d' : List ℤ) (R : ℤ)
    (hterm : ∀ j < C.n, ∀ i < C.n, ((lget (colN N C.n j) i).natDegree : ℤ) + C.infExp * i + d'.getD j 0 ≤ R)
    (hd : ∀ j < C.n, d'.getD j 0 ≤ R) (hR : 0 ≤ R) :
    (infCoords C (powB C.n) N 1 d').1 ≤ R := by
  simp only [infCoords]
  set Q : PQ := 1 * denExcept (powB C.n) C.n C.n
  set Ks := ((List.range C.n).map fun j => numPolyL (powB C.n) C.n (colN N C.n j)).map fun c =>
    (List.range C.n).foldl (fun a i => max a ((lget c i).natDegree + C.infExp * i)) 0
  have hK : ∀ j < C.n, ((Ks.getD j 0 : ℕ) : ℤ) + d'.getD j 0 ≤ R := by
    intro j hj
    have e1 : Ks.getD j 0 = (List.range C.n).foldl
        (fun a i => max a ((lget (colN N C.n j) i).natDegree + C.infExp * i)) 0 := by
      simp only [Ks, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some, Function.comp_apply]
      exact foldl_congr_mem _ _ _ 0 fun a i hi => by rw [lget_numPolyL_powB C.n _ i (List.mem_range.1 hi)]
    rw [e1]
    have := foldl_maxN_le (List.range C.n) (fun i => (lget (colN N C.n j) i).natDegree + C.infExp * i)
      (R - d'.getD j 0) (by linarith [hd j hj]) (fun i hi => by
        have := hterm j hj i (List.mem_range.1 hi); push_cast; linarith)
    linarith
  set ss : List ℤ := (List.range C.n).map fun j => (Ks.getD j 0 : ℤ) + d'.getD j 0 - Q.natDegree
  have hss : ∀ x ∈ ss, x ≤ R := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have := hK j (List.mem_range.1 hj); omega
  refine foldl_maxZ_le ss _ R ?_ hss
  rw [List.getD_eq_getElem?_getD]
  cases h : ss[0]? with
  | none => simpa using hR
  | some x => exact hss x (List.mem_of_getElem? h)

include hs hm hD in
/-- **The precision invariant** (§11an): on the fibre at infinity at precision `P ≥ P(D∞)`, if every column's exponent
in `d′` is valid (`xᵈʲ vⱼ` meets `D` at infinity), the band at every place has its precision. -/
theorem prec_of_valid (hS : kumSqf C = true) {P : ℕ} (hW : W = fibreInfAt3 C P) (hP : precD C mD ≤ P)
    (hm0 : ∀ k < W.places.length, 0 ≤ mD.inf.getD k 0) (N : Mat) (d' : List ℤ)
    (hne : ∀ j < C.n, vecL (powB C.n) C (colN N C.n j) ≠ 0)
    (hv : ∀ j < C.n, inL D (colElt C N j (d'.getD j 0))) :
    ∀ k (hk : k < W.places.length), ((W.places.get ⟨k, hk⟩).e : ℤ) *
      (infCoords C (powB C.n) N 1 d').1 - mD.inf.getD k 0 + (W.places.get ⟨k, hk⟩).e ≤
        (W.places.get ⟨k, hk⟩).ys.length := by
  obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hf
  set dT := f.natDegree
  set M : ℤ := max 0 (maxInf mD.inf) with hMdef
  have hM0 : 0 ≤ M := le_max_left _ _
  set e := C.n / Nat.gcd C.n dT with hedef
  have hge : Nat.gcd C.n dT * e = C.n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hge; omega
  have he : ∀ w ∈ W.places, w.e = e := fun w hw => by
    rw [hW] at hw; rw [(fibreInfAt3_place hw).1, infData3_e hf]
  have hys : ∀ w ∈ W.places, w.ys.length = max (infN3 (infData3 C)) P := fun w hw => by
    rw [hW] at hw; exact (fibreInfAt3_place hw).2
  have hM : ∀ k < W.places.length, mD.inf.getD k 0 ≤ M := fun k hk => by
    have hms : mD.inf.length = W.places.length := by
      simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
    have hmem : mD.inf.getD k 0 ∈ mD.inf := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    have := (le_foldl_max mD.inf (mD.inf.getD 0 0)).2 _ hmem
    exact this.trans (le_max_right _ _)
  set R : ℤ := infReadK' C.n dT C.infExp 0 (-((M.toNat + e : ℕ) : ℤ)) + M / e with hRdef
  have hIK0 : (0 : ℤ) ≤ infReadK' C.n dT C.infExp 0 (-((M.toNat + e : ℕ) : ℤ)) :=
    le_trans (by positivity) (le_max_right _ _)
  have hMe : 0 ≤ M / e := Int.ediv_nonneg hM0 (by omega)
  have hR0 : 0 ≤ R := by linarith
  -- each column
  have hcol : ∀ j < C.n, 0 ≤ M - e * d'.getD j 0 ∧ ∀ i < C.n, lget (colN N C.n j) i ≠ 0 →
      ((C.n * (lget (colN N C.n j) i).natDegree + i * dT : ℕ) : ℤ) ≤ Nat.gcd C.n dT * (M - e * d'.getD j 0) :=
    fun j hj => weight_of_valid hs hm hD hf (by omega) he hM _ (hne j hj) _ (hv j hj)
  have hS' : (infCoords C (powB C.n) N 1 d').1 ≤ R := by
    refine infCoords_fst_le N d' R (fun j hj i hi => ?_) (fun j hj => ?_) hR0
    · obtain ⟨hc0, hw⟩ := hcol j hj
      refine term_le C.n dT C.infExp (by omega) M hM0 e he0 hge _ hc0 i hi _ ?_
      by_cases h0 : lget (colN N C.n j) i = 0
      · left; rw [h0]; rfl
      · exact Or.inr (hw i hi h0)
    · obtain ⟨hc0, -⟩ := hcol j hj
      have : d'.getD j 0 ≤ M / e := by rw [Int.le_ediv_iff_mul_le (by omega)]; linarith
      linarith
  intro k hk
  have hw := List.get_mem W.places ⟨k, hk⟩
  rw [he _ hw, hys _ hw]
  have hmk := hm0 k hk
  set X := infReadK' C.n dT C.infExp 0 (-((M.toNat + e : ℕ) : ℤ)) with hX
  have hprecD : (precD C mD : ℤ) = e * X + M + e + 1 := by
    have h1 : (0 : ℤ) ≤ e * X := by positivity
    have hpd : precD C mD = ((e : ℤ) * X).toNat + M.toNat + e + 1 := by
      unfold precD; simp only [hf, Option.getD_some]; rfl
    rw [hpd]; push_cast; rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg hM0]
  have hmul : (e : ℤ) * (M / e) ≤ M := Int.mul_ediv_self_le (by omega)
  have : (e : ℤ) * (infCoords C (powB C.n) N 1 d').1 ≤ e * R := mul_le_mul_of_nonneg_left hS' (by positivity)
  have hPle : (P : ℤ) ≤ (max (infN3 (infData3 C)) P : ℕ) := by exact_mod_cast le_max_right _ _
  have : (precD C mD : ℤ) ≤ P := by exact_mod_cast hP
  rw [hRdef, mul_add] at *
  linarith

end Prec

end Risch.AlgC.M3
