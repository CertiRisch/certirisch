import Risch.AlgC.M3.GCertG1Inv

/-!
# ADR 0060 stage S5b2: what `gcertOf3`'s reads return (§11ak step 2)

* `readD_exact`: with the other columns at valid reads `d₀`, `readD` returns a valid exponent `≥ d₀ⱼ`, and no exponent
  above it up to `hi` is valid: the truncated read is the exact `dⱼ` (capped at `hi`).
* `valid_le_bnd`: a valid exponent is at most `B′ = bnd`.
* `valid_start`: the start `d₀ = −n·E` is valid for `N = I`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Read

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {W : FibreW} {mD : Mults}
  (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) ⟨[], W⟩) (hm : checkMults ⟨[], W⟩ mD = true)
  {D : Divisor C} (hD : ⇑D = wdivFun C ⟨[], W⟩ mD)
  (hS : kumSqf C = true) {P : ℕ} (hW : W = fibreInfAt3 C P) (hP : precD C mD ≤ P)
  (hm0 : ∀ k < W.places.length, 0 ≤ mD.inf.getD k 0)

/-- Every column's read in `d` is valid. -/
def Valid (C : Curve) [Fact (Irreducible C.toPolyK)] (D : Divisor C) (N : Mat) (d : List ℤ) : Prop :=
  ∀ j < C.n, inL D (colElt C N j (d.getD j 0))

lemma valid_set {D : Divisor C} {N : Mat} {d : List ℤ} (hv : Valid C D N d) (j : ℕ) (i : ℤ)
    (hi : inL D (colElt C N j i)) : Valid C D N (d.set j i) := fun t ht => by
  by_cases htj : t = j
  · subst htj
    by_cases hlen : t < d.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hlen]; exact hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      have := hv t ht
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm htj), ← List.getD_eq_getElem?_getD]
    exact hv t ht

include hs hm hD hS hW hP hm0 in
/-- **The truncated read is exact** (given valid reads `d₀` of the other columns). -/
theorem readD_exact (N : Mat) (hne : ∀ j < C.n, vecL (powB C.n) C (colN N C.n j) ≠ 0) (d₀ : List ℤ)
    (hd₀ : d₀.length = C.n) (hv : Valid C D N d₀) (lo hi : ℤ) (j : ℕ) (hj : j < C.n)
    (hlo : lo ≤ d₀.getD j 0) (hhi : d₀.getD j 0 ≤ hi) :
    let r := readD C W mD.inf N d₀ j lo hi
    d₀.getD j 0 ≤ r ∧ r ≤ hi ∧ inL D (colElt C N j r) ∧ ∀ i, r < i → i ≤ hi → ¬ inL D (colElt C N j i) := by
  intro r
  have hlen : ∀ i, (d₀.set j i).length = C.n := fun i => by rw [List.length_set, hd₀]
  -- completeness at a valid exponent
  have hcomp : ∀ i, inL D (colElt C N j i) → memCol C W mD.inf N d₀ j i = true := fun i hi' =>
    (memCol_iff_inL hs hm hD N d₀ hd₀ j hj i
      (prec_of_valid hs hm hD hS hW hP hm0 N (d₀.set j i) hne (valid_set hv j i hi'))).2 hi'
  obtain ⟨h1, h2, h3, h4⟩ := readD_spec (memCol C W mD.inf N d₀ j) lo hi (hlo.trans hhi)
  have hr : r = (((List.range (hi - lo + 1).toNat).map fun k : ℕ => hi - (k : ℤ)).find?
      (memCol C W mD.inf N d₀ j)).getD lo := readD_eq C W mD.inf N d₀ j lo hi
  rw [← hr] at h1 h2 h3 h4
  have hge : d₀.getD j 0 ≤ r := by
    by_contra hlt
    push Not at hlt
    have := h4 _ hlt hhi
    rw [hcomp _ (hv j hj)] at this
    exact Bool.noConfusion this
  refine ⟨hge, h2, ?_, fun i hri hih hiL => ?_⟩
  · rcases h3 with h | h
    · exact inL_of_memCol hs hm hD N d₀ hd₀ j hj r h
    · have : r = d₀.getD j 0 := le_antisymm (h ▸ hlo) hge
      rw [this]; exact hv j hj
  · have := h4 i hri hih
    rw [hcomp i hiL] at this
    exact Bool.noConfusion this

include hs hm hD hS hW in
/-- **A valid exponent is at most `B′`.** -/
theorem valid_le_bnd (u : List PQ) (hu0 : vecL (powB C.n) C u ≠ 0) (a : ℤ)
    (hv : inL D (xF C ^ a * vecL (powB C.n) C u)) : a ≤ bnd C mD.inf := by
  obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hf
  set M : ℤ := max 0 (maxInf mD.inf)
  set e := C.n / Nat.gcd C.n f.natDegree with hedef
  have hge : Nat.gcd C.n f.natDegree * e = C.n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hg0 : 0 < Nat.gcd C.n f.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hge; omega
  have he : ∀ w ∈ W.places, w.e = e := fun w hw => by
    rw [hW] at hw; rw [(fibreInfAt3_place hw).1, infData3_e hf]
  have hM : ∀ k < W.places.length, mD.inf.getD k 0 ≤ M := fun k hk => by
    have hms : mD.inf.length = W.places.length := by
      simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
    have hmem : mD.inf.getD k 0 ∈ mD.inf := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact ((le_foldl_max mD.inf (mD.inf.getD 0 0)).2 _ hmem).trans (le_max_right _ _)
  obtain ⟨hc0, -⟩ := weight_of_valid hs hm hD hf (by omega) he hM u hu0 a hv
  have hb : bnd C mD.inf = M / e := by
    unfold bnd
    simp only [hf, Option.getD_some]
    rw [show (C.n : ℤ) = (Nat.gcd C.n f.natDegree : ℤ) * e by exact_mod_cast hge.symm]
    exact Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hg0)
  rw [hb, Int.le_ediv_iff_mul_le (by omega)]
  linarith

end Read

section Start

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

lemma val_le_one_of_integral (w : InfPlace C) (z : FF C.atInf) (hz : IsIntegral ℚ[X] z) :
    w.1.valuation (FF C.atInf) z ≤ 1 :=
  HeightOneSpectrum.valuation_le_one w.1 (⟨z, hz⟩ : OC C.atInf)

lemma isIntegral_xF_atInf : IsIntegral ℚ[X] (xF C.atInf) := by
  rw [show xF C.atInf = algebraMap (Polynomial ℚ) (FF C.atInf) X by
    rw [xF, IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf), RatFunc.algebraMap_X]]
  exact isIntegral_algebraMap

/-- `colElt` of the identity matrix is `xⁱ yʲ`. -/
lemma colElt_mid (j : ℕ) (hj : j < C.n) (i : ℤ) : colElt C (mid C.n) j i = xF C ^ i * yF C ^ j := by
  unfold colElt
  rw [vecL_powB, Finset.sum_eq_single j]
  · rw [lget_colN_mid C.n j j hj hj, if_pos rfl, CPolynomial.toPoly_one, map_one, one_mul]
  · intro t ht htj
    rw [lget_colN_mid C.n t j (Finset.mem_range.1 ht) hj, if_neg htj, CPolynomial.toPoly_zero, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- **The start is valid:** `x^{−n·E} yʲ` is integral at infinity, so it meets any `D ≥ 0` there. -/
theorem valid_start {D : Divisor C} (hD0 : ∀ w : InfPlace C, 0 ≤ D (.inr w)) :
    Valid C D (mid C.n) (List.replicate C.n (-((C.n * C.infExp : ℕ) : ℤ))) := fun j hj w => by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hj, Option.getD_some, colElt_mid j hj]
  refine le_trans ?_ (show (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (D (.inr w)) by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hD0 w)
  show w.1.valuation (FF C.atInf) (phiInf C (xF C ^ (-((C.n * C.infExp : ℕ) : ℤ)) * yF C ^ j)) ≤ 1
  have hx : xF C.atInf ≠ 0 := xF_ne_zero C.atInf
  have e1 : phiInf C (xF C ^ (-((C.n * C.infExp : ℕ) : ℤ)) * yF C ^ j) =
      xF C.atInf ^ (C.infExp * (C.n - j)) * yF C.atInf ^ j := by
    rw [map_mul, map_zpow₀, map_pow, phiInf_xF, phiInf_yF, inv_zpow', neg_neg, zpow_natCast, mul_pow,
      inv_pow, ← pow_mul]
    have : C.n * C.infExp = C.infExp * (C.n - j) + C.infExp * j := by
      rw [← mul_add, Nat.sub_add_cancel hj.le, mul_comm]
    rw [this, pow_add]
    field_simp
  rw [e1, map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one₀ zero_le (val_le_one_of_integral w _ isIntegral_xF_atInf))
    (pow_le_one₀ zero_le (val_le_one_of_integral w _ (GC.isIntegral_yF C.atInf)))

end Start

end Risch.AlgC.M3
