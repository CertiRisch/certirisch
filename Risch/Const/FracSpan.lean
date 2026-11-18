import Risch.Const.Span
import Risch.Tower.Frac

/-!
# ADR 0039 D2: `ConstSpan` on fractions, so `ℚ(c₁, …, cₖ)` (iterated `Frac`) is a constant field

On the span of `F ⊆ K(c)`, multiplying by `D = ∏ den f` gives polynomials of degree `≤ N`; their
coefficients lie in the span of the coefficient family `G ⊆ K`, framed by `K`'s instance.
D2 signed off by the lead (ADR 0039 Part 1, 2026-11-17; Appendix A). **S2** (`fracFrame_lin`) and
**S3** (`fracFrame_inj`) are proved here (M0): `clearP` is linear on the span (`clearP_span`), so
coefficient `j ≤ degB F` of `clearP` on the span is a span element of `lowFam F`
(`coeff_span_lowFam`, through the flattening index `finProdFinEquiv`), and coefficients above
`degB F` vanish (`coeff_eq_zero_of_degB`).
-/

namespace Risch.S2

open Risch Risch.Run CompPoly CPolynomial

set_option linter.unusedSectionVars false
section FracSpan
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The product of the denominators. -/
def denP (F : List (Frac K)) : Poly K := F.foldr (fun f d => f.1.den * d) 1

/-- `a·D` as a polynomial (`0` if it is not one: outside the span; the frame is only claimed on
the span). -/
def clearP (F : List (Frac K)) (a : Frac K) : Poly K :=
  let b := a * Frac.ofP (denP F)
  if b.1.den = 1 then b.1.num else 0

/-- The degree bound. -/
def degB (F : List (Frac K)) : ℕ := (F.map fun f => (clearP F f).natDegree).foldr max 0

/-- The coefficient family one level down. -/
def lowFam (F : List (Frac K)) : List K :=
  (F.map fun f => (List.range (degB F + 1)).map fun j => (clearP F f).coeff j).flatten

/-- **D2.** The frame on `Frac K`. -/
def fracWidth (F : List (Frac K)) : ℕ := (degB F + 1) * ConstSpan.width (lowFam F)

def fracFrame (F : List (Frac K)) (a : Frac K) (i : Fin (fracWidth F)) : ℚ :=
  let w := ConstSpan.width (lowFam F)
  if h : 0 < w then ConstSpan.frame (lowFam F) ((clearP F a).coeff (i.val / w)) ⟨i.val % w, Nat.mod_lt _ h⟩
  else 0


local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- A reduced fraction denoting a polynomial is that polynomial over `1`. -/
theorem repr_of_toRF_eq_poly (f : Frac K) (P : Polynomial K) (h : f.toRF = ι P) :
    f.1.den = 1 ∧ (f.1.num : Polynomial K) = P := by
  obtain ⟨⟨n, d, hd⟩, hm, hg⟩ := f
  have hcop : IsCoprime (n : Polynomial K) d := Risch.Poly.isCoprime_of_gcdMonic_eq_one hg
  have hM : (d : Polynomial K).Monic := (monic_toPoly_iff d).mp hm
  have hd0 : (d : Polynomial K) ≠ 0 := hM.ne_zero
  change RatFn.toRatFunc ⟨n, d, hd⟩ = _ at h
  rw [RatFn.toRatFunc_def, div_eq_iff (RatFunc.algebraMap_ne_zero hd0), ← map_mul] at h
  have hnd : (n : Polynomial K) = P * d := RatFunc.algebraMap_injective K h
  have hunit : IsUnit (d : Polynomial K) :=
    hcop.isUnit_of_dvd' ⟨P, by rw [hnd, mul_comm]⟩ dvd_rfl
  have hd1 : (d : Polynomial K) = 1 := hM.isUnit_iff.mp hunit
  refine ⟨toPoly_injective (by rw [hd1, toPoly_one]), ?_⟩
  change (n : Polynomial K) = P
  rw [hnd, hd1, mul_one]

theorem toRF_eq (f : Frac K) : f.toRF = ι (f.1.num : Polynomial K) / ι (f.1.den : Polynomial K) :=
  RatFn.toRatFunc_def f.1

theorem den_monic (f : Frac K) : (f.1.den : Polynomial K).Monic := (monic_toPoly_iff _).mp f.2.1

theorem denP_cons (f : Frac K) (F : List (Frac K)) : denP (f :: F) = f.1.den * denP F := rfl

theorem denP_monic : (F : List (Frac K)) → ((denP F : Poly K) : Polynomial K).Monic
  | [] => by show ((1 : Poly K) : Polynomial K).Monic; rw [toPoly_one]; exact Polynomial.monic_one
  | f :: F => by rw [denP_cons, toPoly_mul]; exact (den_monic f).mul (denP_monic F)

theorem den_dvd_denP : (F : List (Frac K)) → ∀ f ∈ F,
    (f.1.den : Polynomial K) ∣ (denP F : Polynomial K)
  | [], _, h => absurd h List.not_mem_nil
  | g :: F, f, h => by
    rw [denP_cons, toPoly_mul]
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact (den_dvd_denP F f h).mul_left _

/-- Each member of `F` times `D` is a polynomial. -/
theorem mem_mul_denP (F : List (Frac K)) (f : Frac K) (hf : f ∈ F) :
    ∃ P : Polynomial K, (f * Frac.ofP (denP F)).toRF = ι P := by
  obtain ⟨e, he⟩ := den_dvd_denP F f hf
  refine ⟨(f.1.num : Polynomial K) * e, ?_⟩
  have hd0 : ι (f.1.den : Polynomial K) ≠ 0 := RatFunc.algebraMap_ne_zero (den_monic f).ne_zero
  rw [Frac.toRF_mul, toRF_eq f, Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, he, map_mul, map_mul]
  field_simp

/-- `clearP` on an element whose `D`-multiple is a polynomial. -/
theorem clearP_of_toRF (F : List (Frac K)) (a : Frac K) (P : Polynomial K)
    (h : (a * Frac.ofP (denP F)).toRF = ι P) : ((clearP F a : Poly K) : Polynomial K) = P := by
  have hr := repr_of_toRF_eq_poly _ P h
  simp only [clearP, hr.1, ↓reduceIte]
  exact hr.2

theorem clearP_mem (F : List (Frac K)) (f : Frac K) (hf : f ∈ F) :
    (f * Frac.ofP (denP F)).toRF = ι ((clearP F f : Poly K) : Polynomial K) := by
  obtain ⟨P, hP⟩ := mem_mul_denP F f hf
  rw [clearP_of_toRF F f P hP, hP]

/-- **`clearP` is linear on the span**, as polynomials. -/
theorem clearP_span (F : List (Frac K)) (c : Fin F.length → ℚ) :
    ((clearP F (∑ i, (c i : Frac K) * F.get i) : Poly K) : Polynomial K) =
      ∑ i, Polynomial.C (c i : K) * ((clearP F (F.get i) : Poly K) : Polynomial K) := by
  apply clearP_of_toRF
  rw [Finset.sum_mul, ← Frac.toRFHom_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Frac.toRFHom_apply, Frac.toRF_mul, clearP_mem F _ (List.get_mem F i), map_mul,
    Frac.toRF_ratCast, RatFunc.algebraMap_C, map_ratCast]

/-- Coefficientwise. -/
theorem clearP_span_coeff (F : List (Frac K)) (c : Fin F.length → ℚ) (j : ℕ) :
    (clearP F (∑ i, (c i : Frac K) * F.get i)).coeff j =
      ∑ i, (c i : K) * (clearP F (F.get i)).coeff j := by
  rw [coeff_toPoly, clearP_span, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, coeff_toPoly]

theorem span_mul_denP (F : List (Frac K)) (c : Fin F.length → ℚ) :
    ((∑ i, (c i : Frac K) * F.get i) * Frac.ofP (denP F)).toRF =
      ι ((clearP F (∑ i, (c i : Frac K) * F.get i) : Poly K) : Polynomial K) := by
  rw [clearP_span, map_sum, Finset.sum_mul, ← Frac.toRFHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Frac.toRFHom_apply, Frac.toRF_mul, clearP_mem F _ (List.get_mem F i), map_mul,
    Frac.toRF_ratCast, RatFunc.algebraMap_C, map_ratCast]

/-- The degree bound. -/
theorem natDegree_le_degB (F : List (Frac K)) (f : Frac K) (hf : f ∈ F) :
    (clearP F f).natDegree ≤ degB F := by
  unfold degB
  suffices ∀ L : List (Frac K), f ∈ L →
      (clearP F f).natDegree ≤ (L.map fun g => (clearP F g).natDegree).foldr max 0 from this F hf
  intro L hL
  induction L with
  | nil => exact absurd hL List.not_mem_nil
  | cons g L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hL with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem coeff_eq_zero_of_degB (F : List (Frac K)) (i : Fin F.length) {j : ℕ} (hj : degB F < j) :
    (clearP F (F.get i)).coeff j = 0 := by
  rw [coeff_toPoly]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [← natDegree_toPoly]
  exact (natDegree_le_degB F _ (List.get_mem F i)).trans_lt hj

/-- A flattened list of lists of one length `w`. -/
theorem flatten_uniform {α : Type} (w : ℕ) (L : List (List α)) (hw : ∀ l ∈ L, l.length = w) :
    L.flatten.length = L.length * w ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < w) (h : j + w * i < L.flatten.length),
        L.flatten[j + w * i] = (L[i])[j]'(by rw [hw _ (List.getElem_mem hi)]; exact hj) := by
  induction L with
  | nil => exact ⟨by simp, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons l L ih =>
    have hl : l.length = w := hw l List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun l' h => hw l' (List.mem_cons_of_mem _ h)
    refine ⟨by simp [List.flatten_cons, ih1, hl, Nat.succ_mul, Nat.add_comm], ?_⟩
    intro i j hi hj h
    simp only [List.flatten_cons] at h ⊢
    rcases i with _ | i
    · simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [hl]; exact hj)
    · have h2 : j + w * (i + 1) = (j + w * i) + l.length := by rw [hl]; ring
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [h2]; omega)]
      have hi' : i < L.length := by simpa using hi
      simp only [h2, Nat.add_sub_cancel]
      exact ih2 i j hi' hj (by rw [ih1]; nlinarith)

theorem lowFam_props (F : List (Frac K)) :
    (lowFam F).length = F.length * (degB F + 1) ∧
      ∀ (i : Fin F.length) (j : Fin (degB F + 1)) (h : j.val + (degB F + 1) * i.val < (lowFam F).length),
        (lowFam F)[j.val + (degB F + 1) * i.val] = (clearP F (F.get i)).coeff j := by
  have hw : ∀ l ∈ F.map (fun f => (List.range (degB F + 1)).map fun j => (clearP F f).coeff j),
      l.length = degB F + 1 := by
    intro l hl
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hl
    simp
  obtain ⟨h1, h2⟩ := flatten_uniform (degB F + 1) _ hw
  refine ⟨by rw [lowFam, h1, List.length_map], fun i j h => ?_⟩
  have := h2 i j (by simp) j.2 (by rw [← lowFam]; exact h)
  simp only [lowFam]
  rw [this]
  simp

theorem lowFam_length (F : List (Frac K)) : (lowFam F).length = F.length * (degB F + 1) :=
  (lowFam_props F).1

/-- The coefficient vector on `lowFam F` that picks coefficient `j` of each member. -/
def pick (F : List (Frac K)) (c : Fin F.length → ℚ) (j : ℕ) : Fin (lowFam F).length → ℚ :=
  fun m => let p := finProdFinEquiv.symm (Fin.cast (lowFam_length F) m)
    if (p.2 : ℕ) = j then c p.1 else 0

theorem sum_lowFam {M : Type} [AddCommMonoid M] (F : List (Frac K))
    (g : Fin (lowFam F).length → M) :
    ∑ m, g m = ∑ i : Fin F.length, ∑ j : Fin (degB F + 1),
      g (Fin.cast (lowFam_length F).symm (finProdFinEquiv (i, j))) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (finProdFinEquiv.trans (finCongr (lowFam_length F).symm))
    (fun p => g (Fin.cast (lowFam_length F).symm (finProdFinEquiv p))) g (fun _ => rfl)).symm

theorem lowFam_get (F : List (Frac K)) (i : Fin F.length) (j : Fin (degB F + 1)) :
    (lowFam F).get (Fin.cast (lowFam_length F).symm (finProdFinEquiv (i, j))) =
      (clearP F (F.get i)).coeff j := by
  simp only [List.get_eq_getElem, Fin.val_cast, finProdFinEquiv_apply_val]
  exact (lowFam_props F).2 i j _

theorem pick_at (F : List (Frac K)) (c : Fin F.length → ℚ) (j : ℕ) (i : Fin F.length)
    (j' : Fin (degB F + 1)) :
    pick F c j (Fin.cast (lowFam_length F).symm (finProdFinEquiv (i, j'))) =
      if (j' : ℕ) = j then c i else 0 := by
  simp [pick]

/-- Coefficient `j ≤ degB F` of `clearP` on the span, as a span element of `lowFam F`. -/
theorem coeff_span_lowFam (F : List (Frac K)) (c : Fin F.length → ℚ) (j : ℕ) (hj : j ≤ degB F) :
    (clearP F (∑ i, (c i : Frac K) * F.get i)).coeff j =
      ∑ m, (pick F c j m : K) * (lowFam F).get m := by
  rw [clearP_span_coeff, sum_lowFam]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pick_at, lowFam_get]
  rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
  · simp
  · intro j' _ hne
    have : (j' : ℕ) ≠ j := fun h => hne (Fin.ext h)
    simp [this]
  · simp

/-- **S2.** -/
theorem fracFrame_lin (F : List (Frac K)) (c : Fin F.length → ℚ) :
    fracFrame F (∑ i, (c i : Frac K) * F.get i) = ∑ i, c i • fracFrame F (F.get i) := by
  funext idx
  have hidx := idx.2
  simp only [fracWidth] at hidx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fracFrame]
  by_cases hw : 0 < ConstSpan.width (lowFam F)
  · simp only [hw, ↓reduceDIte]
    have hj : idx.val / ConstSpan.width (lowFam F) ≤ degB F := by
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
      omega
    rw [coeff_span_lowFam F c _ hj, ConstSpan.frame_lin, Finset.sum_apply, sum_lowFam]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, pick_at, lowFam_get]
    rw [Finset.sum_eq_single ⟨_, Nat.lt_succ_of_le hj⟩]
    · simp
    · intro j' _ hne
      have : (j' : ℕ) ≠ idx.val / ConstSpan.width (lowFam F) := fun h => hne (Fin.ext h)
      simp [this]
    · simp
  · simp [hw]

/-- **S3.** -/
theorem fracFrame_inj (F : List (Frac K)) (c : Fin F.length → ℚ)
    (h : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0) : ∑ i, (c i : Frac K) * F.get i = 0 := by
  set a := ∑ i, (c i : Frac K) * F.get i with ha
  have hcoeff : ∀ j, (clearP F a).coeff j = 0 := by
    intro j
    by_cases hj : j ≤ degB F
    · rw [ha, coeff_span_lowFam F c j hj]
      apply ConstSpan.frame_inj (lowFam F) (pick F c j)
      rw [← coeff_span_lowFam F c j hj]
      funext k
      have hk := k.2
      have hidx : j * ConstSpan.width (lowFam F) + k.val < fracWidth F := by
        simp only [fracWidth]; nlinarith
      have := congrFun h ⟨_, hidx⟩
      simp only [fracFrame, Pi.zero_apply] at this
      have hw : 0 < ConstSpan.width (lowFam F) := by omega
      simp only [hw, ↓reduceDIte] at this
      have e1 : (j * ConstSpan.width (lowFam F) + k.val) / ConstSpan.width (lowFam F) = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hk, Nat.zero_add]
      have e2 : (j * ConstSpan.width (lowFam F) + k.val) % ConstSpan.width (lowFam F) = k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      simp only [e1, e2] at this
      exact this
    · rw [ha, clearP_span_coeff]
      exact Finset.sum_eq_zero fun i _ => by
        rw [coeff_eq_zero_of_degB F i (by omega), MulZeroClass.mul_zero]
  have hP : ((clearP F a : Poly K) : Polynomial K) = 0 := by
    ext j; rw [← coeff_toPoly, hcoeff, Polynomial.coeff_zero]
  have h2 := span_mul_denP F c
  rw [← ha, hP, map_zero, Frac.toRF_mul, Frac.toRF_ofP, RatFn.toRatFunc_ofPoly] at h2
  have hD : ι ((denP F : Poly K) : Polynomial K) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (denP_monic F).ne_zero
  apply Frac.toRF_injective
  rw [Frac.toRF_zero]
  exact (mul_eq_zero.mp h2).resolve_right hD

end FracSpan


/-- **D2.** The instance-valued construction. -/
@[reducible] def fracSpan {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] :
    ConstSpan (Frac K) where
  width := fracWidth
  frame := fracFrame
  frame_lin := fracFrame_lin
  frame_inj := fracFrame_inj

end Risch.S2
