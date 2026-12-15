import Risch.GC.C5.Sound

/-!
# ADR 0065 C5b-2: HC2 from `goodRedC` (common to both routes)

`goodRedC p … = true` needs `redMC p mc = some _`, so every entry of C1's multiplication table is `p`-integral (HC2).
This is the only part of `goodRedC` that steps 2–4 read under either route's shared setting.
-/

open CompPoly Risch.GC

namespace Risch.GC.C5b

local notation "tp" => CPolynomial.toPoly

theorem mapM_isSome {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, l', h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some l'' =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨b, ha⟩
        · exact mapM_isSome f l l'' hl x hx

variable (q : ℕ) [Fact q.Prime]

theorem redP_den {a : Poly ℚ} {a' : Poly (ZMod q)} (h : Risch.GC.C5.redP q a = some a') (l : ℕ) :
    ((((tp a).coeff l).den : ℕ) : ZMod q) ≠ 0 := by
  unfold Risch.GC.C5.redP at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  cases hm : ((List.range (a.natDegree + 1)).map a.coeff).mapM (Risch.GC.C5.redRat q) with
  | none => simp [hm] at h
  | some cs =>
    rw [show (tp a).coeff l = a.coeff l from (CPolynomial.coeff_toPoly a l).symm]
    by_cases hl : l < a.natDegree + 1
    · obtain ⟨y, hy⟩ := mapM_isSome _ _ cs hm (a.coeff l) (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)
      unfold Risch.GC.C5.redRat at hy
      split_ifs at hy with hd
      exact hd
    · have : a.coeff l = 0 := (CPolynomial.coeff_toPoly a l).trans
        (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega))
      rw [this]; simp

theorem getD_den_L (l : List (Poly ℚ)) (l' : List (Poly (ZMod q))) (h : l.mapM (Risch.GC.C5.redP q) = some l')
    (k m : ℕ) : ((((tp (l.getD k 0)).coeff m).den : ℕ) : ZMod q) ≠ 0 := by
  rcases lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨y, hy⟩ := mapM_isSome _ _ _ h _ (List.getElem_mem hk)
    exact redP_den q hy m
  · rw [List.getD_eq_default _ _ hk]; simp

theorem getD_den_M (A : List (List (Poly ℚ))) (A' : List (List (Poly (ZMod q))))
    (h : A.mapM (Risch.GC.C5.redL q) = some A') (j k m : ℕ) :
    ((((tp ((A.getD j []).getD k 0)).coeff m).den : ℕ) : ZMod q) ≠ 0 := by
  rcases lt_or_ge j A.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨y, hy⟩ := mapM_isSome _ _ _ h _ (List.getElem_mem hj)
    exact getD_den_L q _ y hy k m
  · rw [List.getD_eq_default _ _ hj]; simp

theorem getD_den_3 (T : List (List (List (Poly ℚ)))) (T' : List (List (List (Poly (ZMod q)))))
    (h : T.mapM (Risch.GC.C5.redM q) = some T') (i j k m : ℕ) :
    ((((tp (((T.getD i []).getD j []).getD k 0)).coeff m).den : ℕ) : ZMod q) ≠ 0 := by
  rcases lt_or_ge i T.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨y, hy⟩ := mapM_isSome _ _ _ h _ (List.getElem_mem hi)
    exact getD_den_M q _ y hy j k m
  · rw [List.getD_eq_default _ _ hi]; simp

/-- **HC2 from `goodRedC`**: every coefficient of every table entry is `q`-integral. -/
theorem table_den {C : Curve ℚ} {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hgood : Risch.GC.C5.goodRedC q C B mc Bi mci δ = true) (i j k l : ℕ) :
    ((((tp (m3 mc i j k)).coeff l).den : ℕ) : ZMod q) ≠ 0 := by
  cases h3 : Risch.GC.C5.redM3 q mc.m with
  | some m3' => exact getD_den_3 q mc.m m3' h3 i j k l
  | none =>
    exfalso
    obtain ⟨-, -, mc', -, -, hmc, -⟩ := Risch.GC.C5.goodRedC_sound q C B mc Bi mci δ hgood
    unfold Risch.GC.C5.redMC at hmc
    rw [h3] at hmc
    cases h1 : Risch.GC.C5.redL q mc.one <;> rw [h1] at hmc <;> cases hmc

end Risch.GC.C5b
