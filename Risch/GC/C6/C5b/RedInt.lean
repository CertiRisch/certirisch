import Risch.GC.C6.Prime

/-!
# ADR 0065 C6-7b (C5b over `K`, a copy per D-C6b-1 (a)) — from C5b-2: HC2 from `goodRedCK`

`goodRedCK R … = true` needs `redMCK R mc = some _`, so every coefficient of every entry of C1's
multiplication table passes `R.isInt`, and so (`R.Realizes σ`) has `‖σ c‖ ≤ 1` (HC2).

Departure from the ℚ copy (`Risch.GC.C5b.table_den`): over `ℚ` integrality is "the denominator is a unit
mod `p`", which holds under any `σ : ℚ →+* ℚ_p`; over `K` it is `R.isInt`, read through `hR` only.
So the conclusion is the norm bound itself, and the callers' `norm_le_of_den σ _ (table_den …)` becomes
`table_norm R hR …`.
-/

open CompPoly Risch Risch.GC Risch.GC.K

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K]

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

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
include hR

theorem redPK_norm {a : Poly K} {a' : Poly (ZMod R.p)} (h : Risch.GC.C6.redPK R a = some a') (l : ℕ) :
    ‖σ ((tp a).coeff l)‖ ≤ 1 := by
  unfold Risch.GC.C6.redPK at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  cases hm : ((List.range (a.natDegree + 1)).map a.coeff).mapM (Risch.GC.C6.redRatK R) with
  | none => simp [hm] at h
  | some cs =>
    rw [show (tp a).coeff l = a.coeff l from (CPolynomial.coeff_toPoly a l).symm]
    by_cases hl : l < a.natDegree + 1
    · obtain ⟨y, hy⟩ := mapM_isSome _ _ cs hm (a.coeff l) (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)
      unfold Risch.GC.C6.redRatK at hy
      split_ifs at hy with hd
      exact (hR.isInt_iff _).1 hd
    · have : a.coeff l = 0 := (CPolynomial.coeff_toPoly a l).trans
        (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega))
      rw [this]; simp

theorem getD_norm_L (l : List (Poly K)) (l' : List (Poly (ZMod R.p))) (h : l.mapM (Risch.GC.C6.redPK R) = some l')
    (k m : ℕ) : ‖σ ((tp (l.getD k 0)).coeff m)‖ ≤ 1 := by
  rcases lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨y, hy⟩ := mapM_isSome _ _ _ h _ (List.getElem_mem hk)
    exact redPK_norm R hR hy m
  · rw [List.getD_eq_default _ _ hk]; simp

theorem getD_norm_M (A : List (List (Poly K))) (A' : List (List (Poly (ZMod R.p))))
    (h : A.mapM (Risch.GC.C6.redLK R) = some A') (j k m : ℕ) :
    ‖σ ((tp ((A.getD j []).getD k 0)).coeff m)‖ ≤ 1 := by
  rcases lt_or_ge j A.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨y, hy⟩ := mapM_isSome _ _ _ h _ (List.getElem_mem hj)
    exact getD_norm_L R hR _ y hy k m
  · rw [List.getD_eq_default _ _ hj]; simp

theorem getD_norm_3 (T : List (List (List (Poly K)))) (T' : List (List (List (Poly (ZMod R.p)))))
    (h : T.mapM (Risch.GC.C6.redMK R) = some T') (i j k m : ℕ) :
    ‖σ ((tp (((T.getD i []).getD j []).getD k 0)).coeff m)‖ ≤ 1 := by
  rcases lt_or_ge i T.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨y, hy⟩ := mapM_isSome _ _ _ h _ (List.getElem_mem hi)
    exact getD_norm_M R hR _ y hy j k m
  · rw [List.getD_eq_default _ _ hi]; simp

/-- **HC2 from `goodRedCK`**: every coefficient of every table entry is `σ`-integral. -/
theorem table_norm {C : Curve K} {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (i j k l : ℕ) :
    ‖σ ((tp (m3 mc i j k)).coeff l)‖ ≤ 1 := by
  cases h3 : Risch.GC.C6.redM3K R mc.m with
  | some m3' => exact getD_norm_3 R hR mc.m m3' h3 i j k l
  | none =>
    exfalso
    have hmc : Risch.GC.C6.redMCK R mc = none := by
      unfold Risch.GC.C6.redMCK
      rw [h3]
      cases Risch.GC.C6.redLK R mc.one <;> rfl
    unfold Risch.GC.C6.goodRedCK at hgood
    rw [hmc] at hgood
    split at hgood <;> simp_all

end Risch.GC.C5b.OverK
