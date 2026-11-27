import Risch.TB.Fuel

/-!
# ADR 0055, stage 2: L1 + L7 (the builder never answers `internal` on pass 1's descent-free certificate)

Exit `"genE: ledger"`: `spanQS` on a zero target returns the zero vector (`spanQS_zero`), so the
second try (`solveZ … 0`, pass 1 has no shifts) always succeeds (`solveZ_zero`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.Linear

theorem solve_zero {K : Type*} [Field K] [DecidableEq K] :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K), solve m n A 0 = .inl 0
  | m, 0, A => by
    unfold solve
    have : findFin (fun i : Fin m => (0 : Fin m → K) i ≠ 0) = none := by
      cases h : findFin (fun i : Fin m => (0 : Fin m → K) i ≠ 0) with
      | none => rfl
      | some i => exact absurd (findFin_some h) (by simp)
    rw [this]
  | 0, n + 1, A => by unfold solve; rfl
  | m + 1, n + 1, A => by
    unfold solve
    split
    · have h0 := solve_zero (m + 1) n (fun i j => A i j.succ)
      erw [h0]; simp only [Sum.inl.injEq]; funext j; cases j using Fin.cases <;> rfl
    · rename_i p _
      simp only [Pi.zero_apply, mul_zero, sub_zero]
      have h0 := solve_zero m n
        (fun i j => A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ)
      erw [h0]
      simp only [Sum.inl.injEq, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_div]
      funext j; cases j using Fin.cases <;> rfl

section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **`spanQS` on a zero target returns the zero vector** (exit 3, the lead 2026-11-27). -/
theorem spanQS_zero {k m : ℕ} (g : Fin m → LvlK K k) : spanQS g 0 = some 0 := by
  set rows := flatQS k (Fin.snoc g 0 : Fin (m + 1) → LvlK K k) with hrows
  set A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray with hA
  set b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray with hb
  have hspan : spanQS g 0 = match Linear.solveArr rows.length m A b with
      | .inl x => some (Linear.Arr.toVec m x)
      | .inr _ => none := rfl
  have hbv : Linear.Arr.toVec rows.length b = fun i => (rows.get i) (Fin.last m) := by
    funext i
    simp [Linear.Arr.toVec, hb, Array.getD_eq_getD_getElem?, List.get_eq_getElem]
  have hlast : ∀ row ∈ rows, row (Fin.last m) = 0 := by
    have h4 := flatQS_spec k (Fin.snoc g 0 : Fin (m + 1) → LvlK K k) (Fin.snoc 0 1)
    rw [combQK_snocS] at h4
    have hz : combQK (0 : Fin m → ℚ) g + ((1 : ℚ) : LvlK K k) * 0 = 0 := by simp [combQK]
    intro row hrow
    have := (h4.mp hz) row hrow
    rw [Fin.sum_univ_castSucc] at this
    simpa using this
  have hb0 : Linear.Arr.toVec rows.length b = 0 := by
    rw [hbv]; funext i; exact hlast _ (List.get_mem _ _)
  have he := Linear.solveArr_eq rows.length m A b
  rw [hb0, solve_zero] at he
  rw [hspan]
  cases hs : Linear.solveArr rows.length m A b with
  | inl x => rw [hs] at he; simp only [Sum.map_inl, Sum.inl.injEq] at he; simp only [he]
  | inr y => rw [hs] at he; simp at he

/-- The ledger's integral solution for a zero target exists (exit `"genE: ledger"`'s second try). -/
theorem solveZ_zero (σ : List K) (L : List (LedgerE K)) :
    solveZ σ L 0 = some ((List.finRange (L.map (·.a σ)).length).map fun _ => 0) := by
  unfold solveZ
  dsimp only
  rw [show (LvlK.cst 0 (0 : K)) = 0 from map_zero _, spanQS_zero]
  simp
end


/-! ## L7: the walk does not see ledger entries appended after a visit -/

section Prefix

open CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem zip_append_of_le {α β : Type} : ∀ (L R : List α) (m : List β), m.length ≤ L.length →
    (L ++ R).zip m = L.zip m
  | [], R, [], _ => by simp
  | [], R, _ :: _, h => by simp at h
  | a :: L, R, [], _ => by simp
  | a :: L, R, b :: m, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.cons.injEq, true_and]
    exact zip_append_of_le L R m (by simpa using h)

theorem natDegree_one' {R : Type} [Field R] [DecidableEq R] : (1 : CPolynomial R).natDegree = 0 := by
  have := natDegree_C (R := R) 1
  first | (rw [show (1 : CPolynomial R) = C 1 from rfl]; exact this) | (simpa using this)

theorem constOfK_cst : ∀ (n : ℕ) (c : K), constOfK (LvlK.cst n c) = some c
  | 0, c => by
    have hn : (show Frac K from LvlK.cst 0 c).1.num = C c := rfl
    have hd : (show Frac K from LvlK.cst 0 c).1.den = 1 := rfl
    unfold constOfK
    simp only [hn, hd, natDegree_C, natDegree_one', coeff_C, coeff_one, ite_true, div_one, and_self]
  | n + 1, c => by
    have hn : (show Frac (LvlK K n) from LvlK.cst (n + 1) c).1.num = C (LvlK.cst n c) := rfl
    have hd : (show Frac (LvlK K n) from LvlK.cst (n + 1) c).1.den = 1 := rfl
    unfold constOfK
    simp only [hn, hd, natDegree_C, natDegree_one', coeff_C, coeff_one, ite_true, div_one, and_self,
      constOfK_cst n c]

theorem visitC_of_visited {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hg : s.get p = none) (hv : VisitedC σ L sub s p a s') :
    visitC σ L sub s p a = .ok s' := by
  have hg' : (s.get p).isSome = false := by simp [hg]
  cases hv with
  | x hn => simp [visitC, hg', hn, pure, Except.pure]
  | cst c hn => simp [visitC, hg', hn, pure, Except.pure]
  | add b c vb vc hn hb hc =>
    simp [visitC, hg', hn, StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | mul b c vb vc hn hb hc =>
    simp [visitC, hg', hn, StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | neg b vb hn hb =>
    simp [visitC, hg', hn, StC.getE, hb, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | inv b vb hn hb h0 =>
    simp [visitC, hg', hn, StC.getE, hb, h0, bind, Except.bind, pure, Except.pure]
  | zpow b z vb hn hb h0 =>
    have : ¬(z < 0 ∧ vb = 0) := fun h => h0 h.1 h.2
    simp [visitC, hg', hn, StC.getE, hb, this, bind, Except.bind, pure, Except.pure]
  | genL b vb hv0 h hn hb =>
    simp [visitC, hg', hn, StC.getE, hb, hv0, bind, Except.bind, pure, Except.pure]
  | genE b vb d c q m hn hb hd hl hq =>
    obtain ⟨h1, h2, h3⟩ := hl
    simp [visitC, hg', hn, StC.getE, hb, hd, h1, h2, h3, hq, bind, Except.bind, pure, Except.pure, map_mul]
  | rwE b vb k m q hn hb hl hvq hq =>
    obtain ⟨h1, h2, h3⟩ := hl
    have hc : constOfK (vb - combZ (vecOf k s.n) s.T.theta) = some q := by
      rw [hvq, add_sub_cancel_left]; exact constOfK_cst _ _
    simp [visitC, hg', hn, StC.getE, hb, h1, h2, h3, hc, hq, bind, Except.bind, pure, Except.pure]
  | rwL b vb N k m hn hb hv0 hN hl hpow =>
    obtain ⟨h1, h2, h3⟩ := hl
    have hp : npowB vb N = LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad := by
      rw [npowB_eq]; exact hpow
    simp [visitC, hg', hn, StC.getE, hb, hv0, hN, h1, h2, h3, hp, bind, Except.bind, pure, Except.pure,
      map_sub, map_div₀]


theorem VisitedC.append {σ : List K} {L : List (LedgerE K)} (R : List (LedgerE K)) {sub : List (ExprK K)}
    {s s' : StC K} {p : ℕ} {a : AnnC K} (hv : VisitedC σ L sub s p a s') :
    VisitedC σ (L ++ R) sub s p a s' := by
  have key : ∀ m : List ℤ, m.length ≤ L.length →
      combA σ (L ++ R) m = combA σ L m ∧ combB σ (L ++ R) m = combB σ L m ∧
        absEven (L ++ R) m = absEven L m := fun m hm =>
    ⟨by simp [combA, zip_append_of_le L R m hm], by simp [combB, zip_append_of_le L R m hm],
      by simp [absEven, zip_append_of_le L R m hm]⟩
  have hlen : ∀ (k m : List ℤ), lenOK s L k m → lenOK s (L ++ R) k m := by
    rintro k m ⟨h1, h2, h3⟩
    exact ⟨h1, by simp; omega, by rw [(key m h2).2.2]; exact h3⟩
  cases hv with
  | x hn => exact .x hn
  | cst c hn => exact .cst c hn
  | add b c vb vc hn hb hc => exact .add b c vb vc hn hb hc
  | mul b c vb vc hn hb hc => exact .mul b c vb vc hn hb hc
  | neg b vb hn hb => exact .neg b vb hn hb
  | inv b vb hn hb h0 => exact .inv b vb hn hb h0
  | zpow b z vb hn hb h0 => exact .zpow b z vb hn hb h0
  | genL b vb hv0 h hn hb => exact .genL b vb hv0 h hn hb
  | genE b vb d c q m hn hb hd hl hq =>
    obtain ⟨hA, hB, -⟩ := key m hl.2.1
    have := VisitedC.genE (σ := σ) (L := L ++ R) b vb d c q m hn hb hd (hlen c m hl) (by rw [hA]; exact hq)
    rwa [hB] at this
  | rwE b vb k m q hn hb hl hvq hq =>
    obtain ⟨hA, hB, -⟩ := key m hl.2.1
    have := VisitedC.rwE (σ := σ) (L := L ++ R) b vb k m q hn hb (hlen k m hl) hvq (by rw [hA]; exact hq)
    rwa [hB] at this
  | rwL b vb N k m hn hb hv0 hN hl hpow =>
    obtain ⟨hA, hB, -⟩ := key m hl.2.1
    have := VisitedC.rwL (σ := σ) (L := L ++ R) b vb N k m hn hb hv0 hN (hlen k m hl) (by rw [hB]; exact hpow)
    rwa [hA] at this

/-- **A visit does not see ledger entries appended after it** (L7). -/
theorem visitC_append' {σ : List K} {L : List (LedgerE K)} (R : List (LedgerE K))
    {sub : List (ExprK K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (h : visitC σ L sub s p a = .ok s') : visitC σ (L ++ R) sub s p a = .ok s' := by
  by_cases hw : ∃ u hh, a = .genW u hh
  · obtain ⟨u, hh, rfl⟩ := hw
    simpa [visitC] using h
  · push Not at hw
    obtain ⟨hg, hv⟩ := visitC_ok (fun u hh => hw u hh) h
    exact visitC_of_visited hg (hv.append R)

end Prefix

end Risch.TB
