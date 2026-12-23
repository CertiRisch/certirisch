
namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b Risch.S2 Risch.TB
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
/-- **The builder's step is accepted** (ADR 0008 S5's `decide_good` over `K`, reports not checked). -/
theorem decideK_good {sub : List (ExprK K)} {s : St K} {p : ℕ} (hT : IsRegularTowerK s.T)
    (hp : s.get p = none) {node : ExprK K} (hn : sub[p]? = some node)
    (hch : ∀ c ∈ node.children, ∃ v, s.get (posOf sub c) = some v) :
    DecideGoodK sub s p (decideK sub s p) := by
  have hp' : (s.get p).isSome = false := by rw [hp]; rfl
  unfold decideK
  cases node with
  | x =>
    simp only [hn]
    exact ⟨s.set p (LvlK.x s.n), by unfold visitOne; simp [hp', hn, pure, Except.pure], hT⟩
  | cst c =>
    simp only [hn]
    exact ⟨s.set p (LvlK.cst s.n c), by unfold visitOne; simp [hp', hn, pure, Except.pure], hT⟩
  | add b c =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    obtain ⟨vc, hc⟩ := hch c (by simp [ExprK.children])
    simp only [hn]
    exact ⟨s.set p (vb + vc), by unfold visitOne; simp [hp', hn, St.getE, hb, hc, bind,
      Except.bind, pure, Except.pure], hT⟩
  | mul b c =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    obtain ⟨vc, hc⟩ := hch c (by simp [ExprK.children])
    simp only [hn]
    exact ⟨s.set p (vb * vc), by unfold visitOne; simp [hp', hn, St.getE, hb, hc, bind,
      Except.bind, pure, Except.pure], hT⟩
  | neg b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn]
    exact ⟨s.set p (-vb), by unfold visitOne; simp [hp', hn, St.getE, hb, bind, Except.bind,
      pure, Except.pure, Functor.map, Except.map], hT⟩
  | inv b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : vb = 0
    · simp only [h0, ite_true, throw, throwThe, MonadExceptOf.throw]; trivial
    · simp only [h0, ite_false]
      exact ⟨s.set p vb⁻¹, by unfold visitOne; simp [hp', hn, St.getE, hb, h0, bind,
        Except.bind, pure, Except.pure], hT⟩
  | zpow b k =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : k < 0 ∧ vb = 0
    · rw [if_pos h0]; trivial
    · rw [if_neg h0]
      exact ⟨s.set p (vb ^ k), by unfold visitOne; simp [hp', hn, St.getE, hb, h0, bind,
        Except.bind, pure, Except.pure], hT⟩
  | exp b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    cases hs : spanQK s.T.w (s.T.D vb) with
    | none =>
      simp only
      refine ⟨s.push (.exp vb) p, by unfold visitOne; simp [hp', hn, St.getE, hb, bind,
        Except.bind, pure, Except.pure, Functor.map, Except.map], ?_⟩
      exact (stepCheckK_spec s.T hT (.exp vb)).1.mp (by simp [stepCheckK, stepFromK, stepTargetK, hs])
    | some r =>
      simp only
      have hr := (spanQK_spec _ _).1 r hs
      obtain ⟨q, hq⟩ := constOfK_of_const hT (D_expConstK s.T vb r hr)
      have hfq := constOfK_spec hq
      have hq' : constOfK ((denL r : LvlK K s.n) * vb - combZ (vecOf ((List.finRange s.n).map
          fun j => ((denL r : ℚ) * r j).num) s.n) s.T.theta) = some q := hq
      rw [hq']
      simp only
      split_ifs with hq0 hN1
      · trivial
      · refine ⟨s.set p (radProdK (vecOf (kListK r) s.n) s.T.rad), ?_, hT⟩
        have hq00 : q = 0 := not_not.mp hq0
        have hid : vb = combZ (vecOf (kListK r) s.n) s.T.theta := by
          rw [hq00, hN1] at hfq
          have : LvlK.cst s.n (0 : K) = 0 := by
            have := constOfK_spec (constOfK_cst (K := K) s.n 0)
            simpa using (map_zero (LvlK.cst (K := K) s.n))
          rw [this, Nat.cast_one, one_mul] at hfq
          exact (sub_eq_zero.mp hfq.symm)
        unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure]
        change (if (1 : ℕ) ≠ 1 then _ else _) = _
        simp only [ne_eq, not_true_eq_false, ite_false]
        have hlen' : ((List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num).length = s.n :=
          kListK_length r
        have hid' : vb = combZ (vecOf ((List.finRange s.n).map
            fun j => ((denL r : ℚ) * r j).num) s.n) s.T.theta := hid
        rw [if_neg (not_not.mpr hlen'), if_neg (not_not.mpr hid')]
        rfl
      · trivial
  | log b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : vb = 0
    · rw [if_pos h0]; trivial
    rw [if_neg h0]
    cases hs : spanQK s.T.w (s.T.D vb / vb) with
    | none =>
      simp only
      refine ⟨s.push (.log vb h0) p, ?_, ?_⟩
      · unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure, dif_neg h0]
      · exact (stepCheckK_spec s.T hT (.log vb h0)).1.mp
          (by simp [stepCheckK, stepFromK, stepTargetK, hs])
    | some r =>
      simp only
      have hr := (spanQK_spec _ _).1 r hs
      obtain ⟨κ, hκ⟩ := constOfK_of_const hT (D_logConstK s.T vb h0 r hr)
      have hfκ := constOfK_spec hκ
      have hκ' : constOfK (vb ^ denL r / radProdK (vecOf ((List.finRange s.n).map
          fun j => ((denL r : ℚ) * r j).num) s.n) s.T.rad) = some κ := hκ
      rw [hκ']
      simp only
      have hR := (logDeriv_radProdKS s.T (vecOf (kListK r) s.n) s.T.rad
        fun i => (TowerK.rad_specS s.T i).1).1
      split_ifs with hκ1 hN1
      · trivial
      · refine ⟨s.set p (combZ (vecOf (kListK r) s.n) s.T.theta), ?_, hT⟩
        have hid : vb = radProdK (vecOf (kListK r) s.n) s.T.rad := by
          have h1 : κ = 1 := not_not.mp hκ1
          rw [h1, hN1] at hfκ
          have : LvlK.cst s.n (1 : K) = 1 := map_one _
          rw [this, pow_one] at hfκ
          exact (div_eq_one_iff_eq hR).mp hfκ.symm
        unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure]
        change (if (1 : ℕ) ≠ 1 then _ else _) = _
        simp only [ne_eq, not_true_eq_false, ite_false]
        have hlen' : ((List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num).length = s.n :=
          kListK_length r
        have hid' : vb = radProdK (vecOf ((List.finRange s.n).map
            fun j => ((denL r : ℚ) * r j).num) s.n) s.T.rad := hid
        rw [if_neg (not_not.mpr hlen'), if_neg (not_not.mpr hid')]
        rfl
      · trivial

end Risch.M2I
