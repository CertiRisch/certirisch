import Risch.G0F.Hom

/-!
# ADR 0031 (G0-F), stage F1: S1b `evalAll_realize`, S2 `annihilated`

The checked evaluation in `A` reads in every realization as the realization's own values: each
base as `rᵢ^{qᵢ}`, the integrand as `srcVal`. Inverse witnesses (`u·v = 1` in `A`) read as
inverses. Then the checker's product of the factors at the integrand, zero in `A`, is zero in `L`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Risch.Run Risch.G0
open scoped Differential

universe u

section Field

variable {L : Type u} [Field L] [Differential L] (ev : Lvl 0 →+* L) (r : ℕ → L)

lemma toL_toBase : ∀ (j : ℕ) (a : AW) (c : Lvl 0), AW.toBase? j a = some c →
    AW.toL ev r j a = ev c
  | 0, a, c, h => by
    simp only [AW.toBase?, Option.some.injEq] at h
    simp [AW.toL, h]
  | j + 1, a, c, h => by
    rw [toL_succ]
    simp only [AW.toBase?] at h
    split_ifs at h with hz
    simp only [List.all_eq_true] at hz
    cases hu : a.coeffs j with
    | nil =>
      rw [hu] at h
      simp only [List.getD_nil] at h
      rw [levFrom_nil, ← toL_toBase j _ c h, toL_zero]
    | cons c0 us =>
      rw [hu] at hz h
      simp only [List.getD_cons_zero] at h
      rw [levFrom_cons, levFrom_succ, toL_toBase j c0 c h]
      have hz' : ∀ x ∈ us, AW.isZero j x = true := fun x hx => hz x (by simpa using hx)
      have : levFrom (AW.toL ev r j) (r j) 0 us = 0 := by
        clear hu h hz
        suffices ∀ n, levFrom (AW.toL ev r j) (r j) n us = 0 from this 0
        induction us with
        | nil => intro n; simp [levFrom_nil]
        | cons x us ih =>
          intro n
          rw [levFrom_cons, toL_isZero ev r j x (hz' x (by simp)),
            ih (fun y hy => hz' y (by simp [hy])) (n + 1)]
          ring
      rw [this]; ring

lemma toL_npow (qs : ℕ → ℕ) (bs : List AW) (j : ℕ)
    (hmul : ∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b)
    (e : AW) (k : ℕ) : AW.toL ev r j (AW.npow qs bs j e k) = AW.toL ev r j e ^ k := by
  unfold AW.npow
  suffices ∀ (n : ℕ) (acc : AW), AW.toL ev r j ((List.range n).foldl
      (fun acc _ => AW.mul qs bs j acc e) acc) = AW.toL ev r j acc * AW.toL ev r j e ^ n by
    rw [this, toL_one, one_mul]
  intro n
  induction n with
  | zero => intro acc; simp
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hmul, ih, pow_succ]
    ring

/-- **The evaluation of an expression reads as its value.** At level `j`, with the bases below `j`
reading as `rᵢ^{qᵢ}` (`qᵢ ≥ 1`), a successful run of `evalA` (any witnesses) gives an element that
reads as `evalL x r`. -/
lemma evalA_sound (qs : ℕ → ℕ) (bs : List AW) (j : ℕ) (hq : ∀ i < j, 1 ≤ qs i)
    (hb : ∀ i < j, AW.toL ev r i (bs.getD i (AW.zero i)) = r i ^ qs i) :
    ∀ (e : RExpr) (ws ws' : List AW) (v : AW),
      (e.evalA qs bs j).run ws = some (v, ws') →
        AW.toL ev r j v = e.evalL (ev (Lvl.x 0)) r := by
  have H := toL_hom ev r qs bs j hq hb
  obtain ⟨hadd, hmul, hconst, hgen, -, -⟩ := H
  intro e
  induction e with
  | x =>
    intro ws ws' v h
    simp only [RExpr.evalA, StateT.run_pure, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [← h.1, hconst]; rfl
  | rat q =>
    intro ws ws' v h
    simp only [RExpr.evalA, StateT.run_pure, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [← h.1, hconst, map_ratCast]; rfl
  | add a b iha ihb =>
    intro ws ws' v h
    simp only [RExpr.evalA, StateT.run_bind, StateT.run_pure] at h
    match ha : (a.evalA qs bs j).run ws, h with
    | some (va, ws1), h =>
      match hb' : (b.evalA qs bs j).run ws1, h with
      | some (vb, ws2), h =>
        simp only [ha, hb', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, hadd, iha _ _ _ ha, ihb _ _ _ hb']; rfl
      | none, h => simp [ha, hb'] at h
    | none, h => simp [ha] at h
  | neg a iha =>
    intro ws ws' v h
    simp only [RExpr.evalA, StateT.run_bind, StateT.run_pure] at h
    match ha : (a.evalA qs bs j).run ws, h with
    | some (va, ws1), h =>
      simp only [ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, toL_neg, iha _ _ _ ha]; rfl
    | none, h => simp [ha] at h
  | mul a b iha ihb =>
    intro ws ws' v h
    simp only [RExpr.evalA, StateT.run_bind, StateT.run_pure] at h
    match ha : (a.evalA qs bs j).run ws, h with
    | some (va, ws1), h =>
      match hb' : (b.evalA qs bs j).run ws1, h with
      | some (vb, ws2), h =>
        simp only [ha, hb', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, hmul, iha _ _ _ ha, ihb _ _ _ hb']; rfl
      | none, h => simp [ha, hb'] at h
    | none, h => simp [ha] at h
  | pow a k iha =>
    intro ws ws' v h
    simp only [RExpr.evalA, StateT.run_bind, StateT.run_pure] at h
    match ha : (a.evalA qs bs j).run ws, h with
    | some (va, ws1), h =>
      simp only [ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, toL_npow ev r qs bs j hmul, iha _ _ _ ha]; rfl
    | none, h => simp [ha] at h
  | root i =>
    intro ws ws' v h
    simp only [RExpr.evalA] at h
    split_ifs at h with hi
    · simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, hgen i hi]; rfl
    · simp [StateT.run, failure, StateT.failure] at h
  | inv a iha =>
    intro ws ws' v h
    simp only [RExpr.evalA, StateT.run_bind] at h
    match ha : (a.evalA qs bs j).run ws, h with
    | some (va, ws1), h =>
      simp only [ha, Option.bind_eq_bind, Option.bind_some] at h
      have hva := iha _ _ _ ha
      simp only [RExpr.evalL]
      cases hc : AW.toBase? j va with
      | some c =>
        rw [hc] at h
        simp only at h
        split_ifs at h with hc0
        · simp [StateT.run, failure, StateT.failure] at h
        · simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, hconst, map_inv₀, ← toL_toBase ev r j va c hc, hva]
      | none =>
        rw [hc] at h
        simp only at h
        cases ws1 with
        | nil =>
          simp [StateT.run, get, getThe, MonadStateOf.get, StateT.get, failure, bind,
            StateT.bind] at h
          simp [StateT.failure] at h
        | cons u rest =>
          simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
          split_ifs at h with hz
          · simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]
            have h1 := toL_isZero ev r j _ hz
            rw [hadd, hmul, hconst, map_neg, map_one] at h1
            have hprod : AW.toL ev r j u * AW.toL ev r j va = 1 := by linear_combination h1
            rw [← hva]
            exact (eq_inv_of_mul_eq_one_left hprod)
          · simp [StateT.run, failure, StateT.failure] at h
    | none, h => simp [ha] at h

lemma toL_foldl_mul (qs : ℕ → ℕ) (bs : List AW) (j : ℕ)
    (hmul : ∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b) :
    ∀ (l : List AW) (acc : AW), AW.toL ev r j (l.foldl (AW.mul qs bs j) acc) =
      AW.toL ev r j acc * (l.map (AW.toL ev r j)).prod
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, toL_foldl_mul qs bs j hmul l, hmul, List.map_cons, List.prod_cons]; ring

/-- The bases, node by node: after `m` nodes, `m` bases, each reading as `rᵢ^{qᵢ}`. -/
lemma basesOf_realize (nodes : List Node) (hq : ∀ i < nodes.length, 1 ≤ qsOf nodes i)
    (hrad : ∀ i < nodes.length,
      r i ^ qsOf nodes i = (nodes.getD i default).base.evalL (ev (Lvl.x 0)) r) :
    ∀ m, m ≤ nodes.length → ∀ (ws ws' : List AW) (bs : List AW),
      ((List.range m).foldlM (fun bs k => do
          let b ← (nodes.getD k default).base.evalA (qsOf nodes) bs k
          pure (bs ++ [b])) ([] : List AW) : StateT (List AW) Option (List AW)).run ws =
        some (bs, ws') →
      bs.length = m ∧ ∀ i < m, AW.toL ev r i (bs.getD i (AW.zero i)) = r i ^ qsOf nodes i
  | 0, _, ws, ws', bs, h => by
    simp only [List.range_zero, List.foldlM_nil, StateT.run_pure, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | m + 1, hm, ws, ws', bs, h => by
    rw [List.range_succ, List.foldlM_append] at h
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at h
    simp only [StateT.run_bind] at h
    match h0 : ((List.range m).foldlM (fun bs k => do
          let b ← (nodes.getD k default).base.evalA (qsOf nodes) bs k
          pure (bs ++ [b])) ([] : List AW) : StateT (List AW) Option (List AW)).run ws, h with
    | some (bs0, ws1), h =>
      obtain ⟨hlen, hval⟩ := basesOf_realize nodes hq hrad m (by omega) ws ws1 bs0 h0
      simp only [h0, Option.bind_eq_bind, Option.bind_some, StateT.run_bind, StateT.run_pure,
        Option.pure_def] at h
      match hb : ((nodes.getD m default).base.evalA (qsOf nodes) bs0 m).run ws1, h with
      | some (b, ws2), h =>
        simp only [hb, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        have hbv := evalA_sound ev r (qsOf nodes) bs0 m (fun i hi => hq i (by omega))
          (fun i hi => hval i hi) _ _ _ _ hb
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [List.getD_append _ _ _ _ (by omega)]; exact hval i hi
        · rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero,
            hbv, hrad i (by omega)]
      | none, h => simp [hb] at h
    | none, h => simp [h0] at h

end Field

section Real

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S1b (the evaluation reads the realization).** With well-formed nodes and the bases and the
integrand evaluating in `A` (all witnesses used), in every realization the bases read as
`rᵢ^{qᵢ}` and the integrand as `srcVal`. -/
theorem evalAll_realize {inp : G0FInput} {invs : List AW} {bs : List AW} {e : AW}
    (h : (evalAll inp).run invs = some ((bs, e), []))
    (hwf : (List.range inp.nodes.length).all (fun i => decide (2 ≤ qsOf inp.nodes i) &&
      decide ((inp.nodes.getD i default).base.refs ≤ i)) = true)
    (R : G0FRealization inp C L) :
    (∀ i < inp.nodes.length, AW.toL R.ev R.r i (bs.getD i (AW.zero i)) =
      R.r i ^ qsOf inp.nodes i) ∧
    AW.toL R.ev R.r inp.nodes.length e = R.srcVal := by
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hq : ∀ i < inp.nodes.length, 1 ≤ qsOf inp.nodes i := fun i hi => by
    have := (hwf i hi).1; omega
  have hrad : ∀ i < inp.nodes.length, R.r i ^ qsOf inp.nodes i =
      (inp.nodes.getD i default).base.evalL (R.ev (Lvl.x 0)) R.r := R.rad
  simp only [evalAll, StateT.run_bind, StateT.run_pure] at h
  match h0 : (basesOf inp.nodes).run invs, h with
  | some (bs0, ws1), h =>
    simp only [h0, Option.bind_eq_bind, Option.bind_some] at h
    match he : (inp.f.evalA (qsOf inp.nodes) bs0 inp.nodes.length).run ws1, h with
    | some (e0, ws2), h =>
      simp only [he, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      obtain ⟨-, hval⟩ := basesOf_realize R.ev R.r inp.nodes hq hrad inp.nodes.length le_rfl
        invs ws1 bs0 h0
      exact ⟨hval, evalA_sound R.ev R.r (qsOf inp.nodes) bs0 inp.nodes.length hq hval _ _ _ _ he⟩
    | none, h => simp [he] at h
  | none, h => simp [h0] at h

/-- **S2 (every branch lands on a certified factor).** A passing certificate: in every
realization, the integrand's value is a root of one of the factors. (From S1 and S1b.) -/
theorem annihilated {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)
    (R : G0FRealization inp C L) : ∃ fa ∈ c.factors, fa.evalAt R.ev R.srcVal = 0 := by
  simp only [checkG0F, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hwf, -⟩, -⟩, hm⟩ := hc
  split at hm
  · rename_i bs e hrun
    simp only [Bool.and_eq_true, List.all_eq_true] at hm
    obtain ⟨hz, -⟩ := hm
    obtain ⟨hval, hsrc⟩ := evalAll_realize hrun hwf R
    have hq : ∀ i < inp.nodes.length, 1 ≤ qsOf inp.nodes i := by
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact fun i hi => by have := (hwf i hi).1; omega
    obtain ⟨-, hmul, -, -, hpoly, -⟩ := toL_hom R.ev R.r (qsOf inp.nodes) bs inp.nodes.length hq hval
    have h0 := toL_isZero R.ev R.r _ _ hz
    rw [toL_foldl_mul R.ev R.r _ bs _ hmul, toL_one, one_mul, List.map_map] at h0
    obtain ⟨y, hy, hy0⟩ := List.prod_eq_zero_iff.mp h0 |> fun h => List.mem_map.mp h
    refine ⟨y, hy, ?_⟩
    simp only [Function.comp_apply, hpoly, hsrc] at hy0
    exact hy0
  · simp at hm

end Real

end Risch.G0F
