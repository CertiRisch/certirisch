import Risch.S2b.RadReal

/-!
# ADR 0064 N1-S4: the mirror's denominators

`NodeRel` records, at each visited position, what the mirror's denominator is: `1`, a constant's
canonical denominator, or a product or power of its children's pairs. The mirrored walk establishes
it at every visit (`mwalk_rel`), alongside the simulation; (F2) reads it at the realized values.
-/

namespace Risch.S2b.RadDyn
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I
variable {m : ℕ} {D : List ℕ}

/-- **The mirror's denominator at a visited position**, by node and annotation: `1`, a constant's
canonical denominator, or a product/power of the children's pairs. -/
def NodeRel (σ : List (FQ m)) (L : List (LedgerE (FQ m))) (sub : List (ExprK (FQ m))) (s : MSt m D)
    (p : ℕ) (a : AnnC (FQ m)) : Prop :=
  ∃ ab, s.get p = some ab ∧
    let den := fun (y : FQ m) => LvlK.cst s.n (spToFQ (m := m) (repCanon y).d.val)
    match sub[p]?, a with
    | some .x, .plain => wpEmb ab.2 = 1
    | some (.cst c), .plain => wpEmb ab.2 = den c
    | some (.add b c), .plain => ∃ x y, s.get (posOf sub b) = some x ∧ s.get (posOf sub c) = some y ∧
        wpEmb ab.2 = wpEmb x.2 * wpEmb y.2
    | some (.mul b c), .plain => ∃ x y, s.get (posOf sub b) = some x ∧ s.get (posOf sub c) = some y ∧
        wpEmb ab.2 = wpEmb x.2 * wpEmb y.2
    | some (.neg b), .plain => ∃ x, s.get (posOf sub b) = some x ∧ wpEmb ab.2 = wpEmb x.2
    | some (.inv b), .plain => ∃ x, s.get (posOf sub b) = some x ∧ wpEmb ab.2 = wpEmb x.1
    | some (.zpow b z), .plain => ∃ x, s.get (posOf sub b) = some x ∧
        wpEmb ab.2 = if 0 ≤ z then wpEmb x.2 ^ z.toNat else wpEmb x.1 ^ z.natAbs
    | some (.log _), .genL h => wpEmb ab.2 = den h
    | some (.exp _), .genE _ _ _ mm => wpEmb ab.2 = den (combB σ L mm)
    | some (.exp _), .rwE _ mm => wpEmb ab.2 = den (combB σ L mm)
    | some (.log _), .rwL N _ mm => wpEmb ab.2 = den ((combA σ L mm - 0) / (N : FQ m))
    | _, _ => False

theorem MSt.get_set_old {s : MSt m D} {p q : ℕ} {ab : WP m D s.n × WP m D s.n} {x : WP m D s.n × WP m D s.n}
    (h : s.get q = some x) : (s.set p ab).get q = some x := by
  unfold MSt.get at h ⊢
  show ((s.val ++ [(p, ab)]).find? (·.1 = q)).map (·.2) = _
  rw [List.find?_append]
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv => rw [hf] at h; simpa using h

theorem MSt.get_set_new {s : MSt m D} {p : ℕ} {ab : WP m D s.n × WP m D s.n} (h : s.get p = none) :
    (s.set p ab).get p = some ab := by
  unfold MSt.get at h ⊢
  show ((s.val ++ [(p, ab)]).find? (·.1 = p)).map (·.2) = _
  rw [List.find?_append]
  rw [Option.map_eq_none_iff] at h
  rw [h]; simp

theorem MSt.get_push_old {s : MSt m D} {st : StepK ↥(subD m D) s.n} {p q : ℕ}
    {f : WP m D (s.n + 1) × WP m D (s.n + 1)} {x : WP m D s.n × WP m D s.n} (h : s.get q = some x) :
    (s.push st p f).get q = some (WP.up x.1, WP.up x.2) := by
  unfold MSt.get at h ⊢
  show (((s.val.map fun pv => (pv.1, (WP.up pv.2.1, WP.up pv.2.2))) ++ [(p, f)]).find? (·.1 = q)).map (·.2) = _
  rw [List.find?_append, List.find?_map]
  have hcomp : ((fun x : ℕ × WP m D (s.n + 1) × WP m D (s.n + 1) => decide (x.1 = q)) ∘
      fun pv : ℕ × WP m D s.n × WP m D s.n => (pv.1, (WP.up pv.2.1, WP.up pv.2.2))) =
      fun x => decide (x.1 = q) := rfl
  rw [hcomp]
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rfl

theorem MSt.get_push_new {s : MSt m D} {st : StepK ↥(subD m D) s.n} {p : ℕ}
    {f : WP m D (s.n + 1) × WP m D (s.n + 1)} (h : s.get p = none) : (s.push st p f).get p = some f := by
  unfold MSt.get at h ⊢
  show (((s.val.map fun pv => (pv.1, (WP.up pv.2.1, WP.up pv.2.2))) ++ [(p, f)]).find? (·.1 = p)).map (·.2) = _
  rw [List.find?_append, List.find?_map]
  have hcomp : ((fun x : ℕ × WP m D (s.n + 1) × WP m D (s.n + 1) => decide (x.1 = p)) ∘
      fun pv : ℕ × WP m D s.n × WP m D s.n => (pv.1, (WP.up pv.2.1, WP.up pv.2.2))) =
      fun x => decide (x.1 = p) := rfl
  rw [hcomp]
  rw [Option.map_eq_none_iff] at h
  rw [h]; simp

variable {σ : List (FQ m)} {L : List (LedgerE (FQ m))} {sub : List (ExprK (FQ m))}

theorem NodeRel.keep_set {s : MSt m D} {p q : ℕ} {a : AnnC (FQ m)} {ab : WP m D s.n × WP m D s.n}
    (h : NodeRel σ L sub s q a) : NodeRel σ L sub (s.set p ab) q a := by
  obtain ⟨x, hx, hr⟩ := h
  refine ⟨x, MSt.get_set_old hx, ?_⟩
  revert hr
  split <;> intro hr
  all_goals first
    | exact hr
    | (obtain ⟨x', y', hx', hy', he⟩ := hr; exact ⟨x', y', MSt.get_set_old hx', MSt.get_set_old hy', he⟩)
    | (obtain ⟨x', hx', he⟩ := hr; exact ⟨x', MSt.get_set_old hx', he⟩)

theorem up_cst_spToFQ {n : ℕ} (y : FQ m) :
    LvlK.up (LvlK.cst n (spToFQ (m := m) (repCanon y).d.val)) =
      LvlK.cst (n + 1) (spToFQ (m := m) (repCanon y).d.val) := rfl

theorem NodeRel.keep_push {s : MSt m D} {st : StepK ↥(subD m D) s.n} {p q : ℕ} {a : AnnC (FQ m)}
    {f : WP m D (s.n + 1) × WP m D (s.n + 1)} (h : NodeRel σ L sub s q a) :
    NodeRel σ L sub (s.push st p f) q a := by
  obtain ⟨x, hx, hr⟩ := h
  refine ⟨(WP.up x.1, WP.up x.2), MSt.get_push_old hx, ?_⟩
  revert hr
  split <;> intro hr
  all_goals first
    | trivial
    | (show wpEmb (WP.up x.2) = _; rw [wpEmb_up, hr]; first | rfl | exact map_one _)
    | (obtain ⟨x', y', hx', hy', he⟩ := hr
       refine ⟨_, _, MSt.get_push_old hx', MSt.get_push_old hy', ?_⟩
       show wpEmb (WP.up x.2) = wpEmb (WP.up x'.2) * wpEmb (WP.up y'.2)
       rw [wpEmb_up, wpEmb_up, wpEmb_up, he, map_mul])
    | (obtain ⟨x', hx', he⟩ := hr
       refine ⟨_, MSt.get_push_old hx', ?_⟩
       first
         | (show wpEmb (WP.up x.2) = wpEmb (WP.up x'.2); rw [wpEmb_up, wpEmb_up, he])
         | (show wpEmb (WP.up x.2) = wpEmb (WP.up x'.1); rw [wpEmb_up, wpEmb_up, he])
         | (show wpEmb (WP.up x.2) = if _ then wpEmb (WP.up x'.2) ^ _ else wpEmb (WP.up x'.1) ^ _
            rw [wpEmb_up, wpEmb_up, wpEmb_up, he]
            split_ifs <;> exact map_pow _ _ _))

theorem constWP_den {G n : ℕ} {y : FQ m} {ab : WP m D n × WP m D n}
    (h : constWP (D := D) canonRep G n y = some ab) :
    wpEmb ab.2 = LvlK.cst n (spToFQ (m := m) (repCanon y).d.val) := by
  obtain ⟨-, -, r, hr, -, hb, -, -⟩ := constWP_spec canonRep G y h
  rw [rep?_canonRep] at hr
  cases hr
  exact hb

/-- **A fresh visit establishes `NodeRel` at its position.** -/
theorem NodeRel.step (G : ℕ) {s s' : MSt m D} {p : ℕ} {a : AnnC (FQ m)} (hG : MGood (D.length + G) s)
    (hfresh : s.get p = none) (hv : mvisitW canonRep G σ L sub s p a = some s') :
    NodeRel σ L sub s' p a := by
  have hwf : ∀ {q : ℕ} {x : WP m D s.n × WP m D s.n}, s.get q = some x →
      WfV (D.length + G) x.1 ∧ WfV (D.length + G) x.2 := fun hx => ⟨(hG.get hx).1, (hG.get hx).2.1⟩
  unfold mvisitW at hv
  simp only [Option.bind_eq_bind] at hv
  cases hn : sub[p]? with
  | none => rw [hn] at hv; cases hv
  | some node =>
    rw [hn, Option.bind_some] at hv
    unfold NodeRel
    split at hv
    all_goals try simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    · subst hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      show wpEmb (WP.cst _ 1 : WP m D s.n) = 1
      rw [wpEmb_cst, mapF_one']
    · obtain ⟨ab, hab, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      exact constWP_den hab
    · obtain ⟨x, hx, y, hy, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      exact ⟨x, y, MSt.get_set_old hx, MSt.get_set_old hy,
        (wpEmb_fadd (hwf hx).1 (hwf hx).2 (hwf hy).1 (hwf hy).2).2⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      exact ⟨x, y, MSt.get_set_old hx, MSt.get_set_old hy, wpEmb_mul (hwf hx).2 (hwf hy).2⟩
    · obtain ⟨x, hx, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      exact ⟨x, MSt.get_set_old hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      exact ⟨x, MSt.get_set_old hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      refine ⟨x, MSt.get_set_old hx, ?_⟩
      split_ifs with hz
      · exact wpEmb_pow (hwf hx).2 _
      · exact wpEmb_pow (hwf hx).1 _
    · obtain ⟨x, -, w, -, hv⟩ := hv
      split_ifs at hv
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨hc, hhc, rfl⟩ := hv
      refine ⟨_, MSt.get_push_new hfresh, ?_⟩
      simp only [hn]
      have hw2 := (constWP_spec canonRep G _ hhc).2.1
      show wpEmb (WP.mul (WP.cst _ 1) hc.2) = _
      rw [wpEmb_mul (wf_cst _ _) hw2, wpEmb_cst, mapF_one', one_mul]
      exact constWP_den hhc
    · obtain ⟨x, -, w, -, cb, hcb, rfl⟩ := hv
      refine ⟨_, MSt.get_push_new hfresh, ?_⟩
      simp only [hn]
      exact constWP_den hcb
    · obtain ⟨cb, hcb, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      exact constWP_den hcb
    · obtain ⟨lam, hlam, rfl⟩ := hv
      refine ⟨_, MSt.get_set_new hfresh, ?_⟩
      simp only [hn]
      have hw2 := (constWP_spec canonRep G _ hlam).2.1
      show wpEmb (WP.mul (WP.cst _ 1) lam.2) = _
      rw [wpEmb_mul (wf_cst _ _) hw2, wpEmb_cst, mapF_one', one_mul]
      exact constWP_den hlam
    · cases hv

theorem NodeRel.keep_visit (G : ℕ) {s s' : MSt m D} {p q : ℕ} {a a' : AnnC (FQ m)}
    (hv : mvisitW canonRep G σ L sub s p a = some s') (h : NodeRel σ L sub s q a') :
    NodeRel σ L sub s' q a' := by
  unfold mvisitW at hv
  simp only [Option.bind_eq_bind] at hv
  cases hn : sub[p]? with
  | none => rw [hn] at hv; cases hv
  | some node =>
    rw [hn, Option.bind_some] at hv
    split at hv
    all_goals try simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    all_goals first
      | (subst hv; exact h.keep_set)
      | (obtain ⟨_, -, rfl⟩ := hv; exact h.keep_set)
      | (obtain ⟨_, -, _, -, rfl⟩ := hv; exact h.keep_set)
      | (obtain ⟨_, -, _, -, _, -, rfl⟩ := hv; exact h.keep_push)
      | (obtain ⟨_, -, _, -, hv⟩ := hv
         split_ifs at hv
         simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
         obtain ⟨_, -, rfl⟩ := hv
         exact h.keep_push)
      | cases hv

/-- **The mirrored walk establishes `NodeRel` at every visit** (with the simulation's conclusions). -/
theorem mwalk_rel (G : ℕ) :
    ∀ (vs : List (ℕ × AnnC (FQ m))) (done : List (ℕ × AnnC (FQ m))) (s : MSt m D) (c' : StC (FQ m))
      (sh : List (FQ m)),
      MGood (D.length + G) s → (∀ qa ∈ done, NodeRel σ L sub s qa.1 qa.2) →
      (∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h) →
      vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) (embSt s sh) = .ok c' →
      (∀ v ∈ D, towerFreeOfVar canonRep v c'.T = true) → (∀ x ∈ c'.sh, x = 0) →
      ∃ s', vs.foldlM (fun s pa => mvisitW canonRep G σ L sub s pa.1 pa.2) s = some s' ∧
        embSt s' c'.sh = c' ∧ MGood (D.length + G) s' ∧
        (∀ qa ∈ done ++ vs, NodeRel σ L sub s' qa.1 qa.2) ∧
        ∀ qa ∈ vs, ∀ h, qa.2 = .genL h → h = 0
  | [], done, s, c', sh, hG, hd, _, h, _, _ => by
    cases h; exact ⟨s, rfl, rfl, hG, by simpa using hd, fun _ h => by simp at h⟩
  | pa :: vs, done, s, c', sh, hG, hd, hw, h, hT, hsh => by
    obtain ⟨c1, h1, h2⟩ := foldlM_ok_cons _ _ _ _ _ h
    obtain ⟨hnone, hV⟩ := visitC_ok (hw pa List.mem_cons_self) h1
    have hfresh : s.get pa.1 = none := by
      rw [embSt_get] at hnone
      cases hs : s.get pa.1 with
      | none => rfl
      | some x => rw [hs] at hnone; cases hnone
    have hw' : ∀ x ∈ vs, ∀ u h, x.2 ≠ .genW u h := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    obtain ⟨t2, l2, e2⟩ := walk_mono vs c1 c' hw' h2
    obtain ⟨-, l1, e1⟩ := visited_mono hV
    have hsh1 : ∀ x ∈ sh, x = 0 := fun x hx => hsh x (by
      rw [e2, e1]; exact List.mem_append_left _ (List.mem_append_left _ hx))
    obtain ⟨s1, hs1, he1, hG1⟩ := mvisit_sim G hG hsh1 hV fun v hv => t2 v (hT v hv)
    have hd1 : ∀ qa ∈ done ++ [pa], NodeRel σ L sub s1 qa.1 qa.2 := by
      intro qa hqa
      rcases List.mem_append.mp hqa with hqa | hqa
      · exact (hd qa hqa).keep_visit G hs1
      · rw [List.mem_singleton] at hqa; subst hqa
        exact NodeRel.step G hG hfresh hs1
    rw [← he1] at h2
    obtain ⟨s', hs', he', hG', hr, hz⟩ := mwalk_rel G vs (done ++ [pa]) s1 c' c1.sh hG1 hd1 hw' h2 hT hsh
    have hzero : ∀ qa ∈ pa :: vs, ∀ h, qa.2 = .genL h → h = 0 := by
      intro qa hqa h hq
      rcases List.mem_cons.mp hqa with rfl | hqa
      · rw [hq] at hV
        cases hV with
        | genL b vb hv0 h' hn hb =>
          apply hsh
          rw [e2]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      · exact hz qa hqa h hq
    refine ⟨s', ?_, he', hG', fun qa hqa => hr qa (by simpa using hqa), hzero⟩
    rw [List.foldlM_cons, hs1]
    exact hs'

/-! ## (F2): the denominators read as nonzero -/

theorem walk_val_visited {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {vs : List (ℕ × AnnC K)} {s : StC K}
    (hW : ∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h) (h : walkC σ L sub vs = .ok s) :
    ∀ q ∈ s.val.map Prod.fst, ∃ a, (q, a) ∈ vs := by
  refine walkC_induction' (fun s : StC K => ∀ q ∈ s.val.map Prod.fst, ∃ a, (q, a) ∈ vs)
    (fun q hq => by cases hq) ?_ hW h
  intro s p a s' hpa _ hV hQ q hq
  rw [hV.fst_eq.1] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hQ q hq
  · rw [List.mem_singleton.mp hq]; exact ⟨a, hpa⟩

section Core
variable {m : ℕ} {D : List ℕ} {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  {L' : Type} [Field L']

/-- **(F2), the combinatorial core.** For a reading `Φ` of the final level that is multiplicative on a
set containing every mirror value, reads each visited value as its subterm's value, and is nonzero on
the relevant constants' canonical denominators: every visited denominator reads as nonzero. -/
theorem den_read_ne_zero (σ : List (FQ m)) (Lg : List (LedgerE (FQ m))) (ι : K₀ → FQ m)
    (hι : Function.Injective ι) (e₀ : ExprK K₀) (vs : List (ℕ × AnnC (FQ m))) (s : MSt m D) (V : ℕ)
    (hG : MGood V s) (hrel : ∀ qa ∈ vs, NodeRel σ Lg (e₀.mapC ι).subterms s qa.1 qa.2)
    (hz : ∀ qa ∈ vs, ∀ h, qa.2 = .genL h → h = 0)
    (hcov : ∀ t ∈ e₀.subterms, ∃ a, (posOf (e₀.mapC ι).subterms (t.mapC ι), a) ∈ vs)
    (ev : ExprK K₀ → L') (A : Set (LvlK (FQ m) s.n)) (Φ : LvlK (FQ m) s.n → L')
    (hA : ∀ P : WP m D s.n, wpEmb P ∈ A) (hAv : ∀ q ab, s.get q = some ab → wpEmb ab.1 / wpEmb ab.2 ∈ A)
    (hAmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hΦmul : ∀ a ∈ A, ∀ b ∈ A, Φ (a * b) = Φ a * Φ b)
    (hΦ1 : Φ 1 = 1)
    (hΦv : ∀ q ab, s.get q = some ab → Φ (wpEmb ab.1 / wpEmb ab.2) = ev (e₀.subterms.getD q .x))
    (hinv : ∀ b, ExprK.inv b ∈ e₀.subterms → ev b ≠ 0)
    (hzpow : ∀ b z, ExprK.zpow b z ∈ e₀.subterms → z < 0 → ev b ≠ 0)
    (hcst : ∀ y, (∃ c₀, y = ι c₀) ∨ y = 0 ∨ (∃ mm, y = combB σ Lg mm) ∨
      (∃ (mm : List ℤ) (N : ℕ), y = (combA σ Lg mm - 0) / (N : FQ m)) →
      Φ (LvlK.cst s.n (spToFQ (m := m) (repCanon y).d.val)) ≠ 0) :
    ∀ t ∈ e₀.subterms, ∀ ab, s.get (posOf (e₀.mapC ι).subterms (t.mapC ι)) = some ab →
      Φ (wpEmb ab.2) ≠ 0 := by
  have hsub : (e₀.mapC ι).subterms = e₀.subterms.map (ExprK.mapC ι) := subterms_mapC hι e₀
  have hpos : ∀ t, posOf (e₀.mapC ι).subterms (t.mapC ι) = posOf e₀.subterms t := fun t => by
    rw [hsub]; exact posOf_map hι _ t
  have hnode : ∀ t ∈ e₀.subterms, (e₀.mapC ι).subterms[posOf (e₀.mapC ι).subterms (t.mapC ι)]? =
      some (t.mapC ι) := fun t ht =>
    getElem?_posOf (by rw [hsub]; exact List.mem_map_of_mem ht)
  have hev : ∀ t ∈ e₀.subterms, e₀.subterms.getD (posOf (e₀.mapC ι).subterms (t.mapC ι)) .x = t :=
    fun t ht => by rw [hpos]; exact SF.getD_posOf ht
  -- a child's numerator reads as its value times its denominator
  have hnum : ∀ q ab, s.get q = some ab → Φ (wpEmb ab.1) = ev (e₀.subterms.getD q .x) * Φ (wpEmb ab.2) := by
    intro q ab hq
    have hne := (hG.get hq).2.2
    have he : wpEmb ab.1 = (wpEmb ab.1 / wpEmb ab.2) * wpEmb ab.2 := (div_mul_cancel₀ _ hne).symm
    rw [he, hΦmul _ (hAv q ab hq) _ (hA _), hΦv q ab hq]
  have hpow : ∀ a ∈ A, ∀ k : ℕ, a ^ k ∈ A ∧ Φ (a ^ k) = Φ a ^ k := by
    intro a ha k
    induction k with
    | zero =>
      have h1 := hA (WP.cst 0 1 : WP m D s.n)
      rw [wpEmb_cst, mapF_one'] at h1
      exact ⟨by simpa using h1, by simp [hΦ1]⟩
    | succ k ih => exact ⟨by rw [pow_succ]; exact hAmul _ ih.1 _ ha, by rw [pow_succ, hΦmul _ ih.1 _ ha, ih.2, pow_succ]⟩
  intro t ht
  induction t with
  | x =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    rw [hr, hΦ1]; exact one_ne_zero
  | cst c₀ =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    rw [hr]; exact hcst _ (Or.inl ⟨c₀, rfl⟩)
  | add b c ihb ihc =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    obtain ⟨x, y, hx, hy, he⟩ := hr
    have hb := ExprK.child_mem_subterms (c := b) ht (by simp [ExprK.children])
    have hc := ExprK.child_mem_subterms (c := c) ht (by simp [ExprK.children])
    rw [he, hΦmul _ (hA _) _ (hA _)]
    exact mul_ne_zero (ihb hb x hx) (ihc hc y hy)
  | mul b c ihb ihc =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    obtain ⟨x, y, hx, hy, he⟩ := hr
    have hb := ExprK.child_mem_subterms (c := b) ht (by simp [ExprK.children])
    have hc := ExprK.child_mem_subterms (c := c) ht (by simp [ExprK.children])
    rw [he, hΦmul _ (hA _) _ (hA _)]
    exact mul_ne_zero (ihb hb x hx) (ihc hc y hy)
  | neg b ihb =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    obtain ⟨x, hx, he⟩ := hr
    have hb := ExprK.child_mem_subterms (c := b) ht (by simp [ExprK.children])
    rw [he]; exact ihb hb x hx
  | inv b ihb =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    obtain ⟨x, hx, he⟩ := hr
    have hb := ExprK.child_mem_subterms (c := b) ht (by simp [ExprK.children])
    rw [he, hnum _ x hx, hev b hb]
    exact mul_ne_zero (hinv b ht) (ihb hb x hx)
  | zpow b z ihb =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    obtain ⟨x, hx, he⟩ := hr
    have hb := ExprK.child_mem_subterms (c := b) ht (by simp [ExprK.children])
    rw [he]
    split_ifs with hz0
    · rw [(hpow _ (hA _) _).2]; exact pow_ne_zero _ (ihb hb x hx)
    · rw [(hpow _ (hA _) _).2, hnum _ x hx, hev b hb]
      exact pow_ne_zero _ (mul_ne_zero (hzpow b z ht (by omega)) (ihb hb x hx))
  | exp b _ =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    · rw [hr]; exact hcst _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
    · rw [hr]; exact hcst _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  | log b _ =>
    intro ab hab
    obtain ⟨a, ha⟩ := hcov _ ht
    obtain ⟨ab', hab', hr⟩ := hrel _ ha
    rw [hab] at hab'; cases hab'
    simp only [hnode _ ht] at hr
    cases a <;> simp only [ExprK.mapC] at hr
    · rename_i h
      rw [hr, hz _ ha h rfl]; exact hcst _ (Or.inr (Or.inl rfl))
    · rw [hr]; exact hcst _ (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))

end Core


end Risch.S2b.RadDyn
