import Risch.Analytic.QI.ConicDefs

/-!
# ADR 0076 §18: one square root `√q`, the theorems (CQ-S1 to S5; signed by the lead, 2026-12-24)

`conic_compose` (CQ-S1), `conic_notElementary_on` (CQ-S2), `conic_printed_on` (CQ-S3), `conic_segOK` (CQ-S5). CQ-S4, the sign of `r`, is a
clause of `ConicAt`. The proofs were first written by the reviewer of the draft, from §16's.
-/

set_option autoImplicit false
namespace Risch.Analytic.Conic
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.ArcG0 Risch.Analytic.AC1 Risch.M2I Filter Topology

theorem right_nearC {q : DExpr} {w : ParamW} (hw : checkRightC q w = true) {x : ℝ} (hq : q.DefinedAt e0 x)
    (hpos : 0 < q.val e0 x) (hS : (w.S).DefinedAt (envQ q x) x) :
    DifferentiableAt ℝ (sigC q w) x ∧ (∀ᶠ t in 𝓝[≠] x, (w.X).val e0 (sigC q w t) = t) ∧
      (∀ᶠ t in 𝓝[≠] x, (w.Y).val e0 (sigC q w t) = envQ q t 0) ∧ RatY w.X = true ∧ RatY w.Y = true ∧ RatY q = true ∧
      RatY w.S = true ∧ DifferentiableAt ℝ (fun t => envQ q t 0) x := by
  unfold checkRightC at hw
  split at hw
  · simp at hw
  rename_i qx hqx
  split at hw
  swap
  · simp at hw
  rename_i Sxy hSxy
  split at hw
  swap
  · simp at hw
  rename_i xs ys hxs hys
  simp only [Bool.and_eq_true, eqR, decide_eq_true_eq, RatFn.equiv_iff] at hw
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hw
  have rq := ratY_evalR q qx hqx
  have du : DifferentiableAt ℝ (fun t => q.val e0 t) x := rat_cont rq hq
  have dy : DifferentiableAt ℝ (fun t => envQ q t 0) x := by
    simp only [envQ, ite_true]; exact du.sqrt hpos.ne'
  have hu' : ∀ᶠ t in 𝓝[≠] x, q.val e0 t = ev t qx.toRatFunc :=
    evalR_val (env := fun _ _ => 0) (Eventually.of_forall fun t => (ev_X t).symm)
      (Eventually.of_forall fun t => by simp [ev_zero]) q qx hqx
  have hy : ∀ᶠ t in 𝓝[≠] x, (envQ q t 0) ^ 2 = ev t qx.toRatFunc := by
    filter_upwards [nhdsWithin_le_nhds (du.continuousAt.eventually (lt_mem_nhds hpos)), hu'] with t h1 h2
    simp only [envQ, ite_true]; rw [Real.sq_sqrt h1.le, h2]
  have hσ := evalQY_val (env := envQ q) hy (fun _ => rfl) w.S Sxy hSxy
  have rS := ratY_evalQY w.S Sxy hSxy
  refine ⟨ratY_diff differentiableAt_id dy w.S rS hS, ?_, ?_, ratY_composeQY _ _ hxs, ratY_composeQY _ _ hys, rq, rS, dy⟩
  · filter_upwards [composeQY_val hy hσ (env := fun _ => 0) w.X xs hxs] with t h
    show (w.X).val (fun _ => 0) ((w.S).val (envQ q t) t) = t
    rw [h, rd, e1, e2, sVar, ev_X, RatFn.toRatFunc_zero, ev_zero]; ring
  · filter_upwards [composeQY_val hy hσ (env := fun _ => 0) w.Y ys hys] with t h
    show (w.Y).val (fun _ => 0) ((w.S).val (envQ q t) t) = envQ q t 0
    rw [h, rd, e3, e4, RatFn.toRatFunc_zero, ev_zero, RatFn.toRatFunc_one, ev_one]; ring

theorem cR {q : DExpr} {w : ParamW} (hw : checkConic q w = true) : checkRightC q w = true := by
  simp only [checkConic, Bool.and_eq_true] at hw; exact hw.2

theorem compose_ne {q : DExpr} {w : ParamW} (hw : checkRightC q w = true) (f g : ℝ → ℝ) (G : ℝ → ℝ) (x : ℝ)
    (hq : q.DefinedAt e0 x) (hpos : 0 < q.val e0 x) (hS : (w.S).DefinedAt (envQ q x) x)
    (hX : (w.X).DefinedAt e0 (sigC q w x))
    (hg : g (sigC q w x) = f ((w.X).val e0 (sigC q w x)) * deriv (fun s => (w.X).val e0 s) (sigC q w x))
    (hG : HasDerivAt G (g (sigC q w x)) (sigC q w x)) :
    HasDerivAt (G ∘ sigC q w) (f x) x ∧ deriv (fun s => (w.X).val e0 s) (sigC q w x) ≠ 0 := by
  obtain ⟨dS, h1, -, rX, -⟩ := right_nearC hw hq hpos hS
  exact compose_core dS.hasDerivAt (rat_cont rX hX).hasDerivAt h1 hg hG

theorem sameV_rat {a b : DExpr} (h : sameV a b = true) : RatY a = true ∧ RatY b = true := by
  unfold sameV at h
  split at h
  · rename_i h1 h2; exact ⟨ratY_evalR a _ h1, ratY_evalR b _ h2⟩
  · simp at h

theorem findR_some {l : List (DExpr × DExpr)} {a : DExpr} {b : DExpr × DExpr} (h : findR l a = some b) :
    b ∈ l ∧ sameV a b.1 = true := ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

structure AtC (q : DExpr) (w : ParamW) (rs : RootW) (s : ℝ) : Prop where
  rq : RatY q = true
  hX : (w.X).DefinedAt e0 s
  hY : (w.Y).DefinedAt e0 s
  pos : 0 < (w.Y).val e0 s
  curve : (w.Y).val e0 s ^ 2 = q.val e0 ((w.X).val e0 s)
  hq : q.DefinedAt e0 ((w.X).val e0 s)
  hrs : ∀ p ∈ rs.rad ++ rs.arc, p.1.DefinedAt e0 ((w.X).val e0 s) ∧ p.2.DefinedAt e0 ((w.X).val e0 s) ∧ 0 < p.2.val e0 ((w.X).val e0 s)
  hred : ∀ t ∈ rs.red, t.DefinedAt e0 s

/-- **The lemma:** the argument written agrees with the raw one wherever both are defined. -/
theorem argT_spec {rs : RootW} {raw : DExpr} {s : ℝ} (hd : raw.DefinedAt e0 s) (h : ∀ t ∈ rs.red, t.DefinedAt e0 s) :
    (argT rs raw).DefinedAt e0 s ∧ (argT rs raw).val e0 s = raw.val e0 s := by
  unfold argT
  cases hf : rs.red.find? (fun t => sameV raw t) with
  | none => exact ⟨hd, rfl⟩
  | some t =>
    have ht := h t (List.mem_of_find?_eq_some hf)
    exact ⟨ht, (sameV_val (by simpa using List.find?_some hf) hd ht).symm⟩

theorem argT_rat {rs : RootW} {raw : DExpr} : argT rs raw = raw ∨ RatY (argT rs raw) = true := by
  unfold argT
  cases hf : rs.red.find? (fun t => sameV raw t) with
  | none => exact .inl rfl
  | some t => exact .inr (sameV_rat (by simpa using List.find?_some hf)).2

theorem red_rat {q : DExpr} {rs : RootW} (hr : checkRoots q rs = true) : ∀ t ∈ rs.red, RatY t = true := by
  simp only [checkRoots, Bool.and_eq_true, List.all_eq_true] at hr
  intro t ht
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hr.2 t ht)
  exact ratY_evalR t v hv

theorem rad_rat {q : DExpr} {rs : RootW} (hr : checkRoots q rs = true) :
    ∀ p ∈ rs.rad ++ rs.arc, RatY p.1 = true ∧ RatY p.2 = true := by
  simp only [checkRoots, Bool.and_eq_true, List.all_eq_true] at hr
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · have := sameV_rat (hr.1.1 p h); simp only [RatY, Bool.and_eq_true] at this; exact ⟨this.1, this.2.2.1⟩
  · have := sameV_rat (hr.1.2 p h); simp only [circ, RatY, Bool.and_eq_true] at this; exact ⟨this.1.2.1, this.2.2.1⟩

theorem rootS_spec {w : ParamW} {s : ℝ} {r : DExpr} (rr : RatY r = true) (hX : (w.X).DefinedAt e0 s) (hY : (w.Y).DefinedAt e0 s)
    (hr : r.DefinedAt e0 ((w.X).val e0 s)) :
    (rootS w r).DefinedAt e0 s ∧ (rootS w r).val e0 s = r.val e0 ((w.X).val e0 s) * (w.Y).val e0 s := by
  obtain ⟨a, b⟩ := uX_spec hX r rr hr
  unfold rootS
  split
  · rename_i h; refine ⟨hY, ?_⟩
    unfold isOne at h; split at h
    · simp only [beq_iff_eq] at h; subst h; simp [DExpr.val]
    · simp at h
  · exact ⟨⟨a, hY⟩, by simp only [DExpr.val, b]⟩

theorem fwdC_spec {q : DExpr} {w : ParamW} {rs : RootW} {s : ℝ} (hr : checkRoots q rs = true) (h : AtC q w rs s) :
    ∀ e : DExpr, Plain e = true → e.DefinedAt e0 ((w.X).val e0 s) →
      (fwdC w rs e).DefinedAt e0 s ∧ (fwdC w rs e).val e0 s = e.val e0 ((w.X).val e0 s) := by
  have hrr := rad_rat hr
  simp only [checkRoots, Bool.and_eq_true, List.all_eq_true] at hr
  have sq : ∀ r : DExpr, r.DefinedAt e0 ((w.X).val e0 s) → (DExpr.mul q (.mul r r)).DefinedAt e0 ((w.X).val e0 s) ∧
      (DExpr.mul q (.mul r r)).val e0 ((w.X).val e0 s) = (r.val e0 ((w.X).val e0 s) * (w.Y).val e0 s) ^ 2 := fun r hd =>
    ⟨⟨h.hq, hd, hd⟩, by simp only [DExpr.val]; rw [← h.curve]; ring⟩
  intro e
  induction e with
  | x => intro _ _; exact ⟨h.hX, rfl⟩
  | rat q => intro _ _; exact ⟨trivial, rfl⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro hp hd; simp only [Plain, Bool.and_eq_true] at hp
    obtain ⟨a1, a2⟩ := iha hp.1 hd.1; obtain ⟨b1, b2⟩ := ihb hp.2 hd.2
    exact ⟨⟨a1, b1⟩, by simp only [fwdC, DExpr.val, a2, b2]⟩
  | neg a iha | exp a iha | sin a iha | cos a iha | arctan a iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd; exact ⟨a1, by simp only [fwdC, DExpr.val, a2]⟩
  | inv a iha | zpow a k iha | log a iha | tan a iha | cot a iha | sec a iha | csc a iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd.1
    exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [fwdC, DExpr.val, a2]⟩
  | rpow a p iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd.1
    simp only [fwdC]
    split
    · rename_i b hb
      split at hb
      swap
      · simp at hb
      rename_i hden
      simp only [beq_iff_eq] at hden
      obtain ⟨hm, hsv⟩ := findR_some hb
      obtain ⟨d1, d2, d3⟩ := h.hrs b (List.mem_append_left _ hm)
      obtain ⟨m1, m2⟩ := sq b.2 d2
      have hv := ((sameV_val hsv hd.1 d1).trans (sameV_val (hr.1.1 b hm) d1 m1)).trans m2
      obtain ⟨r1, r2⟩ := rootS_spec (hrr b (List.mem_append_left _ hm)).2 h.hX h.hY d2
      have hP : 0 < b.2.val e0 ((w.X).val e0 s) * (w.Y).val e0 s := mul_pos d3 h.pos
      refine ⟨⟨r1, Or.inr (by rw [r2]; exact hP.ne')⟩, ?_⟩
      have hq2 : (p : ℝ) = (p.num : ℝ) / 2 := by
        conv_lhs => rw [← Rat.num_div_den p, hden]
        push_cast; rfl
      simp only [DExpr.val]
      rw [hv, hq2, r2]
      show _ = ((b.2.val e0 ((w.X).val e0 s) * (w.Y).val e0 s) ^ 2) ^ ((p.num : ℝ) / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_intCast]; congr 1; push_cast; ring
    · exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [DExpr.val, a2]⟩
  | arcsin a iha | arccos a iha =>
    intro hp hd; obtain ⟨a1, a2⟩ := iha hp hd.1
    simp only [fwdC]
    split
    · rename_i b hb
      obtain ⟨hm, hsv⟩ := findR_some hb
      obtain ⟨d1, d2, d3⟩ := h.hrs b (List.mem_append_right _ hm)
      obtain ⟨m1, m2⟩ := sq b.2 d2
      have hv := sameV_val hsv hd.1 d1
      have hc := (sameV_val (hr.1.2 b hm) ⟨trivial, d1, d1⟩ m1).trans m2
      obtain ⟨r1, r2⟩ := rootS_spec (hrr b (List.mem_append_right _ hm)).2 h.hX h.hY d2
      obtain ⟨u1, u2⟩ := uX_spec h.hX b.1 (hrr b (List.mem_append_right _ hm)).1 d1
      have hP : 0 < b.2.val e0 ((w.X).val e0 s) * (w.Y).val e0 s := mul_pos d3 h.pos
      have hc' : 1 - b.1.val e0 ((w.X).val e0 s) ^ 2 = (b.2.val e0 ((w.X).val e0 s) * (w.Y).val e0 s) ^ 2 := by
        rw [← hc]; simp only [circ, DExpr.val]; push_cast; ring
      have hlt : |b.1.val e0 ((w.X).val e0 s)| < 1 := by rw [← hv]; exact hd.2
      have hs : Real.sqrt (1 - b.1.val e0 ((w.X).val e0 s) ^ 2) = b.2.val e0 ((w.X).val e0 s) * (w.Y).val e0 s := by
        rw [hc']; exact Real.sqrt_sq hP.le
      have h1a := (abs_lt.1 hlt).1
      first
      | (have hraw : (DExpr.mul (uX b.1 w) (.inv (.add (.rat 1) (rootS w b.2)))).DefinedAt e0 s := by
           refine ⟨u1, ⟨trivial, r1⟩, ?_⟩
           simp only [DExpr.val]; rw [r2]; push_cast; positivity
         obtain ⟨t1, t2⟩ := argT_spec hraw h.hred
         refine ⟨⟨trivial, t1⟩, ?_⟩
         simp only [DExpr.val]; rw [t2]; simp only [DExpr.val]
         rw [hv, arcsin_eq_two_arctan hlt, hs, r2, u2]; push_cast; rw [div_eq_mul_inv])
      | (have hraw : (DExpr.mul (rootS w b.2) (.inv (.add (.rat 1) (uX b.1 w)))).DefinedAt e0 s := by
           refine ⟨r1, ⟨trivial, u1⟩, ?_⟩
           simp only [DExpr.val]; rw [u2]; push_cast; linarith
         obtain ⟨t1, t2⟩ := argT_spec hraw h.hred
         refine ⟨⟨trivial, t1⟩, ?_⟩
         simp only [DExpr.val]; rw [t2]; simp only [DExpr.val]
         rw [hv, arccos_eq_two_arctan hlt, hs, r2, u2]; push_cast; rw [div_eq_mul_inv])
    · exact ⟨⟨a1, by rw [a2]; exact hd.2⟩, by simp only [DExpr.val, a2]⟩
  | _ => intro hp; simp [Plain] at hp

/-- plain or `.param` -/
def PP : DExpr → Bool
  | .x | .rat _ | .param _ => true
  | .add a b | .mul a b => PP a && PP b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a | .arcsin a | .arccos a => PP a
  | _ => false
theorem pp_conds {t : ℝ} : ∀ e : DExpr, PP e = true → e.DefinedAt e0 t → CondsAt e0 t (defCond e) := by
  intro e
  induction e with
  | x | rat _ | param _ => intro _ _; simp [defCond, condsAt_nil]
  | add a b iha ihb | mul a b iha ihb =>
    intro h hd; simp only [PP, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]; exact ⟨iha h.1 hd.1, ihb h.2 hd.2⟩
  | neg a iha | exp a iha | sin a iha | cos a iha | arctan a iha => intro h hd; exact iha h hd
  | inv a iha | log a iha | rpow a q iha | tan a iha | cot a iha | sec a iha | csc a iha | arcsin a iha | arccos a iha =>
    intro h hd; rw [defCond, condsAt_cons]; exact ⟨hd.2, iha h hd.1⟩
  | zpow a k iha =>
    intro h hd; rw [defCond, condsAt_append]
    refine ⟨?_, iha h hd.1⟩
    split
    · rename_i hk; rw [condsAt_cons]; exact ⟨hd.2.resolve_left (by omega), by simp [condsAt_nil]⟩
    · simp [condsAt_nil]
  | _ => intro h; simp [PP] at h
theorem pp_uX {w : ParamW} (rX : RatY w.X = true) : ∀ v : DExpr, RatY v = true → PP v = true ∧ PP (uX v w) = true := by
  have k : ∀ v : DExpr, RatY v = true → PP v = true := by
    intro v; induction v <;> simp_all [RatY, PP]
  intro v h
  refine ⟨k v h, ?_⟩
  induction v with
  | x => exact k _ rX
  | add a b iha ihb | mul a b iha ihb =>
    simp only [RatY, Bool.and_eq_true] at h
    simpa [uX, Tof.substX, PP] using And.intro (iha h.1) (ihb h.2)
  | neg a iha | inv a iha | zpow a k iha => simpa [uX, Tof.substX, PP] using iha h
  | param i | rat _ => rfl
  | _ => simp [RatY] at h
theorem pp_fwdC {q : DExpr} {w : ParamW} {rs : RootW} (hr : checkRoots q rs = true) (rX : RatY w.X = true) (rY : RatY w.Y = true) :
    ∀ e : DExpr, Plain e = true → PP (fwdC w rs e) = true := by
  have hrr := rad_rat hr
  have hroot : ∀ r, RatY r = true → PP (rootS w r) = true := fun r h => by
    unfold rootS; split
    · exact (pp_uX rX _ rY).1
    · simp [PP, (pp_uX rX _ rY).1, (pp_uX rX _ h).2]
  intro e
  induction e with
  | x => intro _; exact (pp_uX rX _ rX).1
  | rat _ => intro _; rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [Plain, Bool.and_eq_true] at h; simp [fwdC, PP, iha h.1, ihb h.2]
  | rpow a p iha =>
    intro h; simp only [fwdC]; split
    · rename_i b hb; split at hb
      · exact hroot _ (hrr b (List.mem_append_left _ (findR_some hb).1)).2
      · simp at hb
    · exact iha h
  | arcsin a iha | arccos a iha =>
    intro h; simp only [fwdC]; split
    · rename_i b hb
      have := hrr b (List.mem_append_right _ (findR_some hb).1)
      have hT : ∀ raw, PP raw = true → PP (argT rs raw) = true := fun raw h => by
        rcases argT_rat (rs := rs) (raw := raw) with h1 | h1
        · rw [h1]; exact h
        · exact (pp_uX rX _ h1).1
      simp only [PP, Bool.true_and]
      exact hT _ (by simp [PP, hroot _ this.2, (pp_uX rX _ this.1).2])
    · exact iha h
  | neg a iha | inv a iha | zpow a k iha | exp a iha | log a iha | sin a iha | cos a iha | tan a iha | cot a iha
  | sec a iha | csc a iha | arctan a iha => intro h; exact iha h
  | _ => intro h; simp [Plain] at h

theorem roots_open {q : DExpr} {rs : RootW} (hr : checkRoots q rs = true) {Z : ℝ → ℝ} {x : ℝ} (hZ : DifferentiableAt ℝ Z x)
    (h : ∀ p ∈ rs.rad ++ rs.arc, p.1.DefinedAt e0 (Z x) ∧ p.2.DefinedAt e0 (Z x) ∧ 0 < p.2.val e0 (Z x)) :
    ∀ᶠ t in 𝓝 x, ∀ p ∈ rs.rad ++ rs.arc, p.1.DefinedAt e0 (Z t) ∧ p.2.DefinedAt e0 (Z t) ∧ 0 < p.2.val e0 (Z t) := by
  have hrr := rad_rat hr
  refine (Filter.eventually_all_finite (List.finite_toSet (rs.rad ++ rs.arc))).2 fun p hp => ?_
  obtain ⟨a, b, c⟩ := h p hp
  obtain ⟨r1, r2⟩ := hrr p hp
  exact (ratY_open (env := fun _ _ => 0) hZ (differentiableAt_const _) p.1 r1 a).and
    ((ratY_open (env := fun _ _ => 0) hZ (differentiableAt_const _) p.2 r2 b).and
     (((rat_cont r2 b).continuousAt.comp hZ.continuousAt).eventually (lt_mem_nhds c)))

theorem red_open {rs : RootW} (hred : ∀ t ∈ rs.red, RatY t = true) {Z : ℝ → ℝ} {x : ℝ} (hZ : DifferentiableAt ℝ Z x)
    (h : ∀ t ∈ rs.red, t.DefinedAt e0 (Z x)) : ∀ᶠ z in 𝓝 x, ∀ t ∈ rs.red, t.DefinedAt e0 (Z z) :=
  (Filter.eventually_all_finite (List.finite_toSet rs.red)).2 fun t ht =>
    ratY_open (env := fun _ _ => 0) hZ (differentiableAt_const _) t (hred t ht) (h t ht)

theorem conicAt_open {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) (hr : checkRoots q rs = true) {x : ℝ}
    (h : ConicAt q w rs x) : ∀ᶠ t in 𝓝 x, ConicAt q w rs t := by
  obtain ⟨hq, hpos, hS, hX, hY, hR, hT⟩ := h
  obtain ⟨dS, -, -, rX, rY, rq, rS, dy⟩ := right_nearC (cR hw) hq hpos hS
  exact (ratY_open (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) q rq hq).and
    (((rat_cont rq hq).continuousAt.eventually (lt_mem_nhds hpos)).and
    ((ratY_open (env := envQ q) differentiableAt_id dy w.S rS hS).and
    ((ratY_open (env := fun _ _ => 0) dS (differentiableAt_const _) w.X rX hX).and
    ((ratY_open (env := fun _ _ => 0) dS (differentiableAt_const _) w.Y rY hY).and
     ((roots_open hr differentiableAt_id hR).and (red_open (red_rat hr) dS hT))))))

theorem conicAt_at {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) {x : ℝ}
    (h : ConicAt q w rs x) : (w.X).val e0 (sigC q w x) = x ∧ AtC q w rs (sigC q w x) := by
  obtain ⟨hq, hpos, hS, hX, hY, hR, hT⟩ := h
  obtain ⟨dS, h1, h2, rX, rY, rq, rS, dy⟩ := right_nearC (cR hw) hq hpos hS
  have lim : ∀ {f g : ℝ → ℝ}, ContinuousAt f x → ContinuousAt g x → (∀ᶠ t in 𝓝[≠] x, f t = g t) → f x = g x := fun hf hg h =>
    tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h) (hg.tendsto.mono_left nhdsWithin_le_nhds)
  have hx : (w.X).val e0 (sigC q w x) = x :=
    lim (f := fun t => (w.X).val e0 (sigC q w t)) (g := fun t => t)
      (ContinuousAt.comp (f := sigC q w) (rat_cont rX hX).continuousAt dS.continuousAt) continuousAt_id h1
  have hy : (w.Y).val e0 (sigC q w x) = envQ q x 0 :=
    lim (f := fun t => (w.Y).val e0 (sigC q w t)) (g := fun t => envQ q t 0)
      (ContinuousAt.comp (f := sigC q w) (rat_cont rY hY).continuousAt dS.continuousAt) dy.continuousAt h2
  simp only [envQ, ite_true] at hy
  refine ⟨hx, rq, hX, hY, by rw [hy]; exact Real.sqrt_pos.2 hpos, ?_, by rw [hx]; exact hq, by rw [hx]; exact hR, hT⟩
  rw [hy, hx, Real.sq_sqrt hpos.le]

theorem atC_near {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) (hr : checkRoots q rs = true) {s : ℝ}
    (h : AtC q w rs s) (rX : RatY w.X = true) (rY : RatY w.Y = true) : ∀ᶠ t in 𝓝 s, AtC q w rs t := by
  simp only [checkConic, Bool.and_eq_true] at hw
  have dX := rat_cont rX h.hX
  have dY := rat_cont rY h.hY
  have hcv : ∀ᶠ t in 𝓝[≠] s, (w.Y).val e0 t ^ 2 = q.val e0 ((w.X).val e0 t) := by
    have h1 := hw.1.1
    unfold checkCurveC at h1
    split at h1
    swap
    · simp at h1
    rename_i Xs Ys hXs hYs
    split at h1
    swap
    · simp at h1
    rename_i qXs hqX
    simp only [eqR, decide_eq_true_eq, RatFn.equiv_iff] at h1
    have k : ∀ (e : DExpr) (r : RatFn ℚ), evalR sVar 0 e = some r → ∀ᶠ t in 𝓝[≠] s, e.val e0 t = ev t r.toRatFunc :=
      evalR_val (env := fun _ _ => 0) (Eventually.of_forall fun t => (ev_X t).symm)
        (Eventually.of_forall fun t => by simp [ev_zero])
    filter_upwards [k _ _ hYs, evalR_val (env := fun _ _ => 0) (k _ _ hXs) (Eventually.of_forall fun t => by simp [ev_zero]) q qXs hqX,
      ev_mul Ys.toRatFunc Ys.toRatFunc s] with t h2 h3 h4
    rw [RatFn.toRatFunc_mul] at h1
    rw [h2, h3, pow_two, ← h4, h1]
  rw [eventually_nhdsWithin_iff] at hcv
  filter_upwards [hcv, ratY_open (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) w.X rX h.hX,
    ratY_open (env := fun _ _ => 0) differentiableAt_id (differentiableAt_const _) w.Y rY h.hY,
    dY.continuousAt.eventually (lt_mem_nhds h.pos),
    ratY_open (env := fun _ _ => 0) dX (differentiableAt_const _) q h.rq h.hq, roots_open hr dX h.hrs, red_open (red_rat hr) differentiableAt_id h.hred] with t h1 h2 h3 h4 h5 h6 h7
  refine ⟨h.rq, h2, h3, h4, ?_, h5, h6, h7⟩
  by_cases hts : t = s
  · subst hts; exact h.curve
  · exact h1 hts

theorem gOfC_spec {q : DExpr} {w : ParamW} {rs : RootW} (hr : checkRoots q rs = true) (rX : RatY w.X = true) {s : ℝ} (h : AtC q w rs s)
    {e : DExpr} (hp : Plain e = true) (hd : e.DefinedAt e0 ((w.X).val e0 s)) : (gOfC w rs e).DefinedAt e0 s ∧
      (gOfC w rs e).val e0 s = e.val e0 ((w.X).val e0 s) * (derivD w.X).val e0 s := by
  obtain ⟨h1, h2⟩ := fwdC_spec hr h e hp hd
  exact ⟨⟨h1, (derivX rX h.hX).2⟩, by simp only [gOfC, DExpr.val, h2]⟩

theorem conic_printed {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) (hr : checkRoots q rs = true)
    {e P : DExpr} (he : Plain e = true) (hP : Plain P = true) {cq : CheckQW}
    (h : checkQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) cq = true) {x : ℝ} (hx : ConicAt q w rs x) (hed : e.DefinedAt e0 x)
    (hPd : P.DefinedAt e0 x) (hseg : SegOK cq.c (sigC q w x) (diffQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) cq.intFirst)) :
    HasDerivAt (fun t => P.val e0 t) (e.val e0 x) x := by
  obtain ⟨hX, hA⟩ := conicAt_at hw hx
  obtain ⟨-, -, -, rX, rY, -⟩ := right_nearC (cR hw) hx.1 hx.2.1 hx.2.2.1
  obtain ⟨g1, g2⟩ := gOfC_spec hr rX hA he (by rw [hX]; exact hed)
  have hd := checkQ_point h (pp_conds _ (pp_fwdC hr rX rY P hP) (fwdC_spec hr hA P hP (by rw [hX]; exact hPd)).1) g1 hseg
  have hD := (derivX rX hA.hX).1.deriv
  have key := (compose_ne (cR hw) (fun t => e.val e0 t) (fun s => (gOfC w rs e).val e0 s) (fun s => (fwdC w rs P).val e0 s)
    x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 (by rw [hD]; exact g2) hd).1
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [conicAt_open hw hr hx, plain_open P hP hPd] with t h1 h2
  obtain ⟨a, b⟩ := conicAt_at hw h1
  have := (fwdC_spec hr b P hP (by rw [a]; exact h2)).2
  rw [a] at this; exact this.symm

/-! ## CQ-S1, S3, S2 -/

/-- CQ-S1. (`Y` defined at `σ x` and the roots' signs are not needed here, as in AS-S1′.) -/
theorem conic_compose {q : DExpr} {w : ParamW} (hw : checkConic q w = true) (f g : ℝ → ℝ) (G : ℝ → ℝ) (x : ℝ)
    (hq : q.DefinedAt e0 x) (hpos : 0 < q.val e0 x) (hS : (w.S).DefinedAt (envQ q x) x)
    (hX : (w.X).DefinedAt e0 (sigC q w x))
    (hg : g (sigC q w x) = f ((w.X).val e0 (sigC q w x)) * deriv (fun s => (w.X).val e0 s) (sigC q w x))
    (hG : HasDerivAt G (g (sigC q w x)) (sigC q w x)) : HasDerivAt (G ∘ sigC q w) (f x) x := (compose_ne (cR hw) f g G x hq hpos hS hX hg hG).1

/-- CQ-S3, the printed formula: `P` is an antiderivative of `e` at every point of `I`. If `I` is not an interval, the constant can
differ from piece to piece. -/
theorem conic_printed_on {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) (hr : checkRoots q rs = true)
    {e P : DExpr} (he : Plain e = true) (hP : Plain P = true) {cq : CheckQW}
    (h : checkQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) cq = true) {I : Set ℝ}
    (hI : ∀ x ∈ I, ConicAt q w rs x ∧ e.DefinedAt e0 x ∧ P.DefinedAt e0 x ∧
      SegOK cq.c (sigC q w x) (diffQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) cq.intFirst)) :
    (⟨P, []⟩ : DForm).AntiderivOn e0 (fun t => e.val e0 t) I := ⟨fun s hs => by simp at hs, fun t => P.val e0 t, ⟨fun _ _ _ => 0, fun j => j.elim0, fun t _ => by simp⟩,
    fun x hx => ⟨(hI x hx).2.2.1, conic_printed hw hr he hP h (hI x hx).1 (hI x hx).2.1 (hI x hx).2.2.1 (hI x hx).2.2.2⟩⟩

/-- CQ-S2, notElementary near `x`, and so on every `J` containing `x`. An arcsin argument needs a zero at a rational anchor;
`arcsin(1/x)` has one only through `red`. -/
theorem conic_notElementary_on {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) (hr : checkRoots q rs = true)
    {e : DExpr} (he : Plain e = true) (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOfC w rs e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hrun : runQ PE ιI pr (gOfC w rs e) = .ran k' rc o h .notElementary) {J : Set ℝ} {x : ℝ} (hxJ : x ∈ J)
    (hx : ConicAt q w rs x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sigC q w x) (gOfC w rs e)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ᶠ t : ℝ in 𝓝 x, deriv F t = (e.val e0 t : ℂ) := by
  rintro ⟨F, hEO, hd⟩
  obtain ⟨hXx, hA⟩ := conicAt_at hw hx
  obtain ⟨-, -, -, rX, rY, -⟩ := right_nearC (cR hw) hx.1 hx.2.1 hx.2.2.1
  set s := sigC q w x with hs
  obtain ⟨Xc, hXa, hXr, hXv⟩ := ratY_ext w.X rX hA.hX
  have hXs : Xc (s : ℂ) = (x : ℂ) := by rw [hXv, hXx]
  have hder : ∀ t : ℝ, AnalyticAt ℂ Xc t → (w.X).DefinedAt e0 t → deriv Xc t = ((derivD w.X).val e0 t : ℂ) := by
    intro t h1 h2
    have a := h1.differentiableAt.hasDerivAt.comp_ofReal
    have b := (derivX rX h2).1.ofReal_comp
    simp only [hXv] at a
    exact a.unique b
  have hne : (derivD w.X).val e0 s ≠ 0 := by
    have := (compose_ne (cR hw) (fun _ => 1) (fun s => 1 * deriv (fun s => (w.X).val e0 s) s) (fun s => (w.X).val e0 s) x
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 rfl (by simpa using (rat_cont rX hx.2.2.2.1).hasDerivAt)).2
    rw [← (derivX rX hA.hX).1.deriv]; exact this
  have hnc : ¬ ∀ᶠ z in 𝓝 (s : ℂ), Xc z = Xc s := fun hcst => by
    have h1 : deriv Xc s = 0 := by rw [Filter.EventuallyEq.deriv_eq hcst]; simp
    rw [hder s hXa hA.hX] at h1; exact hne (by exact_mod_cast h1)
  obtain ⟨hF, hel⟩ := hEO x hxJ
  obtain ⟨hFX, hFe⟩ := elementaryAt_comp hXs hXa hXr hnc hF hel
  have hcX : Tendsto Xc (𝓝 (s : ℂ)) (𝓝 (x : ℂ)) := by rw [← hXs]; exact hXa.continuousAt
  have hfX : AnalyticAt ℂ (fun z => deriv F (Xc z) * deriv Xc z) s :=
    (AnalyticAt.comp (g := deriv F) (by rw [hXs]; exact hF.deriv) hXa).mul hXa.deriv
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 s) (𝓝 (s : ℂ)) := Complex.continuous_ofReal.continuousAt
  have hXR : Tendsto (fun t => (w.X).val e0 t) (𝓝 s) (𝓝 x) := by
    have := (rat_cont rX hA.hX).continuousAt.tendsto; rwa [hXx] at this
  refine runQ_notElementary_on_at pr (gOfC w rs e) c hc k' rc o h hrun (J := {s}) (s := s) rfl hseg
    (gOfC_spec hr rX hA he (by rw [hXx]; exact hed)).1 _ hfX ?_ ⟨F ∘ Xc, ?_, ?_⟩
  · filter_upwards [atC_near hw hr hA rX rY, hXR.eventually hd, hXR.eventually (plain_open e he hed),
      hcast.eventually hXa.eventually_analyticAt] with t h1 h2 h3 h4
    rw [hder t h4 h1.hX, hXv, h2, (gOfC_spec hr rX h1 he h3).2]; push_cast; rfl
  · intro t ht; obtain rfl : t = s := ht; exact ⟨hFX, hFe⟩
  · intro t ht; obtain rfl : t = s := ht
    filter_upwards [hcX.eventually hF.eventually_analyticAt, hXa.eventually_analyticAt] with z h2 h3
    rw [deriv_comp z h2.differentiableAt h3.differentiableAt]

/-! ## CQ-S5, proved: reaching the anchor along `x` -/

theorem conic_segOK {q : DExpr} {w : ParamW} {g : DExpr} {c : ℚ} {x₀ x : ℝ}
    (hσ : ContinuousOn (sigC q w) (insert x (openSegment ℝ x₀ x)))
    (hlim : (c : ℝ) ∈ closure (sigC q w '' insert x (openSegment ℝ x₀ x)))
    (hc : ∀ a ∈ segArgs g, a.DefinedAt e0 c)
    (ha : ∀ a ∈ segArgs g, ∀ t ∈ insert x (openSegment ℝ x₀ x), a.DefinedAt e0 (sigC q w t)) :
    SegOK c (sigC q w x) g := by
  set A := insert x (openSegment ℝ x₀ x)
  have hA : IsPreconnected A := by
    refine (convex_openSegment x₀ x).isPreconnected.subset_closure (Set.subset_insert _ _) ?_
    rw [closure_openSegment]
    exact Set.insert_subset (right_mem_segment ℝ x₀ x) (openSegment_subset_segment ℝ x₀ x)
  have hO := (hA.image _ hσ).ordConnected
  have hx : sigC q w x ∈ sigC q w '' A := ⟨x, Set.mem_insert _ _, rfl⟩
  intro a hag t ht
  by_cases htc : t = c
  · subst htc; exact hc a hag
  have : t ∈ sigC q w '' A := by
    rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 hlim (Set.Iio t) isOpen_Iio (lt_of_le_of_ne h1 (Ne.symm htc))
      exact hO.out hyA hx ⟨le_of_lt hy, h2⟩
    · obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 hlim (Set.Ioi t) isOpen_Ioi (lt_of_le_of_ne h2 htc)
      exact hO.out hx hyA ⟨h1, le_of_lt hy⟩
  obtain ⟨z, hz, rfl⟩ := this
  exact ha a hag z hz

end Risch.Analytic.Conic
