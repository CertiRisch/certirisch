import Risch.S2b.FreeLift
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# ADR 0051 S2b-P2: F2, an exp position's constant is the same in every pass

F2's first lemma. An exp/log-free subterm's value is its canonical value (`canonF`, computed in
`K(x)` from the subterm alone) lifted to the current level (`CanonVal`), in the builder's state
and in its `K₀` mirror alike.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF

section Canon

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **The canonical value** of an exp/log-free expression in `K(x)`. -/
def canonF : ExprK K → LvlK K 0
  | .x => LvlK.x 0
  | .cst c => LvlK.cst 0 c
  | .add a b => canonF a + canonF b
  | .mul a b => canonF a * canonF b
  | .neg a => - canonF a
  | .inv a => (canonF a)⁻¹
  | .zpow a z => canonF a ^ z
  | .exp _ | .log _ => 0

theorem lift0_x : ∀ n : ℕ, lift0 n (LvlK.x (K := K) 0) = LvlK.x n
  | 0 => rfl
  | n + 1 => by simp only [lift0, RingHom.comp_apply, lift0_x n]; rfl

theorem lift0_cst : ∀ (n : ℕ) (c : K), lift0 n (LvlK.cst 0 c) = LvlK.cst n c
  | 0, _ => rfl
  | n + 1, c => by simp only [lift0, RingHom.comp_apply, lift0_cst n c]; rfl

/-- **Values are canonical** on exp/log-free positions. -/
def CanonVal (sub : List (ExprK K)) (s : StC K) : Prop :=
  ∀ pv ∈ s.val, noEL (sub.getD pv.1 .x) = true → pv.2 = lift0 s.n (canonF (sub.getD pv.1 .x))

theorem CanonVal.get {sub : List (ExprK K)} {s : StC K} (h : CanonVal sub s) {q : ℕ}
    {v : LvlK K s.n} (hg : s.get q = some v) (hq : noEL (sub.getD q .x) = true) :
    v = lift0 s.n (canonF (sub.getD q .x)) := by
  unfold StC.get at hg
  obtain ⟨pv, hpv, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hm := List.mem_of_find?_eq_some hpv
  have hq' : pv.1 = q := by simpa using List.find?_some hpv
  rw [← hq']
  exact h pv hm (by rw [hq']; exact hq)

theorem CanonVal.set {sub : List (ExprK K)} {s : StC K} (h : CanonVal sub s) {p : ℕ}
    {v : LvlK K s.n} (hv : noEL (sub.getD p .x) = true → v = lift0 s.n (canonF (sub.getD p .x))) :
    CanonVal sub (s.set p v) := by
  intro pv hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h pv hpv
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem CanonVal.push {sub : List (ExprK K)} {s : StC K} (h : CanonVal sub s) {st : StepK K s.n}
    {p : ℕ} {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hp : noEL (sub.getD p .x) = false) :
    CanonVal sub (s.push st p hh f) := by
  intro pv hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact fun hq => by rw [h pv' hpv' hq]; rfl
  · cases hpv with
    | head => intro hq; simp_all
    | tail _ h => cases h

theorem CanonVal.pushW {sub : List (ExprK K)} {s : StC K} (h : CanonVal sub s) {st : StepK K s.n}
    {hh : K} : CanonVal sub (s.pushW st hh) := by
  intro pv hpv
  obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
  exact fun hq => by rw [h pv' hpv' hq]; rfl

variable [Risch.S2.ConstSpan K]

/-- **One checker visit keeps values canonical.** -/
theorem visit_canon {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (h : CanonVal sub s) (hv : visitC σ L sub s p a = .ok s') : CanonVal sub s' := by
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨v, hv0, rfl⟩ := visitC_genW_log hv
    exact h.pushW
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  have hchild : ∀ {node c : ExprK K} {v : LvlK K s.n}, sub[p]? = some node →
      c ∈ node.children → s.get (posOf sub c) = some v → noEL node = true →
      v = lift0 s.n (canonF c) := by
    intro node c v hn hc hg hnode
    have hmem : c ∈ sub := by
      subst hsub
      exact ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc
    have := h.get hg (by rw [getD_posOf hmem]; exact noEL_child hnode hc)
    rwa [getD_posOf hmem] at this
  cases hV with
  | x hn => exact h.set fun _ => by rw [getD_of_get hn]; exact (lift0_x s.n).symm
  | cst c hn => exact h.set fun _ => by rw [getD_of_get hn]; exact (lift0_cst s.n c).symm
  | add b c vb vc hn hb hc =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq ⊢
    rw [hchild hn (by simp [ExprK.children]) hb hq, hchild hn (by simp [ExprK.children]) hc hq]
    simp [canonF]
  | mul b c vb vc hn hb hc =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq ⊢
    rw [hchild hn (by simp [ExprK.children]) hb hq, hchild hn (by simp [ExprK.children]) hc hq]
    simp [canonF]
  | neg b vb hn hb =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq ⊢
    rw [hchild hn (by simp [ExprK.children]) hb hq]
    simp [canonF]
  | inv b vb hn hb _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq ⊢
    rw [hchild hn (by simp [ExprK.children]) hb hq]
    simp [canonF]
  | zpow b z vb hn hb _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq ⊢
    rw [hchild hn (by simp [ExprK.children]) hb hq]
    simp [canonF]
  | genL b vb hv0 hh hn hb => exact h.push (by rw [getD_of_get hn]; rfl)
  | genE b vb d c q m hn hb hd _ _ => exact h.push (by rw [getD_of_get hn]; rfl)
  | rwE b vb k m q hn hb _ _ _ =>
    exact h.set fun hq => by rw [getD_of_get hn] at hq; simp [noEL] at hq
  | rwL b vb N k m hn hb _ _ _ _ =>
    exact h.set fun hq => by rw [getD_of_get hn] at hq; simp [noEL] at hq

end Canon


section Mirror

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

theorem canonF_mapC (φ : K₀ →+* K) : ∀ a : ExprK K₀,
    canonF (a.mapC φ) = LvlK.mapRH φ 0 (canonF a)
  | .x => by simp only [ExprK.mapC, canonF]; rw [LvlK.mapRH_coe]; exact (Frac.mapF_X _).symm
  | .cst c => by simp only [ExprK.mapC, canonF]; rw [LvlK.mapRH_cst]
  | .add a b => by simp [ExprK.mapC, canonF, canonF_mapC φ a, canonF_mapC φ b]
  | .mul a b => by simp [ExprK.mapC, canonF, canonF_mapC φ a, canonF_mapC φ b]
  | .neg a => by simp [ExprK.mapC, canonF, canonF_mapC φ a]
  | .inv a => by simp [ExprK.mapC, canonF, canonF_mapC φ a]
  | .zpow a z => by simp [ExprK.mapC, canonF, canonF_mapC φ a]
  | .exp _ => by simp [ExprK.mapC, canonF]
  | .log _ => by simp [ExprK.mapC, canonF]

theorem mapRH_lift0 (φ : K₀ →+* K) : ∀ (n : ℕ) (a : LvlK K₀ 0),
    LvlK.mapRH φ n (lift0 n a) = lift0 n (LvlK.mapRH φ 0 a)
  | 0, _ => rfl
  | n + 1, a => by
    show LvlK.mapRH φ (n + 1) (LvlK.up (lift0 n a)) = LvlK.up (lift0 n (LvlK.mapRH φ 0 a))
    rw [mapRH_up, mapRH_lift0 φ n a]

theorem cast_lift0 {n n' : ℕ} (h : n = n') (a : LvlK K₀ 0) : (h ▸ lift0 n a) = lift0 n' a := by
  subst h; rfl

/-- **The mirror's values are canonical** too. -/
def MirCanon (sub0 : List (ExprK K₀)) (b : BSt K₀ K) : Prop :=
  ∀ m, b.m0 = some m → CanonVal sub0 m.1

theorem apply_canon {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    {e0 : ExprK K₀} {sub0 : List (ExprK K₀)} (hsub0 : sub0 = e0.subterms) {b b' : BSt K₀ K} {p : ℕ}
    {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (hC : CanonVal sub b.s) (hM : MirCanon sub0 b)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') :
    CanonVal sub b'.s ∧ MirCanon sub0 b' := by
  refine ⟨visit_canon hsub hC (apply_fields h).1, ?_⟩
  unfold BSt.apply at h
  split at h
  · cases h
    intro m hm
    simp only [bind, Option.bind] at hm
    split at hm
    · cases hm
    · rename_i m1 hm1
      cases a0 with
      | none => simp at hm
      | some x =>
        simp only at hm
        split at hm
        · rename_i s0' hv0
          cases hm
          exact visit_canon hsub0 (hM m1 hm1) hv0
        · cases hm
  · cases h

theorem logRw_canon {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    {e0 : ExprK K₀} {sub0 : List (ExprK K₀)} (hsub0 : sub0 = e0.subterms) {b b' : BSt K₀ K} {p : ℕ}
    {c : ExprK K} (hC : CanonVal sub b.s) (hM : MirCanon sub0 b)
    (h : bstep.logRw cf sub sub0 b p c = .go b') : CanonVal sub b'.s ∧ MirCanon sub0 b' := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals exact apply_canon hsub hsub0 hC hM h

/-- **Every step keeps values canonical**, in the state and its mirror (no split position). -/
theorem bstep_go_canon {cf : BCfg K₀ K} {rn : BRun K} (hsp : rn.splitAt = []) {e : ExprK K}
    {sub : List (ExprK K)} (hsub : sub = e.subterms) {e0 : ExprK K₀} {sub0 : List (ExprK K₀)}
    (hsub0 : sub0 = e0.subterms) {b b' : BSt K₀ K} {p : ℕ} (hC : CanonVal sub b.s)
    (hM : MirCanon sub0 b) (h : bstep cf rn sub sub0 b p = .go b') :
    CanonVal sub b'.s ∧ MirCanon sub0 b' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact apply_canon hsub hsub0 hC hM h
    | exact logRw_canon hsub hsub0 hC hM h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (cases h
       have key := apply_canon hsub hsub0 hC hM ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       exact ⟨key.1, key.2⟩)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)

/-- **The genE constant the builder proposes is `0`** on an exp/log-free argument: the state's
and the mirror's values are both canonical. -/
theorem genE_q_zero {cf : BCfg K₀ K} {φ : K₀ →+* K} (hιc : cf.ι = ⇑φ) {sub0 : List (ExprK K₀)}
    {sub : List (ExprK K)} (hsub : sub = sub0.map (ExprK.mapC φ)) {b : BSt K₀ K}
    (hC : CanonVal sub b.s) (hM : MirCanon sub0 b) {c : ExprK K} (hc : c ∈ sub) (hnc : noEL c = true)
    {v : LvlK K b.s.n} (hg : b.s.get (posOf sub c) = some v) :
    ((b.get0 (posOf sub c)).bind fun v0 => constOfK (v - LvlK.mapF cf.ι b.s.n v0)).getD 0 = 0 := by
  set i := posOf sub c
  have hci : sub.getD i .x = c := getD_posOf hc
  have hc0 : (sub0.getD i .x).mapC φ = c := by
    rw [← hci, hsub]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases sub0[i]? <;> rfl
  have hv : v = lift0 b.s.n (canonF c) := by
    have := hC.get hg (by rw [hci]; exact hnc)
    rwa [hci] at this
  unfold BSt.get0
  cases hm : b.m0 with
  | none => rfl
  | some m =>
    simp only [Option.bind_some]
    split_ifs with hn
    · cases hw : m.1.get i with
      | none => rfl
      | some w =>
        have hn0 : noEL (sub0.getD i .x) = true := by rw [← noEL_mapC φ, hc0]; exact hnc
        have hw' := (hM m hm).get hw hn0
        simp only [Option.map_some, Option.bind_some]
        rw [hw', cast_lift0, hv, ← hc0, canonF_mapC, hιc, ← LvlK.mapRH_coe, mapRH_lift0, sub_self]
        rw [show (0 : LvlK K b.s.n) = LvlK.cst b.s.n 0 from (map_zero _).symm, constOfK_cst]
        rfl
    · rfl

end Mirror


section Gen

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The derivation `d/dx` on `K(x)`, `ℚ`-linear. -/
noncomputable def D0 : LvlK K 0 →ₗ[ℚ] LvlK K 0 :=
  ((TowerK.base : TowerK K 0).D : LvlK K 0 →+ LvlK K 0).toRatLinearMap

theorem D0_apply (a : LvlK K 0) : D0 a = (TowerK.base : TowerK K 0).D a := rfl

theorem D_lift0 : ∀ {n : ℕ} (T : TowerK K n) (a : LvlK K 0), T.D (lift0 n a) = lift0 n (D0 a)
  | 0, .base, _ => by rw [D0_apply]; rfl
  | _, .snoc T s, a => by
    show (T.snoc s).D (LvlK.up (lift0 _ a)) = LvlK.up (lift0 _ (D0 a))
    rw [TowerK.D_up, D_lift0 T a]

/-- **The tower's exp steps are, in order, the canonical arguments** `G` (lifted). -/
def ExpStepsAre : {n : ℕ} → TowerK K n → List (LvlK K 0) → Prop
  | 0, .base, G => G = []
  | _, .snoc T (.log _ _), G => ExpStepsAre T G
  | n + 1, .snoc T (.exp b), G => ∃ G' a, G = G' ++ [a] ∧ ExpStepsAre T G' ∧ b = lift0 n a

variable [Risch.S2.ConstSpan K]

/-- **The canonical exp generators**: the greedy list of exp arguments (in position order) whose
derivatives are outside the span of the earlier ones'. -/
noncomputable def canonGen (sub : List (ExprK K)) : ℕ → List (LvlK K 0)
  | 0 => []
  | q + 1 =>
    let G := canonGen sub q
    match sub.getD q .x with
    | .exp c =>
      if (spanQS (k := 0) (fun j : Fin G.length => D0 (G.get j)) (D0 (canonF c))).isNone then
        G ++ [canonF c] else G
    | _ => G

theorem span_range_get (G : List (LvlK K 0)) (f : LvlK K 0 → LvlK K 0) :
    Set.range (fun j : Fin G.length => f (G.get j)) = f '' {x | x ∈ G} := by
  ext y; simp [List.mem_iff_get]

theorem spanQS_isNone_iff (G : List (LvlK K 0)) (a : LvlK K 0) :
    (spanQS (k := 0) (fun j : Fin G.length => D0 (G.get j)) (D0 a)).isNone = true ↔
      D0 a ∉ Submodule.span ℚ (D0 '' {x | x ∈ G}) := by
  rw [← span_range_get, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro h ⟨c, hc⟩
    cases hs : spanQS (k := 0) (fun j : Fin G.length => D0 (G.get j)) (D0 a) with
    | some r => rw [hs] at h; cases h
    | none =>
      refine (spanQS_spec _ _).2 hs c ?_
      rw [← hc]; unfold combQK; simp [Rat.smul_def]
  · intro h
    cases hs : spanQS (k := 0) (fun j : Fin G.length => D0 (G.get j)) (D0 a) with
    | none => rfl
    | some r =>
      exfalso; apply h
      refine ⟨r, ?_⟩
      rw [← (spanQS_spec _ _).1 r hs]; unfold combQK; simp [Rat.smul_def]

/-- **The canonical generators' derivatives are `ℚ`-independent.** -/
theorem canonGen_indep (sub : List (ExprK K)) : ∀ q, LinearIndepOn ℚ D0 {x | x ∈ canonGen sub q}
  | 0 => by simp [canonGen]
  | q + 1 => by
    have ih := canonGen_indep sub q
    simp only [canonGen]
    split
    · rename_i c _
      split_ifs with hn
      · rw [spanQS_isNone_iff] at hn
        have hnot : canonF c ∉ {x | x ∈ canonGen sub q} := fun hm =>
          hn (Submodule.subset_span ⟨_, hm, rfl⟩)
        have hset : {x | x ∈ canonGen sub q ++ [canonF c]} = insert (canonF c) {x | x ∈ canonGen sub q} := by
          ext y; simp [or_comm]
        rw [hset, linearIndepOn_insert hnot]
        exact ⟨ih, hn⟩
      · exact ih
    · exact ih

/-- **A constant in the span of independent-derivative elements is `0`.** -/
theorem const_zero_of_span {G : Set (LvlK K 0)} (hind : LinearIndepOn ℚ D0 G) {c : K}
    (h : LvlK.cst 0 c ∈ Submodule.span ℚ G) : c = 0 := by
  rw [← Set.image_id G, Finsupp.mem_span_image_iff_linearCombination] at h
  obtain ⟨l, hl, hc⟩ := h
  have hD : Finsupp.linearCombination ℚ D0 l = 0 := by
    have h1 := congrArg D0 hc
    rw [Finsupp.apply_linearCombination] at h1
    rw [D0_apply, Risch.StructureK.D_cst] at h1
    simpa using h1
  have hl0 := (linearIndepOn_iff.1 hind) l hl hD
  rw [hl0, map_zero] at hc
  exact (map_eq_zero_iff (LvlK.cst (K := K) 0) (RingHom.injective _)).1 hc.symm

end Gen


section Span

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `lift0 n`, `ℚ`-linear. -/
noncomputable def L0lin (n : ℕ) : LvlK K 0 →ₗ[ℚ] LvlK K n := (lift0 n).toAddMonoidHom.toRatLinearMap

theorem L0lin_apply (n : ℕ) (a : LvlK K 0) : L0lin n a = lift0 n a := rfl

/-- **A `θ`-combination with no log coefficient is a lifted element of the generators' span.** -/
theorem theta_span : ∀ {n : ℕ} (T : TowerK K n) (G : List (LvlK K 0)), ExpStepsAre T G →
    ∀ r : Fin n → ℚ, (∀ j, isLogStep T j = true → r j = 0) →
      ∃ y ∈ Submodule.span ℚ {x | x ∈ G}, combQK r T.theta = lift0 n y
  | 0, .base, G, _, r, _ => ⟨0, zero_mem _, by simp [combQK]⟩
  | n + 1, .snoc T (.log u hu), G, hG, r, hr => by
    obtain ⟨y, hy, he⟩ := theta_span T G hG (fun i => r i.castSucc)
      (fun j hj => hr j.castSucc (by simpa [isLogStep, Fin.lastCases_castSucc] using hj))
    refine ⟨y, hy, ?_⟩
    rw [combQK_snoc, he, hr (Fin.last n) (by simp [isLogStep])]
    simp; rfl
  | n + 1, .snoc T (.exp b), G, hG, r, hr => by
    obtain ⟨G', a, rfl, hG', hb⟩ := hG
    obtain ⟨y, hy, he⟩ := theta_span T G' hG' (fun i => r i.castSucc)
      (fun j hj => hr j.castSucc (by simpa [isLogStep, Fin.lastCases_castSucc] using hj))
    have hsub : Submodule.span ℚ {x | x ∈ G'} ≤ Submodule.span ℚ {x | x ∈ G' ++ [a]} :=
      Submodule.span_mono fun x hx => by simp only [Set.mem_setOf_eq, List.mem_append] at hx ⊢; exact .inl hx
    refine ⟨y + (r (Fin.last n) : ℚ) • a, add_mem (hsub hy)
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_⟩
    rw [combQK_snoc, he, hb]
    simp only [TowerK.theta, Fin.lastCases_last, map_add, Rat.smul_def, map_mul, map_ratCast]
    rfl

/-- **Every generator of the span is a `θ`.** -/
theorem theta_of_mem : ∀ {n : ℕ} (T : TowerK K n) (G : List (LvlK K 0)), ExpStepsAre T G →
    ∀ g ∈ G, ∃ j, T.theta j = lift0 n g
  | 0, .base, G, hG, g, hg => by simp [ExpStepsAre] at hG; subst hG; cases hg
  | n + 1, .snoc T (.log u hu), G, hG, g, hg => by
    obtain ⟨j, hj⟩ := theta_of_mem T G hG g hg
    exact ⟨j.castSucc, by simp [TowerK.theta, Fin.lastCases_castSucc, hj]; rfl⟩
  | n + 1, .snoc T (.exp b), G, hG, g, hg => by
    obtain ⟨G', a, rfl, hG', hb⟩ := hG
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨j, hj⟩ := theta_of_mem T G' hG' g hg
      exact ⟨j.castSucc, by simp [TowerK.theta, Fin.lastCases_castSucc, hj]; rfl⟩
    · simp only [List.mem_singleton] at hg
      subst hg
      exact ⟨Fin.last n, by simp [TowerK.theta, Fin.lastCases_last, hb]; rfl⟩

/-- **A lifted element of the span is a `θ`-combination.** -/
theorem combQK_of_span {n : ℕ} (T : TowerK K n) (G : List (LvlK K 0)) (hG : ExpStepsAre T G)
    {y : LvlK K 0} (hy : y ∈ Submodule.span ℚ {x | x ∈ G}) : ∃ r, combQK r T.theta = lift0 n y := by
  have hle : Submodule.map (L0lin n) (Submodule.span ℚ {x | x ∈ G}) ≤
      Submodule.span ℚ (Set.range T.theta) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, hj⟩ := theta_of_mem T G hG g hg
    exact Submodule.subset_span ⟨j, by rw [hj]; rfl⟩
  have hm := hle ⟨y, hy, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, ?_⟩
  rw [← L0lin_apply, ← hc]
  unfold combQK
  simp [Rat.smul_def]

end Span


section Dec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- A visit with an annotation other than genE keeps the exp steps. -/
theorem visit_steps {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} {G : List (LvlK K 0)} (hG : ExpStepsAre s.T G) (hv : visitC σ L sub s p a = .ok s')
    (hne : ∀ d c q m, a ≠ .genE d c q m) : ExpStepsAre s'.T G := by
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨v, hv0, rfl⟩ := visitC_genW_log hv
    exact hG
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  cases hV with
  | genL b vb hv0 hh hn hb => exact hG
  | genE b vb d c q m hn hb hd _ _ => exact (hne d c q m rfl).elim
  | _ => exact hG

/-- A genE visit on an argument with canonical value `A`, no combination, constant `0` and scale
`1` adds `A`. -/
theorem visit_steps_genE {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {c : List ℤ} {m : List ℤ} {G : List (LvlK K 0)} (hG : ExpStepsAre s.T G)
    {node : ExprK K} (hn : sub[p]? = some (.exp node)) {A : LvlK K 0}
    (hA : ∀ v, s.get (posOf sub node) = some v → v = lift0 s.n A) (hc : vecOf c s.n = 0)
    (hv : visitC σ L sub s p (.genE 1 c 0 m) = .ok s') : ExpStepsAre s'.T (G ++ [A]) := by
  obtain ⟨-, hV⟩ := visitC_ok (fun _ _ h => by cases h) hv
  cases hV with
  | genE b vb d c' q m' hn' hb hd _ _ =>
    rw [hn] at hn'
    cases hn'
    refine ⟨G, A, rfl, hG, ?_⟩
    rw [hA vb hb, hc]
    simp [combZ, combQK]

theorem canonGen_succ_of (sub : List (ExprK K)) (q : ℕ) (hq : ∀ c, sub.getD q .x ≠ .exp c) :
    canonGen sub (q + 1) = canonGen sub q := by
  cases h : sub.getD q .x <;> simp only [canonGen, h]
  exact (hq _ h).elim

theorem canonGen_succ_some (sub : List (ExprK K)) (q : ℕ) {c : ExprK K} (hq : sub.getD q .x = .exp c)
    (h : D0 (canonF c) ∈ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub q})) :
    canonGen sub (q + 1) = canonGen sub q := by
  simp only [canonGen, hq]
  rw [if_neg]
  rw [spanQS_isNone_iff]; exact fun h' => h' h

theorem canonGen_succ_none (sub : List (ExprK K)) (q : ℕ) {c : ExprK K} (hq : sub.getD q .x = .exp c)
    (h : D0 (canonF c) ∉ Submodule.span ℚ (D0 '' {x | x ∈ canonGen sub q})) :
    canonGen sub (q + 1) = canonGen sub q ++ [canonF c] := by
  simp only [canonGen, hq]
  rw [if_pos]
  rw [spanQS_isNone_iff]; exact h

theorem ExpStepsAre.argsL0 : ∀ {n : ℕ} (T : TowerK K n) (G : List (LvlK K 0)), ExpStepsAre T G →
    ExpArgsL0 T
  | 0, .base, _, _ => trivial
  | _, .snoc T (.log _ _), G, h => ExpStepsAre.argsL0 T G h
  | _, .snoc T (.exp b), G, h => by
    obtain ⟨G', a, -, h', hb⟩ := h
    exact ⟨ExpStepsAre.argsL0 T G' h', ⟨a, hb.symm⟩⟩

/-- **The builder's span test agrees with the canonical one** (the `some` side). -/
theorem dec_some {n : ℕ} {T : TowerK K n} (hreg : IsRegularTowerK T) {G : List (LvlK K 0)}
    (hG : ExpStepsAre T G) {A : LvlK K 0} {r : Fin n → ℚ}
    (hr : spanQS T.w (T.D (lift0 n A)) = some r) :
    D0 A ∈ Submodule.span ℚ (D0 '' {x | x ∈ G}) := by
  have hspec := (spanQS_spec _ _).1 _ hr
  have hlog := log_coeffs_zero_of_span T hreg (hG.argsL0 T G) ⟨A, rfl⟩ r hspec
  obtain ⟨y, hy, hyθ⟩ := theta_span T G hG r hlog
  have hD : T.D (lift0 n y) = T.D (lift0 n A) := by
    rw [← hyθ, D_combQK]
    simp only [TowerK.D_theta]
    exact hspec
  rw [D_lift0, D_lift0] at hD
  have hDA : D0 A = D0 y := (RingHom.injective (lift0 n) hD).symm
  rw [hDA, ← Submodule.map_span]
  exact ⟨y, hy, rfl⟩

/-- **The builder's span test agrees with the canonical one** (the `none` side). -/
theorem dec_none {n : ℕ} {T : TowerK K n} {G : List (LvlK K 0)} (hG : ExpStepsAre T G)
    {A : LvlK K 0} (hr : spanQS T.w (T.D (lift0 n A)) = none) :
    D0 A ∉ Submodule.span ℚ (D0 '' {x | x ∈ G}) := by
  intro hm
  rw [← Submodule.map_span] at hm
  obtain ⟨y, hy, hyA⟩ := hm
  obtain ⟨r, hrθ⟩ := combQK_of_span T G hG hy
  refine (spanQS_spec _ _).2 hr r ?_
  have : T.D (combQK r T.theta) = combQK r T.w := by
    rw [D_combQK]; simp only [TowerK.D_theta]
  rw [← this, hrθ, D_lift0, D_lift0]
  exact congrArg (lift0 n) hyA

end Dec


section StepG

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

theorem steps_plain {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (hG : ExpStepsAre b.s.T (canonGen sub p)) (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b')
    (hne : ∀ d c q m, a ≠ .genE d c q m) (hcan : canonGen sub (p + 1) = canonGen sub p) :
    ExpStepsAre b'.s.T (canonGen sub (p + 1)) := by
  rw [hcan]; exact visit_steps hG (apply_fields h).1 hne

/-- An exp argument's value is canonical. -/
theorem exp_child_canon {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true) {s : StC K} (hC : CanonVal sub s) {p : ℕ}
    {c : ExprK K} {v : LvlK K s.n} (hn : sub[p]? = some (.exp c)) (hg : s.get (posOf sub c) = some v) :
    v = lift0 s.n (canonF c) := by
  have hmexp := List.mem_of_getElem? hn
  have hcm : c ∈ sub := by
    subst hsub
    exact ExprK.child_mem_subterms hmexp (List.mem_singleton_self _)
  have := hC.get hg (by rw [getD_posOf hcm]; exact hexp c hmexp)
  rwa [getD_posOf hcm] at this

theorem logRw_steps {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hG : ExpStepsAre b.s.T (canonGen sub p)) (hn : sub[p]? = some (.log c))
    (h : bstep.logRw cf sub sub0 b p c = .go b') : ExpStepsAre b'.s.T (canonGen sub (p + 1)) := by
  have hcan : canonGen sub (p + 1) = canonGen sub p :=
    canonGen_succ_of sub p (fun c' hc => by rw [getD_of_get hn] at hc; cases hc)
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    refine steps_plain hG h (fun d c' q m ha => ?_) hcan
    obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    rw [hrw] at ha
    cases ha

/-- **Every step keeps the tower's exp steps canonical** (in class on the headline's scope: no
scale, combination or split; exp arguments without exp or log; values canonical). -/
theorem bstep_go_steps {cf : BCfg K₀ K} {φ : K₀ →+* K} (hιc : cf.ι = ⇑φ) {rn : BRun K}
    (hscale : rn.scale = []) (hlc : rn.lc = []) (hsp : rn.splitAt = []) {e : ExprK K}
    {sub : List (ExprK K)} (hsub : sub = e.subterms) {sub0 : List (ExprK K₀)}
    (hsubm : sub = sub0.map (ExprK.mapC φ)) (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true)
    {b b' : BSt K₀ K} {p : ℕ} (hreg : IsRegularTowerK b.s.T) (hC : CanonVal sub b.s)
    (hM : MirCanon sub0 b) (hG : ExpStepsAre b.s.T (canonGen sub p))
    (h : bstep cf rn sub sub0 b p = .go b') : ExpStepsAre b'.s.T (canonGen sub (p + 1)) := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  case h_1 =>
    rename_i c hn _ v hg _ hnone _ _ _ _ _ _ _ _
    cases h
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    have htry := ‹(_ <|> _) = some _›
    have hvA := exp_child_canon hsub hexp hC hn hg
    have hcm : c ∈ sub := by
      subst hsub
      exact ExprK.child_mem_subterms (List.mem_of_getElem? hn) (List.mem_singleton_self _)
    have hnd := dec_none hG (A := canonF c) (by rw [← hvA]; exact hnone)
    rw [canonGen_succ_none sub p (getD_of_get hn) hnd]
    have hq0 := genE_q_zero hιc hsubm hC hM hcm (hexp c (List.mem_of_getElem? hn)) hg
    rcases try_genE htry with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rw [hm] at hap <;>
      simp only [hscale, lookD, List.find?_nil, Option.map_none, Option.getD_none] at hap
    · rw [hq0] at hap
      exact visit_steps_genE hG hn (fun v' hv' => by rw [hg] at hv'; cases hv'; exact hvA)
        (vecOf_cv_zero hlc _ _ _ _) (apply_fields hap).1
    · exact visit_steps_genE hG hn (fun v' hv' => by rw [hg] at hv'; cases hv'; exact hvA)
        (vecOf_cv_zero hlc _ _ _ _) (apply_fields hap).1
  all_goals first
    | exact steps_plain hG h (fun _ _ _ _ ha => by cases ha)
        (canonGen_succ_some sub p (getD_of_get ‹sub[p]? = some (ExprK.exp _)›)
          (dec_some hreg hG (by
            rw [← exp_child_canon hsub hexp hC ‹sub[p]? = some (ExprK.exp _)›
              ‹b.s.get (posOf sub _) = some _›]
            exact ‹spanQS b.s.T.w (b.s.T.D _) = some _›)))
    | exact logRw_steps hG ‹sub[p]? = some (ExprK.log _)› h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)
    | exact steps_plain hG h (fun _ _ _ _ ha => by cases ha) (canonGen_succ_of sub p (fun c hc =>
        ‹∀ (c : ExprK K), _ = ExprK.exp c → False› c (by rw [getD_of_get ‹sub[p]? = some _›] at hc; exact hc)))
    | exact steps_plain hG h (fun _ _ _ _ ha => by cases ha) (canonGen_succ_of sub p (fun c hc => by
        rw [getD_of_get ‹sub[p]? = some _›] at hc; cases hc))

end StepG


section Q

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- The shifts vanish against a combination with no log coefficient. -/
theorem shK_zero_of {s : StC K} (hsh : ShOK s) {k : List ℤ}
    (hk : ∀ j : Fin s.n, isLogStep s.T j = true → k.getD j 0 = 0) : s.shK k = 0 := by
  unfold StC.shK
  refine foldr_zip_zero _ _ fun i => ?_
  by_cases hi : i < s.n
  · by_cases hl : isLogStep s.T ⟨i, hi⟩ = true
    · exact .inl (hk ⟨i, hi⟩ hl)
    · exact .inr (hsh.2 ⟨i, hi⟩ (by simpa using hl))
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hsh.1]; omega)]
    rfl

/-- **An exp constant is canonical**: `A − Q` lies in the span of the canonical generators. -/
theorem expConst_canon {s : StC K} (hreg : IsRegularTowerK s.T) {G : List (LvlK K 0)}
    (hG : ExpStepsAre s.T G) (hsh : ShOK s) {A : LvlK K 0} {r : Fin s.n → ℚ}
    (hr : spanQS s.T.w (s.T.D (lift0 s.n A)) = some r) (hint : ∀ j, (r j).den = 1) {q : K}
    (hq : constOfK (lift0 s.n A - combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n)
      s.T.theta) = some q) :
    A - LvlK.cst 0 (q + s.shK ((List.finRange s.n).map fun j => (r j).num)) ∈
      Submodule.span ℚ {x | x ∈ G} := by
  have hspec := (spanQS_spec _ _).1 _ hr
  have hlog := log_coeffs_zero_of_span s.T hreg (hG.argsL0 s.T G) ⟨A, rfl⟩ r hspec
  have hget : ∀ j : Fin s.n, ((List.finRange s.n).map fun j => (r j).num).getD j 0 = (r j).num := by
    intro j
    have hfr : (List.finRange s.n)[(j : ℕ)]? = some j := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hfr]; rfl
  have hsh0 : s.shK ((List.finRange s.n).map fun j => (r j).num) = 0 :=
    shK_zero_of hsh fun j hj => by rw [hget j, hlog j hj]; rfl
  have hcomb : combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n) s.T.theta =
      combQK r s.T.theta := by
    unfold combZ vecOf
    congr 1
    funext j
    rw [hget j]
    have := (Rat.den_eq_one_iff (r j)).1 (hint j)
    exact_mod_cast this
  obtain ⟨y, hy, hyθ⟩ := theta_span s.T G hG r hlog
  have hc := constOfK_spec hq
  rw [hcomb, hyθ, ← map_sub, ← lift0_cst] at hc
  have hAy := RingHom.injective (lift0 s.n) hc
  rw [hsh0, add_zero, hAy]
  simpa using hy

/-- **F2's first cross-pass lemma: an exp position's constant is the same in any two passes.** Two
states at the same position whose towers' exp steps are the canonical list, both in the integral
branch of the exp step, give the same constant `Q`. -/
theorem expConst_same (sub : List (ExprK K)) (p : ℕ) {A : LvlK K 0}
    {s₁ s₂ : StC K} (hreg₁ : IsRegularTowerK s₁.T) (hreg₂ : IsRegularTowerK s₂.T)
    (hG₁ : ExpStepsAre s₁.T (canonGen sub p)) (hG₂ : ExpStepsAre s₂.T (canonGen sub p))
    (hsh₁ : ShOK s₁) (hsh₂ : ShOK s₂) {r₁ : Fin s₁.n → ℚ} {r₂ : Fin s₂.n → ℚ}
    (hr₁ : spanQS s₁.T.w (s₁.T.D (lift0 s₁.n A)) = some r₁) (hi₁ : ∀ j, (r₁ j).den = 1)
    (hr₂ : spanQS s₂.T.w (s₂.T.D (lift0 s₂.n A)) = some r₂) (hi₂ : ∀ j, (r₂ j).den = 1) {q₁ q₂ : K}
    (hq₁ : constOfK (lift0 s₁.n A - combZ (vecOf ((List.finRange s₁.n).map fun j => (r₁ j).num) s₁.n)
      s₁.T.theta) = some q₁)
    (hq₂ : constOfK (lift0 s₂.n A - combZ (vecOf ((List.finRange s₂.n).map fun j => (r₂ j).num) s₂.n)
      s₂.T.theta) = some q₂) :
    q₁ + s₁.shK ((List.finRange s₁.n).map fun j => (r₁ j).num) =
      q₂ + s₂.shK ((List.finRange s₂.n).map fun j => (r₂ j).num) := by
  have h₁ := expConst_canon hreg₁ hG₁ hsh₁ hr₁ hi₁ hq₁
  have h₂ := expConst_canon hreg₂ hG₂ hsh₂ hr₂ hi₂ hq₂
  have hd := sub_mem h₂ h₁
  rw [sub_sub_sub_cancel_left, ← map_sub] at hd
  exact (sub_eq_zero.1 (const_zero_of_span (canonGen_indep sub p) hd))

end Q


section QWalk

open Risch.TB.L5 Risch.TB.R3 Risch.TB.Sat Risch.TB.AI Risch.Analytic

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- **F2's pass invariant**: values canonical in the state and the mirror; the tower's exp steps
the canonical list up to the current position. -/
def QInv (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K) : Prop :=
  CanonVal sub b.s ∧ MirCanon sub0 b ∧ ExpStepsAre b.s.T (canonGen sub b.s.val.length)

theorem QInv.start (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (L : List (LedgerE K))
    (epos : List ℕ) (L0 : Option (List (LedgerE K₀))) :
    QInv sub sub0 (⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩ :
      BSt K₀ K) := by
  refine ⟨fun pv hpv => (by cases hpv), fun m hm => ?_, ?_⟩
  · cases L0 with
    | none => cases hm
    | some L0 => cases hm; exact fun pv hpv => (by cases hpv)
  · show ExpStepsAre TowerK.base (canonGen sub 0)
    rfl

/-- **Every in-class step on the headline's scope keeps `QInv`.** -/
theorem bstep_go_QInv {cf : BCfg K₀ K} {φ : K₀ →+* K} (hιc : cf.ι = ⇑φ) {rn : BRun K}
    (hscale : rn.scale = []) (hlc : rn.lc = []) (hsp : rn.splitAt = []) {e : ExprK K}
    {sub : List (ExprK K)} (hsub : sub = e.subterms) {e0 : ExprK K₀} {sub0 : List (ExprK K₀)}
    (hsub0 : sub0 = e0.subterms) (hsubm : sub = sub0.map (ExprK.mapC φ))
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true) {b b' : BSt K₀ K} {a : ℕ}
    (hreg : IsRegularTowerK b.s.T) (hpos : b.s.val.map Prod.fst = List.range a)
    (hQ : QInv sub sub0 b) (h : bstep cf rn sub sub0 b a = .go b') : QInv sub sub0 b' := by
  obtain ⟨hC, hM, hG⟩ := hQ
  have hlen : b.s.val.length = a := by simpa using congrArg List.length hpos
  have hlen' : b'.s.val.length = a + 1 := by
    simpa [hpos] using congrArg List.length (bstep_go_fst h)
  rw [hlen] at hG
  obtain ⟨hC', hM'⟩ := bstep_go_canon hsp hsub hsub0 hC hM h
  refine ⟨hC', hM', ?_⟩
  rw [hlen']
  exact bstep_go_steps hιc hscale hlc hsp hsub hsubm hexp hreg hC hM hG h

end QWalk

end Risch.S2b
