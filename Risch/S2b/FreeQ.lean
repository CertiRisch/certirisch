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

end Risch.S2b
