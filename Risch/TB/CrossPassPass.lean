import Risch.TB.CrossPassLogStep

/-!
# The cross-pass lemma at the pass level (known debt 27, the restart alternative)

ADR 0051, the restart alternative (signed off 2026-12-09): after a re-basing restart, the new pass
runs, up to the restart position, as the re-based image of the previous one. The step lemma is
`bstep_mapRebase`; here it is lifted to `bpass.go` under any invariant that the original pass
preserves and that gives the step lemma's hypotheses (`go_mapRebase`), and the pass is cut at its
first non-continuing step (`go_cut`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **The pass, lifted.** If every step of the original run that starts from a state satisfying
`Inv` keeps `Inv` and re-bases (the new run's step from the re-based state gives the re-based
result), then so does the run over a list of positions. -/
theorem go_mapRebase {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} (Inv : BSt K₀ K → Prop)
    (ps : List ℕ)
    (hpres : ∀ bb bb1 p, p ∈ ps → Inv bb → bstep cf rn sub sub0 bb p = .go bb1 →
      Inv bb1 ∧ bstep cf rn' sub sub0 (bb.mapRebase cf fd) p = .go (bb1.mapRebase cf fd))
    {b b' : BSt K₀ K} (hb : Inv b) (h : bpass.go cf rn sub sub0 ps b = .go b') :
    bpass.go cf rn' sub sub0 ps (b.mapRebase cf fd) = .go (b'.mapRebase cf fd) := by
  induction ps generalizing b with
  | nil => simp only [bpass.go] at h ⊢; cases h; rfl
  | cons p ps ih =>
    simp only [bpass.go] at h ⊢
    cases hs : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hs] at h
      obtain ⟨hI, hs'⟩ := hpres b b1 p (List.mem_cons_self ..) hb hs
      rw [hs']
      exact ih (fun bb bb1 q hq => hpres bb bb1 q (List.mem_cons_of_mem _ hq)) hI h
    | _ => rw [hs] at h; cases h

/-- **The pass, cut at its first non-continuing step.** -/
theorem go_cut {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    (ps : List ℕ) (b : BSt K₀ K) (r : BR K₀ K) (hr : ∀ b', r ≠ .go b')
    (h : bpass.go cf rn sub sub0 ps b = r) :
    ∃ qs p rest bp, ps = qs ++ p :: rest ∧ bpass.go cf rn sub sub0 qs b = .go bp ∧
      bstep cf rn sub sub0 bp p = r := by
  induction ps generalizing b with
  | nil => simp only [bpass.go] at h; exact absurd h.symm (hr b)
  | cons p ps ih =>
    simp only [bpass.go] at h
    cases hs : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hs] at h
      obtain ⟨qs, q, rest, bp, hps, hgo, hst⟩ := ih b1 h
      exact ⟨p :: qs, q, rest, bp, by rw [hps]; rfl, by simp only [bpass.go, hs]; exact hgo, hst⟩
    | _ =>
      rw [hs] at h
      exact ⟨[], p, ps, b, rfl, rfl, by rw [hs]; exact h⟩

/-- The pass's starting state is its own re-based image. -/
theorem init_mapRebase (cf : BCfg K₀ K) (fd : List (ℕ × ℕ)) :
    BSt.mapRebase cf fd
      (⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩ : BSt K₀ K) =
      ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩ := rfl

/-- **The cross-pass lemma (pass level).** A pass that stopped at position `p` (a re-basing restart,
or any non-continuing step) ran through the positions before `p`; the next pass, on the new choices,
runs through the same positions as the re-based image of the first, provided each of the first
pass's steps there keeps `Inv` and re-bases. -/
theorem bpass_mapRebase_upTo {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} (Inv : BSt K₀ K → Prop)
    (hI0 : Inv ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩)
    {r : BR K₀ K} (hr : ∀ b', r ≠ .go b') (h : bpass cf rn sub sub0 [] [] (some []) = r)
    (hpres : ∀ bb bb1 p, p < sub.length → Inv bb → bstep cf rn sub sub0 bb p = .go bb1 →
      Inv bb1 ∧ bstep cf rn' sub sub0 (bb.mapRebase cf fd) p = .go (bb1.mapRebase cf fd)) :
    ∃ qs p rest bp, List.range sub.length = qs ++ p :: rest ∧
      bpass.go cf rn sub sub0 qs ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩ =
        .go bp ∧ bstep cf rn sub sub0 bp p = r ∧
      bpass.go cf rn' sub sub0 qs ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩ =
        .go (bp.mapRebase cf fd) := by
  obtain ⟨qs, p, rest, bp, hps, hgo, hst⟩ := go_cut _ _ r hr h
  refine ⟨qs, p, rest, bp, hps, hgo, hst, ?_⟩
  rw [← init_mapRebase cf fd]
  refine go_mapRebase Inv qs (fun bb bb1 q hq => hpres bb bb1 q ?_) hI0 hgo
  have : q ∈ List.range sub.length := by rw [hps]; exact List.mem_append_left _ hq
  exact List.mem_range.mp this


/-- (option (a′)) At an uncharged position both guards are open: the step is the uncharged run's. -/
theorem bstep_uncharged_at {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b : BSt K₀ K} {p : ℕ} (hp : rn.charged.contains (1, p) = false) :
    bstep cf rn sub sub0 b p = bstep cf { rn with charged := [] } sub sub0 b p := by
  rcases bstep_charged_or (cf := cf) (rn := rn) (sub := sub) (sub0 := sub0) (b := b) (p := p) with h | h
  · exact h
  · unfold bstep
    simp only [hp, List.contains_nil]

/-- (option (a′)) **A pass is the uncharged pass** when no re-basing request it reaches is at a
charged position. -/
theorem go_charged_eq {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} (ps : List ℕ) (b : BSt K₀ K)
    (hq : ∀ qs q rest bp, ps = qs ++ q :: rest →
      bpass.go cf { rn with charged := [] } sub sub0 qs b = .go bp →
      (bstep cf { rn with charged := [] } sub sub0 bp q).isRE = true → rn.charged.contains (1, q) = false) :
    bpass.go cf rn sub sub0 ps b = bpass.go cf { rn with charged := [] } sub sub0 ps b := by
  induction ps generalizing b with
  | nil => rfl
  | cons q ps ih =>
    have hstep : bstep cf rn sub sub0 b q = bstep cf { rn with charged := [] } sub sub0 b q := by
      cases hre : (bstep cf { rn with charged := [] } sub sub0 b q).isRE with
      | false => exact bstep_charged_irrel hre
      | true => exact bstep_uncharged_at (hq [] q ps b rfl rfl hre)
    simp only [bpass.go]
    rw [hstep]
    cases hs : bstep cf { rn with charged := [] } sub sub0 b q with
    | go b1 =>
      exact ih b1 fun qs q' rest bp hps hgo hre =>
        hq (q :: qs) q' rest bp (by rw [hps]; rfl) (by simp only [bpass.go, hs]; exact hgo) hre
    | _ => rfl

end Risch.TB
