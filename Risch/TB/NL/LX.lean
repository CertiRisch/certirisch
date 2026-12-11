import Risch.TB.NL.Complete

/-!
# ADR 0063 step 2: exact lifts along an empty-ledger witness-free pass (no realization)

The algebraic part of `RX`: the tower and every visited value are exact lifts from `K₀` (`LX`). Every
visit of an empty-ledger witness-free pass keeps it (`LX.visit`), so the final state of pass 1 has a
symbol-free tower (S2-S2, S2-S5a).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {e₀ : ExprK K₀}

/-- **Exact lifts**: the tower (its `θ` and radicals) and every visited value lift from `K₀`. -/
structure LX (φ : K₀ →+* K) (s : StC K) where
  T₀ : TowerK K₀ s.n
  lift : TLift φ T₀ s.T
  hθl : ∀ j, s.T.theta j = LvlK.mapRH φ s.n (T₀.theta j)
  hrl : ∀ j, s.T.rad j = LvlK.mapRH φ s.n (T₀.rad j)
  hval : ∀ pv ∈ s.val, ∃ v₀, pv.2 = LvlK.mapRH φ s.n v₀

theorem LX.get {s : StC K} (I : LX φ s) {q : ℕ} {v : LvlK K s.n} (hg : s.get q = some v) :
    ∃ v₀, v = LvlK.mapRH φ s.n v₀ := I.hval _ (StC.mem_val_of_get hg)

def LX.set {s : StC K} (I : LX φ s) (p : ℕ) (v : LvlK K s.n) (hv : ∃ v₀, v = LvlK.mapRH φ s.n v₀) :
    LX φ (s.set p v) where
  T₀ := I.T₀
  lift := I.lift
  hθl := I.hθl
  hrl := I.hrl
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · exact I.hval pv hpv
    · cases hpv with
      | head => exact hv
      | tail _ h => cases h

/-- A pushed step with exact lifts. -/
def LX.ofPush {s : StC K} (I : LX φ s) {st₀ : StepK K₀ s.n} {st : StepK K s.n} {p : ℕ}
    {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hlift : TLift φ (I.T₀.snoc st₀) (s.T.snoc st))
    (hθ : (s.T.snoc st).theta (Fin.last s.n) =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).theta (Fin.last s.n)))
    (hr : (s.T.snoc st).rad (Fin.last s.n) =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).rad (Fin.last s.n)))
    (hnew : ∃ v₀, f (LvlK.t s.n) = LvlK.mapRH φ (s.n + 1) v₀) :
    LX φ (s.push st p hh f) where
  T₀ := I.T₀.snoc st₀
  lift := hlift
  hθl := fun j => by
    refine Fin.lastCases hθ (fun i => ?_) j
    show (s.T.snoc st).theta i.castSucc =
      LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).theta i.castSucc)
    rw [theta_snoc_cs, theta_snoc_cs, I.hθl, mapRH_up]
  hrl := fun j => by
    refine Fin.lastCases hr (fun i => ?_) j
    show (s.T.snoc st).rad i.castSucc = LvlK.mapRH φ (s.n + 1) ((I.T₀.snoc st₀).rad i.castSucc)
    rw [rad_snoc_cs', rad_snoc_cs', I.hrl, mapRH_up]
  hval := fun pv hpv => by
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
      obtain ⟨v₀, hv⟩ := I.hval pv' hpv'
      exact ⟨LvlK.up v₀, by
        show LvlK.up pv'.2 = LvlK.mapRH φ (s.n + 1) (LvlK.up v₀); rw [hv, mapRH_up]⟩
    · cases hpv with
      | head => exact hnew
      | tail _ h => cases h

theorem LX.combQK_lift {s : StC K} (I : LX φ s) (r : Fin s.n → ℚ) :
    combQK r s.T.theta = LvlK.mapRH φ s.n (combQK r I.T₀.theta) := by
  unfold combQK; rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_ratCast, I.hθl]

theorem LX.combZ_lift {s : StC K} (I : LX φ s) (r : Fin s.n → ℤ) :
    combZ r s.T.theta = LvlK.mapRH φ s.n (combZ r I.T₀.theta) := by
  unfold combZ; exact I.combQK_lift _

theorem LX.radProdK_lift {s : StC K} (I : LX φ s) (k : Fin s.n → ℤ) :
    radProdK k s.T.rad = LvlK.mapRH φ s.n (radProdK k I.T₀.rad) := by
  unfold radProdK; rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀, I.hrl]

/-- **One visit keeps the exact lifts and the zero shifts.** -/
theorem LX.visit (hι : Function.Injective φ) {σ : List K} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (I : LX φ s) (hsh : ∀ h ∈ s.sh, h = 0)
    (hv : visitC σ [] (e₀.mapC φ).subterms s p a = .ok s')
    (hgenL : ∀ h, a = .genL h → h = 0)
    (hW : ∀ u hh, a ≠ .genW u hh) : Nonempty (LX φ s') ∧ ∀ h ∈ s'.sh, h = 0 := by
  have hpush : ∀ {st : StepK K s.n} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} {h : K}, h = 0 →
      ∀ x ∈ (s.push st p h f).sh, x = 0 := by
    intro st f h h0 x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsh x hx
    · rw [List.mem_singleton.mp hx, h0]
  obtain ⟨-, hV⟩ := visitC_ok hW hv
  cases hV with
  | x hn => exact ⟨⟨I.set p _ ⟨LvlK.x s.n, (mapRH_x s.n).symm⟩⟩, hsh⟩
  | cst c hn =>
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i c₀
    subst he
    exact ⟨⟨I.set p _ ⟨LvlK.cst s.n c₀, (mapRH_cst φ s.n c₀).symm⟩⟩, hsh⟩
  | add b c vb vc hn hb hc =>
    obtain ⟨u₀, rfl⟩ := I.get hb; obtain ⟨w₀, rfl⟩ := I.get hc
    exact ⟨⟨I.set p _ ⟨u₀ + w₀, by rw [map_add]⟩⟩, hsh⟩
  | mul b c vb vc hn hb hc =>
    obtain ⟨u₀, rfl⟩ := I.get hb; obtain ⟨w₀, rfl⟩ := I.get hc
    exact ⟨⟨I.set p _ ⟨u₀ * w₀, by rw [map_mul]⟩⟩, hsh⟩
  | neg b vb hn hb =>
    obtain ⟨u₀, rfl⟩ := I.get hb
    exact ⟨⟨I.set p _ ⟨-u₀, by rw [map_neg]⟩⟩, hsh⟩
  | inv b vb hn hb _ =>
    obtain ⟨u₀, rfl⟩ := I.get hb
    exact ⟨⟨I.set p _ ⟨u₀⁻¹, by rw [map_inv₀]⟩⟩, hsh⟩
  | zpow b z vb hn hb _ =>
    obtain ⟨u₀, rfl⟩ := I.get hb
    exact ⟨⟨I.set p _ ⟨u₀ ^ z, by rw [map_zpow₀]⟩⟩, hsh⟩
  | genL b vb hv0 hh hn hb =>
    have hh0 := hgenL hh rfl
    subst hh0
    obtain ⟨v₀, hv₀⟩ := I.get hb
    subst hv₀
    have hv₀0 : v₀ ≠ 0 := fun h0 => hv0 (by rw [h0, map_zero])
    have hlift := TLift.log hv₀0 hv0 1 I.lift (by rw [map_one, one_mul])
    refine ⟨⟨I.ofPush hlift ?_ ?_ ⟨LvlK.t s.n, by rw [mapRH_t, map_zero, sub_zero]⟩⟩, hpush rfl⟩
    · simp only [TowerK.theta, Fin.lastCases_last]; rw [mapRH_t]
    · simp only [TowerK.rad, Fin.lastCases_last]; rw [mapRH_up]
  | genE b vb d c q m hn hb hd _ hq =>
    have hq0 : q = 0 := by rw [combA_nil, shK_zero_sh hsh, sub_zero] at hq; exact hq
    subst hq0
    obtain ⟨v₀, hv₀⟩ := I.get hb
    subst hv₀
    have hd' : ((d : ℕ) : LvlK K s.n) = LvlK.mapRH φ s.n ((d : ℕ) : LvlK K₀ s.n) := by
      rw [map_natCast]
    have harg : (LvlK.mapRH φ s.n v₀ - LvlK.cst s.n 0 + combZ (vecOf c s.n) s.T.theta) /
        ((d : ℕ) : LvlK K s.n) =
        LvlK.mapRH φ s.n ((v₀ + combZ (vecOf c s.n) I.T₀.theta) / ((d : ℕ) : LvlK K₀ s.n)) +
          LvlK.cst s.n 0 := by
      rw [I.combZ_lift, hd', map_div₀, map_add]
      have h0 : LvlK.cst s.n (0 : K) = 0 := map_zero _
      rw [h0, sub_zero, add_zero]
    have hlift := TLift.exp 0 I.lift harg
    refine ⟨⟨I.ofPush hlift ?_ ?_ ⟨npowB (LvlK.t s.n) d *
        LvlK.up (radProdK (fun j => - vecOf c s.n j) I.T₀.rad), ?_⟩⟩, hpush rfl⟩
    · simp only [TowerK.theta, Fin.lastCases_last]; rw [mapRH_up, harg]; simp
    · simp only [TowerK.rad, Fin.lastCases_last]; rw [mapRH_t]
    · have h1 : LvlK.cst s.n (1 : K) = 1 := map_one _
      rw [combB_nil, h1, mul_one, map_mul (LvlK.mapRH φ (s.n + 1)), npowB_eq, npowB_eq,
        map_pow, mapRH_t, mapRH_up, ← I.radProdK_lift]

  | rwE b vb k m q hn hb _ hvb hq =>
    have hq0 : q = 0 := by rw [combA_nil, shK_zero_sh hsh, add_zero] at hq; exact hq
    subst hq0
    exact ⟨⟨I.set p _ ⟨radProdK (vecOf k s.n) I.T₀.rad, by rw [combB_nil, ← I.radProdK_lift]; simp⟩⟩,
      hsh⟩
  | rwL b vb N k m hn hb hv0 hN _ hpow =>
    refine ⟨⟨I.set p _ ⟨combQK (fun j => (vecOf k s.n j : ℚ) / N) I.T₀.theta, ?_⟩⟩, hsh⟩
    rw [combA_nil, shK_zero_sh hsh, sub_zero, zero_div, ← I.combQK_lift]; simp

theorem apply_lx (hι : Function.Injective φ) {cf : BCfg K₀ K}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (I : LX φ b.s) (hsh : ∀ h ∈ b.s.sh, h = 0)
    (h : b.apply cf (e₀.mapC φ).subterms e₀.subterms p a L a0 gen ev epos base = .go b')
    (hL : b'.L = [])
    (hgenL : ∀ h, a = .genL h → h = 0) (hW : ∀ u hh, a ≠ .genW u hh) :
    Nonempty (LX φ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  obtain ⟨hv, -, hLe⟩ := apply_fields_cs h
  rw [← hLe, hL] at hv
  exact I.visit hι hsh hv hgenL hW

theorem logRw_lx (hι : Function.Injective φ) {cf : BCfg K₀ K}
    {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K} (I : LX φ b.s) (hsh : ∀ h ∈ b.s.sh, h = 0)
    (h : bstep.logRw cf (e₀.mapC φ).subterms e₀.subterms b p c = .go b') (hL : b'.L = []) :
    Nonempty (LX φ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    try obtain ⟨_, _, _, rfl⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    refine apply_lx hι I hsh h hL ?_ ?_
    · intro _ ha; cases ha
    · intro _ _ ha; cases ha

theorem split_lx (hι : Function.Injective φ) {cf : BCfg K₀ K}
    {rn : BRun K} {p : ℕ} {c : ExprK K} {ws : List (LW K)} {b0 bb b' : BSt K₀ K}
    (hfold : ws.foldl (pushF cf (e₀.mapC φ).subterms e₀.subterms p rn) (.go b0) = .go bb)
    (I : LX φ b0.s) (hsh : ∀ h ∈ b0.s.sh, h = 0)
    (h : bstep.logRw cf (e₀.mapC φ).subterms e₀.subterms bb p c = .go b') (hL : b'.L = [])
    (hW : hasW b' = false) : Nonempty (LX φ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  obtain ⟨-, hnoW⟩ := pushF_fold_noW ws b0 bb hfold
  have hWb : hasW bb = false := by
    cases hb : hasW bb with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨x, hx, hxW⟩ := List.any_eq_true.mp hb
      have : hasW b' = true := List.any_eq_true.mpr ⟨x, (logRw_anns h).subset hx, hxW⟩
      rw [hW] at this; cases this
  have hs : bb = b0 := hnoW hWb
  subst hs
  exact logRw_lx hι I hsh h hL

/-- **One builder step keeps the exact lifts** (as `bstep_go_rx`, without the realization, and
for any tower scale and log combination). -/
theorem bstep_go_lx (hι : Function.Injective φ) {cf : BCfg K₀ K} {rn : BRun K}
    (hshift : rn.shift = []) {b b' : BSt K₀ K} {p : ℕ} (I : LX φ b.s)
    (hsh : ∀ h ∈ b.s.sh, h = 0) (h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p = .go b')
    (hL : b'.L = []) (hW : hasW b' = false) : Nonempty (LX φ b'.s) ∧ ∀ h ∈ b'.s.sh, h = 0 := by
  have hsh0 : lookD rn.shift p (0 : K) = 0 := by rw [hshift]; rfl
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | (refine apply_lx hι I hsh h hL ?_ ?_
       · intro _ ha; cases ha
       · intro _ _ ha; cases ha)
    | (refine apply_lx hι I hsh h hL ?_ ?_
       · intro _ ha; cases ha; exact hsh0
       · intro _ _ ha; cases ha)
    | exact logRw_lx hι I hsh h hL
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       refine apply_lx hι I hsh hap hL ?_ ?_
       · intro _ ha
         rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha)
       · intro _ _ ha
         rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha))
    | skip
  all_goals first
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | skip
  all_goals try (cases h)
  case h_1.refl =>
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> subst hm <;>
    · obtain ⟨⟨I'⟩, hs'⟩ := apply_lx hι I hsh hap hL (fun _ ha => by cases ha)
        (fun _ _ ha => by cases ha)
      exact ⟨⟨I'⟩, hs'⟩
  all_goals first
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | skip
  all_goals
    have hf : List.foldl (pushF cf _ _ p rn) _ _ = _ := hfold
    exact split_lx hι hf (by exact I) (by exact hsh) h hL hW

/-- **The exact lifts along a pass**, up to its last `go` state. -/
theorem walk_lx (hι : Function.Injective φ) {cf : BCfg K₀ K} {rn : BRun K} (hshift : rn.shift = []) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), LX φ b.s → (∀ h ∈ b.s.sh, h = 0) →
      (stOf (bpass.go cf rn (e₀.mapC φ).subterms e₀.subterms ps b)).L = [] →
      hasW (stOf (bpass.go cf rn (e₀.mapC φ).subterms e₀.subterms ps b)) = false →
      Nonempty (LX φ (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms ps b).s) ∧
        ∀ h ∈ (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms ps b).s.sh, h = 0
  | [], b, I, hsh, _, _ => ⟨⟨I⟩, hsh⟩
  | p :: ps, b, I, hsh, hL, hW => by
    simp only [W0.lastGo]
    simp only [bpass.go] at hL hW
    cases h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p with
    | go b' =>
      rw [h] at hL hW
      dsimp only at hL hW ⊢
      have hE := pass_mono (cf := cf) (rn := rn) (sub := (e₀.mapC φ).subterms) (sub0 := e₀.subterms) ps b'
      obtain ⟨⟨I'⟩, hsh'⟩ := bstep_go_lx hι hshift I hsh h (hE.L_nil hL) (hE.noW hW)
      exact walk_lx hι hshift ps b' I' hsh' hL hW
    | _ => exact ⟨⟨I⟩, hsh⟩

/-! ### The state a non-`go` step carries -/

/-- A result's state keeps the tower `s₀`, or carries a witness generator. -/
def KeepT (s₀ : StC K) (r : BR K₀ K) : Prop := (stOf r).s = s₀ ∨ hasW (stOf r) = true

theorem pushF_keepT {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} {s₀ : StC K} (acc : BR K₀ K) (u : LW K) (h : KeepT s₀ acc) :
    KeepT s₀ (pushF cf sub sub0 p rn acc u) := by
  unfold pushF
  cases acc with
  | go bb =>
    dsimp only
    split_ifs with hz
    · exact h
    · split
      · exact h
      · split
        · right
          exact List.any_eq_true.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · exact h
  | _ => exact h

theorem pushF_fold_keepT {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} {s₀ : StC K} : ∀ (ws : List (LW K)) (acc : BR K₀ K), KeepT s₀ acc →
      KeepT s₀ (ws.foldl (pushF cf sub sub0 p rn) acc)
  | [], acc, h => h
  | u :: ws, acc, h => pushF_fold_keepT ws _ (pushF_keepT acc u h)

theorem apply_keepT {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    {r : BR K₀ K} (h : b.apply cf sub sub0 p a L a0 gen ev epos base = r) (hng : ∀ b', r ≠ .go b') :
    stOf r = b := by
  unfold BSt.apply at h
  split at h
  · exact absurd h.symm (hng _)
  · subst h; rfl

theorem logRw_keepT {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {c : ExprK K} {r : BR K₀ K} (h : bstep.logRw cf sub sub0 b p c = r)
    (hng : ∀ b', r ≠ .go b') : stOf r = b := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (subst h; rfl)
    | exact apply_keepT h hng

theorem logRw_keepT' {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b : BSt K₀ K} {p : ℕ} {c : ExprK K} {r : BR K₀ K} {s₀ : StC K}
    (h : bstep.logRw cf sub sub0 b p c = r) (hng : ∀ b', r ≠ .go b') (hk : KeepT s₀ (.go b)) :
    KeepT s₀ r := by
  unfold KeepT; rw [logRw_keepT h hng]; exact hk

/-- **A non-`go` step keeps the tower, or its state carries a witness generator.** -/
theorem bstep_keepT {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b : BSt K₀ K} {p : ℕ} {r : BR K₀ K} (h : bstep cf rn sub sub0 b p = r)
    (hng : ∀ b', r ≠ .go b') : KeepT b.s r := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (subst h; exact .inl rfl)
    | (left; rw [apply_keepT h hng]; done)
    | (left; rw [logRw_keepT h hng]; done)
    | exact absurd h.symm (hng _)
    | skip
  all_goals
    have hf : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := ‹List.foldl _ _ _ = _›
    first
    | exact logRw_keepT' h hng (hf ▸ pushF_fold_keepT _ _ (.inl rfl))
    | (subst h; exact hf ▸ pushF_fold_keepT _ _ (.inl rfl))

/-! ### Pass 1's final state -/

def LX.init : LX φ (StC.init : StC K) where
  T₀ := .base
  lift := .base
  hθl := fun j => j.elim0
  hrl := fun j => j.elim0
  hval := fun pv hpv => by cases hpv

/-- **The final state of an empty-ledger witness-free pass has an exactly lifted tower.** -/
theorem pass_lx (hι : Function.Injective φ) {cf : BCfg K₀ K} {e₀ : ExprK K₀} {rn : BRun K}
    (hshift : rn.shift = [])
    (hL : (stOf (bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []))).L = [])
    (hW : hasW (stOf (bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []))) = false) :
    Nonempty (LX φ (stOf (bpass cf rn (e₀.mapC φ).subterms e₀.subterms [] [] (some []))).s) := by
  unfold bpass at hL hW ⊢
  set b₀ : BSt K₀ K := ⟨StC.init, [], [], [], [], [], [], (some ([] : List (LedgerE K₀))).map
    fun L0 => (StC.init, [], L0), []⟩
  set ps := List.range (e₀.mapC φ).subterms.length
  obtain ⟨⟨I⟩, -⟩ := walk_lx (e₀ := e₀) hι hshift ps b₀ LX.init (fun h hh => by cases hh) hL hW
  rcases W0.bpass_go_last rn (e₀.mapC φ).subterms e₀.subterms ps b₀ with hg | ⟨m, hg, hng⟩
  · rw [hg]; exact ⟨I⟩
  · rw [hg] at hW ⊢
    rcases bstep_keepT rfl hng with hk | hk
    · rw [hk]; exact ⟨I⟩
    · rw [hW] at hk; cases hk

/-- **S2-S5a's generic core.** -/
theorem noSymRun_of (hι : Function.Injective φ) {cf : BCfg K₀ K} (hφ : (⇑φ : K₀ → K) = cf.ι)
    {e₀ : ExprK K₀} (h : NoLedgerRun cf e₀) : NoSymRun cf e₀ := by
  intro rn hr
  obtain ⟨hL, hW⟩ := NoLedgerRun.reached h hr
  rw [← stOf_eq]
  rw [← hφ] at hr hL hW ⊢
  obtain ⟨I⟩ := pass_lx hι (reached_shift hr) hL hW
  intro j
  refine ⟨I.T₀.w j, ?_⟩
  rw [I.lift.w j, LvlK.mapRH_coe]
  exact congrFun (congrArg (fun f => LvlK.mapF f _) hφ.symm) _

/-- **S2-S5a (v2). A run with an empty ledger brings no constant symbol into a derivation.** -/
theorem _root_.Risch.TB.noLedgerRun_noSymRun (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : NoSymRun (cfFQ rep k (nEL e₀)) e₀ :=
  noSymRun_of (liftHom k (nEL e₀)).injective rfl h

end Risch.TB.NL
