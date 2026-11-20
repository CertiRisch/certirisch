import Risch.BuildK.Embed
import Risch.BuildK.Model
import Risch.Build.Rep

/-!
# ADR 0018, S2: the representation theorem over `K` (K11)

**K11 `repOfK_sound`**: ADR 0008's `repOf_sound` over `K`. A checked certificate gives a tower
regular over `K` (through K7) in which every subterm of `e` has a value, and in every exp/log
structure (characteristic 0, `X′ = 1`) in which `e` is defined, for every `σ : K →+* L`, a
differential embedding of the tower with `x ↦ X` and `φ ∘ cst = σ` sends each value to its
subterm's value (`IsRepK`), and the top value to `e`'s.

The proof walks the certificate's visits with ADR 0008's invariant plus the constants conjunct
(`RepInvK`). The base is K9 (`exists_baseK`), a generator step K10 (`extend_stepK`); a rewrite
needs no extension (`ExpLog.E_zcomb`, generic in `L`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog zcomb zprod map_zcomb map_zprod)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## The invariant along the walk -/

section Walk

variable {L : Type u} [Field L] [Differential L]

/-- **The invariant of Rep over `K`** at a state: `φ` is a differential embedding of the current
level, `x ↦ X`, `cst c ↦ σ c`, every visited value goes to its subterm's value, and every step's
`θⱼ` goes into `A` with `E (φ θⱼ) = φ ρⱼ`. -/
def RepInvK (σ : K →+* L) (sub : List (ExprK K)) (S : ExpLog L) (X : L) (s : St K)
    (φ : LvlK K s.n →+* L) : Prop :=
  (∀ a, φ (s.T.D a) = (φ a)′) ∧ φ (LvlK.x s.n) = X ∧ (∀ c, φ (LvlK.cst s.n c) = σ c) ∧
    (∀ pv ∈ s.val, φ pv.2 = (sub.getD pv.1 .x).eval σ S X) ∧
    ∀ j, φ (s.T.theta j) ∈ S.A ∧ S.E (φ (s.T.theta j)) = φ (s.T.rad j)

theorem getD_of_getElem?K {sub : List (ExprK K)} {p : ℕ} {e' : ExprK K} (h : sub[p]? = some e') :
    sub.getD p .x = e' := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

variable {σ : K →+* L} {e : ExprK K} {S : ExpLog L} {X : L}

/-- A visited child's value goes to the child's value. -/
theorem RepInvK.child {s : St K} {φ : LvlK K s.n →+* L} (h : RepInvK σ e.subterms S X s φ)
    {p : ℕ} {node b : ExprK K} (hn : e.subterms[p]? = some node) (hc : b ∈ node.children)
    {vb : LvlK K s.n} (hb : s.get (posOf e.subterms b) = some vb) : φ vb = b.eval σ S X := by
  have := h.2.2.2.1 _ (St.mem_val_of_get hb)
  rw [this, getD_of_getElem?K (getElem?_posOf
    (ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc))]

theorem RepInvK.set {s : St K} {φ : LvlK K s.n →+* L} (h : RepInvK σ e.subterms S X s φ) (p : ℕ)
    (v : LvlK K s.n) (hv : φ v = (e.subterms.getD p .x).eval σ S X) :
    RepInvK σ e.subterms S X (s.set p v) φ := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2.2.2.1 pv hpv
  · rw [List.mem_singleton.mp hpv]; exact hv

theorem RepInvK.push {s : St K} {φ : LvlK K s.n →+* L} (h : RepInvK σ e.subterms S X s φ)
    (st : StepK K s.n) (p : ℕ) (ψ : LvlK K (s.n + 1) →+* L)
    (hD : ∀ a, ψ ((s.T.snoc st).D a) = (ψ a)′) (hup : ∀ a, ψ (LvlK.up a) = φ a)
    (hv : ψ (LvlK.t s.n) = (e.subterms.getD p .x).eval σ S X)
    (hlast : ψ ((s.T.snoc st).theta (Fin.last s.n)) ∈ S.A ∧
      S.E (ψ ((s.T.snoc st).theta (Fin.last s.n))) = ψ ((s.T.snoc st).rad (Fin.last s.n))) :
    RepInvK σ e.subterms S X (s.push st p) ψ := by
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · change ψ (LvlK.up (LvlK.x s.n)) = X; rw [hup]; exact h.2.1
  · intro c; change ψ (LvlK.up (LvlK.cst s.n c)) = σ c; rw [hup]; exact h.2.2.1 c
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, LvlK.t s.n)] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
      change ψ (LvlK.up pv0.2) = _; rw [hup]; exact h.2.2.2.1 pv0 hpv0
    · rw [List.mem_singleton.mp hpv]; exact hv
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases hlast (fun i => ?_) j
    change ψ ((s.T.snoc st).theta i.castSucc) ∈ S.A ∧
      S.E (ψ ((s.T.snoc st).theta i.castSucc)) = ψ ((s.T.snoc st).rad i.castSucc)
    rw [thetaK_castSucc, radK_castSucc, hup, hup]
    exact h.2.2.2.2 i

/-- **One visit keeps the invariant**, given that the new tower is regular and `e` is defined. -/
theorem RepInvK.visit [CharZero L] (hdef : ∀ s' ∈ e.subterms, s'.LocalOK σ S X) {s s' : St K}
    {p : ℕ} (hv : Visited e.subterms s p s') (hreg : IsRegularTowerK s'.T)
    {φ : LvlK K s.n →+* L} (h : RepInvK σ e.subterms S X s φ) :
    ∃ ψ, RepInvK σ e.subterms S X s' ψ := by
  cases hv with
  | x hn => exact ⟨φ, h.set _ _ (by rw [getD_of_getElem?K hn]; exact h.2.1)⟩
  | cst c hn => exact ⟨φ, h.set _ _ (by rw [getD_of_getElem?K hn, h.2.2.1 c]; rfl)⟩
  | add b c vb vc hn hb hc =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_add, h.child hn (by simp [ExprK.children]) hb,
      h.child hn (by simp [ExprK.children]) hc]; rfl
  | mul b c vb vc hn hb hc =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_mul, h.child hn (by simp [ExprK.children]) hb,
      h.child hn (by simp [ExprK.children]) hc]; rfl
  | neg b vb hn hb =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_neg, h.child hn (by simp [ExprK.children]) hb]; rfl
  | inv b vb hn hb h0 =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_inv₀, h.child hn (by simp [ExprK.children]) hb]; rfl
  | zpow b k vb hn hb h0 =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem?K hn, map_zpow₀, h.child hn (by simp [ExprK.children]) hb]; rfl
  | expRw b vb k hn hb hk hid =>
    refine ⟨φ, h.set _ _ ?_⟩
    have hθ : ∀ j, φ (s.T.theta j) ∈ S.A := fun j => (h.2.2.2.2 j).1
    rw [getD_of_getElem?K hn]
    change φ (radProdK (vecOf k s.n) s.T.rad) = S.E (b.eval σ S X)
    rw [← h.child hn (by simp [ExprK.children]) hb, hid, combZ_eq_zcomb, radProd_eq_zprod,
      map_zcomb, map_zprod, S.E_zcomb _ hθ]
    congr 1; funext j; exact ((h.2.2.2.2 j).2).symm
  | logRw b vb k hn hb hk hid =>
    refine ⟨φ, h.set _ _ ?_⟩
    have hθ : ∀ j, φ (s.T.theta j) ∈ S.A := fun j => (h.2.2.2.2 j).1
    rw [getD_of_getElem?K hn]
    change φ (combZ (vecOf k s.n) s.T.theta) = S.Lg (b.eval σ S X)
    rw [← h.child hn (by simp [ExprK.children]) hb, hid, combZ_eq_zcomb, radProd_eq_zprod,
      map_zcomb, map_zprod]
    have : (zprod (vecOf k s.n) fun j => φ (s.T.rad j)) =
        S.E (zcomb (vecOf k s.n) fun j => φ (s.T.theta j)) := by
      rw [S.E_zcomb _ hθ]; congr 1; funext j; exact ((h.2.2.2.2 j).2).symm
    rw [this, S.Lg_E _ (S.zcomb_mem _ hθ)]
  | expGen b vb hn hb =>
    have hbv := h.child hn (by simp [ExprK.children]) hb
    have hA : b.eval σ S X ∈ S.A := hdef _ (List.mem_of_getElem? hn)
    set y := S.E (b.eval σ S X) with hy
    have hlaw : StepLawK s.T φ (.exp vb) y := by
      refine ⟨S.P_ne_zero _ (S.E_mem _ hA), ?_⟩
      rw [hy, S.deriv_E _ hA, h.1 vb, hbv]
    obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK s.T (.exp vb) hreg φ h.1 y hlaw
    refine ⟨ψ, h.push _ _ ψ hD hup ?_ ?_⟩
    · rw [ht, getD_of_getElem?K hn]; rfl
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      rw [hup, hbv, ht]
      exact ⟨hA, rfl⟩
  | logGen b vb h0 hn hb =>
    have hbv := h.child hn (by simp [ExprK.children]) hb
    have hP : b.eval σ S X ∈ S.P := hdef _ (List.mem_of_getElem? hn)
    set y := S.Lg (b.eval σ S X) with hy
    have hlaw : StepLawK s.T φ (.log vb h0) y := by
      change y′ = φ (s.T.D vb) / φ vb
      rw [hy, S.deriv_Lg hP, h.1 vb, hbv]
    obtain ⟨ψ, hD, hup, ht⟩ := extend_stepK s.T (.log vb h0) hreg φ h.1 y hlaw
    refine ⟨ψ, h.push _ _ ψ hD hup ?_ ?_⟩
    · rw [ht, getD_of_getElem?K hn]; rfl
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      rw [hup, hbv, ht]
      exact ⟨S.Lg_mem _ hP, S.E_Lg _ hP⟩

/-- The tower of a later state is regular only if this one's is. -/
theorem Visited.regular_ofK {sub : List (ExprK K)} {s s' : St K} {p : ℕ}
    (hv : Visited sub s p s') (h : IsRegularTowerK s'.T) : IsRegularTowerK s.T := by
  cases hv <;> first | exact h | exact IsRegularTowerK.of_snoc h

/-- **The walk gives an embedding**, on every regular end state. -/
theorem walk_repK [CharZero L] [Algebra.IsAlgebraic ℚ K] (hX : X′ = 1) (hdef : e.Defined σ S X)
    {vs : List (ℕ × Ann)} {s : St K} (hw : walk e.subterms vs = .ok s)
    (hreg : IsRegularTowerK s.T) : ∃ φ, RepInvK σ e.subterms S X s φ := by
  have hloc := (ExprK.defined_iff σ S X e).mp hdef
  refine walk_induction' (sub := e.subterms)
    (fun s => IsRegularTowerK s.T → ∃ φ, RepInvK σ e.subterms S X s φ) ?_ ?_ hw hreg
  · intro _
    obtain ⟨φ, hD, hx, hc⟩ := exists_baseK σ X hX
    refine ⟨φ, ?_⟩
    unfold RepInvK
    exact ⟨hD, hx, hc, (fun pv hpv => by cases hpv), fun j => Fin.elim0 j⟩
  · intro s p s' _ hv ih hreg'
    obtain ⟨φ, hφ⟩ := ih (hv.regular_ofK hreg')
    exact RepInvK.visit hloc hv hreg' hφ

end Walk

/-! ## Every position is visited -/

/-- Positions are distinct and in range along the walk. -/
def PosInvK (sub : List (ExprK K)) (s : St K) : Prop :=
  (s.val.map Prod.fst).Nodup ∧ ∀ q ∈ s.val.map Prod.fst, q < sub.length

theorem St.get_eq_noneK {s : St K} {p : ℕ} (h : s.get p = none) : p ∉ s.val.map Prod.fst := by
  intro hp
  obtain ⟨pv, hpv, rfl⟩ := List.mem_map.mp hp
  unfold St.get at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h pv hpv (by simp)

theorem Visited.fst_eqK {sub : List (ExprK K)} {s s' : St K} {p : ℕ} (hv : Visited sub s p s') :
    s'.val.map Prod.fst = s.val.map Prod.fst ++ [p] ∧ p < sub.length := by
  have hlt : ∀ node, sub[p]? = some node → p < sub.length := fun _ hn =>
    (List.getElem?_eq_some_iff.mp hn).1
  cases hv with
  | expGen b vb hn hb =>
    refine ⟨?_, hlt _ hn⟩
    change (s.val.map (fun pv : ℕ × LvlK K s.n => (pv.1, LvlK.up pv.2)) ++ [(p, LvlK.t s.n)]).map Prod.fst = _
    simp [List.map_map, Function.comp_def]
  | logGen b vb h0 hn hb =>
    refine ⟨?_, hlt _ hn⟩
    change (s.val.map (fun pv : ℕ × LvlK K s.n => (pv.1, LvlK.up pv.2)) ++ [(p, LvlK.t s.n)]).map Prod.fst = _
    simp [List.map_map, Function.comp_def]
  | x hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | cst c hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | add b c vb vc hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | mul b c vb vc hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | neg b vb hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | inv b vb hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | zpow b k vb hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | expRw b vb k hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | logRw b vb k hn => exact ⟨by simp [St.set], hlt _ hn⟩

theorem PosInvK.visit {sub : List (ExprK K)} {s s' : St K} {p : ℕ} (hn : s.get p = none)
    (hv : Visited sub s p s') (h : PosInvK sub s) : PosInvK sub s' := by
  have hp := St.get_eq_noneK hn
  obtain ⟨heq, hlt⟩ := hv.fst_eqK
  unfold PosInvK
  rw [heq]
  refine ⟨List.nodup_append.mpr ⟨h.1, List.nodup_singleton p, ?_⟩, ?_⟩
  · intro a ha b hb; rw [List.mem_singleton.mp hb]; rintro rfl; exact hp ha
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.2 q hq
    · rw [List.mem_singleton.mp hq]; exact hlt

theorem PosInvK.covers {sub : List (ExprK K)} {s : St K} (h : PosInvK sub s)
    (hl : s.val.length = sub.length) : ∀ p < sub.length, ∃ v, (p, v) ∈ s.val := by
  intro p hp
  set l := s.val.map Prod.fst
  have hsub : l.toFinset ⊆ Finset.range sub.length := fun q hq =>
    Finset.mem_range.mpr (h.2 q (List.mem_toFinset.mp hq))
  have hcard : (Finset.range sub.length).card ≤ l.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup h.1, List.length_map, hl]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : p ∈ l := List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hp)
  obtain ⟨pv, hpv, rfl⟩ := List.mem_map.mp this
  exact ⟨pv.2, hpv⟩

/-! ## Rep over `K` -/

section Rep

variable {L : Type u} [Field L] [Differential L]

/-- **K11 (ADR 0018, signed off 2026-11-11).** Rep over `K`: a checked certificate gives a
tower regular over `K` in which every subterm of `e` has a value, and **in every exp/log structure
in which `e` is defined**, for every `σ`, a differential embedding of the tower with `IsRepK σ`
sends the top value to `e`'s. -/
theorem repOfK_sound [ConstCoords K] [CharZero L] [Algebra.IsAlgebraic ℚ K] (e : ExprK K) (c : RepCertK)
    (o : RepOutK K) (h : repOfK e c = .ok o) :
    IsRegularTowerK o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (σ : K →+* L) (S : ExpLog L) (X : L), X′ = 1 → e.Defined σ S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval σ S X := by
  obtain ⟨s, hw, hl, hreg, v, hv, rfl⟩ := repOfK_ok h
  refine ⟨hreg, ?_, ?_⟩
  · have hpos : PosInvK e.subterms s :=
      walk_induction' (PosInvK e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
        (fun _ _ _ hn hv h => h.visit hn hv) hw
    exact hpos.covers hl
  · intro σ S X hX hdef
    obtain ⟨φ, hD, hx, hc, hvals, -⟩ := walk_repK hX hdef hw hreg
    refine ⟨φ, ⟨hD, hx, hc, hvals⟩, ?_⟩
    rw [hvals _ (St.mem_val_of_get hv), getD_of_getElem?K (ExprK.getElem?_subterms_last e)]

end Rep

end Risch.M2I
