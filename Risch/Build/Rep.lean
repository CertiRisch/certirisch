import Risch.Build.Check
import Risch.Build.Embed

/-!
# ADR 0008, S4: the representation theorem (Rep)

**`repOf_sound`** (ADR 0008, signed off): a checked certificate gives a regular tower in which
every subterm of `e` has a value, and in every exp/log structure (characteristic 0, `X′ = 1`) in
which `e` is defined, a differential embedding of the tower sends each value to its subterm's
value, and the top value to `e`'s.

The proof walks the certificate's visits (`walk_induction'`) with the invariant `RepInv`: a
differential embedding `φ` of the current level with `φ x = X`, every visited value sent to its
subterm's value, and every step's `θⱼ` sent into `A` with `E (φ θⱼ) = φ ρⱼ`. A generator step
extends `φ` by the embedding lemma (`extend_step`, S3), with the value `E(φ b)` or `Lg(φ u)`;
`Defined` supplies `φ b ∈ A` and `φ u ∈ P` (`defined_iff`). A rewrite needs no extension: the
checked identity `a = Σ kθ` (`u = ∏ ρᵏ`) and the functional equations give its value
(`ExpLog.E_zcomb`).
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-! ## Sums and products under `E` and ring homs -/

section Sums

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L)

theorem ExpLog.E_zsmul {a : L} (ha : a ∈ S.A) (n : ℤ) : S.E (n • a) = S.E a ^ n := by
  have hne : S.E a ≠ 0 := S.P_ne_zero _ (S.E_mem a ha)
  induction n using Int.induction_on with
  | zero => rw [zero_smul, S.E_zero, zpow_zero]
  | succ n ih =>
    rw [add_smul, one_smul, S.E_add _ (S.A.zsmul_mem ha n) _ ha, ih, zpow_add_one₀ hne]
  | pred n ih =>
    have hneg : S.E (-a) = (S.E a)⁻¹ := eq_inv_of_mul_eq_one_left (S.E_neg_mul ha)
    rw [sub_smul, one_smul, sub_eq_add_neg, S.E_add _ (S.A.zsmul_mem ha _) _ (S.A.neg_mem ha), ih,
      hneg, zpow_sub_one₀ hne]

theorem ExpLog.zcomb_mem {m : ℕ} (k : Fin m → ℤ) {a : Fin m → L} (ha : ∀ j, a j ∈ S.A) :
    zcomb k a ∈ S.A := by
  unfold zcomb
  refine S.A.sum_mem fun j _ => ?_
  rw [← zsmul_eq_mul]
  exact S.A.zsmul_mem (ha j) _

/-- **`E` of an integer combination** is the product of powers. -/
theorem ExpLog.E_zcomb {m : ℕ} (k : Fin m → ℤ) {a : Fin m → L} (ha : ∀ j, a j ∈ S.A) :
    S.E (zcomb k a) = zprod k fun j => S.E (a j) := by
  unfold zcomb zprod
  have key : ∀ s : Finset (Fin m), S.E (∑ j ∈ s, (k j : L) * a j) = ∏ j ∈ s, S.E (a j) ^ k j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [S.E_zero]
    | insert i s hi ih =>
      have hmem : ∀ t : Finset (Fin m), ∑ j ∈ t, (k j : L) * a j ∈ S.A := fun t =>
        S.A.sum_mem fun j _ => by rw [← zsmul_eq_mul]; exact S.A.zsmul_mem (ha j) _
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        S.E_add _ (by rw [← zsmul_eq_mul]; exact S.A.zsmul_mem (ha i) _) _ (hmem s), ih,
        ← zsmul_eq_mul, S.E_zsmul (ha i)]
  exact key _

theorem ExpLog.zprod_mem_P {m : ℕ} (k : Fin m → ℤ) {a : Fin m → L} (ha : ∀ j, a j ∈ S.A) :
    (zprod k fun j => S.E (a j)) ∈ S.P := by
  rw [← S.E_zcomb k ha]
  exact S.E_mem _ (S.zcomb_mem k ha)

/-- `Lg (uᴺ) = N·Lg u` on `P`. -/
theorem ExpLog.Lg_pow {u : L} (hu : u ∈ S.P) (N : ℕ) : S.Lg (u ^ N) = (N : L) * S.Lg u := by
  have hA := S.Lg_mem u hu
  have h : u ^ N = S.E ((N : ℤ) • S.Lg u) := by rw [S.E_zsmul hA, S.E_Lg u hu, zpow_natCast]
  rw [h, S.Lg_E _ (S.A.zsmul_mem hA _), natCast_zsmul, nsmul_eq_mul]

theorem ExpLog.pow_mem_P {u : L} (hu : u ∈ S.P) (N : ℕ) : u ^ N ∈ S.P := by
  have hA := S.Lg_mem u hu
  have h : u ^ N = S.E ((N : ℤ) • S.Lg u) := by rw [S.E_zsmul hA, S.E_Lg u hu, zpow_natCast]
  rw [h]; exact S.E_mem _ (S.A.zsmul_mem hA _)

end Sums

theorem map_zcomb {K M : Type*} [Field K] [Field M] (φ : K →+* M) {m : ℕ} (k : Fin m → ℤ)
    (a : Fin m → K) : φ (zcomb k a) = zcomb k fun j => φ (a j) := by
  simp [zcomb, map_sum]

theorem map_zprod {K M : Type*} [Field K] [Field M] (φ : K →+* M) {m : ℕ} (k : Fin m → ℤ)
    (a : Fin m → K) : φ (zprod k a) = zprod k fun j => φ (a j) := by
  simp [zprod, map_prod, map_zpow₀]

/-! ## The invariant along the walk -/

section Walk

variable {L : Type u} [Field L] [Differential L]

/-- **The invariant of Rep** at a state: `φ` is a differential embedding of the current level,
`x ↦ X`, every visited value goes to its subterm's value, and every step's `θⱼ` goes into `A`
with `E (φ θⱼ) = φ ρⱼ`. -/
def RepInv (sub : List Expr) (S : ExpLog L) (X : L) (s : St) (φ : Lvl s.n →+* L) : Prop :=
  (∀ a, φ (s.T.D a) = (φ a)′) ∧ φ (Lvl.x s.n) = X ∧
    (∀ pv ∈ s.val, φ pv.2 = (sub.getD pv.1 .x).eval S X) ∧
    ∀ j, φ (s.T.theta j) ∈ S.A ∧ S.E (φ (s.T.theta j)) = φ (s.T.rad j)

theorem getD_of_getElem? {sub : List Expr} {p : ℕ} {e' : Expr} (h : sub[p]? = some e') :
    sub.getD p .x = e' := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

variable {e : Expr} {S : ExpLog L} {X : L}

/-- A visited child's value goes to the child's value. -/
theorem RepInv.child {s : St} {φ : Lvl s.n →+* L} (h : RepInv e.subterms S X s φ) {p : ℕ}
    {node b : Expr} (hn : e.subterms[p]? = some node) (hc : b ∈ node.children) {vb : Lvl s.n}
    (hb : s.get (posOf e.subterms b) = some vb) : φ vb = b.eval S X := by
  have := h.2.2.1 _ (St.mem_val_of_get hb)
  rw [this, getD_of_getElem? (getElem?_posOf
    (Expr.child_mem_subterms (List.mem_of_getElem? hn) hc))]

theorem RepInv.set {s : St} {φ : Lvl s.n →+* L} (h : RepInv e.subterms S X s φ) (p : ℕ)
    (v : Lvl s.n) (hv : φ v = (e.subterms.getD p .x).eval S X) :
    RepInv e.subterms S X (s.set p v) φ := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2.2.1 pv hpv
  · rw [List.mem_singleton.mp hpv]; exact hv

theorem RepInv.push {s : St} {φ : Lvl s.n →+* L} (h : RepInv e.subterms S X s φ) (st : Step s.n)
    (p : ℕ) (ψ : Lvl (s.n + 1) →+* L) (hD : ∀ a, ψ ((s.T.snoc st).D a) = (ψ a)′)
    (hup : ∀ a, ψ (Lvl.up a) = φ a)
    (hv : ψ (Lvl.t s.n) = (e.subterms.getD p .x).eval S X)
    (hlast : ψ ((s.T.snoc st).theta (Fin.last s.n)) ∈ S.A ∧
      S.E (ψ ((s.T.snoc st).theta (Fin.last s.n))) = ψ ((s.T.snoc st).rad (Fin.last s.n))) :
    RepInv e.subterms S X (s.push st p) ψ := by
  refine ⟨hD, ?_, ?_, ?_⟩
  · change ψ (Lvl.up (Lvl.x s.n)) = X; rw [hup]; exact h.2.1
  · intro pv hpv
    change pv ∈ s.val.map (fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)] at hpv
    rcases List.mem_append.mp hpv with hpv | hpv
    · obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
      change ψ (Lvl.up pv0.2) = _; rw [hup]; exact h.2.2.1 pv0 hpv0
    · rw [List.mem_singleton.mp hpv]; exact hv
  · intro j
    change Fin (s.n + 1) at j
    refine Fin.lastCases hlast (fun i => ?_) j
    change ψ ((s.T.snoc st).theta i.castSucc) ∈ S.A ∧
      S.E (ψ ((s.T.snoc st).theta i.castSucc)) = ψ ((s.T.snoc st).rad i.castSucc)
    rw [Tower.theta_castSucc, Tower.rad_castSucc, hup, hup]
    exact h.2.2.2 i

/-- **One visit keeps the invariant**, given that the new tower is regular and `e` is defined. -/
theorem RepInv.visit [CharZero L] (hdef : ∀ s' ∈ e.subterms, s'.LocalOK S X) {s s' : St}
    {p : ℕ} (hv : Visited e.subterms s p s') (hreg : IsRegularTower s'.T)
    {φ : Lvl s.n →+* L} (h : RepInv e.subterms S X s φ) : ∃ ψ, RepInv e.subterms S X s' ψ := by
  cases hv with
  | x hn => exact ⟨φ, h.set _ _ (by rw [getD_of_getElem? hn]; exact h.2.1)⟩
  | rat q hn => exact ⟨φ, h.set _ _ (by rw [getD_of_getElem? hn, map_ratCast]; rfl)⟩
  | add b c vb vc hn hb hc =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem? hn, map_add, h.child hn (by simp [Expr.children]) hb,
      h.child hn (by simp [Expr.children]) hc]; rfl
  | mul b c vb vc hn hb hc =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem? hn, map_mul, h.child hn (by simp [Expr.children]) hb,
      h.child hn (by simp [Expr.children]) hc]; rfl
  | neg b vb hn hb =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem? hn, map_neg, h.child hn (by simp [Expr.children]) hb]; rfl
  | inv b vb hn hb h0 =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem? hn, map_inv₀, h.child hn (by simp [Expr.children]) hb]; rfl
  | zpow b k vb hn hb h0 =>
    refine ⟨φ, h.set _ _ ?_⟩
    rw [getD_of_getElem? hn, map_zpow₀, h.child hn (by simp [Expr.children]) hb]; rfl
  | expRw b vb k hn hb hk hid =>
    refine ⟨φ, h.set _ _ ?_⟩
    have hθ : ∀ j, φ (s.T.theta j) ∈ S.A := fun j => (h.2.2.2 j).1
    rw [getD_of_getElem? hn]
    change φ (radProd (vecOf k s.n) s.T.rad) = S.E (b.eval S X)
    rw [← h.child hn (by simp [Expr.children]) hb, hid, combZ_eq_zcomb, radProd_eq_zprod,
      map_zcomb, map_zprod, S.E_zcomb _ hθ]
    congr 1; funext j; exact ((h.2.2.2 j).2).symm
  | logRw b vb k hn hb hk hid =>
    refine ⟨φ, h.set _ _ ?_⟩
    have hθ : ∀ j, φ (s.T.theta j) ∈ S.A := fun j => (h.2.2.2 j).1
    rw [getD_of_getElem? hn]
    change φ (combZ (vecOf k s.n) s.T.theta) = S.Lg (b.eval S X)
    rw [← h.child hn (by simp [Expr.children]) hb, hid, combZ_eq_zcomb, radProd_eq_zprod,
      map_zcomb, map_zprod]
    have : (zprod (vecOf k s.n) fun j => φ (s.T.rad j)) =
        S.E (zcomb (vecOf k s.n) fun j => φ (s.T.theta j)) := by
      rw [S.E_zcomb _ hθ]; congr 1; funext j; exact ((h.2.2.2 j).2).symm
    rw [this, S.Lg_E _ (S.zcomb_mem _ hθ)]
  | expGen b vb hn hb =>
    have hbv := h.child hn (by simp [Expr.children]) hb
    have hA : b.eval S X ∈ S.A := hdef _ (List.mem_of_getElem? hn)
    set y := S.E (b.eval S X) with hy
    have hlaw : StepLaw s.T φ (.exp vb) y := by
      refine ⟨S.P_ne_zero _ (S.E_mem _ hA), ?_⟩
      rw [hy, S.deriv_E _ hA, h.1 vb, hbv]
    obtain ⟨ψ, hD, hup, ht⟩ := extend_step s.T (.exp vb) hreg φ h.1 y hlaw
    refine ⟨ψ, h.push _ _ ψ hD hup ?_ ?_⟩
    · rw [ht, getD_of_getElem? hn]; rfl
    · simp only [Tower.theta, Tower.rad, Fin.lastCases_last]
      rw [hup, hbv, ht]
      exact ⟨hA, rfl⟩
  | logGen b vb h0 hn hb =>
    have hbv := h.child hn (by simp [Expr.children]) hb
    have hP : b.eval S X ∈ S.P := hdef _ (List.mem_of_getElem? hn)
    set y := S.Lg (b.eval S X) with hy
    have hlaw : StepLaw s.T φ (.log vb h0) y := by
      change y′ = φ (s.T.D vb) / φ vb
      rw [hy, S.deriv_Lg hP, h.1 vb, hbv]
    obtain ⟨ψ, hD, hup, ht⟩ := extend_step s.T (.log vb h0) hreg φ h.1 y hlaw
    refine ⟨ψ, h.push _ _ ψ hD hup ?_ ?_⟩
    · rw [ht, getD_of_getElem? hn]; rfl
    · simp only [Tower.theta, Tower.rad, Fin.lastCases_last]
      rw [hup, hbv, ht]
      exact ⟨S.Lg_mem _ hP, S.E_Lg _ hP⟩

/-- The tower of a later state is regular only if this one's is. -/
theorem Visited.regular_of {sub : List Expr} {s s' : St} {p : ℕ} (hv : Visited sub s p s')
    (h : IsRegularTower s'.T) : IsRegularTower s.T := by
  cases hv <;> first | exact h | exact IsRegularTower.of_snoc h

/-- **The walk gives an embedding**, on every regular end state. -/
theorem walk_rep [CharZero L] (hX : X′ = 1) (hdef : e.Defined S X) {vs : List (ℕ × Ann)}
    {s : St} (hw : walk e.subterms vs = .ok s) (hreg : IsRegularTower s.T) :
    ∃ φ, RepInv e.subterms S X s φ := by
  have hloc := (Expr.defined_iff S X e).mp hdef
  refine walk_induction' (sub := e.subterms)
    (fun s => IsRegularTower s.T → ∃ φ, RepInv e.subterms S X s φ) ?_ ?_ hw hreg
  · intro _
    obtain ⟨φ, hD, hx⟩ := exists_base X hX
    refine ⟨φ, ?_⟩
    unfold RepInv
    exact ⟨hD, hx, (fun pv hpv => by cases hpv), fun j => Fin.elim0 j⟩
  · intro s p s' _ hv ih hreg'
    obtain ⟨φ, hφ⟩ := ih (hv.regular_of hreg')
    exact RepInv.visit hloc hv hreg' hφ

end Walk

/-! ## Every position is visited -/

/-- Positions are distinct and in range along the walk. -/
def PosInv (sub : List Expr) (s : St) : Prop :=
  (s.val.map Prod.fst).Nodup ∧ ∀ q ∈ s.val.map Prod.fst, q < sub.length

theorem St.get_eq_none {s : St} {p : ℕ} (h : s.get p = none) : p ∉ s.val.map Prod.fst := by
  intro hp
  obtain ⟨pv, hpv, rfl⟩ := List.mem_map.mp hp
  unfold St.get at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h pv hpv (by simp)

theorem Visited.fst_eq {sub : List Expr} {s s' : St} {p : ℕ} (hv : Visited sub s p s') :
    s'.val.map Prod.fst = s.val.map Prod.fst ++ [p] ∧ p < sub.length := by
  have hlt : ∀ node, sub[p]? = some node → p < sub.length := fun _ hn =>
    (List.getElem?_eq_some_iff.mp hn).1
  cases hv with
  | expGen b vb hn hb =>
    refine ⟨?_, hlt _ hn⟩
    change (s.val.map (fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)]).map Prod.fst = _
    simp [List.map_map, Function.comp_def]
  | logGen b vb h0 hn hb =>
    refine ⟨?_, hlt _ hn⟩
    change (s.val.map (fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)]).map Prod.fst = _
    simp [List.map_map, Function.comp_def]
  | x hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | rat q hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | add b c vb vc hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | mul b c vb vc hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | neg b vb hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | inv b vb hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | zpow b k vb hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | expRw b vb k hn => exact ⟨by simp [St.set], hlt _ hn⟩
  | logRw b vb k hn => exact ⟨by simp [St.set], hlt _ hn⟩

theorem PosInv.visit {sub : List Expr} {s s' : St} {p : ℕ} (hn : s.get p = none)
    (hv : Visited sub s p s') (h : PosInv sub s) : PosInv sub s' := by
  have hp := St.get_eq_none hn
  obtain ⟨heq, hlt⟩ := hv.fst_eq
  unfold PosInv
  rw [heq]
  refine ⟨List.nodup_append.mpr ⟨h.1, List.nodup_singleton p, ?_⟩, ?_⟩
  · intro a ha b hb; rw [List.mem_singleton.mp hb]; rintro rfl; exact hp ha
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.2 q hq
    · rw [List.mem_singleton.mp hq]; exact hlt

theorem PosInv.covers {sub : List Expr} {s : St} (h : PosInv sub s)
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

/-! ## Rep -/

section Rep

variable {L : Type u} [Field L] [Differential L]

/-- **Rep (ADR 0008, signed off; proved in S4).** A checked certificate gives a regular tower in
which every subterm of `e` has a value, and **in every exp/log structure in which `e` is
defined**, a differential embedding of the tower sends each value to the subterm's value, and
the top value to `e`'s. -/
theorem repOf_sound [CharZero L] (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    IsRegularTower o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined S X →
      ∃ φ : Lvl o.n →+* L, IsRep e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval S X := by
  obtain ⟨s, hw, hl, hreg, v, hv, rfl⟩ := repOf_ok h
  refine ⟨hreg, ?_, ?_⟩
  · have hpos : PosInv e.subterms s :=
      walk_induction' (PosInv e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
        (fun _ _ _ hn hv h => h.visit hn hv) hw
    exact hpos.covers hl
  · intro S X hX hdef
    obtain ⟨φ, hD, hx, hvals, -⟩ := walk_rep hX hdef hw hreg
    refine ⟨φ, ⟨hD, hx, hvals⟩, ?_⟩
    rw [hvals _ (St.mem_val_of_get hv), getD_of_getElem? (Expr.getElem?_subterms_last e)]

end Rep

end Risch.Build
