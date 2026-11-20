import Risch.BuildK.Walk
import Risch.Build.Model
import Risch.StructureK.RegularK
import Risch.StructureK.Statements

/-!
# ADR 0018, S2: the tower model over `K` (K14)

ADR 0008's tower model (`Risch/Build/Model.lean`'s `towerExpLog`) over `K`: on a tower regular
over `K`, `A = ℤ-span θ`, `P = {∏ ρᵏ}`, `E(Σ kθ) = ∏ ρᵏ` (`ofFamilies`, generic in the field).
Both maps are injective because **no nonzero ℤ-combination of the `θ`'s is constant** on a regular
tower (`zcomb_thetaK_hw`), by the review's argument: take the last nonzero coefficient `kⱼ`; for a
log step `θⱼ = tⱼ`, and the constant `Σ kθ ∈ K` would put `tⱼ` in the level below; for an exp step
`θⱼ = bⱼ`, and `∏ ρᵏ` (whose logarithmic derivative is `(Σ kθ)′ = 0`) would be a constant `c ∈ K`,
so `tⱼ^{kⱼ} = c / ∏_{i<j} ρᵢ^{kᵢ}` is in the level below. Both contradict the transcendence of
`tⱼ` (`LvlK.t_ne_up`, `t_zpow_ne_upK`).

**K14 `towerModelK`**: for every checked certificate, the tower model on the computed tower's
own field, with `σ = LvlK.cst`, makes `e` defined with the computed value (ADR 0008's
`towerModel`; regularity of the computed tower from the checker's `regularB` through K7).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog zcomb zprod ofFamilies zcomb_injective_of zprod_injective_of deriv_zcomb
  deriv_zprod ofFamilies_mem_A ofFamilies_mem_P ofFamilies_E ofFamilies_Lg zprod_ne_zero)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## `θ`, `ρ` and `w` over `K` -/

/-- `wᵢ` is the derivative of `θᵢ` (ADR 0006's `Tower.D_theta` over `K`). -/
theorem D_thetaK {n : ℕ} (T : TowerK K n) (i : Fin n) : T.D (T.theta i) = T.w i := by
  induction T with
  | base => exact i.elim0
  | snoc T s ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases s with
      | log u hu =>
        simp only [TowerK.theta, TowerK.w, Fin.lastCases_last, TowerK.D_log_t]
      | exp b =>
        simp only [TowerK.theta, TowerK.w, Fin.lastCases_last, TowerK.D_up]
    · cases s <;> simp only [TowerK.theta, TowerK.w, Fin.lastCases_castSucc, TowerK.D_up, ih]

/-- `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0` (ADR 0006's `Tower.rad_spec` over
`K`). -/
theorem rad_specK {n : ℕ} (T : TowerK K n) (i : Fin n) :
    T.rad i ≠ 0 ∧ T.D (T.rad i) = T.w i * T.rad i := by
  induction T with
  | base => exact i.elim0
  | snoc T s ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases s with
      | log u hu =>
        simp only [TowerK.rad, TowerK.w, Fin.lastCases_last, TowerK.D_up, ← map_mul]
        exact ⟨(map_ne_zero _).mpr hu, by rw [div_mul_cancel₀ _ hu]⟩
      | exp b =>
        simp only [TowerK.rad, TowerK.w, Fin.lastCases_last, TowerK.D_exp_t]
        exact ⟨LvlK.t_ne_zero _, trivial⟩
    · cases s <;> simp only [TowerK.rad, TowerK.w, Fin.lastCases_castSucc, TowerK.D_up]
      all_goals
        obtain ⟨h1, h2⟩ := ih j
        exact ⟨(map_ne_zero _).mpr h1, by rw [h2, map_mul]⟩

theorem rad_hDK {n : ℕ} (T : TowerK K n) (j : Fin n) :
    T.D (T.rad j) = T.D (T.theta j) * T.rad j := by
  rw [D_thetaK]; exact (rad_specK T j).2

/-! ## No nonzero ℤ-combination of the `θ`'s is constant on a regular tower -/

theorem zcomb_snocK {n : ℕ} (T : TowerK K n) (s : StepK K n) (k : Fin (n + 1) → ℤ) :
    zcomb k (T.snoc s).theta =
      LvlK.up (zcomb (fun i => k i.castSucc) T.theta) + (k (Fin.last n) : LvlK K (n + 1)) *
        (T.snoc s).theta (Fin.last n) := by
  unfold zcomb
  rw [Fin.sum_univ_castSucc, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_intCast]
  congr 1
  cases s <;> simp [TowerK.theta]

theorem zprod_snocK {n : ℕ} (T : TowerK K n) (s : StepK K n) (k : Fin (n + 1) → ℤ) :
    zprod k (T.snoc s).rad =
      LvlK.up (zprod (fun i => k i.castSucc) T.rad) * (T.snoc s).rad (Fin.last n) ^ k (Fin.last n) := by
  unfold zprod
  rw [Fin.prod_univ_castSucc, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀]
  congr 1
  cases s <;> simp [TowerK.rad]

/-- **On a regular tower, `(Σ kθ)′ = 0` forces `k = 0`** (the review's argument; see the
module docstring). -/
theorem zcomb_thetaK_hw {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T) (k : Fin n → ℤ)
    (h : T.D (zcomb k T.theta) = 0) : k = 0 := by
  induction T with
  | base => funext i; exact i.elim0
  | @snoc m T s ih =>
    set k₀ : Fin m → ℤ := fun i => k i.castSucc
    set a := zcomb k₀ T.theta
    have hsplit := zcomb_snocK T s k
    by_cases hl : k (Fin.last m) = 0
    · have h0 : T.D a = 0 := by
        apply LvlK.up_injective
        rw [map_zero, ← TowerK.D_up T s, ← h, hsplit, hl, Int.cast_zero, zero_mul, add_zero]
      have hk₀ := ih (IsRegularTowerK.of_snoc hT) k₀ h0
      funext i
      refine Fin.lastCases hl (fun j => ?_) i
      exact congrFun hk₀ j
    · exfalso
      obtain ⟨c, hc⟩ := hT _ h
      cases s with
      | log u hu =>
        have ht : (T.snoc (.log u hu)).theta (Fin.last m) = LvlK.t m := by simp [TowerK.theta]
        rw [hsplit, ht] at hc
        have hm : (k (Fin.last m) : LvlK K m) ≠ 0 := by exact_mod_cast hl
        apply LvlK.t_ne_up ((LvlK.cst m c - a) / (k (Fin.last m) : LvlK K m))
        rw [map_div₀, map_sub, LvlK.up_cst, ← hc, map_intCast]
        have hm' : (k (Fin.last m) : LvlK K (m + 1)) ≠ 0 := by exact_mod_cast hl
        field_simp
        ring
      | exp b =>
        -- `y = ∏ ρᵏ` is constant: `y′ = (Σ kθ)′·y = 0`
        let _ : Differential (LvlK K (m + 1)) := ⟨(T.snoc (.exp b)).D⟩
        have hy : (T.snoc (.exp b)).D (zprod k (T.snoc (.exp b)).rad) = 0 := by
          have := deriv_zprod (fun j => (rad_specK (T.snoc (.exp b)) j).1)
            (rad_hDK (T.snoc (.exp b))) k
          change (zprod k (T.snoc (.exp b)).rad)′ = 0
          rw [this]
          change (T.snoc (.exp b)).D (zcomb k (T.snoc (.exp b)).theta) * _ = 0
          rw [h, zero_mul]
        obtain ⟨c', hc'⟩ := hT _ hy
        have hr : (T.snoc (.exp b)).rad (Fin.last m) = LvlK.t m := by simp [TowerK.rad]
        rw [zprod_snocK, hr] at hc'
        set z := zprod k₀ T.rad
        have hz : z ≠ 0 := zprod_ne_zero (fun j => (rad_specK T j).1) k₀
        have hz' : LvlK.up z ≠ 0 := (map_ne_zero _).mpr hz
        apply t_zpow_ne_upK hl (LvlK.cst m c' / z)
        rw [map_div₀, LvlK.up_cst, ← hc']
        field_simp

/-! ## The tower model -/

/-- **The tower model over `K`**: on a regular tower, `A = ℤ-span θ`, `P = {∏ ρᵏ}`,
`E(Σ kθ) = ∏ ρᵏ`, for the tower's own derivation. -/
noncomputable def towerExpLogK {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T) :
    @ExpLog (LvlK K n) _ ⟨T.D⟩ :=
  letI : Differential (LvlK K n) := ⟨T.D⟩
  ofFamilies T.theta T.rad (fun j => (rad_specK T j).1) (rad_hDK T)
    (zcomb_injective_of (zcomb_thetaK_hw T hT))
    (zprod_injective_of (fun j => (rad_specK T j).1) (rad_hDK T) (zcomb_thetaK_hw T hT))


/-- **At the end, in the tower model**: every visited value is its subterm's value, and the subterm
is defined. -/
theorem LocalInv.eval {e : (ExprK K)} {s : (St K)} (hT : IsRegularTowerK s.T) (h : LocalInv e.subterms s) :
    letI : Differential (LvlK K s.n) := ⟨s.T.D⟩
    ∀ (e' : (ExprK K)) (p : ℕ) (v : LvlK K s.n), (p, v) ∈ s.val → e.subterms[p]? = some e' →
      e'.Defined (LvlK.cst s.n) (towerExpLogK s.T hT) (LvlK.x s.n) ∧ e'.eval (LvlK.cst s.n) (towerExpLogK s.T hT) (LvlK.x s.n) = v := by
  let _ : Differential (LvlK K s.n) := ⟨s.T.D⟩
  intro e'
  induction e' with
  | x =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    exact ⟨trivial, this.symm⟩
  | cst c =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    exact ⟨trivial, this.symm⟩
  | add b c ihb ihc =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, vc, hb, hc, rfl⟩ := this
    have hmem := List.mem_of_getElem? hp
    have hb' := ihb _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (ExprK.child_mem_subterms hmem (by simp [ExprK.children])))
    have hc' := ihc _ _ (St.mem_val_of_get hc)
      (getElem?_posOf (ExprK.child_mem_subterms hmem (by simp [ExprK.children])))
    exact ⟨⟨hb'.1, hc'.1⟩, by simp only [ExprK.eval, hb'.2, hc'.2]⟩
  | mul b c ihb ihc =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, vc, hb, hc, rfl⟩ := this
    have hmem := List.mem_of_getElem? hp
    have hb' := ihb _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (ExprK.child_mem_subterms hmem (by simp [ExprK.children])))
    have hc' := ihc _ _ (St.mem_val_of_get hc)
      (getElem?_posOf (ExprK.child_mem_subterms hmem (by simp [ExprK.children])))
    exact ⟨⟨hb'.1, hc'.1⟩, by simp only [ExprK.eval, hb'.2, hc'.2]⟩
  | neg b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (ExprK.child_mem_subterms (List.mem_of_getElem? hp) (by simp [ExprK.children])))
    exact ⟨hb'.1, by simp only [ExprK.eval, hb'.2]⟩
  | inv b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, h0, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (ExprK.child_mem_subterms (List.mem_of_getElem? hp) (by simp [ExprK.children])))
    exact ⟨⟨hb'.1, by rw [hb'.2]; exact h0⟩, by simp only [ExprK.eval, hb'.2]⟩
  | zpow b k ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, h0, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (ExprK.child_mem_subterms (List.mem_of_getElem? hp) (by simp [ExprK.children])))
    exact ⟨⟨hb'.1, by rw [hb'.2]; exact h0⟩, by simp only [ExprK.eval, hb'.2]⟩
  | exp b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, k, rfl, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (ExprK.child_mem_subterms (List.mem_of_getElem? hp) (by simp [ExprK.children])))
    refine ⟨⟨hb'.1, ?_⟩, ?_⟩
    · rw [hb'.2]; exact ofFamilies_mem_A k
    · simp only [ExprK.eval]; rw [hb'.2]; exact ofFamilies_E k
  | log b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, k, rfl, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (ExprK.child_mem_subterms (List.mem_of_getElem? hp) (by simp [ExprK.children])))
    refine ⟨⟨hb'.1, ?_⟩, ?_⟩
    · rw [hb'.2]; exact ofFamilies_mem_P k
    · simp only [ExprK.eval]; rw [hb'.2]; exact ofFamilies_Lg k


/-! ## What `repOfK` checked, and K14 -/

/-- `regularB` decides regularity over `K` (K7). -/
theorem regularB_iffK [ConstCoords K] {n : ℕ} (T : TowerK K n) : regularB T = true ↔ IsRegularTowerK T := by
  rw [← checkTowerK_regular_iff]
  unfold regularB
  split <;> simp_all

set_option linter.unusedSimpArgs false in
/-- What `repOfK` checked. -/
theorem repOfK_ok [ConstCoords K] {e : ExprK K} {c : RepCertK} {o : RepOutK K} (h : repOfK e c = .ok o) :
    ∃ s : St K, walk e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      IsRegularTowerK s.T ∧ ∃ v, s.get (e.subterms.length - 1) = some v ∧
      o = ⟨s.n, s.T, s.val, v⟩ := by
  unfold repOfK at h
  cases hw : walk e.subterms c.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s =>
    simp only [hw, bind, Except.bind] at h
    by_cases hl : s.val.length = e.subterms.length
    · by_cases hr : regularB s.T = true
      · simp only [hl, hr, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true,
          pure, Except.pure] at h
        cases hv : s.get (e.subterms.length - 1) with
        | none => simp [St.getE, hv, throw, throwThe, MonadExceptOf.throw] at h
        | some v =>
          simp only [St.getE, hv] at h
          cases h
          exact ⟨s, rfl, hl, (regularB_iffK _).mp hr, v, hv, rfl⟩
      · simp [hl, hr, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hl, throw, throwThe, MonadExceptOf.throw] at h

/-- **K14 (ADR 0018, signed off 2026-11-11).** Non-vacuity: for every checked certificate, the
tower model on the computed tower's own field (`towerExpLogK`: `A = ℤ-span θ`, `P = {∏ ρᵏ}`),
with the constants read by `σ = LvlK.cst`, makes `e` defined, with the computed value. -/
theorem towerModelK [ConstCoords K] (e : ExprK K) (c : RepCertK) (o : RepOutK K) (h : repOfK e c = .ok o) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by
  obtain ⟨s, hw, -, hreg, v, hv, rfl⟩ := repOfK_ok h
  have hinv : LocalInv e.subterms s :=
    walk_induction' (LocalInv e.subterms) (LocalInv.init _) (fun _ _ _ _ hv h => h.visit hv) hw
  exact ⟨towerExpLogK s.T hreg, hinv.eval hreg e _ v (St.mem_val_of_get hv)
    (ExprK.getElem?_subterms_last e)⟩

end Risch.M2I
