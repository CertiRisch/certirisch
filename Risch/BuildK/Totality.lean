import Risch.BuildK.Walk
import Risch.BuildK.Model
import Risch.TB.MapRebase
import Risch.Const.CheckSpanK
import Risch.StructureK.Statements

/-!
# ADR 0076 Q2: ADR 0008 S5's totality ported to `buildK` (QI-T's `runQ_ne_buildFailed`)

**`buildK_total`**: `buildK` never answers `failed`, and every representation it builds passes `repOfK`, over any
`ConstCoords` field. A port of `Risch/Build/Order.lean`'s order lemmas and `Risch/Build/Totality.lean`
(`go_spec`, `decide_good`, `repOf_of_walk`). The K-specific steps are `constOfK_of_const` (a constant of a regular
tower is found), `D_expConstK`/`D_logConstK` and `regularB_iffK`. Report checks are not here (QI-R's, with Q2).
-/

set_option autoImplicit false

namespace Risch.M2I

open Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-! ## Children first -/

/-- Every listed expression's children are listed before it. -/
def ChildrenFirstEK (l : List (ExprK K)) : Prop :=
  ∀ i (hi : i < l.length), ∀ c ∈ l[i].children, c ∈ l.take i

theorem ChildrenFirstEK.ins {l : List (ExprK K)} (h : ChildrenFirstEK l) {e : (ExprK K)}
    (hc : ∀ c ∈ e.children, c ∈ l) : ChildrenFirstEK (ExprK.ins e l) := by
  unfold ExprK.ins
  split_ifs with he
  · exact h
  · intro i hi c hci
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [List.getElem_append_left hi'] at hci
      rw [List.take_append_of_le_length hi'.le]
      exact h i hi' c hci
    · rw [List.getElem_append_right (le_refl _)] at hci
      simp only [Nat.sub_self, List.getElem_cons_zero] at hci
      rw [List.take_append_of_le_length (le_refl _), List.take_length]
      exact hc c hci

theorem ExprK.nodup_ins {l : List (ExprK K)} (h : l.Nodup) (e : (ExprK K)) : (ExprK.ins e l).Nodup := by
  unfold ExprK.ins
  split_ifs with he
  · exact h
  · exact List.nodup_append.mpr ⟨h, List.nodup_singleton e, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; rintro rfl; exact he ha⟩

theorem ExprK.nodup_post (e : (ExprK K)) : ∀ acc : List (ExprK K), acc.Nodup → (e.post acc).Nodup := by
  induction e with
  | x | cst _ => intro acc h; exact ExprK.nodup_ins h _
  | add a b iha ihb | mul a b iha ihb => intro acc h; exact ExprK.nodup_ins (ihb _ (iha _ h)) _
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro acc h; exact ExprK.nodup_ins (ih _ h) _

theorem ExprK.nodup_subterms (e : (ExprK K)) : e.subterms.Nodup :=
  ExprK.nodup_post e [] List.nodup_nil

theorem ExprK.childrenFirst_post (e : (ExprK K)) :
    ∀ acc : List (ExprK K), ChildrenFirstEK acc → ChildrenFirstEK (e.post acc) := by
  induction e with
  | x | cst _ => intro acc h; exact h.ins (by simp [ExprK.children])
  | add a b iha ihb | mul a b iha ihb =>
    intro acc h
    refine (ihb _ (iha _ h)).ins ?_
    simp only [ExprK.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · rw [ExprK.mem_post]; exact .inl ((ExprK.mem_post _ _).mpr (.inr (ExprK.mem_allSub_self _)))
    · rw [ExprK.mem_post]; exact .inr (ExprK.mem_allSub_self _)
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro acc h
    refine (ih _ h).ins ?_
    simp only [ExprK.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl
    rw [ExprK.mem_post]; exact .inr (ExprK.mem_allSub_self _)

theorem ExprK.childrenFirst_subterms (e : (ExprK K)) : ChildrenFirstEK e.subterms :=
  ExprK.childrenFirst_post e [] (fun i hi => absurd hi (Nat.not_lt_zero _))

/-- In the subterm list, a child's position is smaller than its parent's. -/
theorem posOf_child_ltK {e : (ExprK K)} {p : ℕ} (hp : p < e.subterms.length) {c : (ExprK K)}
    (hc : c ∈ e.subterms[p].children) : posOf e.subterms c < p := by
  have hm := ExprK.childrenFirst_subterms e p hp c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  unfold posOf
  rw [(ExprK.nodup_subterms e).idxOf_getElem]
  exact lt_of_lt_of_le hj (Nat.min_le_left _ _)

/-! ## Positions in children-first order -/

/-- A list of positions is **children first** if each listed position's children (by `posOf`)
are listed before it. -/
def ChildrenFirstK (sub : List (ExprK K)) (l : List ℕ) : Prop :=
  ∀ i (hi : i < l.length), ∀ c ∈ (sub.getD l[i] .x).children, posOf sub c ∈ l.take i

theorem ChildrenFirstK.append {sub : List (ExprK K)} {l₁ l₂ : List ℕ} (h₁ : ChildrenFirstK sub l₁)
    (h₂ : ChildrenFirstK sub l₂) : ChildrenFirstK sub (l₁ ++ l₂) := by
  intro i hi c hc
  by_cases hi1 : i < l₁.length
  · rw [List.getElem_append_left hi1] at hc
    rw [List.take_append_of_le_length hi1.le]
    exact h₁ i hi1 c hc
  · push_neg at hi1
    rw [List.length_append] at hi
    rw [List.getElem_append_right hi1] at hc
    have := h₂ (i - l₁.length) (by omega) c hc
    rw [List.take_append, List.mem_append]
    right
    have hmin : i - l₁.length = i - l₁.length := rfl
    simpa [Nat.sub_eq_iff_eq_add] using this

theorem ChildrenFirstK.flatMap {sub : List (ExprK K)} {α : Type} (l : List α) (f : α → List ℕ)
    (h : ∀ a ∈ l, ChildrenFirstK sub (f a)) : ChildrenFirstK sub (l.flatMap f) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact (h a (List.mem_cons_self ..)).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The range of positions, in index order, is children first. -/
theorem childrenFirstK_range (e : (ExprK K)) :
    ChildrenFirstK e.subterms (List.range e.subterms.length) := by
  intro i hi c hc
  rw [List.length_range] at hi
  rw [List.getElem_range] at hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hc
  rw [List.take_range, List.mem_range]
  exact lt_min (posOf_child_ltK hi hc) ((posOf_child_ltK hi hc).trans hi)

/-- A subterm's own subterms, as positions of `e.subterms`, are children first. -/
theorem childrenFirstK_sub_subterms {e s : (ExprK K)} (hs : s ∈ e.subterms) :
    ChildrenFirstK e.subterms (s.subterms.map (posOf e.subterms)) := by
  intro i hi c hc
  rw [List.length_map] at hi
  rw [List.getElem_map] at hc
  have hmem : s.subterms[i] ∈ e.subterms := by
    rw [ExprK.mem_subterms] at hs ⊢
    exact ExprK.allSub_trans (ExprK.mem_subterms.mp (List.getElem_mem hi)) hs
  rw [List.getD_eq_getElem?_getD, getElem?_posOf hmem, Option.getD_some] at hc
  rw [← List.map_take]
  exact List.mem_map_of_mem (ExprK.childrenFirst_subterms s i hi c hc)

/-! ## `dedupKeep` -/

theorem dedupKeepK_foldl_mem (l acc : List ℕ) (x : ℕ) :
    x ∈ l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    split_ifs with ha
    · simp only [List.mem_cons]; constructor
      · rintro (h | h); exact .inl h; exact .inr (.inr h)
      · rintro (h | rfl | h); exact .inl h; exact .inl ha; exact .inr h
    · simp only [List.mem_append, List.mem_singleton, List.mem_cons]; tauto

theorem mem_dedupKeepK {l : List ℕ} {x : ℕ} : x ∈ dedupKeep l ↔ x ∈ l := by
  unfold dedupKeep; rw [dedupKeepK_foldl_mem]; simp

theorem dedupKeepK_foldl_nodup (l acc : List ℕ) (h : acc.Nodup) :
    (l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih =>
    rw [List.foldl_cons]
    apply ih
    split_ifs with ha
    · exact h
    · exact List.nodup_append.mpr ⟨h, List.nodup_singleton a, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]; rintro rfl; exact ha hx⟩

theorem nodup_dedupKeepK (l : List ℕ) : (dedupKeep l).Nodup :=
  dedupKeepK_foldl_nodup l [] List.nodup_nil

theorem dedupKeepK_foldl_cf {sub : List (ExprK K)} (l acc : List ℕ) (hacc : ChildrenFirstK sub acc)
    (hl : ∀ i (hi : i < l.length), ∀ c ∈ (sub.getD l[i] .x).children,
      posOf sub c ∈ acc ∨ posOf sub c ∈ l.take i) :
    ChildrenFirstK sub (l.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) acc) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    rw [List.foldl_cons]
    have ha0 := hl 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.not_mem_nil, or_false] at ha0
    apply ih
    · split_ifs with ha
      · exact hacc
      · intro i hi c hc
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · rw [List.getElem_append_left hi'] at hc
          rw [List.take_append_of_le_length hi'.le]
          exact hacc i hi' c hc
        · rw [List.getElem_append_right (le_refl _)] at hc
          simp only [Nat.sub_self, List.getElem_cons_zero] at hc
          rw [List.take_append_of_le_length (le_refl _), List.take_length]
          exact ha0 c hc
    · intro i hi c hc
      have := hl (i + 1) (by simp; omega) c (by simpa using hc)
      simp only [List.take_succ_cons, List.mem_cons] at this
      split_ifs with ha
      · rcases this with h | rfl | h
        · exact .inl h
        · exact .inl ha
        · exact .inr h
      · rcases this with h | rfl | h
        · exact .inl (List.mem_append_left _ h)
        · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
        · exact .inr h

/-- `dedupKeep` keeps a children-first list children first. -/
theorem ChildrenFirstK.dedupKeepK {sub : List (ExprK K)} {l : List ℕ} (h : ChildrenFirstK sub l) :
    ChildrenFirstK sub (dedupKeep l) :=
  dedupKeepK_foldl_cf l [] (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun i hi c hc => .inr (h i hi c hc))

/-! ## `visitOrder` -/

theorem visitOrderK_mem (e : (ExprK K)) (baseFirst : Bool) (p : ℕ) :
    p ∈ visitOrderK e baseFirst ↔ p < e.subterms.length := by
  unfold visitOrderK
  cases baseFirst
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [mem_dedupKeepK, List.mem_append, List.mem_range]
    constructor
    · rintro (h | h)
      · obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp h
        split at hb
        · rename_i s hs
          obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hb
          have hmem : s' ∈ e.subterms := by
            rw [ExprK.mem_subterms] at hs' ⊢
            exact ExprK.allSub_trans hs' (ExprK.mem_subterms.mp (List.mem_of_getElem? hs))
          exact List.idxOf_lt_length_of_mem hmem
        · cases hb
      · exact h
    · exact .inr

theorem visitOrderK_nodup (e : (ExprK K)) (baseFirst : Bool) : (visitOrderK e baseFirst).Nodup := by
  unfold visitOrderK
  cases baseFirst
  · exact List.nodup_range
  · exact nodup_dedupKeepK _

theorem visitOrderK_childrenFirst (e : (ExprK K)) (baseFirst : Bool) :
    ChildrenFirstK e.subterms (visitOrderK e baseFirst) := by
  unfold visitOrderK
  cases baseFirst
  · exact childrenFirstK_range e
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine ChildrenFirstK.dedupKeepK (ChildrenFirstK.append ?_ (childrenFirstK_range e))
    refine ChildrenFirstK.flatMap _ _ fun p _ => ?_
    split
    · rename_i s hs
      exact childrenFirstK_sub_subterms (List.mem_of_getElem? hs)
    · intro i hi; simp at hi

theorem visitOrderK_length (e : (ExprK K)) (baseFirst : Bool) :
    (visitOrderK e baseFirst).length = e.subterms.length := by
  have h1 := visitOrderK_nodup e baseFirst
  have : (visitOrderK e baseFirst).toFinset = Finset.range e.subterms.length := by
    ext p; simp [visitOrderK_mem]
  rw [← List.toFinset_card_of_nodup h1, this, Finset.card_range]

end Risch.M2I

/-! ## Totality (ADR 0008 S5's `go_spec`, `decide_good`, `repOf_of_walk`), without the report checks -/

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b Risch.S2 Risch.TB
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- The builder's exponent list `kⱼ = N·rⱼ`, `N = denL r`. -/
def kListK {n : ℕ} (r : Fin n → ℚ) : List ℤ :=
  (List.finRange n).map fun j => ((denL r : ℚ) * r j).num

theorem kListK_length {n : ℕ} (r : Fin n → ℚ) : (kListK r).length = n := by simp [kListK]

theorem vecOf_kListK {n : ℕ} (r : Fin n → ℚ) (j : Fin n) :
    vecOf (kListK r) n j = ((denL r : ℚ) * r j).num := by
  simp [vecOf, kListK, List.getD_eq_getElem?_getD]

theorem combZ_kListK {n : ℕ} (r : Fin n → ℚ) (g : Fin n → LvlK K n) :
    combZ (vecOf (kListK r) n) g = (denL r : LvlK K n) * combQK r g := by
  unfold combZ combQK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vecOf_kListK, denL_mul_num]
  push_cast
  ring

theorem constOfK_of_const {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {a : LvlK K n}
    (h : T.D a = 0) : ∃ q, constOfK a = some q := by
  obtain ⟨q, rfl⟩ := hT a h
  exact ⟨q, constOfK_cst n q⟩

theorem D_combZK {n : ℕ} (T : TowerK K n) (k : Fin n → ℤ) :
    T.D (combZ k T.theta) = combZ k T.w := by
  unfold combZ
  rw [D_combQKS]
  exact congrArg _ (funext fun i => D_thetaK T i)

theorem D_natCast_mulK {n : ℕ} (T : TowerK K n) (N : ℕ) (v : LvlK K n) :
    T.D ((N : LvlK K n) * v) = (N : LvlK K n) * T.D v := by
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

theorem D_expConstK {n : ℕ} (T : TowerK K n) (v : LvlK K n) (r : Fin n → ℚ)
    (hr : combQK r T.w = T.D v) :
    T.D ((denL r : LvlK K n) * v - combZ (vecOf (kListK r) n) T.theta) = 0 := by
  rw [map_sub, D_natCast_mulK, D_combZK, combZ_kListK, hr, sub_self]

theorem D_logConstK {n : ℕ} (T : TowerK K n) (v : LvlK K n) (hv : v ≠ 0) (r : Fin n → ℚ)
    (hr : combQK r T.w = T.D v / v) :
    T.D (v ^ denL r / radProdK (vecOf (kListK r) n) T.rad) = 0 := by
  have hρ : ∀ i, T.rad i ≠ 0 := fun i => (TowerK.rad_specS T i).1
  obtain ⟨hR, hlog⟩ := logDeriv_radProdKS T (vecOf (kListK r) n) T.rad hρ
  have hw : ∀ i, T.D (T.rad i) / T.rad i = T.w i := fun i => by
    rw [(TowerK.rad_specS T i).2, mul_div_cancel_right₀ _ (hρ i)]
  have hR' : T.D (radProdK (vecOf (kListK r) n) T.rad) =
      combZ (vecOf (kListK r) n) T.w * radProdK (vecOf (kListK r) n) T.rad := by
    rw [← div_mul_cancel₀ (T.D _) hR, hlog]
    congr 1
    unfold combZ combQK
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw]; push_cast; ring
  have hN := denL_pos r
  rw [Derivation.leibniz_div, hR', combZ_kListK, hr, Derivation.leibniz_pow]
  obtain ⟨N', hN'⟩ : ∃ N', denL r = N' + 1 := ⟨denL r - 1, by omega⟩
  rw [hN', Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  apply mul_eq_zero_of_right
  simp only [smul_eq_mul, div_eq_mul_inv]
  rw [pow_succ]
  have hv' : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  linear_combination (-(radProdK (vecOf (kListK r) n) T.rad * ((N' + 1 : ℕ) : LvlK K n) * v ^ N' *
    T.D v)) * hv'

/-- What `checkReportK` checks at the cited position (ADR 0008's `ReportChecked`, over `K`). -/
inductive ReportCheckedK (sub : List (ExprK K)) (s : St K) (p : ℕ) : ReportK K → Prop
  | inv (b : ExprK K) : sub[p]? = some (.inv b) → s.get (posOf sub b) = some 0 →
      ReportCheckedK sub s p .undefined
  | zpow (b : ExprK K) (k : ℤ) : sub[p]? = some (.zpow b k) → k < 0 →
      s.get (posOf sub b) = some 0 → ReportCheckedK sub s p .undefined
  | log (b : ExprK K) : sub[p]? = some (.log b) → s.get (posOf sub b) = some 0 →
      ReportCheckedK sub s p .undefined
  | logConst (b : ExprK K) (vb : LvlK K s.n) (N : ℕ) (k : List ℤ) (κ : K) :
      sub[p]? = some (.log b) → s.get (posOf sub b) = some vb → N ≠ 0 → k.length = s.n →
      κ ≠ 1 → κ ≠ 0 → gcdL N k = 1 → vb ^ N = LvlK.cst s.n κ * radProdK (vecOf k s.n) s.T.rad →
      ReportCheckedK sub s p (.logConst N k κ)
  | expConst (b : ExprK K) (vb : LvlK K s.n) (N : ℕ) (k : List ℤ) (q : K) :
      sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb → N ≠ 0 → k.length = s.n →
      q ≠ 0 → gcdL N k = 1 → (N : LvlK K s.n) * vb = LvlK.cst s.n q + combZ (vecOf k s.n) s.T.theta →
      ReportCheckedK sub s p (.expConst N k q)
  | expRoot (b : ExprK K) (vb : LvlK K s.n) (N : ℕ) (k : List ℤ) :
      sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb → 2 ≤ N → k.length = s.n →
      gcdL N k = 1 → (N : LvlK K s.n) * vb = combZ (vecOf k s.n) s.T.theta →
      ReportCheckedK sub s p (.expRoot N k)
  | logRoot (b : ExprK K) (vb : LvlK K s.n) (N : ℕ) (k : List ℤ) :
      sub[p]? = some (.log b) → s.get (posOf sub b) = some vb → 2 ≤ N → k.length = s.n →
      gcdL N k = 1 → vb ≠ 0 → vb ^ N = radProdK (vecOf k s.n) s.T.rad →
      ReportCheckedK sub s p (.logRoot N k)

/-- What one `decideK` result must satisfy. -/
def DecideGoodK (sub : List (ExprK K)) (s : St K) (p : ℕ) : Except (Option (ReportK K)) Ann → Prop
  | .ok a => ∃ s', visitOne sub s p a = .ok s' ∧ IsRegularTowerK s'.T
  | .error (some r) => ReportCheckedK sub s p r
  | .error none => False

/-- `gcd(N, k) = 1` for the builder's `N = denL r`, `kⱼ = N·rⱼ` (ADR 0008's `gcdL_denL`). -/
theorem gcdL_denLK {n : ℕ} (r : Fin n → ℚ) : gcdL (denL r) (kListK r) = 1 :=
  Risch.Build.gcdL_denL r

end Risch.M2I

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b Risch.S2 Risch.TB
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
/-- **The builder's step is accepted** (ADR 0008 S5's `decide_good` over `K`, reports not checked). -/
theorem decideK_good {sub : List (ExprK K)} {s : St K} {p : ℕ} (hT : IsRegularTowerK s.T)
    (hp : s.get p = none) {node : ExprK K} (hn : sub[p]? = some node)
    (hch : ∀ c ∈ node.children, ∃ v, s.get (posOf sub c) = some v) :
    DecideGoodK sub s p (decideK sub s p) := by
  have hp' : (s.get p).isSome = false := by rw [hp]; rfl
  unfold decideK
  cases node with
  | x =>
    simp only [hn]
    exact ⟨s.set p (LvlK.x s.n), by unfold visitOne; simp [hp', hn, pure, Except.pure], hT⟩
  | cst c =>
    simp only [hn]
    exact ⟨s.set p (LvlK.cst s.n c), by unfold visitOne; simp [hp', hn, pure, Except.pure], hT⟩
  | add b c =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    obtain ⟨vc, hc⟩ := hch c (by simp [ExprK.children])
    simp only [hn]
    exact ⟨s.set p (vb + vc), by unfold visitOne; simp [hp', hn, St.getE, hb, hc, bind,
      Except.bind, pure, Except.pure], hT⟩
  | mul b c =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    obtain ⟨vc, hc⟩ := hch c (by simp [ExprK.children])
    simp only [hn]
    exact ⟨s.set p (vb * vc), by unfold visitOne; simp [hp', hn, St.getE, hb, hc, bind,
      Except.bind, pure, Except.pure], hT⟩
  | neg b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn]
    exact ⟨s.set p (-vb), by unfold visitOne; simp [hp', hn, St.getE, hb, bind, Except.bind,
      pure, Except.pure, Functor.map, Except.map], hT⟩
  | inv b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : vb = 0
    · simp only [h0, ite_true, throw, throwThe, MonadExceptOf.throw]; exact .inv b hn (h0 ▸ hb)
    · simp only [h0, ite_false]
      exact ⟨s.set p vb⁻¹, by unfold visitOne; simp [hp', hn, St.getE, hb, h0, bind,
        Except.bind, pure, Except.pure], hT⟩
  | zpow b k =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : k < 0 ∧ vb = 0
    · rw [if_pos h0]; exact .zpow b k hn h0.1 (h0.2 ▸ hb)
    · rw [if_neg h0]
      exact ⟨s.set p (vb ^ k), by unfold visitOne; simp [hp', hn, St.getE, hb, h0, bind,
        Except.bind, pure, Except.pure], hT⟩
  | exp b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    cases hs : spanQK s.T.w (s.T.D vb) with
    | none =>
      simp only
      refine ⟨s.push (.exp vb) p, by unfold visitOne; simp [hp', hn, St.getE, hb, bind,
        Except.bind, pure, Except.pure, Functor.map, Except.map], ?_⟩
      exact (stepCheckK_spec s.T hT (.exp vb)).1.mp (by simp [stepCheckK, stepFromK, stepTargetK, hs])
    | some r =>
      simp only
      have hr := (spanQK_spec _ _).1 r hs
      obtain ⟨q, hq⟩ := constOfK_of_const hT (D_expConstK s.T vb r hr)
      have hfq := constOfK_spec hq
      have hq' : constOfK ((denL r : LvlK K s.n) * vb - combZ (vecOf ((List.finRange s.n).map
          fun j => ((denL r : ℚ) * r j).num) s.n) s.T.theta) = some q := hq
      rw [hq']
      simp only
      have hN0 : denL r ≠ 0 := (denL_pos r).ne'
      split_ifs with hq0 hN1
      · refine .expConst b vb (denL r) (kListK r) q hn hb hN0 (kListK_length r) hq0 (gcdL_denLK r) ?_
        have hfq' : LvlK.cst s.n q = (denL r : LvlK K s.n) * vb - combZ (vecOf (kListK r) s.n) s.T.theta := hfq
        rw [hfq']; ring
      · refine ⟨s.set p (radProdK (vecOf (kListK r) s.n) s.T.rad), ?_, hT⟩
        have hq00 : q = 0 := not_not.mp hq0
        have hid : vb = combZ (vecOf (kListK r) s.n) s.T.theta := by
          rw [hq00, hN1] at hfq
          have : LvlK.cst s.n (0 : K) = 0 := by
            have := constOfK_spec (constOfK_cst (K := K) s.n 0)
            simpa using (map_zero (LvlK.cst (K := K) s.n))
          rw [this, Nat.cast_one, one_mul] at hfq
          exact (sub_eq_zero.mp hfq.symm)
        unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure]
        change (if (1 : ℕ) ≠ 1 then _ else _) = _
        simp only [ne_eq, not_true_eq_false, ite_false]
        have hlen' : ((List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num).length = s.n :=
          kListK_length r
        have hid' : vb = combZ (vecOf ((List.finRange s.n).map
            fun j => ((denL r : ℚ) * r j).num) s.n) s.T.theta := hid
        rw [if_neg (not_not.mpr hlen'), if_neg (not_not.mpr hid')]
        rfl
      · have hq00 : q = 0 := not_not.mp hq0
        have h2 : 2 ≤ denL r := by have := denL_pos r; omega
        refine .expRoot b vb (denL r) (kListK r) hn hb h2 (kListK_length r) (gcdL_denLK r) ?_
        have hfq' : LvlK.cst s.n q = (denL r : LvlK K s.n) * vb - combZ (vecOf (kListK r) s.n) s.T.theta := hfq
        rw [hq00, map_zero] at hfq'
        exact sub_eq_zero.mp hfq'.symm
  | log b =>
    obtain ⟨vb, hb⟩ := hch b (by simp [ExprK.children])
    simp only [hn, hb, bind, Except.bind, pure, Except.pure]
    by_cases h0 : vb = 0
    · rw [if_pos h0]; exact .log b hn (h0 ▸ hb)
    rw [if_neg h0]
    cases hs : spanQK s.T.w (s.T.D vb / vb) with
    | none =>
      simp only
      refine ⟨s.push (.log vb h0) p, ?_, ?_⟩
      · unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure, dif_neg h0]
      · exact (stepCheckK_spec s.T hT (.log vb h0)).1.mp
          (by simp [stepCheckK, stepFromK, stepTargetK, hs])
    | some r =>
      simp only
      have hr := (spanQK_spec _ _).1 r hs
      obtain ⟨κ, hκ⟩ := constOfK_of_const hT (D_logConstK s.T vb h0 r hr)
      have hfκ := constOfK_spec hκ
      have hκ' : constOfK (vb ^ denL r / radProdK (vecOf ((List.finRange s.n).map
          fun j => ((denL r : ℚ) * r j).num) s.n) s.T.rad) = some κ := hκ
      rw [hκ']
      simp only
      have hR := (logDeriv_radProdKS s.T (vecOf (kListK r) s.n) s.T.rad
        fun i => (TowerK.rad_specS s.T i).1).1
      have hfκ' : LvlK.cst s.n κ = vb ^ denL r / radProdK (vecOf (kListK r) s.n) s.T.rad := hfκ
      split_ifs with hκ1 hN1
      · refine .logConst b vb (denL r) (kListK r) κ hn hb (denL_pos r).ne' (kListK_length r) hκ1 ?_
          (gcdL_denLK r) ?_
        · rintro rfl
          rw [map_zero, eq_comm, div_eq_zero_iff] at hfκ'
          rcases hfκ' with h | h
          · exact h0 (pow_eq_zero_iff (denL_pos r).ne' |>.mp h)
          · exact hR h
        · rw [hfκ', div_mul_cancel₀ _ hR]
      · refine ⟨s.set p (combZ (vecOf (kListK r) s.n) s.T.theta), ?_, hT⟩
        have hid : vb = radProdK (vecOf (kListK r) s.n) s.T.rad := by
          have h1 : κ = 1 := not_not.mp hκ1
          rw [h1, hN1] at hfκ
          have : LvlK.cst s.n (1 : K) = 1 := map_one _
          rw [this, pow_one] at hfκ
          exact (div_eq_one_iff_eq hR).mp hfκ.symm
        unfold visitOne
        simp only [hp', Bool.false_eq_true, ite_false, hn, St.getE, hb, bind, Except.bind,
          pure, Except.pure]
        change (if (1 : ℕ) ≠ 1 then _ else _) = _
        simp only [ne_eq, not_true_eq_false, ite_false]
        have hlen' : ((List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num).length = s.n :=
          kListK_length r
        have hid' : vb = radProdK (vecOf ((List.finRange s.n).map
            fun j => ((denL r : ℚ) * r j).num) s.n) s.T.rad := hid
        rw [if_neg (not_not.mpr hlen'), if_neg (not_not.mpr hid')]
        rfl
      · have h1 : κ = 1 := not_not.mp hκ1
        have h2 : 2 ≤ denL r := by have := denL_pos r; omega
        refine .logRoot b vb (denL r) (kListK r) hn hb h2 (kListK_length r) (gcdL_denLK r) h0 ?_
        rw [h1, map_one, eq_comm] at hfκ'
        exact (div_eq_one_iff_eq hR).mp hfκ'

end Risch.M2I

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b Risch.S2 Risch.TB
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

theorem St.get_isSome_iffQ {s : St K} {q : ℕ} : (s.get q).isSome ↔ q ∈ s.val.map Prod.fst := by
  unfold St.get
  rw [Option.isSome_map, List.find?_isSome]
  simp

theorem St.get_eq_none_ofQ {s : St K} {q : ℕ} (h : q ∉ s.val.map Prod.fst) : s.get q = none := by
  cases hq : s.get q with
  | none => rfl
  | some v => exact absurd (St.get_isSome_iffQ.mp (by rw [hq]; rfl)) h

theorem walk_snoc_okQ {sub : List (ExprK K)} {acc : List (ℕ × Ann)} {s s' : St K} {p : ℕ} {a : Ann}
    (hw : walk sub acc = .ok s) (hv : visitOne sub s p a = .ok s') :
    walk sub (acc ++ [(p, a)]) = .ok s' := by
  unfold walk at hw ⊢
  rw [List.foldlM_append, hw]
  simp [List.foldlM_cons, hv, bind, Except.bind, pure, Except.pure]

/-- A citable position: unvisited, in range, its children visited. -/
theorem citableK_of {sub : List (ExprK K)} {s : St K} {p : ℕ} (hp : s.get p = none) {node : ExprK K}
    (hn : sub[p]? = some node)
    (hch : ∀ c ∈ node.children, ∃ v, s.get (posOf sub c) = some v) : citable sub s p = true := by
  unfold citable
  rw [hp, hn]
  simp only [Option.isNone_none, Option.map_some, Bool.true_and, beq_iff_eq, Option.some.injEq,
    List.all_eq_true]
  intro c hc
  obtain ⟨v, hv⟩ := hch c hc
  rw [hv]; rfl

set_option maxHeartbeats 400000 in
/-- **The builder's loop** (ADR 0008 S5's `go_spec` over `K`): along `visitOrderK e`, nothing fails, a finished
run's walk reaches a regular tower covering every position, and a report's claim is checked. -/
theorem goK_spec (e : ExprK K) : ∀ (ps : List ℕ) (s : St K) (acc : List (ℕ × Ann)),
    walk e.subterms acc = .ok s → IsRegularTowerK s.T →
    s.val.map Prod.fst = acc.map Prod.fst →
    acc.map Prod.fst ++ ps = visitOrderK e →
    (∀ m, buildK.go e.subterms ps s acc ≠ .failed m) ∧
    (∀ c, buildK.go e.subterms ps s acc = .rep c →
      ∃ s', walk e.subterms c.visit = .ok s' ∧ IsRegularTowerK s'.T ∧
        s'.val.map Prod.fst = visitOrderK e) ∧
    (∀ w, buildK.go e.subterms ps s acc = .report w →
      ∃ s', walk e.subterms w.visit = .ok s' ∧ IsRegularTowerK s'.T ∧
        citable e.subterms s' w.pos = true ∧ ReportCheckedK e.subterms s' w.pos w.rep) := by
  intro ps
  induction ps with
  | nil =>
    intro s acc hw hT hpos hO
    rw [List.append_nil] at hO
    refine ⟨(fun m h => by simp [buildK.go] at h), (fun c h => ?_),
      fun w h => by simp [buildK.go] at h⟩
    simp only [buildK.go, BuildOut.rep.injEq] at h
    subst h
    exact ⟨s, hw, hT, hpos.trans hO⟩
  | cons p ps ih =>
    intro s acc hw hT hpos hO
    have hnd := visitOrderK_nodup e true
    have hcf := visitOrderK_childrenFirst e true
    rw [← hO] at hnd hcf
    have hpnot : p ∉ acc.map Prod.fst := by
      intro hp
      have := (List.nodup_append.mp hnd).2.2 p hp p (List.mem_cons_self ..)
      exact this rfl
    have hp : s.get p = none := St.get_eq_none_ofQ (hpos ▸ hpnot)
    have hplt : p < e.subterms.length :=
      (visitOrderK_mem e true p).mp (hO ▸ List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨node, hn⟩ : ∃ node, e.subterms[p]? = some node :=
      ⟨_, List.getElem?_eq_getElem hplt⟩
    have hch : ∀ c ∈ node.children, ∃ v, s.get (posOf e.subterms c) = some v := by
      intro c hc
      have hi : (acc.map Prod.fst).length < (acc.map Prod.fst ++ p :: ps).length := by simp
      have := hcf _ hi c (by
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [getD_of_getElem?K hn]; exact hc)
      rw [List.take_append_of_le_length (le_refl _), List.take_length, ← hpos] at this
      have hs := St.get_isSome_iffQ.mpr this
      exact Option.isSome_iff_exists.mp hs
    have hgood := decideK_good hT hp hn hch
    have hgo : buildK.go e.subterms (p :: ps) s acc = match decideK e.subterms s p with
        | .error (some r) => .report ⟨acc, p, r⟩
        | .error none => .failed s!"internal at position {p}"
        | .ok a =>
          match visitOne e.subterms s p a with
          | .ok s' => buildK.go e.subterms ps s' (acc ++ [(p, a)])
          | .error m => .failed m := rfl
    rw [hgo]
    revert hgood
    cases decideK e.subterms s p with
    | error r =>
      cases r with
      | none => intro h; exact h.elim
      | some r =>
        intro hrc
        refine ⟨(fun m h => by cases h), (fun c h => by cases h), fun w h => ?_⟩
        simp only [BuildOut.report.injEq] at h
        subst h
        exact ⟨s, hw, hT, citableK_of hp hn hch, hrc⟩
    | ok a =>
      rintro ⟨s', hv, hT'⟩
      simp only [hv]
      have hw' : walk e.subterms (acc ++ [(p, a)]) = .ok s' := walk_snoc_okQ hw hv
      have hpos' : s'.val.map Prod.fst = (acc ++ [(p, a)]).map Prod.fst := by
        rw [(Visited.fst_eqK (visitOne_ok hv).2).1, hpos]; simp
      have hO' : (acc ++ [(p, a)]).map Prod.fst ++ ps = visitOrderK e := by
        rw [← hO]; simp
      exact ih s' _ hw' hT' hpos' hO'

set_option linter.unusedSimpArgs false in
/-- A walk over all positions to a regular tower makes `repOfK` succeed. -/
theorem repOfK_of_walk {e : ExprK K} {c : RepCertK} {s : St K} (hw : walk e.subterms c.visit = .ok s)
    (hT : IsRegularTowerK s.T) (hpos : s.val.map Prod.fst = visitOrderK e) :
    ∃ o, repOfK e c = .ok o := by
  have hl : s.val.length = e.subterms.length := by
    rw [← List.length_map (f := Prod.fst), hpos, visitOrderK_length]
  have hr : regularB s.T = true := (regularB_iffK _).mpr hT
  obtain ⟨l, hlast⟩ := ExprK.subterms_last e
  have hlen : 0 < e.subterms.length := by rw [hlast]; simp
  have hmem : e.subterms.length - 1 ∈ s.val.map Prod.fst := by
    rw [hpos, visitOrderK_mem]; omega
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (St.get_isSome_iffQ.mpr hmem)
  unfold repOfK
  simp [hw, bind, Except.bind, hl, hr, St.getE, hv, pure, Except.pure]

/-- **`buildK` never fails, and its representations pass `repOfK`** (ADR 0008 S5 over any `ConstCoords` field). -/
theorem buildK_total (e : ExprK K) :
    (∀ m, buildK e ≠ .failed m) ∧ ∀ c, buildK e = .rep c → ∃ o, repOfK e c = .ok o := by
  obtain ⟨hf, hrep, -⟩ := goK_spec e (visitOrderK e) St.init [] rfl IsRegularTowerK.base rfl rfl
  refine ⟨hf, fun c hc => ?_⟩
  obtain ⟨s, hw, hT, hpos⟩ := hrep c hc
  exact repOfK_of_walk hw hT hpos

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
/-- The converse of `checkReportK`'s checks: a walk to a regular tower, a citable position and a checked
claim make `checkReportK` succeed. -/
theorem checkReportK_of_checked {e : ExprK K} {w : ReportCertK K} {s : St K}
    (hw : walk e.subterms w.visit = .ok s) (hT : IsRegularTowerK s.T)
    (hc : citable e.subterms s w.pos = true) (hrc : ReportCheckedK e.subterms s w.pos w.rep) :
    ∃ o, checkReportK e w = .ok o := by
  have hr : regularB s.T = true := (regularB_iffK _).mpr hT
  unfold checkReportK
  simp only [hw, bind, Except.bind, hr, hc, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize w.rep = r at hrc ⊢
  cases hrc with
  | inv b hn hb =>
    simp [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
  | zpow b k hn hk hb =>
    simp [hn, St.getE, hb, hk, bind, Except.bind, pure, Except.pure]
  | log b hn hb =>
    simp [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
  | logConst b vb N k κ hn hb h1 h2 h3 h4 h5 hid =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h1, h2, h3, h4, h5]), if_neg (not_not.mpr hid)]
    exact ⟨_, rfl⟩
  | expConst b vb N k q hn hb h1 h2 h3 h4 hid =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h1, h2, h3, h4]), if_neg (not_not.mpr hid)]
    exact ⟨_, rfl⟩
  | expRoot b vb N k hn hb h1 h2 h3 hid =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h2, h3]; omega), if_neg (not_not.mpr hid)]
    exact ⟨_, rfl⟩
  | logRoot b vb N k hn hb h1 h2 h3 h0 hid =>
    simp only [hn, St.getE, hb, bind, Except.bind, pure, Except.pure]
    rw [if_neg (by simp [h2, h3]; omega), if_neg (by simp [h0, hid])]
    exact ⟨_, rfl⟩

/-- **`buildK`'s reports pass `checkReportK`** (ADR 0008 S5's report half, over any `ConstCoords` field). -/
theorem buildK_report_ok (e : ExprK K) (w : ReportCertK K) (hb : buildK e = .report w) :
    ∃ o, checkReportK e w = .ok o := by
  obtain ⟨-, -, hrep⟩ := goK_spec e (visitOrderK e) St.init [] rfl IsRegularTowerK.base rfl rfl
  obtain ⟨s, hw, hT, hc, hrc⟩ := hrep w hb
  exact checkReportK_of_checked hw hT hc hrc

end Risch.M2I
