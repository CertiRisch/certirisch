import Risch.TB.Exact
import Risch.TB.Real

/-!
# ADR 0055 stage 2b-i: the specialization before the first witness generator

Before any witness generator, every generator's value and every ledger entry's constant are fixed
by the input's actual values and the earlier symbols' values. The **shadow** computes them along the
run's annotations: a log generator reads `Lg` of its argument; an exp generator reads
`(b̂ − q̂ + Σ cⱼθ̂ⱼ)/d`; a new exp entry's constant is `(b̂ − Σ kⱼθ̂ⱼ)/d`; a new log entry's constant is
`b̂ᴺ / (Π ρ̂ⱼ^{kⱼ} · Π B̂ₗ^{mₗ})`. The symbols' values are read from it in creation order
(`E(â)` for an exp entry, `Lg(κ̂)` for a log entry), and the walk shows the specialization agrees.
-/

namespace Risch.TB.W0

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

/-! ## The shadow -/

section Shadow

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- The shadow's accumulator: the generators' values `θ̂ⱼ` and radicals' values `ρ̂ⱼ`, and each
ledger entry's values `(â, b̂)` (entry `l`'s `a` and `b` read by the specialization). -/
structure Sh (L : Type u) where
  th : List L
  rd : List L
  ent : List (L × L)

variable (κ'' : K₀ →+* L) (S : ExpLog L) (C : CExp L) (evW : LW K → L) (X : L) (e₀ : ExprK K₀)
  (Lg : List (LedgerE K))
  (s : List L) (epos : List ℕ)

/-- The actual value of the child of the exp or log node at `p`. -/
def chAct (p : ℕ) : L :=
  match e₀.subterms.getD p .x with
  | .exp b | .log b => b.eval κ'' S X
  | _ => 0

/-- `Σ zₗ vₗ` over a list. -/
def zsum (z : List ℤ) (v : List L) : L := (z.zip v).foldr (fun zv acc => (zv.1 : L) * zv.2 + acc) 0

/-- `Π vₗ^{zₗ}` over a list. -/
def zprd (z : List ℤ) (v : List L) : L := (z.zip v).foldr (fun zv acc => zv.2 ^ zv.1 * acc) 1

/-- (2b-ii-b) A logarithm of `y` in `C` (chosen; `0` if there is none): a witness generator's value. -/
noncomputable def lwC (y : L) : L := by
  classical exact if h : ∃ l ∈ C.A, C.E l = y then h.choose else 0

/-- **One shadow step.** (2b-ii-b) A witness generator reads its piece's value `ev u` and a
logarithm of it in `C`; a created log entry's `a` is `N·Lg(b̂) − Σkθ̂ − Σmâ` (the rewrite's exact
value; before a witness generator it is `Lg` of the entry's `b`). -/
noncomputable def shStep (acc : Sh L) (pa : ℕ × AnnC K) : Sh L :=
  let p := pa.1
  let cnt := acc.ent.length
  let created := epos.getD cnt (p + 1) = p
  match pa.2 with
  | .genL _ => ⟨acc.th ++ [S.Lg (chAct κ'' S X e₀ p)], acc.rd ++ [chAct κ'' S X e₀ p], acc.ent⟩
  | .genE d c _ m =>
    let qv := zsum m (acc.ent.map (·.1))
    let t := (chAct κ'' S X e₀ p - qv + zsum c acc.th) / (d : L)
    ⟨acc.th ++ [t], acc.rd ++ [C.E t], acc.ent⟩
  | .rwE k m =>
    if created then
      ⟨acc.th, acc.rd, acc.ent ++
        [((chAct κ'' S X e₀ p - zsum k acc.th) / ((m.getD cnt 1 : ℤ) : L), s.getD cnt 0)]⟩
    else acc
  | .rwL N k m =>
    if created then
      ⟨acc.th, acc.rd, acc.ent ++
        [((N : L) * S.Lg (chAct κ'' S X e₀ p) - zsum k acc.th - zsum m (acc.ent.map (·.1)),
          chAct κ'' S X e₀ p ^ N / (zprd k acc.rd * zprd m (acc.ent.map (·.2))))]⟩
    else acc
  | .genW u _ => ⟨acc.th ++ [lwC C (evW u)], acc.rd ++ [evW u], acc.ent⟩
  | _ => acc

/-- **The shadow** of a run's annotations. -/
noncomputable def shadow (anns : List (ℕ × AnnC K)) : Sh L :=
  anns.foldl (shStep κ'' S C evW X e₀ s epos) ⟨[], [], []⟩

theorem getD_append_single_ne (epos : List ℕ) (p p' cnt : ℕ) (hp : p' ≠ p) :
    ((epos ++ [p]).getD cnt (p' + 1) = p') ↔ (epos.getD cnt (p' + 1) = p') := by
  rcases lt_trichotomy cnt epos.length with h | h | h
  · rw [List.getD_append _ _ _ _ h]
  · subst h
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_eq_default _ _ le_rfl]
    simp only [List.getD_cons_zero]
    constructor
    · intro h'; exact absurd h'.symm hp
    · intro h'; omega
  · rw [List.getD_append_right _ _ _ _ h.le, List.getD_eq_default _ _ (le_of_lt h)]
    rw [List.getD_eq_default _ _ (by simp; omega)]

theorem shStep_epos (s : List L) (epos : List ℕ) (p : ℕ) (acc : Sh L) (pa : ℕ × AnnC K)
    (hp : pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h) :
    shStep κ'' S C evW X e₀ s (epos ++ [p]) acc pa = shStep κ'' S C evW X e₀ s epos acc pa := by
  rcases hp with hp | ⟨u, h, hpa⟩
  · unfold shStep
    simp only [getD_append_single_ne epos p pa.1 _ hp]
  · obtain ⟨x, a⟩ := pa
    simp only at hpa
    subst hpa
    rfl

theorem shadow_epos (s : List L) (epos : List ℕ) (p : ℕ) :
    ∀ (anns : List (ℕ × AnnC K)) (acc : Sh L), (∀ pa ∈ anns, pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h) →
      anns.foldl (shStep κ'' S C evW X e₀ s (epos ++ [p])) acc = anns.foldl (shStep κ'' S C evW X e₀ s epos) acc
  | [], _, _ => rfl
  | pa :: anns, acc, h => by
    rw [List.foldl_cons, List.foldl_cons, shStep_epos κ'' S C evW X e₀ s epos p acc pa
      (h pa (List.mem_cons_self ..))]
    exact shadow_epos s epos p anns _ fun pa' hpa' => h pa' (List.mem_cons_of_mem _ hpa')

theorem shadow_snoc (s : List L) (epos : List ℕ) (anns : List (ℕ × AnnC K)) (pa : ℕ × AnnC K) :
    shadow κ'' S C evW X e₀ s epos (anns ++ [pa]) = shStep κ'' S C evW X e₀ s epos (shadow κ'' S C evW X e₀ s epos anns) pa := by
  unfold shadow; rw [List.foldl_append]; rfl

/-- The shadow after one more visit, with the creation positions kept (`epos' = epos`) or extended by
this visit's position. -/
theorem shadow_step (s : List L) (epos : List ℕ) (anns : List (ℕ × AnnC K)) (p : ℕ) (a : AnnC K)
    (hpos : ∀ pa ∈ anns, pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h) (new : Bool) :
    shadow κ'' S C evW X e₀ s (if new then epos ++ [p] else epos) (anns ++ [(p, a)]) =
      shStep κ'' S C evW X e₀ s (if new then epos ++ [p] else epos) (shadow κ'' S C evW X e₀ s epos anns) (p, a) := by
  rw [shadow_snoc]
  congr 1
  cases new
  · rfl
  · exact shadow_epos κ'' S C evW X e₀ s epos p anns _ hpos

/-- **The created flag**: with one creation position per entry, a visit creates the next entry iff
its position was just appended. -/
theorem created_iff (epos : List ℕ) (cnt p : ℕ) (h : epos.length = cnt) (new : Bool) :
    ((if new then epos ++ [p] else epos).getD cnt (p + 1) = p) ↔ new = true := by
  cases new
  · simp only [if_false, Bool.false_eq_true, iff_false]
    rw [List.getD_eq_default _ _ (le_of_eq h)]; omega
  · simp only [if_true, iff_true]
    rw [List.getD_append_right _ _ _ _ (le_of_eq h), h, Nat.sub_self]; rfl

theorem shStep_len (s : List L) (epos : List ℕ) (acc : Sh L) (pa : ℕ × AnnC K) :
    acc.ent.length ≤ (shStep κ'' S C evW X e₀ s epos acc pa).ent.length := by
  unfold shStep; dsimp only
  split <;> (try split) <;> simp

theorem fold_len (s : List L) (epos : List ℕ) :
    ∀ (anns : List (ℕ × AnnC K)) (acc : Sh L),
      acc.ent.length ≤ (anns.foldl (shStep κ'' S C evW X e₀ s epos) acc).ent.length
  | [], _ => le_rfl
  | pa :: anns, acc => (shStep_len κ'' S C evW X e₀ s epos acc pa).trans (fold_len s epos anns _)

/-- A shadow step reads the symbols only at the entry it creates. -/
theorem shStep_agree (s s' : List L) (epos : List ℕ) (acc : Sh L) (pa : ℕ × AnnC K)
    (h : s.getD acc.ent.length 0 = s'.getD acc.ent.length 0 ∨
      (shStep κ'' S C evW X e₀ s epos acc pa).ent.length = acc.ent.length) :
    shStep κ'' S C evW X e₀ s epos acc pa = shStep κ'' S C evW X e₀ s' epos acc pa := by
  rcases h with h | h
  · unfold shStep; dsimp only; rw [h]
  · unfold shStep at h ⊢; dsimp only at h ⊢
    split <;> (try split) <;> simp_all

/-- **Symbol vectors agreeing below `t` give the same shadow while it has at most `t` entries.** -/
theorem fold_agree (s s' : List L) (t : ℕ) (hag : ∀ i < t, s.getD i 0 = s'.getD i 0) (epos : List ℕ) :
    ∀ (anns : List (ℕ × AnnC K)) (acc : Sh L),
      (anns.foldl (shStep κ'' S C evW X e₀ s epos) acc).ent.length ≤ t →
      anns.foldl (shStep κ'' S C evW X e₀ s epos) acc = anns.foldl (shStep κ'' S C evW X e₀ s' epos) acc
  | [], _, _ => rfl
  | pa :: anns, acc, h => by
    simp only [List.foldl_cons] at h ⊢
    have h1 := fold_len κ'' S C evW X e₀ s epos anns (shStep κ'' S C evW X e₀ s epos acc pa)
    have hst : shStep κ'' S C evW X e₀ s epos acc pa = shStep κ'' S C evW X e₀ s' epos acc pa := by
      apply shStep_agree
      by_cases hc : (shStep κ'' S C evW X e₀ s epos acc pa).ent.length = acc.ent.length
      · exact .inr hc
      · left
        have := shStep_len κ'' S C evW X e₀ s epos acc pa
        exact hag _ (by omega)
    rw [← hst]
    exact fold_agree s s' t hag epos anns _ h

/-- **Appending later creation positions** (none of them a visited position) does not change the
shadow. -/
theorem shadow_epos_list (s : List L) (epos E : List ℕ) :
    ∀ (anns : List (ℕ × AnnC K)) (acc : Sh L), (∀ pa ∈ anns, pa.1 ∉ E) →
      anns.foldl (shStep κ'' S C evW X e₀ s (epos ++ E)) acc = anns.foldl (shStep κ'' S C evW X e₀ s epos) acc
  | [], _, _ => rfl
  | pa :: anns, acc, h => by
    rw [List.foldl_cons, List.foldl_cons]
    have hpa : pa.1 ∉ E := h pa List.mem_cons_self
    have hst : shStep κ'' S C evW X e₀ s (epos ++ E) acc pa = shStep κ'' S C evW X e₀ s epos acc pa := by
      unfold shStep
      have hc : ((epos ++ E).getD acc.ent.length (pa.1 + 1) = pa.1) ↔
          (epos.getD acc.ent.length (pa.1 + 1) = pa.1) := by
        rcases lt_or_ge acc.ent.length epos.length with hl | hl
        · rw [List.getD_append _ _ _ _ hl]
        · rw [List.getD_append_right _ _ _ _ hl, List.getD_eq_default _ _ hl]
          constructor
          · intro h'
            exfalso
            by_cases hE : acc.ent.length - epos.length < E.length
            · rw [List.getD_eq_getElem _ _ hE] at h'
              exact hpa (h' ▸ List.getElem_mem hE)
            · rw [List.getD_eq_default _ _ (by omega)] at h'; omega
          · intro h'; omega
      simp only [hc]
    rw [hst]
    exact shadow_epos_list s epos E anns _ fun pa' h' => h pa' (List.mem_cons_of_mem _ h')

/-- The shadow's entries only grow along more annotations. -/
theorem fold_ent_prefix (s : List L) (epos : List ℕ) :
    ∀ (anns : List (ℕ × AnnC K)) (acc : Sh L), ∀ i < acc.ent.length,
      (anns.foldl (shStep κ'' S C evW X e₀ s epos) acc).ent.getD i (0, 0) = acc.ent.getD i (0, 0)
  | [], _, _, _ => rfl
  | pa :: anns, acc, i, hi => by
    rw [List.foldl_cons, fold_ent_prefix s epos anns _ i
      (lt_of_lt_of_le hi (shStep_len κ'' S C evW X e₀ s epos acc pa))]
    unfold shStep; dsimp only
    split <;> (try split) <;> first | rfl | exact List.getD_append _ _ _ _ hi

theorem shStep_len_eq (s s' : List L) (epos : List ℕ) (acc acc' : Sh L) (pa : ℕ × AnnC K)
    (h : acc.ent.length = acc'.ent.length) :
    (shStep κ'' S C evW X e₀ s epos acc pa).ent.length = (shStep κ'' S C evW X e₀ s' epos acc' pa).ent.length := by
  unfold shStep
  dsimp only
  rw [h]
  split <;> (try split) <;> simp [h]

theorem fold_len_indep (s s' : List L) (epos : List ℕ) :
    ∀ (anns : List (ℕ × AnnC K)) (acc acc' : Sh L), acc.ent.length = acc'.ent.length →
      (anns.foldl (shStep κ'' S C evW X e₀ s epos) acc).ent.length =
        (anns.foldl (shStep κ'' S C evW X e₀ s' epos) acc').ent.length
  | [], _, _, h => h
  | pa :: anns, acc, acc', h => by
    simp only [List.foldl_cons]
    exact fold_len_indep s s' epos anns _ _ (shStep_len_eq κ'' S C evW X e₀ s s' epos acc acc' pa h)

/-- The value a new entry gives its symbol: `E(â)` for an exp entry, the shadow's `â` for a log
entry (2b-ii-b: the rewrite's exact value). -/
def symVal (ent : LedgerE K) (v : L × L) : L :=
  match ent with
  | .expK .. => C.E v.1
  | .logK .. => v.1

/-- `s` below `t`, padded: the symbols' values a new entry `t` may read. -/
def padTo {L : Type u} [Zero L] (s : List L) (t : ℕ) : List L := List.ofFn fun i : Fin t => s.getD i 0

theorem padTo_getD {L : Type u} [Zero L] (s : List L) (t i : ℕ) (hi : i < t) :
    (padTo s t).getD i 0 = s.getD i 0 := by
  rw [padTo, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

/-- (2b-ii-b) **The actual values the shadow reads at the annotations**: an exp annotation's
position has its argument's actual value in `A`, a log annotation's in `P`. -/
def AnnR (anns : List (ℕ × AnnC K)) : Prop :=
  ∀ pa ∈ anns, (∀ d c q m, pa.2 = .genE d c q m → chAct κ'' S X e₀ pa.1 ∈ S.A) ∧
    (∀ k m, pa.2 = .rwE k m → chAct κ'' S X e₀ pa.1 ∈ S.A) ∧
    (∀ h, pa.2 = .genL h → chAct κ'' S X e₀ pa.1 ∈ S.P) ∧
    (∀ N k m, pa.2 = .rwL N k m → chAct κ'' S X e₀ pa.1 ∈ S.P)

theorem zsum_mem (A : AddSubgroup L) : ∀ (k : List ℤ) (v : List L), (∀ x ∈ v, x ∈ A) → zsum k v ∈ A
  | [], _, _ => by simp [zsum]
  | _ :: _, [], _ => by simp [zsum]
  | z :: k, x :: v, h => by
    simp only [zsum, List.zip_cons_cons, List.foldr_cons]
    exact A.add_mem (by rw [← zsmul_eq_mul]; exact A.zsmul_mem (h x List.mem_cons_self) z)
      (zsum_mem A k v fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Before a witness generator the shadow is real**: its generators' values and its entries' `â`
are in `S.A`. -/
theorem shadow_real (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A) (s : List L)
    (epos : List ℕ) : ∀ (anns : List (ℕ × AnnC K)) (acc : Sh L), AnnR κ'' S X e₀ anns →
      (∀ pa ∈ anns, ∀ u h, pa.2 ≠ .genW u h) → (∀ x ∈ acc.th, x ∈ S.A) → (∀ x ∈ acc.ent, x.1 ∈ S.A) →
      (∀ x ∈ (anns.foldl (shStep κ'' S C evW X e₀ s epos) acc).th, x ∈ S.A) ∧
        (∀ x ∈ (anns.foldl (shStep κ'' S C evW X e₀ s epos) acc).ent, x.1 ∈ S.A)
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | pa :: anns, acc, hR, hW, h1, h2 => by
    have hdz : ∀ a ∈ S.A, ∀ z : ℤ, a / (z : L) ∈ S.A := by
      intro a ha z
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact_mod_cast hdiv a ha n hn
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · rw [Int.cast_neg, div_neg, Int.cast_natCast]; exact S.A.neg_mem (hdiv a ha n hn)
    have hdn : ∀ a ∈ S.A, ∀ d : ℕ, a / (d : L) ∈ S.A := fun a ha d => by
      simpa using hdz a ha d
    have hent1 : ∀ x ∈ acc.ent.map (·.1), x ∈ S.A := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h2 y hy
    obtain ⟨hgE, hrE, hgL, hrL⟩ := hR pa List.mem_cons_self
    rw [List.foldl_cons]
    refine shadow_real hdiv s epos anns _ (fun pa' h => hR pa' (List.mem_cons_of_mem _ h))
      (fun pa' h => hW pa' (List.mem_cons_of_mem _ h)) ?_ ?_
    all_goals
      obtain ⟨x, a⟩ := pa
      cases a with
      | genL h =>
        simp only [shStep, List.mem_append, List.mem_singleton]
        first
          | exact fun y hy => hy.elim (h1 y) (fun e => e ▸ S.Lg_mem _ (hgL h rfl))
          | exact h2
      | genE d c q m =>
        simp only [shStep, List.mem_append, List.mem_singleton]
        first
          | exact fun y hy => hy.elim (h1 y) (fun e => e ▸ hdn _ (S.A.add_mem (S.A.sub_mem (hgE d c q m rfl)
              (zsum_mem S.A m _ hent1)) (zsum_mem S.A c _ h1)) d)
          | exact h2
      | rwE k m =>
        simp only [shStep]
        split
        · simp only [List.mem_append, List.mem_singleton]
          first
            | exact h1
            | exact fun y hy => hy.elim (h2 y) (fun e => e ▸ hdz _ (S.A.sub_mem (hrE k m rfl)
                (zsum_mem S.A k _ h1)) _)
        · first | exact h1 | exact h2
      | rwL N k m =>
        simp only [shStep]
        split
        · simp only [List.mem_append, List.mem_singleton]
          first
            | exact h1
            | exact fun y hy => hy.elim (h2 y) (fun e => e ▸ S.A.sub_mem (S.A.sub_mem
                (by rw [← nsmul_eq_mul]; exact S.A.nsmul_mem (S.Lg_mem _ (hrL N k m rfl)) N)
                (zsum_mem S.A k _ h1)) (zsum_mem S.A m _ hent1))
        · first | exact h1 | exact h2
      | genW u h => exact absurd rfl (hW _ List.mem_cons_self u h)
      | _ => first | exact h1 | exact h2

end Shadow

/-! ## The walk's invariant -/

section WInv

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable (cf : BCfg K₀ K) (κ'' : K₀ →+* L) (S : ExpLog L) (C : CExp L) (evW : LW K → L) (X : L)
  (e₀ : ExprK K₀) (s : List L)

/-- Whether a state's annotations contain a witness generator. -/
def hasW (b : BSt K₀ K) : Bool := b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false

/-- **The invariant before the first witness generator**, at a builder state: a specialization of the
level reading `x ↦ X`, the input's constants by `κ''`, the symbols by `s`, every visited value as
its subterm's actual value, every generator as the shadow says (real-type, `E(θ̂) = ρ̂`), every
ledger entry's constants as the shadow says with the real identity `E(â) = b̂`; no shifts. -/
structure WInv (b : BSt K₀ K) where
  P : Const.LocalSpec b.s.T.D L
  hx : LvlK.x b.s.n ∈ P.A ∧ F P (LvlK.x b.s.n) = X
  hconst : ∀ c₀, LvlK.cst b.s.n (cf.ι c₀) ∈ P.A ∧ F P (LvlK.cst b.s.n (cf.ι c₀)) = κ'' c₀
  hsym : ∀ i, LvlK.cst b.s.n (cf.σ.getD i 0) ∈ P.A ∧
    F P (LvlK.cst b.s.n (cf.σ.getD i 0)) = s.getD i 0
  hval : ∀ pv ∈ b.s.val, pv.2 ∈ P.A ∧ F P pv.2 = (e₀.subterms.getD pv.1 .x).eval κ'' S X
  hθ : ∀ j : Fin b.s.n, b.s.T.theta j ∈ P.A ∧ b.s.T.rad j ∈ P.A ∧
    F P (b.s.T.theta j) = (shadow κ'' S C evW X e₀ s b.epos b.anns).th.getD j 0 ∧
    F P (b.s.T.rad j) = (shadow κ'' S C evW X e₀ s b.epos b.anns).rd.getD j 0 ∧
    F P (b.s.T.theta j) ∈ C.A ∧ C.E (F P (b.s.T.theta j)) = F P (b.s.T.rad j)
  hled : ∀ i (hi : i < b.L.length), LvlK.cst b.s.n (b.L[i].a cf.σ) ∈ P.A ∧
    LvlK.cst b.s.n (b.L[i].b cf.σ) ∈ P.A ∧
    F P (LvlK.cst b.s.n (b.L[i].a cf.σ)) = ((shadow κ'' S C evW X e₀ s b.epos b.anns).ent.getD i (0, 0)).1 ∧
    F P (LvlK.cst b.s.n (b.L[i].b cf.σ)) = ((shadow κ'' S C evW X e₀ s b.epos b.anns).ent.getD i (0, 0)).2 ∧
    F P (LvlK.cst b.s.n (b.L[i].a cf.σ)) ∈ C.A ∧
    C.E (F P (LvlK.cst b.s.n (b.L[i].a cf.σ))) = F P (LvlK.cst b.s.n (b.L[i].b cf.σ))
  hsh : ∀ j : Fin b.s.n, b.s.shF j = 0
  hshl : b.s.sh.length = b.s.n
  hlen : (shadow κ'' S C evW X e₀ s b.epos b.anns).th.length = b.s.n ∧
    (shadow κ'' S C evW X e₀ s b.epos b.anns).rd.length = b.s.n ∧
    (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length = b.L.length

variable {cf κ'' S C evW X e₀ s}

/-- The invariant as the visit lemma's, with the level specialization's own constants as base. -/
theorem WInv.toR {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) :
    ∃ I : SpecInvR (constsOf W.P) κ'' e₀ S C X b.s, I.P = W.P := by
  refine ⟨⟨W.P, W.hx, fun c hc => ⟨hc, (constsOf_F W.P hc).2.symm⟩, W.hval, fun j => ?_⟩, rfl⟩
  obtain ⟨h1, h2, -, -, h5, h6⟩ := W.hθ j
  have h0 : (0 : K) ∈ (constsOf W.P).A := (constsOf W.P).A.zero_mem
  refine ⟨h1, h2, h5, ?_⟩
  rw [W.hsh j, F_zero, C.E_zero, mul_one, h6]

/-- The shadow's generator values are in `C.A`, with `E` the radicals' values. -/
theorem WInv.thE {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) :
    (∀ x ∈ (shadow κ'' S C evW X e₀ s b.epos b.anns).th, x ∈ C.A) ∧
      (shadow κ'' S C evW X e₀ s b.epos b.anns).th.map C.E = (shadow κ'' S C evW X e₀ s b.epos b.anns).rd := by
  obtain ⟨h1, h2, -⟩ := W.hlen
  refine ⟨fun x hx => ?_, List.ext_getElem (by simp [h1, h2]) fun j hj1 hj2 => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨-, -, h3, -, h5, -⟩ := W.hθ ⟨j, h1 ▸ hj⟩
    rw [← List.getD_eq_getElem _ 0 hj, ← h3]; exact h5
  · have hj : j < (shadow κ'' S C evW X e₀ s b.epos b.anns).th.length := by simpa using hj1
    obtain ⟨-, -, h3, h4, -, h6⟩ := W.hθ ⟨j, h1 ▸ hj⟩
    rw [List.getElem_map, ← List.getD_eq_getElem _ 0 hj, ← List.getD_eq_getElem _ 0 hj2, ← h3, ← h4, h6]

/-- The shadow's entries' `â` are in `C.A`, with `E` their `b̂`. -/
theorem WInv.entE {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) :
    (∀ x ∈ (shadow κ'' S C evW X e₀ s b.epos b.anns).ent, x.1 ∈ C.A) ∧
      ((shadow κ'' S C evW X e₀ s b.epos b.anns).ent.map (·.1)).map C.E =
        (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.map (·.2) := by
  have h1 := W.hlen.2.2
  refine ⟨fun x hx => ?_, List.ext_getElem (by simp) fun i hi1 hi2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨-, -, h3, -, h5, -⟩ := W.hled i (h1 ▸ hi)
    rw [← List.getD_eq_getElem _ (0, 0) hi, ← h3]; exact h5
  · have hi : i < (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length := by simpa using hi1
    obtain ⟨-, -, h3, h4, -, h6⟩ := W.hled i (h1 ▸ hi)
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem _ (0, 0) hi, ← h3, ← h4, h6]

/-- **Before a witness generator the invariant's values are real** (the generators' values and the
ledger's `a`s are in `S.A`). -/
theorem WInv.real {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b)
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A) (hR : AnnR κ'' S X e₀ b.anns)
    (hw : hasW b = false) :
    (∀ j, F W.P (b.s.T.theta j) ∈ S.A) ∧ ∀ i (hi : i < b.L.length),
      F W.P (LvlK.cst b.s.n (b.L[i].a cf.σ)) ∈ S.A := by
  have hnw : ∀ pa ∈ b.anns, ∀ u h, pa.2 ≠ .genW u h := by
    intro pa hpa u h he
    unfold hasW at hw
    rw [List.any_eq_false] at hw
    exact hw pa hpa (by rw [he])
  obtain ⟨h1, h2⟩ := shadow_real κ'' S C evW X e₀ hdiv s b.epos b.anns ⟨[], [], []⟩ hR hnw
    (by simp) (by simp)
  refine ⟨fun j => ?_, fun i hi => ?_⟩
  · obtain ⟨-, -, h3, -⟩ := W.hθ j
    have hj : (j : ℕ) < (shadow κ'' S C evW X e₀ s b.epos b.anns).th.length := by rw [W.hlen.1]; exact j.isLt
    rw [h3, List.getD_eq_getElem _ _ hj]
    exact h1 _ (List.getElem_mem hj)
  · obtain ⟨-, -, h3, -⟩ := W.hled i hi
    have hi' : i < (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length := by rw [W.hlen.2.2]; exact hi
    rw [h3, List.getD_eq_getElem _ _ hi']
    exact h2 _ (List.getElem_mem hi')

end WInv

/-! ## Combinations read by a specialization -/

section CombW

open LocalSpecF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- `Σ mₗ aₗ` and `Π bₗ^{mₗ}` over the ledger, read through a level specialization, are the shadow's
sums over the entries' values. -/
theorem comb_read {n : ℕ} {T : TowerK K n} (P : Const.LocalSpec T.D L) (σ : List K) :
    ∀ (Lg : List (LedgerE K)) (vs : List (L × L)), vs.length = Lg.length →
      (∀ i (hi : i < Lg.length), LvlK.cst n (Lg[i].a σ) ∈ P.A ∧ LvlK.cst n (Lg[i].b σ) ∈ P.A ∧
        F P (LvlK.cst n (Lg[i].a σ)) = (vs.getD i (0, 0)).1 ∧
        F P (LvlK.cst n (Lg[i].b σ)) = (vs.getD i (0, 0)).2 ∧ (vs.getD i (0, 0)).2 ≠ 0) →
      ∀ m : List ℤ, LvlK.cst n (combA σ Lg m) ∈ P.A ∧
        F P (LvlK.cst n (combA σ Lg m)) = zsum m (vs.map (·.1)) ∧
        LvlK.cst n (combB σ Lg m) ∈ P.A ∧
        F P (LvlK.cst n (combB σ Lg m)) = zprd m (vs.map (·.2))
  | [], [], _, _, m => by
    simp only [combA, combB, List.zip_nil_left, List.foldr_nil, zsum, zprd, List.map_nil,
      List.zip_nil_right, map_zero, map_one]
    exact ⟨P.A.zero_mem, F_zero, P.A.one_mem, F_one⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | ent :: Lg, v :: vs, hlen, hv, [] => by
    simp only [combA, combB, List.zip_nil_right, List.foldr_nil, zsum, zprd, List.map_cons,
      map_zero, map_one]
    exact ⟨P.A.zero_mem, F_zero, P.A.one_mem, F_one⟩
  | ent :: Lg, v :: vs, hlen, hv, z :: m => by
    simp only [List.length_cons, add_left_inj] at hlen
    obtain ⟨ha, hb, hav, hbv, hb0⟩ := hv 0 (by simp)
    simp only [List.getElem_cons_zero, List.getD_cons_zero] at ha hb hav hbv hb0
    obtain ⟨g1, g2, g3, g4⟩ := comb_read P σ Lg vs hlen (fun i hi => by
      have := hv (i + 1) (by simp; omega)
      simpa using this) m
    have hca : combA σ (ent :: Lg) (z :: m) = (z : K) * ent.a σ + combA σ Lg m := by
      simp [combA, List.zip_cons_cons, List.foldr_cons]
    have hcb : combB σ (ent :: Lg) (z :: m) = ent.b σ ^ z * combB σ Lg m := by
      simp [combB, List.zip_cons_cons, List.foldr_cons, zpowB_eq]
    have hza : LvlK.cst n ((z : K) * ent.a σ) ∈ P.A := by
      rw [map_mul, map_intCast]; exact P.A.mul_mem (intCast_mem P.A z) ha
    have hbF : F P (LvlK.cst n (ent.b σ)) ≠ 0 := by rw [hbv]; exact hb0
    obtain ⟨hbz, hbzv⟩ := zpow_mem hb z (fun _ => hbF)
    rw [hca, hcb]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_add]; exact P.A.add_mem hza g1
    · rw [map_add, F_add hza g1, map_mul, map_intCast, F_mul (intCast_mem P.A z) ha, F_intCast, hav, g2]
      simp [zsum, List.zip_cons_cons, List.foldr_cons]
    · rw [map_mul, map_zpow₀]; exact P.A.mul_mem hbz g3
    · rw [map_mul, map_zpow₀, F_mul hbz g3, hbzv, hbv, g4]
      simp [zprd, List.zip_cons_cons, List.foldr_cons]

/-- `zcomb` over `vecOf` is the list sum, for lists of the tower's length. -/
theorem zcomb_vecOf {n : ℕ} (c : List ℤ) (th : List L) (hc : c.length = n) (hth : th.length = n) :
    zcomb (vecOf c n) (fun j : Fin n => th.getD j 0) = zsum c th := by
  subst hc
  induction c generalizing th with
  | nil => cases th with
    | nil => simp [zcomb, zsum]
    | cons _ _ => simp at hth
  | cons z c ih =>
    cases th with
    | nil => simp at hth
    | cons t th =>
      simp only [List.length_cons, add_left_inj] at hth
      have := ih th hth
      rw [zcomb] at this
      simp only [vecOf] at this
      rw [zcomb]
      simp only [List.length_cons, Fin.sum_univ_succ, vecOf, Fin.val_zero, List.getD_cons_zero,
        Fin.val_succ, List.getD_cons_succ]
      rw [this]
      simp [zsum, List.zip_cons_cons, List.foldr_cons]

end CombW

/-! ## One visit, set-shaped -/

section StepSet

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {C : CExp L} {evW : LW K → L} {X : L} {e₀ : ExprK K₀}
  {s : List L}

/-- **A set-shaped visit keeps the invariant**, given the new specialization (with the old one's
constants and generators' values) and the shadow's step (an entry added with its facts, or none). -/
theorem W_set {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b)
    {p : ℕ} {v : LvlK K b.s.n} (I' : SpecInvR (constsOf W.P) κ'' e₀ S C X (b.s.set p v))
    (hth : ∀ j : Fin b.s.n, F I'.P (b.s.T.theta j) = F W.P (b.s.T.theta j))
    (b' : BSt K₀ K) (hbs : b'.s = b.s.set p v)
    (hsh' : (shadow κ'' S C evW X e₀ s b'.epos b'.anns).th = (shadow κ'' S C evW X e₀ s b.epos b.anns).th ∧
      (shadow κ'' S C evW X e₀ s b'.epos b'.anns).rd = (shadow κ'' S C evW X e₀ s b.epos b.anns).rd)
    (hent : ((shadow κ'' S C evW X e₀ s b'.epos b'.anns).ent = (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ∧
        b'.L = b.L) ∨
      ∃ e vv, (shadow κ'' S C evW X e₀ s b'.epos b'.anns).ent = (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ++ [vv] ∧
        b'.L = b.L ++ [e] ∧ LvlK.cst b.s.n (e.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (e.b cf.σ) ∈ W.P.A ∧
        F W.P (LvlK.cst b.s.n (e.a cf.σ)) = vv.1 ∧ F W.P (LvlK.cst b.s.n (e.b cf.σ)) = vv.2 ∧
        vv.1 ∈ C.A ∧ C.E vv.1 = vv.2) :
    Nonempty (WInv cf κ'' S C evW X e₀ s b') := by
  obtain ⟨bs, anns, Lb, epos, isE, gp, ev, m0, base⟩ := b'
  simp only at hbs hsh' hent ⊢
  subst hbs
  -- constants carried over
  have hcar : ∀ c, LvlK.cst b.s.n c ∈ W.P.A →
      LvlK.cst b.s.n c ∈ I'.P.A ∧ F I'.P (LvlK.cst b.s.n c) = F W.P (LvlK.cst b.s.n c) := by
    intro c hc
    obtain ⟨h1, h2⟩ := I'.hc c hc
    exact ⟨h1, h2.trans (constsOf_F W.P hc).2⟩
  refine ⟨⟨I'.P, I'.hx, fun c₀ => ?_, fun i => ?_, I'.hval, fun j => ?_, ?_, W.hsh, W.hshl, ?_⟩⟩
  all_goals try dsimp only
  · obtain ⟨h1, h2⟩ := W.hconst c₀
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2⟩ := W.hsym i
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hθ j
    obtain ⟨g1, g2, g3, g4⟩ := I'.hθ j
    have hθj : F I'.P (b.s.T.theta j) = F W.P (b.s.T.theta j) := hth j
    have e1 : C.E (F I'.P (b.s.T.theta j)) = F I'.P (b.s.T.rad j) := by
      have hz : F (constsOf W.P) ((b.s.set p v).shF j) = 0 := by
        rw [show (b.s.set p v).shF j = 0 from W.hsh j, F_zero]
      have g4' := g4
      rw [hz, C.E_zero, mul_one] at g4'
      exact g4'
    have hrad : F I'.P (b.s.T.rad j) = F W.P (b.s.T.rad j) := by
      rw [← e1, hθj, h6]
    refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
    · exact hθj.trans (h3.trans (by rw [hsh'.1]))
    · exact hrad.trans (h4.trans (by rw [hsh'.2]))
    · exact hθj ▸ h5
    · exact (congrArg C.E hθj).trans (h6.trans hrad.symm)
  · intro i hi
    rcases hent with ⟨he, hL⟩ | ⟨e, vv, he, hL, ha, hb, hav, hbv, hA, hE⟩
    · subst hL
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
      obtain ⟨g1, g2⟩ := hcar _ h1
      obtain ⟨g3, g4⟩ := hcar _ h2
      refine ⟨g1, g3, ?_, ?_, ?_, ?_⟩
      · exact g2.trans (h3.trans (by rw [he]))
      · exact g4.trans (h4.trans (by rw [he]))
      · exact g2 ▸ h5
      · exact (congrArg C.E g2).trans (h6.trans g4.symm)
    · subst hL
      rw [he]
      by_cases hib : i < b.L.length
      · have hlen := W.hlen.2.2
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hib
        obtain ⟨g1, g2⟩ := hcar _ h1
        obtain ⟨g3, g4⟩ := hcar _ h2
        simp only [List.getElem_append_left hib, List.getD_append _ _ _ _ (hlen ▸ hib)]
        refine ⟨g1, g3, ?_, ?_, ?_, ?_⟩
        · exact g2.trans h3
        · exact g4.trans h4
        · exact g2 ▸ h5
        · exact (congrArg C.E g2).trans (h6.trans g4.symm)
      · have hi' : i = b.L.length := by simp at hi; omega
        subst hi'
        have hlen := W.hlen.2.2
        obtain ⟨g1, g2⟩ := hcar _ ha
        obtain ⟨g3, g4⟩ := hcar _ hb
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
          List.getD_append_right _ _ _ _ (le_of_eq hlen), hlen, List.getD_cons_zero]
        refine ⟨g1, g3, ?_, ?_, ?_, ?_⟩
        · exact g2.trans hav
        · exact g4.trans hbv
        · exact (g2.trans hav) ▸ hA
        · exact (congrArg C.E (g2.trans hav)).trans (hE.trans (g4.trans hbv).symm)
  · refine ⟨?_, ?_, ?_⟩
    · rw [hsh'.1]; exact W.hlen.1
    · rw [hsh'.2]; exact W.hlen.2.1
    · rcases hent with ⟨he, hL⟩ | ⟨e, vv, he, hL, -⟩
      · rw [he, hL]; exact W.hlen.2.2
      · rw [he, hL, List.length_append, List.length_append, W.hlen.2.2]; rfl

/-- **A push-shaped visit keeps the invariant** (`genL`, `genE` with no shift): the old generators
keep their values, the new one reads `τ` (real), its radical `E(τ)`; the shadow adds both. -/
theorem W_push {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b)
    {st : StepK K b.s.n} {p : ℕ} {f : LvlK K (b.s.n + 1) → LvlK K (b.s.n + 1)}
    (I' : SpecInvR (constsOf W.P) κ'' e₀ S C X (b.s.push st p 0 f))
    (hth : ∀ j : Fin b.s.n, F I'.P ((b.s.T.snoc st).theta (Fin.castSucc j)) = F W.P (b.s.T.theta j))
    {τ : L} (hτ : F I'.P ((b.s.T.snoc st).theta (Fin.last b.s.n)) = τ) (hτA : τ ∈ C.A)
    (b' : BSt K₀ K) (hbs : b'.s = b.s.push st p 0 f)
    (hsh' : (shadow κ'' S C evW X e₀ s b'.epos b'.anns).th = (shadow κ'' S C evW X e₀ s b.epos b.anns).th ++ [τ] ∧
      (shadow κ'' S C evW X e₀ s b'.epos b'.anns).rd = (shadow κ'' S C evW X e₀ s b.epos b.anns).rd ++ [C.E τ] ∧
      (shadow κ'' S C evW X e₀ s b'.epos b'.anns).ent = (shadow κ'' S C evW X e₀ s b.epos b.anns).ent)
    (hL : b'.L = b.L) : Nonempty (WInv cf κ'' S C evW X e₀ s b') := by
  obtain ⟨bs, anns, Lb, epos, isE, gp, ev, m0, base⟩ := b'
  simp only at hbs hsh' hL ⊢
  subst hbs hL
  have hcar : ∀ c, LvlK.cst b.s.n c ∈ W.P.A →
      LvlK.cst (b.s.n + 1) c ∈ I'.P.A ∧ F I'.P (LvlK.cst (b.s.n + 1) c) = F W.P (LvlK.cst b.s.n c) := by
    intro c hc
    obtain ⟨h1, h2⟩ := I'.hc c hc
    exact ⟨h1, h2.trans (constsOf_F W.P hc).2⟩
  have hthl := W.hlen.1
  have hrdl := W.hlen.2.1
  have hshF : ∀ j : Fin (b.s.n + 1), (b.s.push st p 0 f).shF j = 0 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact StC.shF_push_last b.s W.hshl st p 0 f
    · rw [StC.shF_push_castSucc b.s W.hshl st p 0 f i]; exact W.hsh i
  have hE1 : ∀ j : Fin (b.s.n + 1), C.E (F I'.P ((b.s.T.snoc st).theta j)) =
      F I'.P ((b.s.T.snoc st).rad j) := by
    intro j
    have g4 := (I'.hθ j).2.2.2
    have hz : F (constsOf W.P) ((b.s.push st p 0 f).shF j) = 0 := by rw [hshF j, F_zero]
    rw [hz, C.E_zero, mul_one] at g4
    exact g4
  refine ⟨⟨I'.P, I'.hx, fun c₀ => ?_, fun i => ?_, I'.hval, fun j => ?_, ?_, hshF, ?_, ?_⟩⟩
  all_goals try dsimp only
  · obtain ⟨h1, h2⟩ := W.hconst c₀
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2⟩ := W.hsym i
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨g1, g2, -, -⟩ := I'.hθ j
    have e1 := hE1 j
    revert g1 g2 e1
    refine Fin.lastCases ?_ (fun i => ?_) j
    · intro g1 g2 e1
      have hrad : F I'.P ((b.s.T.snoc st).rad (Fin.last b.s.n)) = C.E τ := by
        rw [← e1, hτ]
      refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
      · exact hτ.trans (by rw [hsh'.1, Fin.val_last, List.getD_append_right _ _ _ _ (le_of_eq hthl),
          hthl, Nat.sub_self]; rfl)
      · exact hrad.trans (by rw [hsh'.2.1, Fin.val_last, List.getD_append_right _ _ _ _
          (le_of_eq hrdl), hrdl, Nat.sub_self]; rfl)
      · exact hτ ▸ hτA
      · exact (congrArg C.E hτ).trans hrad.symm
    · intro g1 g2 e1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hθ i
      have hθi := hth i
      have hrad : F I'.P ((b.s.T.snoc st).rad (Fin.castSucc i)) = F W.P (b.s.T.rad i) := by
        rw [← e1, hθi, h6]
      refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
      · exact hθi.trans (h3.trans (by rw [hsh'.1, Fin.val_castSucc,
          List.getD_append _ _ _ _ (by rw [hthl]; exact i.isLt)]))
      · exact hrad.trans (h4.trans (by rw [hsh'.2.1, Fin.val_castSucc,
          List.getD_append _ _ _ _ (by rw [hrdl]; exact i.isLt)]))
      · exact hθi ▸ h5
      · exact (congrArg C.E hθi).trans (h6.trans hrad.symm)
  · intro i hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
    obtain ⟨g1, g2⟩ := hcar _ h1
    obtain ⟨g3, g4⟩ := hcar _ h2
    refine ⟨g1, g3, ?_, ?_, ?_, ?_⟩
    · exact g2.trans (h3.trans (by rw [hsh'.2.2]))
    · exact g4.trans (h4.trans (by rw [hsh'.2.2]))
    · exact g2 ▸ h5
    · exact (congrArg C.E g2).trans (h6.trans g4.symm)
  · show (b.s.sh ++ [0]).length = b.s.n + 1
    rw [List.length_append, W.hshl]; rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [hsh'.1, List.length_append, hthl]; rfl
    · rw [hsh'.2.1, List.length_append, hrdl]; rfl
    · rw [hsh'.2.2]; exact W.hlen.2.2

end StepSet

/-! ## One visit through `apply` -/

section Dispatch

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {C : CExp L} {evW : LW K → L} {X : L} {e₀ : ExprK K₀}
  {s : List L}

theorem apply_epos {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {Lg : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)} (h : b.apply cf sub sub0 p a Lg a0 gen ev epos base = .go b') :
    b'.epos = epos := by
  unfold BSt.apply at h
  cases hv : visitC cf.σ Lg sub b.s p a with
  | error m => rw [hv] at h; cases h
  | ok s' => rw [hv] at h; cases h; rfl

/-- The shift combination is `0` when every shift is. -/
theorem shK_zero {st : StC K} (hsh : ∀ j : Fin st.n, st.shF j = 0) (hshl : st.sh.length = st.n)
    (k : List ℤ) (hk : k.length = st.n) : st.shK k = 0 := by
  rw [st.shK_eq k hk hshl, zcomb]
  exact Finset.sum_eq_zero fun j _ => by rw [hsh j, mul_zero]

/-- The ledger's facts as the visit lemma reads them (through the level specialization's
constants), from the real identities. -/
theorem led_visit {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b)
    {Lg : List (LedgerE K)}
    (hLg : ∀ ent ∈ Lg, LvlK.cst b.s.n (ent.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (ent.b cf.σ) ∈ W.P.A ∧
      F W.P (LvlK.cst b.s.n (ent.a cf.σ)) ∈ C.A ∧
      C.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ))) :
    ∀ ent ∈ Lg, ent.a cf.σ ∈ (constsOf W.P).A ∧ ent.b cf.σ ∈ (constsOf W.P).A ∧
      F (constsOf W.P) (ent.a cf.σ) ∈ C.A ∧
      FlagIdC C ent (F (constsOf W.P) (ent.a cf.σ)) (F (constsOf W.P) (ent.b cf.σ)) := by
  intro ent hent
  obtain ⟨h1, h2, h3, h4⟩ := hLg ent hent
  rw [(constsOf_F W.P h1).2, (constsOf_F W.P h2).2]
  have hA := h3
  refine ⟨h1, h2, hA, ?_⟩
  have hE : C.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ)) := h4
  cases ent with
  | logK i c bb ab =>
    cases ab with
    | false => exact hE
    | true =>
      show C.E (2 * _) = _ ^ 2
      rw [two_mul, C.E_add _ hA _ hA, hE, sq]
  | expK => exact hE


/-- `Σ mₗaₗ` lies in an additive subgroup `A` when every entry's `a` does (`S.A`: real; `C.A`). -/
theorem combA_real {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} {A : AddSubgroup L} (σ : List K) :
    ∀ (Lg : List (LedgerE K)), (∀ ent ∈ Lg, ent.a σ ∈ P0.A ∧ F P0 (ent.a σ) ∈ A) →
      ∀ m : List ℤ, combA σ Lg m ∈ P0.A ∧ F P0 (combA σ Lg m) ∈ A
  | [], _, m => by simp only [combA, List.zip_nil_left, List.foldr_nil]; exact ⟨P0.A.zero_mem, by rw [F_zero]; exact A.zero_mem⟩
  | _ :: _, _, [] => by simp only [combA, List.zip_nil_right, List.foldr_nil]; exact ⟨P0.A.zero_mem, by rw [F_zero]; exact A.zero_mem⟩
  | ent :: Lg, h, z :: m => by
    obtain ⟨g1, g2⟩ := combA_real σ Lg (fun e he => h e (List.mem_cons_of_mem _ he)) m
    obtain ⟨h1, h2⟩ := h ent List.mem_cons_self
    have hc : combA σ (ent :: Lg) (z :: m) = (z : K) * ent.a σ + combA σ Lg m := by
      simp [combA, List.zip_cons_cons, List.foldr_cons]
    have hza : (z : K) * ent.a σ ∈ P0.A := P0.A.mul_mem (intCast_mem P0.A z) h1
    rw [hc]
    refine ⟨P0.A.add_mem hza g1, ?_⟩
    rw [F_add hza g1, F_mul (intCast_mem P0.A z) h1, F_intCast]
    exact A.add_mem (by rw [← zsmul_eq_mul]; exact A.zsmul_mem h2 z) g2

/-- A set-shaped annotation that creates nothing leaves the shadow unchanged. -/
theorem shStep_keep (s : List L) (epos : List ℕ) (acc : Sh L) (p : ℕ) (a : AnnC K)
    (ha : ∀ h, a ≠ .genL h) (hb : ∀ d c q m, a ≠ .genE d c q m) (hw : ∀ u h, a ≠ .genW u h)
    (hnc : ¬ (epos.getD acc.ent.length (p + 1) = p)) :
    shStep κ'' S C evW X e₀ s epos acc (p, a) = acc := by
  unfold shStep
  cases a with
  | genL h => exact absurd rfl (ha h)
  | genE d c q m => exact absurd rfl (hb d c q m)
  | rwE k m => dsimp only; rw [if_neg hnc]
  | rwL N k m => dsimp only; rw [if_neg hnc]
  | genW u h => exact absurd rfl (hw u h)
  | _ => rfl

theorem chAct_exp (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {p : ℕ} {c : ExprK K} (hn : (e₀.mapC cf.ι).subterms[p]? = some (.exp c)) : chAct κ'' S X e₀ p ∈ S.A := by
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  simp only [chAct, getD_of_getElem?K hn₀]
  exact hdef _ (List.mem_of_getElem? hn₀)

theorem chAct_log (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {p : ℕ} {c : ExprK K} (hn : (e₀.mapC cf.ι).subterms[p]? = some (.log c)) : chAct κ'' S X e₀ p ∈ S.P := by
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  simp only [chAct, getD_of_getElem?K hn₀]
  exact hdef _ (List.mem_of_getElem? hn₀)

/-- A visit keeps `AnnR` (its annotation is checked against its node). -/
theorem apply_AnnR (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {Lg : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (hap : b.apply cf (e₀.mapC cf.ι).subterms sub0 p a Lg a0 gen ev epos base = .go b')
    (hR : AnnR κ'' S X e₀ b.anns) : AnnR κ'' S X e₀ b'.anns := by
  obtain ⟨hv, hanns, -⟩ := apply_fields hap
  rw [hanns]
  intro pa hpa
  rcases List.mem_append.mp hpa with hpa | hpa
  · exact hR pa hpa
  rw [List.mem_singleton.mp hpa]
  by_cases hw : ∃ u h, a = .genW u h
  · obtain ⟨u, h, rfl⟩ := hw
    exact ⟨(fun _ _ _ _ e => by simp at e), (fun _ _ e => by simp at e), (fun _ e => by simp at e),
      (fun _ _ _ e => by simp at e)⟩
  have hV := (visitC_ok (fun u h e => hw ⟨u, h, e⟩) hv).2
  generalize b'.s = s' at hV
  have n4 : ∀ {P₁ P₂ P₃ P₄ : Prop}, P₁ → P₂ → P₃ → P₄ → P₁ ∧ P₂ ∧ P₃ ∧ P₄ := fun a b c d => ⟨a, b, c, d⟩
  cases hV with
  | genE _ _ _ _ _ _ hn =>
    exact n4 (fun _ _ _ _ _ => chAct_exp hι hdef hn) (fun _ _ e => by simp at e) (fun _ e => by simp at e)
      (fun _ _ _ e => by simp at e)
  | rwE _ _ _ _ _ hn =>
    exact n4 (fun _ _ _ _ e => by simp at e) (fun _ _ _ => chAct_exp hι hdef hn) (fun _ e => by simp at e)
      (fun _ _ _ e => by simp at e)
  | genL _ _ _ _ hn =>
    exact n4 (fun _ _ _ _ e => by simp at e) (fun _ _ e => by simp at e) (fun _ _ => chAct_log hι hdef hn)
      (fun _ _ _ e => by simp at e)
  | rwL _ _ _ _ _ hn =>
    exact n4 (fun _ _ _ _ e => by simp at e) (fun _ _ e => by simp at e) (fun _ e => by simp at e)
      (fun _ _ _ _ => chAct_log hι hdef hn)
  | _ =>
    exact n4 (fun _ _ _ _ e => by simp at e) (fun _ _ e => by simp at e) (fun _ e => by simp at e)
      (fun _ _ _ e => by simp at e)

/-- **One visit before the first witness generator keeps the walk's invariant.** `new` says whether
the visit creates a ledger entry (its position is appended to `epos`); the new entry's constants are
supplied with the shadow's values. -/
theorem apply_W (hι : Function.Injective cf.ι) (hcomp : Compat S C)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b b' : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {p : ℕ} {a : AnnC K} {Lg : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {base : List (Piece K × Bool)} (new : Bool)
    (hap : b.apply cf (e₀.mapC cf.ι).subterms e₀.subterms p a Lg a0 gen ev
      (if new then b.epos ++ [p] else b.epos) base = .go b')
    (ha : ∀ u h, a ≠ .genW u h) (hgL : ∀ h, a = .genL h → h = 0)
    (hpos : ∀ pa ∈ b.anns, pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h) (hepos : b.epos.length = b.L.length)
    (hLg : (new = false ∧ Lg = b.L) ∨ (new = true ∧ ∃ e vv, Lg = b.L ++ [e] ∧
      (shStep κ'' S C evW X e₀ s (b.epos ++ [p]) (shadow κ'' S C evW X e₀ s b.epos b.anns) (p, a)).ent =
        (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ++ [vv] ∧
      (shStep κ'' S C evW X e₀ s (b.epos ++ [p]) (shadow κ'' S C evW X e₀ s b.epos b.anns) (p, a)).th =
        (shadow κ'' S C evW X e₀ s b.epos b.anns).th ∧
      (shStep κ'' S C evW X e₀ s (b.epos ++ [p]) (shadow κ'' S C evW X e₀ s b.epos b.anns) (p, a)).rd =
        (shadow κ'' S C evW X e₀ s b.epos b.anns).rd ∧
      LvlK.cst b.s.n (e.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (e.b cf.σ) ∈ W.P.A ∧
      F W.P (LvlK.cst b.s.n (e.a cf.σ)) = vv.1 ∧ F W.P (LvlK.cst b.s.n (e.b cf.σ)) = vv.2 ∧
      vv.1 ∈ C.A ∧ C.E vv.1 = vv.2))
    (hRL : ∀ N k m b₀, a = .rwL N k m → e₀.subterms[p]? = some (.log b₀) →
      ((∀ j, F W.P (b.s.T.theta j) ∈ S.A) ∧ ∀ ent ∈ Lg, F (constsOf W.P) (ent.a cf.σ) ∈ S.A) ∨
        (zcomb (vecOf k b.s.n) fun j => F W.P (b.s.T.theta j)) +
        F (constsOf W.P) (combA cf.σ Lg m) = (N : L) * S.Lg (b₀.eval κ'' S X)) :
    Nonempty (WInv cf κ'' S C evW X e₀ s b') ∧ b'.epos.length = b'.L.length := by
  obtain ⟨hv, hanns, hLb'⟩ := apply_fields hap
  have hep := apply_epos hap
  have hcnt : (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length = b.L.length := W.hlen.2.2
  -- the ledger the visit reads, with its facts
  have hLfacts : ∀ ent ∈ Lg, LvlK.cst b.s.n (ent.a cf.σ) ∈ W.P.A ∧
      LvlK.cst b.s.n (ent.b cf.σ) ∈ W.P.A ∧ F W.P (LvlK.cst b.s.n (ent.a cf.σ)) ∈ C.A ∧
      C.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ)) := by
    have hold : ∀ ent ∈ b.L, LvlK.cst b.s.n (ent.a cf.σ) ∈ W.P.A ∧
        LvlK.cst b.s.n (ent.b cf.σ) ∈ W.P.A ∧ F W.P (LvlK.cst b.s.n (ent.a cf.σ)) ∈ C.A ∧
        C.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ)) := by
      intro ent hent
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
      obtain ⟨h1, h2, -, -, h5, h6⟩ := W.hled i hi
      exact ⟨h1, h2, h5, h6⟩
    rcases hLg with ⟨-, rfl⟩ | ⟨-, e, vv, rfl, -, -, -, h1, h2, h3, h4, h5, h6⟩
    · exact hold
    · intro ent hent
      rcases List.mem_append.mp hent with hent | hent
      · exact hold ent hent
      · rw [List.mem_singleton.mp hent]
        exact ⟨h1, h2, by rw [h3]; exact h5, by rw [h3, h4]; exact h6⟩
  obtain ⟨I, hIP⟩ := W.toR
  have hP0 : ∀ c₀, cf.ι c₀ ∈ (constsOf W.P).A ∧ F (constsOf W.P) (cf.ι c₀) = κ'' c₀ := fun c₀ => by
    obtain ⟨h1, h2⟩ := W.hconst c₀
    exact ⟨h1, (constsOf_F W.P h1).2.trans h2⟩
  have hshA : ∀ j, b.s.shF j ∈ (constsOf W.P).A ∧ F (constsOf W.P) (b.s.shF j) ∈ C.A := fun j => by
    rw [W.hsh j]; exact ⟨(constsOf W.P).A.zero_mem, by rw [F_zero]; exact C.A.zero_mem⟩
  have hnew : ∀ h', a = .genL h' → h' ∈ (constsOf W.P).A ∧ F (constsOf W.P) h' ∈ C.A := by
    intro h' ha'
    rw [hgL h' ha']; exact ⟨(constsOf W.P).A.zero_mem, by rw [F_zero]; exact C.A.zero_mem⟩
  have hthA : ∀ j, F W.P (b.s.T.theta j) ∈ C.A := fun j => (W.hθ j).2.2.2.2.1
  have hzθ : ∀ k : List ℤ, (zcomb (vecOf k b.s.n) fun j => F W.P (b.s.T.theta j)) ∈ C.A := fun k =>
    C.A.sum_mem fun j _ => by rw [← zsmul_eq_mul]; exact C.A.zsmul_mem (hthA j) _
  have hzsh : ∀ k : List ℤ, F (constsOf W.P) (zcomb (vecOf k b.s.n) b.s.shF) = 0 := fun k => by
    have : zcomb (vecOf k b.s.n) b.s.shF = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [W.hsh j, mul_zero]
    rw [this, F_zero]
  have hLreal : ∀ ent ∈ Lg, ent.a cf.σ ∈ (constsOf W.P).A ∧ F (constsOf W.P) (ent.a cf.σ) ∈ C.A :=
    fun ent hent => ⟨(hLfacts ent hent).1, by
      rw [(constsOf_F W.P (hLfacts ent hent).1).2]; exact (hLfacts ent hent).2.2.1⟩
  have hrwL : ∀ N k m b₀, a = .rwL N k m → e₀.subterms[p]? = some (.log b₀) →
      rwLComb (P0 := constsOf W.P) I.P cf.σ Lg k m ∈ S.A ∨
        rwLComb (P0 := constsOf W.P) I.P cf.σ Lg k m = (N : L) * S.Lg (b₀.eval κ'' S X) := by
    intro N k m b₀ h1 h2
    unfold rwLComb
    rw [hIP, hzsh k, sub_zero]
    rcases hRL N k m b₀ h1 h2 with ⟨hθS, hLS⟩ | hex
    · exact .inl (S.A.add_mem (S.A.sum_mem fun j _ => by
        rw [← zsmul_eq_mul]; exact S.A.zsmul_mem (hθS j) _)
        (combA_real cf.σ Lg (fun ent h => ⟨(hLreal ent h).1, hLS ent h⟩) m).2)
    · exact .inr hex
  generalize hs' : b'.s = s' at hv
  have hV := (visitC_ok ha hv).2
  obtain ⟨I', ⟨hnle, hth⟩, hnθ⟩ := SpecInvR.visit hι hcomp hdef hP0 (led_visit W hLfacts) hV
    W.hshl hshA hnew I hrwL
  rw [hIP] at hth hnθ
  have hshb' : shadow κ'' S C evW X e₀ s b'.epos b'.anns =
      shStep κ'' S C evW X e₀ s (if new then b.epos ++ [p] else b.epos)
        (shadow κ'' S C evW X e₀ s b.epos b.anns) (p, a) := by
    rw [hep, hanns]; exact shadow_step κ'' S C evW X e₀ s b.epos b.anns p a hpos new
  -- the epos invariant
  have hepos' : b'.epos.length = b'.L.length := by
    rw [hep, hLb']
    rcases hLg with ⟨rfl, rfl⟩ | ⟨rfl, e, vv, rfl, -⟩
    · exact hepos
    · simp [hepos]
  refine ⟨?_, hepos'⟩
  -- a set-shaped visit: the shadow's generators unchanged; its entries unchanged or one more
  have hkeep : (∀ h, a ≠ .genL h) → (∀ d c q m, a ≠ .genE d c q m) →
      ((shadow κ'' S C evW X e₀ s b'.epos b'.anns).th = (shadow κ'' S C evW X e₀ s b.epos b.anns).th ∧
        (shadow κ'' S C evW X e₀ s b'.epos b'.anns).rd = (shadow κ'' S C evW X e₀ s b.epos b.anns).rd) ∧
      (((shadow κ'' S C evW X e₀ s b'.epos b'.anns).ent = (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ∧
          b'.L = b.L) ∨
        ∃ e vv, (shadow κ'' S C evW X e₀ s b'.epos b'.anns).ent =
            (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ++ [vv] ∧
          b'.L = b.L ++ [e] ∧ LvlK.cst b.s.n (e.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (e.b cf.σ) ∈ W.P.A ∧
          F W.P (LvlK.cst b.s.n (e.a cf.σ)) = vv.1 ∧ F W.P (LvlK.cst b.s.n (e.b cf.σ)) = vv.2 ∧
          vv.1 ∈ C.A ∧ C.E vv.1 = vv.2) := by
    intro hnL hnE
    rw [hshb', hLb']
    rcases hLg with ⟨rfl, rfl⟩ | ⟨rfl, e, vv, rfl, h1, h2, h3, h4⟩
    · have hnc : ¬ (b.epos.getD (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length (p + 1) = p) := by
        rw [hcnt, ← hepos]
        exact fun h' => by simpa using (created_iff b.epos b.epos.length p rfl false).mp h'
      simp only [if_false, Bool.false_eq_true]
      rw [shStep_keep s b.epos _ p a hnL hnE ha hnc]
      simp
    · simp only [ite_true]
      exact ⟨⟨h2, h3⟩, .inr ⟨e, vv, h1, rfl, h4⟩⟩
  -- a push-shaped visit creates no entry
  have hnonew : (∀ h, a = .genL h → new = false) ∧ (∀ d c q m, a = .genE d c q m → new = false) := by
    constructor
    all_goals
      intros
      subst a
      rcases hLg with ⟨h, -⟩ | ⟨-, e, vv, -, h1, -⟩
      · exact h
      · exfalso
        have hl := congrArg List.length h1
        simp [shStep] at hl
  cases hV
  case genL b₁ vb hv0 hh hn hb =>
    have hnf := hnonew.1 hh rfl
    subst hnf
    have hh0 := hgL hh rfl
    subst hh0
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    have hP : b₀.eval κ'' S X ∈ S.P := hdef _ (List.mem_of_getElem? hn₀)
    have hτ := hnθ (Nat.lt_succ_self _)
    simp only [thNew, getD_of_getElem?K hn₀, F_zero, add_zero] at hτ
    have hch : chAct κ'' S X e₀ p = b₀.eval κ'' S X := by
      simp only [chAct, getD_of_getElem?K hn₀]
    rcases hLg with ⟨-, hLL⟩ | ⟨h, -⟩
    · refine W_push W I' (fun j => hth j) hτ (hcomp.hA _ (S.Lg_mem _ hP)) b' hs' ?_
        (hLb'.trans hLL)
      rw [hshb']
      simp [shStep, hch, hcomp.hE _ (S.Lg_mem _ hP), S.E_Lg _ hP]
    · cases h
  case genE b₁ vb d c q m hn hb hd hlen hq =>
    have hnf := hnonew.2 d c q m rfl
    subst hnf
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    have hAS : b₀.eval κ'' S X ∈ C.A := hcomp.hA _ (hdef _ (List.mem_of_getElem? hn₀))
    rcases hLg with ⟨-, hLL⟩ | ⟨h, -⟩
    swap; · cases h
    subst hLL
    have hτ := hnθ (Nat.lt_succ_self _)
    simp only [thNew, getD_of_getElem?K hn₀] at hτ
    have hch : chAct κ'' S X e₀ p = b₀.eval κ'' S X := by
      simp only [chAct, getD_of_getElem?K hn₀]
    -- `q` is the ledger combination (no shifts), read as the shadow's sum
    have hqc : q = combA cf.σ b.L m := by
      have := shK_zero W.hsh W.hshl c hlen.1
      rw [← hq, this, sub_zero]
    have hcr := comb_read W.P cf.σ b.L (shadow κ'' S C evW X e₀ s b.epos b.anns).ent hcnt
      (fun i hi => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
        refine ⟨h1, h2, h3, h4, ?_⟩
        rw [← h4, ← h6]; exact C.E_ne _ h5) m
    have hqv : F (constsOf W.P) q = zsum m ((shadow κ'' S C evW X e₀ s b.epos b.anns).ent.map (·.1)) := by
      rw [hqc, (constsOf_F W.P hcr.1).2, hcr.2.1]
    have hzc : (zcomb (vecOf c b.s.n) fun j => F W.P (b.s.T.theta j)) =
        zsum c (shadow κ'' S C evW X e₀ s b.epos b.anns).th := by
      rw [← zcomb_vecOf c _ hlen.1 W.hlen.1]
      congr 1; funext j; exact (W.hθ j).2.2.1
    have hqA : F (constsOf W.P) q ∈ C.A := by
      rw [hqc]; exact (combA_real cf.σ b.L (fun ent hent => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
        obtain ⟨h1, -, -, -, h5, -⟩ := W.hled i hi
        exact ⟨h1, by rw [(constsOf_F W.P h1).2]; exact h5⟩) m).2
    have hτA : (b₀.eval κ'' S X - F (constsOf W.P) q +
        zcomb (vecOf c b.s.n) fun j => F W.P (b.s.T.theta j)) / (d : L) ∈ C.A :=
      C.div_mem _ (C.A.add_mem (C.A.sub_mem hAS hqA) (hzθ c)) d
    refine W_push W I' (fun j => hth j) hτ hτA b' hs' ?_ hLb'
    rw [hshb']
    simp only [Bool.false_eq_true, ite_false, shStep, hch]
    rw [hqv, hzc]
    simp
  all_goals
    exact W_set W I' (fun j => hth j) b' hs'
      (hkeep (by intro h hh; cases hh) (by intro d c q m hh; cases hh)).1
      (hkeep (by intro h hh; cases hh) (by intro d c q m hh; cases hh)).2

end Dispatch

/-! ## The builder's steps before the first witness generator -/

section BStepW

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {C : CExp L} {evW : LW K → L} {X : L} {e₀ : ExprK K₀}
  {s : List L}

/-- The invariant only reads a state's checker state, annotations, ledger and creation positions. -/
def WInv.congr {b b₂ : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) (hs : b₂.s = b.s) (ha : b₂.anns = b.anns)
    (hL : b₂.L = b.L) (he : b₂.epos = b.epos) : WInv cf κ'' S C evW X e₀ s b₂ := by
  obtain ⟨s₂, a₂, L₂, e₂, i₂, g₂, v₂, m₂, B₂⟩ := b₂
  simp only at hs ha hL he
  subst hs ha hL he
  exact ⟨W.P, W.hx, W.hconst, W.hsym, W.hval, W.hθ, W.hled, W.hsh, W.hshl, W.hlen⟩

/-- A child's value is the actual value of the input's child. -/
theorem WInv.child (hι : Function.Injective cf.ι) {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b)
    {p : ℕ} {node₀ b₀ : ExprK K₀} (hn₀ : e₀.subterms[p]? = some node₀) (hc : b₀ ∈ node₀.children)
    {vb : LvlK K b.s.n} (hb : b.s.get (posOf (e₀.mapC cf.ι).subterms (b₀.mapC cf.ι)) = some vb) :
    vb ∈ W.P.A ∧ F W.P vb = b₀.eval κ'' S X := by
  obtain ⟨h, hv⟩ := W.hval _ (StC.mem_val_of_get hb)
  refine ⟨h, ?_⟩
  rw [hv, subterms_mapC hι, posOf_map hι, getD_of_getElem?K (getElem?_posOf
    (ExprK.child_mem_subterms (List.mem_of_getElem? hn₀) hc))]

theorem div_mem_S (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A) {a : L} (ha : a ∈ S.A)
    (d : ℕ) : a / (d : L) ∈ S.A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, div_zero]; exact S.A.zero_mem
  · exact hdiv a ha d hd

/-- **2b-i's exponential**: `S`'s exponential on `S.A` as a `CExp` (the walk before the first witness
generator; 2b-ii-b's after-witness walk uses `cexpAn r` instead), given `S.A`'s division by naturals. -/
def expC (S : ExpLog L) (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A) : CExp L where
  A := S.A
  E := S.E
  E_add := S.E_add
  E_ne := fun a ha => S.P_ne_zero _ (S.E_mem a ha)
  deriv_E := S.deriv_E
  div_mem := fun a ha d => div_mem_S hdiv ha d

theorem compat_expC (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A) : Compat S (expC S hdiv) :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

/-- **The new entry's value** (rule-free): if the step adds a ledger entry, the shadow (with the
symbols padded below it) has it, and its symbol's value is `E` or `Lg` of a constant's specialized
value. -/
def NewVal {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) (b' : BSt K₀ K) : Prop :=
  ∀ hi : b.L.length < b'.L.length,
    b.L.length < (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.length ∧
    ∃ c : K, LvlK.cst b.s.n c ∈ W.P.A ∧
      ((F W.P (LvlK.cst b.s.n c) ∈ C.A ∧ symVal C (b'.L[b.L.length]'hi)
          ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0)) =
            C.E (F W.P (LvlK.cst b.s.n c))) ∨
       (symVal C (b'.L[b.L.length]'hi)
          ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0)) ∈ C.A ∧
        C.E (symVal C (b'.L[b.L.length]'hi)
          ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0))) =
            F W.P (LvlK.cst b.s.n c)))

/-- **A new exp entry** (`newE`): its constant `(q + Σkh)/d` reads `(b̂ − Σkθ̂)/d`, the shadow's value,
and its symbol `E` of it (by the symbol values' rule). -/
theorem newE_W (hι : Function.Injective cf.ι) (hcomp : Compat S C)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b b' : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) (hep : b.epos.length = b.L.length)
    {p : ℕ} (hpos : ∀ pa ∈ b.anns, pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h) {c : ExprK K}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some (.exp c)) {v : LvlK K b.s.n}
    (hg : b.s.get (posOf (e₀.mapC cf.ι).subterms c) = some v) {k : List ℤ} (hk : k.length = b.s.n)
    {q : K} (hq : constOfK (v - combZ (vecOf k b.s.n) b.s.T.theta) = some q) (d : ℕ)
    {m : List ℤ} (hm : m.getD b.L.length 1 = (d : ℤ)) {a : K} (ha : a = (q + b.s.shK k) / (d : K))
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {base : List (Piece K × Bool)}
    (hap : b.apply cf (e₀.mapC cf.ι).subterms e₀.subterms p (.rwE k m)
      (b.L ++ [.expK b.L.length a]) a0 gen ev (b.epos ++ [p]) base = .go b')
 :
    NewVal W b' ∧ ((∀ hi : b.L.length < b'.L.length,
      b.L.length < (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.length →
      s.getD b.L.length 0 = symVal C (b'.L[b.L.length]'hi)
        ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0))) →
    Nonempty (WInv cf κ'' S C evW X e₀ s b') ∧ b'.epos.length = b'.L.length) := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  have hNV0 : (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent =
        (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ++
        [((chAct κ'' S X e₀ p - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th) / (d : L),
          (padTo s b.L.length).getD b.L.length 0)] ∧ b'.L = b.L ++ [.expK b.L.length a] := by
    have hcnt : (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length = b.L.length := W.hlen.2.2
    have hcr : (b.epos ++ [p]).getD b.L.length (p + 1) = p := (created_iff b.epos _ p hep true).mpr rfl
    have hb'L : b'.L = b.L ++ [.expK b.L.length a] := (apply_fields hap).2.2
    have hpad : shadow κ'' S C evW X e₀ (padTo s b.L.length) b.epos b.anns = shadow κ'' S C evW X e₀ s b.epos b.anns :=
      (fold_agree κ'' S C evW X e₀ s _ b.L.length (fun i hi => (padTo_getD s _ i hi).symm) b.epos b.anns
        ⟨[], [], []⟩ (le_of_eq W.hlen.2.2)).symm
    have hb'sh : (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent =
        (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ++
        [((chAct κ'' S X e₀ p - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th) / (d : L),
          (padTo s b.L.length).getD b.L.length 0)] := by
      rw [apply_epos hap, (apply_fields hap).2.1,
        show b.epos ++ [p] = if true then b.epos ++ [p] else b.epos from rfl,
        shadow_step κ'' S C evW X e₀ _ b.epos b.anns p _ hpos true, hpad]
      simp only [ite_true, shStep, hcnt, hcr, hm, Int.cast_natCast]
    exact ⟨hb'sh, hb'L⟩
  obtain ⟨hb'sh, hb'L⟩ := hNV0
  have hcnt0 : (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length = b.L.length := W.hlen.2.2
  have hsymV : ∀ hi : b.L.length < b'.L.length, symVal C (b'.L[b.L.length]'hi)
      ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0)) =
      C.E ((chAct κ'' S X e₀ p - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th) / (d : L)) := by
    intro hi
    rw [List.getElem_of_eq hb'L, List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, hb'sh,
      List.getD_append_right _ _ _ _ (le_of_eq hcnt0), hcnt0, List.getD_cons_zero, symVal]
  have hlen' : b.L.length < (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.length := by
    rw [hb'sh]; simp [hcnt0]
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i b₀
  subst he
  have hAS : b₀.eval κ'' S X ∈ C.A := hcomp.hA _ (hdef _ (List.mem_of_getElem? hn₀))
  have hch : chAct κ'' S X e₀ p = b₀.eval κ'' S X := by simp only [chAct, getD_of_getElem?K hn₀]
  obtain ⟨hv, hvv⟩ := W.child hι hn₀ (by simp [ExprK.children]) hg
  have hθ : ∀ j, b.s.T.theta j ∈ W.P.A := fun j => (W.hθ j).1
  obtain ⟨hz, hzv⟩ := combZ_memF W.P (vecOf k b.s.n) hθ
  have hzc : (zcomb (vecOf k b.s.n) fun j => F W.P (b.s.T.theta j)) =
      zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th := by
    rw [← zcomb_vecOf k _ hk W.hlen.1]
    congr 1; funext j; exact (W.hθ j).2.2.1
  have hqe : LvlK.cst b.s.n q = v - combZ (vecOf k b.s.n) b.s.T.theta := constOfK_spec hq
  have hq0 : LvlK.cst b.s.n q ∈ W.P.A := by rw [hqe]; exact W.P.A.sub_mem hv hz
  have hqF : F W.P (LvlK.cst b.s.n q) = chAct κ'' S X e₀ p - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th := by
    rw [hqe, F_sub hv hz, hvv, hzv, hzc, hch]
  have hsh0 : b.s.shK k = 0 := shK_zero W.hsh W.hshl k hk
  have hcnt : (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length = b.L.length := W.hlen.2.2
  -- the entry's constant
  have haF : LvlK.cst b.s.n a ∈ W.P.A ∧
      F W.P (LvlK.cst b.s.n a) = (chAct κ'' S X e₀ p - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th) / (d : L) := by
    rw [ha, hsh0, add_zero]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, div_zero, map_zero]
      exact ⟨W.P.A.zero_mem, F_zero⟩
    · have hdA : ((d : ℕ) : LvlK K b.s.n) ∈ W.P.A := by exact_mod_cast intCast_mem W.P.A (d : ℤ)
      have hdL : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
      obtain ⟨hdi, hdiF⟩ := inv_mem hdA (by rw [F_natCast]; exact hdL)
      rw [map_div₀, map_natCast, div_eq_mul_inv]
      refine ⟨W.P.A.mul_mem hq0 hdi, ?_⟩
      rw [F_mul hq0 hdi, hdiF, F_natCast, hqF, div_eq_mul_inv]
  have hvvA : (chAct κ'' S X e₀ p - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th) / (d : L) ∈ C.A := by
    refine C.div_mem _ ?_ d
    rw [hch, ← hzc]
    exact C.A.sub_mem hAS (C.A.sum_mem fun j _ => by
      rw [← zsmul_eq_mul]; exact C.A.zsmul_mem (W.hθ j).2.2.2.2.1 _)
  refine ⟨fun hi => ⟨hlen', a, haF.1, .inl ⟨by rw [haF.2]; exact hvvA, by rw [hsymV hi, haF.2]⟩⟩,
    fun hR' => ?_⟩
  have hR : s.getD b.L.length 0 = C.E ((chAct κ'' S X e₀ p -
      zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th) / (d : L)) := by
    have hi : b.L.length < b'.L.length := by rw [hb'L]; simp
    rw [hR' hi hlen', hsymV hi]
  refine apply_W hι hcomp hdef W true (by exact hap) (fun u h hh => by cases hh)
    (fun h hh => by cases hh) hpos hep (.inr ⟨rfl, .expK b.L.length a,
      ((chAct κ'' S X e₀ p - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th) / (d : L),
        s.getD b.L.length 0), rfl, ?_, ?_, ?_, ?_⟩) (fun _ _ _ _ h => by cases h)
  all_goals
    have hcr : (b.epos ++ [p]).getD b.L.length (p + 1) = p :=
      (created_iff b.epos _ p hep true).mpr rfl
  · simp only [shStep, hcnt, hcr, ite_true, hm, Int.cast_natCast]
  · simp only [shStep, hcnt, hcr, ite_true]
  · simp only [shStep, hcnt, hcr, ite_true]
  · obtain ⟨hs1, hs2⟩ := W.hsym b.L.length
    refine ⟨haF.1, hs1, haF.2, hs2, hvvA, ?_⟩
    exact hR.symm


theorem zprod_vecOf {L : Type u} [Field L] {n : ℕ} (k : List ℤ) (rd : List L) (hk : k.length = n)
    (hrd : rd.length = n) : zprod (vecOf k n) (fun j : Fin n => rd.getD j 0) = zprd k rd := by
  subst hk
  induction k generalizing rd with
  | nil => cases rd with
    | nil => simp [zprod, zprd]
    | cons _ _ => simp at hrd
  | cons z k ih =>
    cases rd with
    | nil => simp at hrd
    | cons t rd =>
      simp only [List.length_cons, add_left_inj] at hrd
      have := ih rd hrd
      rw [zprod] at this
      simp only [vecOf] at this
      rw [zprod]
      simp only [List.length_cons, Fin.prod_univ_succ, vecOf, Fin.val_zero, List.getD_cons_zero,
        Fin.val_succ, List.getD_cons_succ]
      rw [this]
      simp [zprd, List.zip_cons_cons, List.foldr_cons]

theorem E_zsum {L : Type u} [Field L] [Differential L] (C : CExp L) :
    ∀ (k : List ℤ) (v : List L), (∀ x ∈ v, x ∈ C.A) →
      zsum k v ∈ C.A ∧ C.E (zsum k v) = zprd k (v.map C.E)
  | [], v, _ => by simp only [zsum, zprd, List.zip_nil_left, List.foldr_nil]; exact ⟨C.A.zero_mem, C.E_zero⟩
  | _ :: _, [], _ => by simp only [zsum, zprd, List.zip_nil_right, List.map_nil, List.foldr_nil]; exact ⟨C.A.zero_mem, C.E_zero⟩
  | z :: k, x :: v, h => by
    obtain ⟨h1, h2⟩ := E_zsum C k v (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [zsum, zprd, List.zip_cons_cons, List.foldr_cons, List.map_cons] at h1 h2 ⊢
    have hzx : (z : L) * x ∈ C.A := by rw [← zsmul_eq_mul]; exact C.A.zsmul_mem hx z
    exact ⟨C.A.add_mem hzx h1, by rw [C.E_add _ hzx _ h1, C.E_zsmul hx, h2]⟩

theorem E_sub' {L : Type u} [Field L] [Differential L] (C : CExp L) {a b : L} (ha : a ∈ C.A)
    (hb : b ∈ C.A) : C.E (a - b) = C.E a / C.E b := by
  have h := C.E_add _ (C.A.sub_mem ha hb) _ hb
  rw [sub_add_cancel] at h
  rw [h, mul_div_cancel_right₀ _ (C.E_ne _ hb)]

/-- **A created log entry's value** (the shadow's `N·Lg(v̂) − Σkθ̂ − Σmâ`): in `C.A`, with `E` the
entry's `b̂ = v̂ᴺ/(Πρ̂ᵏ·Πb̂ᵐ)`. -/
theorem E_shat {L : Type u} [Field L] [Differential L] {S : ExpLog L} {C : CExp L} (hcomp : Compat S C)
    {v : L} (hv : v ∈ S.P) (N : ℕ) (k m : List ℤ) {th rd : List L} {ent : List (L × L)}
    (hth : ∀ x ∈ th, x ∈ C.A) (hrd : th.map C.E = rd) (hent : ∀ x ∈ ent, x.1 ∈ C.A)
    (hentE : (ent.map (·.1)).map C.E = ent.map (·.2)) :
    (N : L) * S.Lg v - zsum k th - zsum m (ent.map (·.1)) ∈ C.A ∧
      C.E ((N : L) * S.Lg v - zsum k th - zsum m (ent.map (·.1))) =
        v ^ N / (zprd k rd * zprd m (ent.map (·.2))) := by
  have hL : S.Lg v ∈ C.A := hcomp.hA _ (S.Lg_mem v hv)
  have hNL : (N : L) * S.Lg v ∈ C.A := by rw [← nsmul_eq_mul]; exact C.A.nsmul_mem hL N
  obtain ⟨hk1, hk2⟩ := E_zsum C k th hth
  obtain ⟨hm1, hm2⟩ := E_zsum C m (ent.map (·.1)) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hent y hy)
  refine ⟨C.A.sub_mem (C.A.sub_mem hNL hk1) hm1, ?_⟩
  rw [E_sub' C (C.A.sub_mem hNL hk1) hm1, E_sub' C hNL hk1, C.E_nsmul hL, hcomp.hE _ (S.Lg_mem v hv),
    S.E_Lg v hv, hk2, hm2, hrd, hentE, div_div]

theorem zprd_mem_P {L : Type u} [Field L] [Differential L] (S : ExpLog L) :
    ∀ (k : List ℤ) (v : List L), (∀ x ∈ v, x ∈ S.P) → zprd k v ∈ S.P
  | [], _, _ => by simp [zprd]; exact one_mem_P S
  | _ :: _, [], _ => by simp [zprd]; exact one_mem_P S
  | z :: k, x :: v, h => by
    simp only [zprd, List.zip_cons_cons, List.foldr_cons]
    exact mul_mem_P S (zpow_mem_P S (h x List.mem_cons_self) z)
      (zprd_mem_P S k v fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem combB_take (σ : List K) :
    ∀ (Lg : List (LedgerE K)) (m : List ℤ), combB σ Lg (m.take Lg.length) = combB σ Lg m
  | [], m => by simp [combB]
  | _ :: _, [] => by simp [combB]
  | e :: Lg, z :: m => by
    simp only [List.length_cons, List.take_succ_cons, combB, List.zip_cons_cons, List.foldr_cons]
    congr 1
    exact combB_take σ Lg m

theorem combA_take (σ : List K) :
    ∀ (Lg : List (LedgerE K)) (m : List ℤ), combA σ Lg (m.take Lg.length) = combA σ Lg m
  | [], m => by simp [combA]
  | _ :: _, [] => by simp [combA]
  | e :: Lg, z :: m => by
    simp only [List.length_cons, List.take_succ_cons, combA, List.zip_cons_cons, List.foldr_cons]
    congr 1
    exact combA_take σ Lg m

theorem combA_append_one (σ : List K) (Lg : List (LedgerE K)) (e : LedgerE K) (xs : List ℤ) (z : ℤ)
    (hx : xs.length = Lg.length) : combA σ (Lg ++ [e]) (xs ++ [z]) = combA σ Lg xs + (z : K) * e.a σ := by
  unfold combA
  rw [List.zip_append hx.symm, List.foldr_append]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldr_cons, List.foldr_nil, add_zero]
  generalize (z : K) * e.a σ = w
  induction Lg generalizing xs with
  | nil => cases xs with | nil => simp | cons _ _ => simp at hx
  | cons a Lg ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.zip_cons_cons, List.foldr_cons]
      rw [ih xs (by simpa using hx), add_assoc]

theorem zprd_ne_zero' {L : Type u} [Field L] : ∀ (k : List ℤ) (v : List L), (∀ x ∈ v, x ≠ 0) → zprd k v ≠ 0
  | [], _, _ => by simp [zprd]
  | _ :: _, [], _ => by simp [zprd]
  | z :: k, x :: v, h => by
    simp only [zprd, List.zip_cons_cons, List.foldr_cons]
    exact mul_ne_zero (zpow_ne_zero _ (h x List.mem_cons_self))
      (zprd_ne_zero' k v fun y hy => h y (List.mem_cons_of_mem _ hy))


/-- After a witness generator, a log rewrite always creates its own entry. -/
theorem logConstAnn_W {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {a : AnnC K}
    {L' : List (LedgerE K)} {isNew : Bool} (hw : hasW b = true)
    (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) : isNew = true := by
  unfold hasW at hw
  unfold logConstAnn at h
  dsimp only at h
  split at h
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.2.symm
    · cases h
  · exact absurd hw ‹_›

theorem set_last_eq {l : List ℤ} {n : ℕ} (hl : l.length = n + 1) (z : ℤ) :
    l.set n z = l.take n ++ [z] := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_set, hl] at h1
    rw [List.getElem_set]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
    · rw [if_neg (by omega), List.getElem_append_left (by simp [hl]; omega), List.getElem_take]
    · rw [if_pos rfl, List.getElem_append_right (by simp [hl])]
      simp [hl]

/-- **The log-constant step's two outcomes**: no new entry, or a new log entry `logK i 1 κ₀` read
with coefficient exactly `1`. -/
theorem logConstAnn_cases {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {a : AnnC K}
    {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    (isNew = false ∧ L' = b.L) ∨ (isNew = true ∧ ∃ N' k' m' κ0, a = .rwL N' k' m' ∧
      m'.length = b.L.length + 1 ∧ m'.getD b.L.length 0 = 1 ∧
      L' = b.L ++ [.logK b.L.length 1 κ0 false]) := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl⟩)
    | (cases h; done)
    | skip
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine .inr ⟨rfl, _, _, _, _, rfl, ?_, ?_, rfl⟩
  all_goals simp [unitV, List.getD_eq_getElem?_getD]

/-- **The log rewrite before the first witness generator**: no new entry, or a new log entry whose
constant `κ₀` reads the shadow's `b̂ᴺ / (Π ρ̂ᵏ · Π B̂ᵐ)` (positive) and whose symbol is `Lg` of it. -/
theorem logRw_W (hι : Function.Injective cf.ι) (hcomp : Compat S C) {b b' : BSt K₀ K}
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A) (hAR : AnnR κ'' S X e₀ b.anns)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X) (W : WInv cf κ'' S C evW X e₀ s b) (hep : b.epos.length = b.L.length)
    {p : ℕ} (hpos : ∀ pa ∈ b.anns, pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h) {c : ExprK K}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some (.log c))
    (h : bstep.logRw cf (e₀.mapC cf.ι).subterms e₀.subterms b p c = .go b')
 :
    NewVal W b' ∧ ((∀ hi : b.L.length < b'.L.length,
      b.L.length < (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.length →
      s.getD b.L.length 0 = symVal C (b'.L[b.L.length]'hi)
        ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0))) →
    Nonempty (WInv cf κ'' S C evW X e₀ s b') ∧ b'.epos.length = b'.L.length) := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  unfold bstep.logRw at h
  dsimp only at h
  split at h
  · cases h
  rename_i v hg
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
  rename_i κ hκ
  split at h
  · cases h
  rename_i a L' isNew hl
  obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL hl
  have ha : ∀ u hh, a ≠ .genW u hh := fun u hh h' => by rw [hrw] at h'; cases h'
  have hgL : ∀ hh, a = .genL hh → hh = 0 := fun hh h' => by rw [hrw] at h'; cases h'
  rcases logConstAnn_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, N, k, m, κ0, rfl, hml, hmi, rfl⟩
  · exact ⟨fun hi => absurd hi (by rw [(apply_fields h).2.2]; exact lt_irrefl _),
      fun _ => apply_W hι hcomp hdef W false h ha hgL hpos hep (.inl ⟨rfl, rfl⟩)
        (fun _ _ _ _ _ _ => by
          have hw : hasW b = false := by
            cases hw : hasW b
            · rfl
            · exact absurd (logConstAnn_W hw hl) (by simp)
          obtain ⟨hθS, hLS⟩ := W.real hdiv hAR hw
          refine .inl ⟨hθS, fun ent hent => ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
          rw [(constsOf_F W.P (W.hled i hi).1).2]
          exact hLS i hi)⟩
  -- a new log entry: read `κ₀` off the visit's own check
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i b₀
  subst he
  have hP : b₀.eval κ'' S X ∈ S.P := hdef _ (List.mem_of_getElem? hn₀)
  have hch : chAct κ'' S X e₀ p = b₀.eval κ'' S X := by simp only [chAct, getD_of_getElem?K hn₀]
  have hcnt : (shadow κ'' S C evW X e₀ s b.epos b.anns).ent.length = b.L.length := W.hlen.2.2
  obtain ⟨hvis, -, -⟩ := apply_fields h
  have hV := (visitC_ok ha hvis).2
  generalize hs' : b'.s = s' at hV
  cases hV
  rename_i bc vb hn' hb hv0 hN hlen hpow
  have hbe : bc = ExprK.mapC cf.ι b₀ := by
    rw [hn] at hn'
    simp only [Option.some.injEq, ExprK.log.injEq] at hn'
    exact hn'.symm
  subst hbe
  obtain ⟨hvb, hvbv⟩ := W.child hι hn₀ (by simp [ExprK.children]) hb
  have hρ : ∀ j, b.s.T.rad j ∈ W.P.A := fun j => (W.hθ j).2.1
  have hρ0 : ∀ j, F W.P (b.s.T.rad j) ≠ 0 := fun j => by
    rw [← (W.hθ j).2.2.2.2.2]; exact C.E_ne _ (W.hθ j).2.2.2.2.1
  obtain ⟨hR0, hR0v⟩ := radProd_memF W.P (vecOf k b.s.n) hρ hρ0
  have hRv : F W.P (radProdK (vecOf k b.s.n) b.s.T.rad) = zprd k (shadow κ'' S C evW X e₀ s b.epos b.anns).rd := by
    rw [hR0v, ← zprod_vecOf k _ hlen.1 W.hlen.2.1]
    congr 1; funext j; exact (W.hθ j).2.2.2.1
  have hRne : F W.P (radProdK (vecOf k b.s.n) b.s.T.rad) ≠ 0 :=
    hR0v ▸ zprod_ne_zero _ _ hρ0
  -- the old ledger's product
  have hcr := comb_read W.P cf.σ b.L (shadow κ'' S C evW X e₀ s b.epos b.anns).ent hcnt
    (fun i hi => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [← h4, ← h6]; exact C.E_ne _ h5) m
  have hBne : F W.P (LvlK.cst b.s.n (combB cf.σ b.L m)) ≠ 0 := by
    rw [hcr.2.2.2, ← W.entE.2]
    refine zprd_ne_zero' _ _ fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact C.E_ne _ (W.entE.1 z hz)
  -- `combB` of the new ledger is the old one's times `κ₀`, `combA` the old one's plus `σ_len`
  have hm : m = m.take b.L.length ++ [1] := by
      apply List.ext_getElem
      · simp [hml]
      · intro i h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hml ▸ h1) with hi | rfl
        · rw [List.getElem_append_left (by simp [hml]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [hml])]
          simp only [List.length_take, hml, Nat.min_eq_left (Nat.le_succ _), Nat.sub_self,
            List.getElem_cons_zero]
          rw [← List.getD_eq_getElem _ 0 h1]; exact hmi
  have hsplit : combB cf.σ (b.L ++ [.logK b.L.length 1 κ0 false]) m = combB cf.σ b.L m * κ0 := by
    conv_lhs => rw [hm]
    rw [combB_append_one _ _ _ _ _ (by simp [hml]), combB_take]
    simp [LedgerE.b, zpowB_eq]
  have hsplitA : combA cf.σ (b.L ++ [.logK b.L.length 1 κ0 false]) m =
      combA cf.σ b.L m + cf.σ.getD b.L.length 0 := by
    conv_lhs => rw [hm]
    rw [combA_append_one _ _ _ _ _ (by simp [hml]), combA_take]
    simp [LedgerE.a]
  have hB0 : LvlK.cst b.s.n (combB cf.σ b.L m) ∈ W.P.A := hcr.2.2.1
  obtain ⟨hBi, hBiv⟩ := inv_mem hB0 hBne
  obtain ⟨hRi, hRiv⟩ := inv_mem hR0 hRne
  have hvN := LocalSpecF.pow_mem hvb N
  -- `cst κ₀ = vᴺ / (Π ρᵏ · cst(Π bᵐ))`
  have hκe : LvlK.cst b.s.n κ0 = vb ^ N * (radProdK (vecOf k b.s.n) b.s.T.rad)⁻¹ *
      (LvlK.cst b.s.n (combB cf.σ b.L m))⁻¹ := by
    have hR' : radProdK (vecOf k b.s.n) b.s.T.rad ≠ 0 := fun h0 => hRne (by rw [h0, F_zero])
    have hB' : LvlK.cst b.s.n (combB cf.σ b.L m) ≠ 0 := fun h0 => hBne (by rw [h0, F_zero])
    rw [hpow, hsplit, map_mul]
    field_simp
  have hκ0 : LvlK.cst b.s.n κ0 ∈ W.P.A := by
    rw [hκe]; exact W.P.A.mul_mem (W.P.A.mul_mem hvN.1 hRi) hBi
  set bval := chAct κ'' S X e₀ p ^ N /
    (zprd k (shadow κ'' S C evW X e₀ s b.epos b.anns).rd * zprd m ((shadow κ'' S C evW X e₀ s b.epos b.anns).ent.map (·.2)))
    with hbval
  have hκF : F W.P (LvlK.cst b.s.n κ0) = bval := by
    rw [hκe, F_mul (W.P.A.mul_mem hvN.1 hRi) hBi, F_mul hvN.1 hRi, hvN.2, hRiv, hBiv, hvbv, hRv,
      hcr.2.2.2, hbval, hch]
    field_simp
  -- the entry's value `N·Lg(v̂) − Σkθ̂ − Σmâ`, with `E` of it `bval`
  set shat := (N : L) * S.Lg (chAct κ'' S X e₀ p) - zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th -
    zsum m ((shadow κ'' S C evW X e₀ s b.epos b.anns).ent.map (·.1)) with hshat
  obtain ⟨hshA, hshE⟩ : shat ∈ C.A ∧ C.E shat = bval := by
    rw [hshat, hbval]
    exact E_shat hcomp (hch ▸ hP) N k m W.thE.1 W.thE.2 W.entE.1 W.entE.2
  -- the shadow adds `(shat, bval)`
  have hcr' : (b.epos ++ [p]).getD b.L.length (p + 1) = p := (created_iff b.epos _ p hep true).mpr rfl
  have hstep : shStep κ'' S C evW X e₀ s (b.epos ++ [p]) (shadow κ'' S C evW X e₀ s b.epos b.anns) (p, (.rwL N k m : AnnC K)) =
      ⟨(shadow κ'' S C evW X e₀ s b.epos b.anns).th, (shadow κ'' S C evW X e₀ s b.epos b.anns).rd,
        (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ++ [(shat, bval)]⟩ := by
    simp only [shStep, hcnt, hcr', ite_true, hbval, hshat]
  -- the symbol's value, from the rule
  have hb'L : b'.L = b.L ++ [.logK b.L.length 1 κ0 false] := (apply_fields h).2.2
  have hpad : shadow κ'' S C evW X e₀ (padTo s b.L.length) b.epos b.anns = shadow κ'' S C evW X e₀ s b.epos b.anns :=
    (fold_agree κ'' S C evW X e₀ s _ b.L.length (fun i hi => (padTo_getD s _ i hi).symm) b.epos b.anns
      ⟨[], [], []⟩ (le_of_eq W.hlen.2.2)).symm
  have hb'sh : (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent =
      (shadow κ'' S C evW X e₀ s b.epos b.anns).ent ++ [(shat, bval)] := by
    rw [apply_epos h, (apply_fields h).2.1, shadow_step κ'' S C evW X e₀ _ b.epos b.anns p _ hpos true, hpad]
    simp only [ite_true, shStep, hcnt, hcr', ite_true, hbval, hshat]
  have hsymV : ∀ hi : b.L.length < b'.L.length, symVal C (b'.L[b.L.length]'hi)
      ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0)) = shat := by
    intro hi
    rw [List.getElem_of_eq hb'L, List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, hb'sh,
      List.getD_append_right _ _ _ _ (le_of_eq hcnt), hcnt, List.getD_cons_zero, symVal]
  have hlen' : b.L.length < (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.length := by
    rw [hb'sh]; simp [hcnt]
  refine ⟨fun hi => ⟨hlen', κ0, hκ0, .inr ⟨by rw [hsymV hi]; exact hshA, by rw [hsymV hi, hshE, hκF]⟩⟩,
    fun hR => ?_⟩
  have hsv : s.getD b.L.length 0 = shat := by
    have hi : b.L.length < b'.L.length := by rw [hb'L]; simp
    rw [hR hi hlen', hsymV hi]
  obtain ⟨hs1, hs2⟩ := W.hsym b.L.length
  refine apply_W hι hcomp hdef W true h ha hgL hpos hep
    (.inr ⟨rfl, .logK b.L.length 1 κ0 false, (shat, bval), rfl, ?_, ?_, ?_, ?_⟩)
    (fun N' k' m' b₀' h1 h2 => by
      simp only [AnnC.rwL.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      rw [hn₀] at h2
      cases h2
      right
      have hsum : LvlK.cst b.s.n (combA cf.σ b.L m + cf.σ.getD b.L.length 0) ∈ W.P.A := by
        rw [map_add]; exact W.P.A.add_mem hcr.1 hs1
      have hzc : (zcomb (vecOf k b.s.n) fun j => F W.P (b.s.T.theta j)) =
          zsum k (shadow κ'' S C evW X e₀ s b.epos b.anns).th := by
        rw [← zcomb_vecOf k _ hlen.1 W.hlen.1]
        congr 1; funext j; exact (W.hθ j).2.2.1
      rw [hsplitA, (constsOf_F W.P hsum).2, map_add, F_add hcr.1 hs1, hcr.2.1, hs2, hsv, hzc, hshat, hch]
      ring)
  · rw [hstep]
  · rw [hstep]
  · rw [hstep]
  · simp only [LedgerE.a, LedgerE.b, one_mul]
    exact ⟨hs1, hκ0, hs2.trans hsv, hκF, hshA, hshE⟩


/-- **A witness-push fold that reaches a state without witness generators pushed nothing.** -/
theorem pushF_fold_noW (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (p : ℕ) (rn : BRun K) :
    ∀ (ws : List (LW K)) (b0 bb : BSt K₀ K), ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb →
      (∃ R, bb.anns = b0.anns ++ R ∧ ∀ pa ∈ R, ∃ u h, pa.2 = .genW u h) ∧
      (hasW bb = false → bb.s = b0.s ∧ bb.anns = b0.anns ∧ bb.L = b0.L ∧ bb.epos = b0.epos)
  | [], b0, bb, h => by
    cases h; exact ⟨⟨[], (List.append_nil _).symm, by simp⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | u :: ws, b0, bb, h => by
    rw [List.foldl_cons] at h
    have hone : pushF cf sub sub0 p rn (.go b0) u = .go b0 ∨
        (∃ b1, pushF cf sub sub0 p rn (.go b0) u = .go b1 ∧ ∃ x hh, b1.anns = b0.anns ++ [(x, .genW u hh)]) ∨
        (∀ b1, pushF cf sub sub0 p rn (.go b0) u ≠ .go b1) := by
      unfold pushF
      dsimp only
      split_ifs with h0
      · exact .inl rfl
      split
      · exact .inl rfl
      split
      · exact .inr (.inl ⟨_, rfl, p, _, rfl⟩)
      · exact .inr (.inr fun b1 h' => nomatch h')
    rcases hone with h1 | ⟨b1, h1, x, hh, hx⟩ | h1
    · rw [h1] at h; exact pushF_fold_noW sub sub0 p rn ws b0 bb h
    · rw [h1] at h
      obtain ⟨⟨R, hR, hRk⟩, -⟩ := pushF_fold_noW sub sub0 p rn ws b1 bb h
      refine ⟨⟨(x, .genW u hh) :: R, by rw [hR, hx]; simp, fun pa hpa => ?_⟩, fun hw => ?_⟩
      · rcases List.mem_cons.mp hpa with rfl | hpa
        · exact ⟨u, hh, rfl⟩
        · exact hRk pa hpa
      exfalso
      have : hasW bb = true := by
        unfold hasW
        rw [List.any_eq_true]
        exact ⟨(x, .genW u hh), by rw [hR, hx]; simp, rfl⟩
      rw [hw] at this; cases this
    · rw [SF.pushF_fold_nongo cf sub sub0 p rn ws _ (fun bb' h' => by
        cases hb : pushF cf sub sub0 p rn (.go b0) u with
        | go b2 => exact h1 b2 hb
        | _ => rw [hb] at h'; cases h')] at h
      cases hb : pushF cf sub sub0 p rn (.go b0) u with
      | go b2 => exact absurd hb (h1 b2)
      | _ => rw [hb] at h; cases h

theorem logRw_anns {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ}
    {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') : ∃ R, b'.anns = b.anns ++ R := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals exact ⟨_, (apply_fields h).2.1⟩

/-- The chosen logarithm is one, when there is one. -/
theorem lwC_spec {y : L} (h : ∃ l ∈ C.A, C.E l = y) : lwC C y ∈ C.A ∧ C.E (lwC C y) = y := by
  unfold lwC
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- **A witness generator's visit keeps the invariant** (shift `0`): the new generator reads the
chosen logarithm of its piece's value `evW u`, its radical `evW u`. -/
theorem W_pushW {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {sub : List (ExprK K)} {p : ℕ}
    {u : LW K} {s' : StC K} (hv : visitC cf.σ b.L sub b.s p (.genW u 0) = .ok s')
    (hu : LW.eval b.s.n u ∈ W.P.A) (hev : F W.P (LW.eval b.s.n u) = evW u)
    (hlog : ∃ l ∈ C.A, C.E l = evW u) (b' : BSt K₀ K) (hbs : b'.s = s')
    (hanns : b'.anns = b.anns ++ [(p, .genW u 0)]) (hL : b'.L = b.L) (hep : b'.epos = b.epos) :
    Nonempty (WInv cf κ'' S C evW X e₀ s b') := by
  obtain ⟨h0, rfl⟩ := visitC_genW_step hv
  obtain ⟨hlA, hlE⟩ := lwC_spec hlog
  have hF : F W.P (LW.eval b.s.n u) ≠ 0 := by rw [hev, ← hlE]; exact C.E_ne _ hlA
  have hτ : (lwC C (evW u))′ = F W.P (b.s.T.D (LW.eval b.s.n u)) / F W.P (LW.eval b.s.n u) := by
    have h := C.deriv_E _ hlA
    rw [hlE] at h
    rw [F_deriv hu, hev, h, mul_div_cancel_right₀ _ (by rw [← hlE]; exact C.E_ne _ hlA)]
  obtain ⟨Q, hup, ht, htv⟩ := extend_log W.P h0 hu hF _ hτ
  obtain ⟨bs, anns, Lb, epos, isE, gp, evs, m0, base⟩ := b'
  simp only at hbs hanns hL hep ⊢
  subst hbs hanns hL hep
  have hsh : shadow κ'' S C evW X e₀ s b.epos (b.anns ++ [(p, .genW u 0)]) =
      ⟨(shadow κ'' S C evW X e₀ s b.epos b.anns).th ++ [lwC C (evW u)],
        (shadow κ'' S C evW X e₀ s b.epos b.anns).rd ++ [evW u],
        (shadow κ'' S C evW X e₀ s b.epos b.anns).ent⟩ := by
    rw [shadow_snoc]; rfl
  have hthl := W.hlen.1
  have hrdl := W.hlen.2.1
  have hcar : ∀ c, LvlK.cst b.s.n c ∈ W.P.A →
      LvlK.cst (b.s.n + 1) c ∈ Q.A ∧ F Q (LvlK.cst (b.s.n + 1) c) = F W.P (LvlK.cst b.s.n c) :=
    fun c hc => hup _ hc
  refine ⟨⟨Q, ?_, fun c₀ => ?_, fun i => ?_, ?_, fun j => ?_, ?_, fun j => ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := W.hx
    obtain ⟨g1, g2⟩ := hup _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2⟩ := W.hconst c₀
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2⟩ := W.hsym i
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · intro pv hpv
    change pv ∈ b.s.val.map (fun pv => (pv.1, LvlK.up pv.2)) at hpv
    obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
    obtain ⟨h1, h2⟩ := W.hval pv0 hpv0
    obtain ⟨g1, g2⟩ := hup _ h1
    exact ⟨g1, g2.trans h2⟩
  · change Fin (b.s.n + 1) at j
    rw [hsh]
    simp only [StC.pushW]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu', huv⟩ := hup _ hu
      refine ⟨ht, hu', ?_, ?_, ?_, ?_⟩
      · exact htv.trans (by
          rw [Fin.val_last, List.getD_append_right _ _ _ _ (le_of_eq hthl), hthl, Nat.sub_self]; rfl)
      · exact huv.trans (hev.trans (by
          rw [Fin.val_last, List.getD_append_right _ _ _ _ (le_of_eq hrdl), hrdl, Nat.sub_self]; rfl))
      · exact htv.symm ▸ hlA
      · exact (congrArg C.E htv).trans (hlE.trans (hev.symm.trans huv.symm))
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hθ i
      obtain ⟨g1, g2⟩ := hup _ h1
      obtain ⟨g3, g4⟩ := hup _ h2
      rw [thetaK_castSucc, radK_castSucc]
      refine ⟨g1, g3, ?_, ?_, g2.symm ▸ h5, (congrArg C.E g2).trans (h6.trans g4.symm)⟩
      · exact g2.trans (h3.trans (by
          rw [Fin.val_castSucc, List.getD_append _ _ _ _ (by rw [hthl]; exact i.isLt)]))
      · exact g4.trans (h4.trans (by
          rw [Fin.val_castSucc, List.getD_append _ _ _ _ (by rw [hrdl]; exact i.isLt)]))
  · intro i hi
    rw [hsh]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
    obtain ⟨g1, g2⟩ := hcar _ h1
    obtain ⟨g3, g4⟩ := hcar _ h2
    exact ⟨g1, g3, g2.trans h3, g4.trans h4, g2.symm ▸ h5, (congrArg C.E g2).trans (h6.trans g4.symm)⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact StC.shF_pushW_last b.s W.hshl _ 0
    · rw [StC.shF_pushW_castSucc b.s W.hshl _ 0 i]; exact W.hsh i
  · show (b.s.sh ++ [0]).length = b.s.n + 1
    rw [List.length_append, W.hshl]; rfl
  · rw [hsh]
    refine ⟨?_, ?_, W.hlen.2.2⟩
    · rw [List.length_append, hthl]; rfl
    · rw [List.length_append, hrdl]; rfl

/-- **The witness pushes keep the invariant** (no shifts): every pushed piece's value is in the
specialization's domain and reads `evW u`, with a logarithm in `C`. The pushes only add witness
annotations at `p`. -/
theorem push_fold_W {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ} {rn : BRun K}
    (hshift : rn.shift = []) :
    ∀ (ws : List (LW K)) (b0 bb : BSt K₀ K), WInv cf κ'' S C evW X e₀ s b0 →
      (∀ u ∈ ws, ∀ b (W : WInv cf κ'' S C evW X e₀ s b), LW.eval b.s.n u ∈ W.P.A ∧
        F W.P (LW.eval b.s.n u) = evW u) → (∀ u ∈ ws, ∃ l ∈ C.A, C.E l = evW u) →
      ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb →
      Nonempty (WInv cf κ'' S C evW X e₀ s bb) ∧ bb.L = b0.L ∧ bb.epos = b0.epos ∧
        ∃ R, bb.anns = b0.anns ++ R ∧ ∀ pa ∈ R, pa.1 = p ∧ ∃ u h, pa.2 = .genW u h
  | [], b0, bb, W, _, _, h => by
    cases h; exact ⟨⟨W⟩, rfl, rfl, [], (List.append_nil _).symm, by simp⟩
  | u :: ws, b0, bb, W, hU, hlog, h => by
    rw [List.foldl_cons] at h
    have hlk : lookD rn.shift p 0 = 0 := by rw [hshift]; rfl
    have hU' : ∀ u' ∈ ws, ∀ b (W : WInv cf κ'' S C evW X e₀ s b), LW.eval b.s.n u' ∈ W.P.A ∧
        F W.P (LW.eval b.s.n u') = evW u' := fun u' hu' => hU u' (List.mem_cons_of_mem _ hu')
    have hlog' : ∀ u' ∈ ws, ∃ l ∈ C.A, C.E l = evW u' := fun u' hu' => hlog u' (List.mem_cons_of_mem _ hu')
    cases hp : pushF cf sub sub0 p rn (.go b0) u with
    | go b1 =>
      rw [hp] at h
      unfold pushF at hp
      dsimp only at hp
      split_ifs at hp with h0
      · cases hp; exact push_fold_W hshift ws b0 bb W hU' hlog' h
      split at hp
      · cases hp; exact push_fold_W hshift ws b0 bb W hU' hlog' h
      split at hp
      · rename_i s' hv
        rw [hlk] at hv
        injection hp with hb1
        obtain ⟨hu, hev⟩ := hU u List.mem_cons_self b0 W
        obtain ⟨W1⟩ := W_pushW W hv hu hev (hlog u List.mem_cons_self) b1 (by rw [← hb1])
          (by rw [← hb1, hlk]) (by rw [← hb1]) (by rw [← hb1])
        obtain ⟨W2, h1, h2, R, hR, hRp⟩ := push_fold_W hshift ws b1 bb W1 hU' hlog' h
        refine ⟨W2, h1.trans (by rw [← hb1]), h2.trans (by rw [← hb1]), (p, .genW u 0) :: R,
          by rw [hR, ← hb1, hlk]; simp, ?_⟩
        intro pa hpa
        rcases List.mem_cons.mp hpa with rfl | hpa
        · exact ⟨rfl, u, 0, rfl⟩
        · exact hRp pa hpa
      · cases hp
    | _ =>
      rw [hp, SF.pushF_fold_nongo cf sub sub0 p rn ws _ (fun _ h' => by cases h')] at h
      cases h

/-- A log rewrite adds no witness generator. -/
theorem hasW_logRw {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ}
    {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') (hw : hasW b = false) : hasW b' = false := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
       unfold hasW at hw ⊢
       rw [(apply_fields h).2.1, List.any_append, hw, hrw]; rfl)
    | simp at h

theorem AnnR_genW {anns R : List (ℕ × AnnC K)} (hR : AnnR κ'' S X e₀ anns)
    (hR' : ∀ pa ∈ R, ∃ u h, pa.2 = .genW u h) : AnnR κ'' S X e₀ (anns ++ R) := by
  intro pa hpa
  rcases List.mem_append.mp hpa with hpa | hpa
  · exact hR pa hpa
  · obtain ⟨u, h, he⟩ := hR' pa hpa
    rw [he]
    exact ⟨(fun _ _ _ _ e => by simp at e), (fun _ _ e => by simp at e), (fun _ e => by simp at e),
      (fun _ _ _ e => by simp at e)⟩

theorem logRw_AnnR (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (h : bstep.logRw cf (e₀.mapC cf.ι).subterms sub0 b p c = .go b') (hR : AnnR κ'' S X e₀ b.anns) :
    AnnR κ'' S X e₀ b'.anns := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | exact apply_AnnR hι hdef h hR | simp at h

/-- **Every builder step keeps `AnnR`.** -/
theorem bstep_AnnR (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {rn : BRun K} {b b' : BSt K₀ K} {p : ℕ}
    (h : bstep cf rn (e₀.mapC cf.ι).subterms e₀.subterms b p = .go b') (hR : AnnR κ'' S X e₀ b.anns) :
    AnnR κ'' S X e₀ b'.anns := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | exact apply_AnnR hι hdef h hR
    | exact logRw_AnnR hι hdef h hR
    | skip
  all_goals first
    | (have hfold' : List.foldl (pushF cf (e₀.mapC cf.ι).subterms e₀.subterms p rn) _ _ = _ := hfold
       rename_i bb _
       obtain ⟨⟨R, hR', hRk⟩, -⟩ := pushF_fold_noW (cf := cf) _ _ p rn _ _ bb hfold'
       exact logRw_AnnR hι hdef h (hR' ▸ AnnR_genW hR hRk))
    | (cases h
       rename_i hap
       have r := apply_AnnR hι hdef hap hR
       exact r)

/-- **Every builder step keeps the walk's invariant** (2b-ii-b: also at and after the first witness
generator, given the pushed pieces' values and logarithms), given the
symbol values' rule for the entries it reaches. -/
theorem bstep_W (hι : Function.Injective cf.ι) (hcomp : Compat S C) {b b' : BSt K₀ K}
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A) (hAR : AnnR κ'' S X e₀ b.anns)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X) {rn : BRun K} (hshift : rn.shift = [])
    (W : WInv cf κ'' S C evW X e₀ s b) (hep : b.epos.length = b.L.length) {p : ℕ}
    (hpos : ∀ pa ∈ b.anns, pa.1 ≠ p)
    (h : bstep cf rn (e₀.mapC cf.ι).subterms e₀.subterms b p = .go b')
    (hpush : hasW b' = true → ∀ (c : ExprK K) (v : LvlK K b.s.n),
      (e₀.mapC cf.ι).subterms[p]? = some (.log c) → b.s.get (posOf (e₀.mapC cf.ι).subterms c) = some v →
      ∀ u ∈ (splitIn b.base (decompLv b.s.n v).1).2,
        (∀ b₁ (W₁ : WInv cf κ'' S C evW X e₀ s b₁), LW.eval b₁.s.n u ∈ W₁.P.A ∧
          F W₁.P (LW.eval b₁.s.n u) = evW u) ∧ ∃ l ∈ C.A, C.E l = evW u) :
    (∃ b₁, ∃ W₁ : WInv cf κ'' S C evW X e₀ s b₁, b₁.L = b.L ∧ NewVal W₁ b') ∧
    ((∀ hi : b.L.length < b'.L.length,
      b.L.length < (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.length →
      s.getD b.L.length 0 = symVal C (b'.L[b.L.length]'hi)
        ((shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns).ent.getD b.L.length (0, 0))) →
    Nonempty (WInv cf κ'' S C evW X e₀ s b') ∧ b'.epos.length = b'.L.length) := by
  have hlk : lookD rn.shift p 0 = 0 := by rw [hshift]; rfl
  have hp' : ∀ pa ∈ b.anns, pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h := fun pa h => .inl (hpos pa h)
  have hwrap : ∀ {P' : Prop}, NewVal W b' ∧ P' →
      (∃ b₁, ∃ W₁ : WInv cf κ'' S C evW X e₀ s b₁, b₁.L = b.L ∧ NewVal W₁ b') ∧ P' :=
    fun r => ⟨⟨b, W, rfl, r.1⟩, r.2⟩
  have hgen := hpush
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | skip
  all_goals first
    | exact hwrap ⟨fun hi => absurd hi (by rw [(apply_fields h).2.2]; exact lt_irrefl _),
        fun _ => apply_W hι hcomp hdef W false h (fun u hh h' => by cases h')
          (fun hh h' => by simp only [reduceCtorEq, AnnC.genL.injEq] at h' <;> (rw [← h']; exact hlk))
          hp' hep (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ h' _ => by cases h')⟩
    | exact hwrap (logRw_W hι hcomp hdiv hAR hdef W hep hp' ‹_› h)
    | exact hwrap (newE_W hι hcomp hdef W hep hp' ‹_› ‹_› (by simp) ‹_› _
        (by simp [unitV, List.getD_eq_getElem?_getD]) rfl h)
    | skip
  -- the exp generator, then its radical as a base piece (which the invariant does not read)
  all_goals first
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have hL0 := (apply_fields hap).2.2
       refine hwrap ⟨fun hi => absurd hi (by show ¬ b.L.length < _; rw [hL0]; exact lt_irrefl _),
         fun _ => ?_⟩
       obtain ⟨⟨W'⟩, he'⟩ := apply_W hι hcomp hdef W false hap
         (fun u hh h' => by
           rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at h'; cases h'))
         (fun hh h' => by
           rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at h'; cases h'))
         hp' hep (.inl ⟨rfl, rfl⟩) (fun N k m _ h' _ => by
           rcases try_genE ‹(_ <|> _) = some _› with ⟨m', hm⟩ | ⟨m', hm⟩ <;> (rw [hm] at h'; cases h'))
       exact ⟨⟨W'.congr rfl rfl rfl rfl⟩, he'⟩)
    | skip
  -- the split's pushes, then the rewrite
  all_goals
    have hfold' : List.foldl (pushF cf (e₀.mapC cf.ι).subterms e₀.subterms p rn) _ _ = _ := hfold
    rename_i bb _
    cases hbbW : hasW b'
    · obtain ⟨-, hno⟩ := pushF_fold_noW (cf := cf) _ _ p rn _ _ bb hfold'
      have hbb : hasW bb = false := by
        obtain ⟨R, hR'⟩ := logRw_anns h
        unfold hasW at hbbW ⊢
        rw [hR', List.any_append, Bool.or_eq_false_iff] at hbbW
        exact hbbW.1
      obtain ⟨h1, h2, h3, h4⟩ := hno hbb
      obtain ⟨bs, ba, bL, be, bi, bg, bv, bm, bB⟩ := bb
      simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      exact hwrap (logRw_W (b := ⟨b.s, b.anns, b.L, b.epos, bi, bg, bv, bm, bB⟩) hι hcomp hdiv hAR
        hdef (W.congr rfl rfl rfl rfl) hep hp' ‹_› h)
    · have hws := hgen hbbW _ _ ‹_› ‹_›
      obtain ⟨⟨Wb⟩, hbL, hbe, R, hR, hRp⟩ := push_fold_W (cf := cf) (sub := (e₀.mapC cf.ι).subterms)
        (sub0 := e₀.subterms) hshift _ _ bb (by exact W.congr rfl rfl rfl rfl)
        (fun u hu => (hws u (by simpa using hu)).1) (fun u hu => (hws u (by simpa using hu)).2) hfold'
      have hpb : ∀ pa ∈ bb.anns, pa.1 ≠ p ∨ ∃ u h, pa.2 = .genW u h := by
        intro pa hpa
        rw [hR] at hpa
        rcases List.mem_append.mp hpa with hpa | hpa
        · exact .inl (hpos pa hpa)
        · exact .inr (hRp pa hpa).2
      have hARb : AnnR κ'' S X e₀ bb.anns := by
        intro pa hpa
        rw [hR] at hpa
        rcases List.mem_append.mp hpa with hpa | hpa
        · exact hAR pa hpa
        · obtain ⟨-, u, hh, he⟩ := hRp pa hpa
          rw [he]
          exact ⟨(fun _ _ _ _ e => by simp at e), (fun _ _ e => by simp at e), (fun _ e => by simp at e),
            (fun _ _ _ e => by simp at e)⟩
      have r := logRw_W hι hcomp hdiv hARb hdef Wb
        (by rw [hbe, hbL]; exact hep) hpb ‹_› h
      rw [hbL] at r
      exact ⟨⟨bb, Wb, hbL, r.1⟩, r.2⟩

end BStepW

/-! ## Symbol values in creation order -/

section Fix

variable {L : Type u}

/-- `s` and `s'` agree below `t`. -/
def AgreeBelow [Zero L] (s s' : List L) (t : ℕ) : Prop := ∀ i < t, s.getD i 0 = s'.getD i 0

/-- **Values in creation order**: if each value `G t s` depends only on `s` below `t`, some `s`
satisfies `sₜ = G t s` for every `t < N`. -/
theorem exists_fix [Zero L] (G : ℕ → List L → L)
    (hG : ∀ t s s', AgreeBelow s s' t → G t s = G t s') :
    ∀ N, ∃ s : List L, s.length = N ∧ ∀ t < N, s.getD t 0 = G t s
  | 0 => ⟨[], rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | N + 1 => by
    obtain ⟨s, hl, hs⟩ := exists_fix G hG N
    refine ⟨s ++ [G N s], by simp [hl], fun t ht => ?_⟩
    have hag : ∀ t' ≤ N, AgreeBelow (s ++ [G N s]) s t' := fun t' ht' i hi => by
      rw [List.getD_append _ _ _ _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [List.getD_append _ _ _ _ (by omega), hs t ht, hG t _ _ (hag t ht.le)]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self, List.getD_cons_zero,
        hG _ _ _ (hag _ le_rfl)]

end Fix

/-! ## The pass's chain -/

section Chain

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {cf : BCfg K₀ K}

theorem logRw_facts {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ}
    {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') :
    (∃ a, b'.anns = b.anns ++ [(p, a)]) ∧ (b'.epos = b.epos ∨ b'.epos = b.epos ++ [p]) := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    refine ⟨⟨_, (apply_fields h).2.1⟩, ?_⟩
    rw [apply_epos h]; first | (split <;> simp) | simp

/-- **A go step before the first witness generator** appends annotations at its position, and
appends its position to the creation positions or not. -/
theorem bstep_go_facts {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} (h : bstep cf rn sub sub0 b p = .go b') (hW : hasW b' = false) :
    (∃ R, b'.anns = b.anns ++ R ∧ ∀ x ∈ R, x.1 = p) ∧ (b'.epos = b.epos ∨ b'.epos = b.epos ++ [p]) := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | skip
  all_goals first
    | exact ⟨⟨_, (apply_fields h).2.1, by simp⟩, by rw [apply_epos h]; first | exact .inl rfl | exact .inr rfl⟩
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       refine ⟨⟨_, (apply_fields hap).2.1, fun x hx => by rw [List.mem_singleton.mp hx]⟩, ?_⟩
       left
       have he := apply_epos hap
       exact he)
    | (obtain ⟨⟨a, h1⟩, h2⟩ := logRw_facts h
       exact ⟨⟨_, h1, by simp⟩, h2⟩)
    | skip
  all_goals
    have hfold' : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := hfold
    rename_i bb _
    have hbbW : hasW bb = false := by
      obtain ⟨R, hR'⟩ := logRw_anns h
      unfold hasW at hW ⊢
      rw [hR', List.any_append, Bool.or_eq_false_iff] at hW
      exact hW.1
    obtain ⟨-, hno⟩ := pushF_fold_noW (cf := cf) _ _ p rn _ _ bb hfold'
    obtain ⟨-, h2, -, h4⟩ := hno hbbW
    obtain ⟨⟨a, h1⟩, h3⟩ := logRw_facts h
    rw [h1, h2]
    exact ⟨⟨_, rfl, by simp⟩, by rw [← h4]; exact h3⟩

end Chain

/-! ## The walk along a pass -/

section Walk

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {C : CExp L} {evW : LW K → L} {X : L} {e₀ : ExprK K₀}

/-- The last state a pass reaches by `go` steps. -/
def lastGo (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    List ℕ → BSt K₀ K → BSt K₀ K
  | [], b => b
  | p :: ps, b => match bstep cf rn sub sub0 b p with
    | .go b' => lastGo cf rn sub sub0 ps b'
    | _ => b

theorem bpass_go_last (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), bpass.go cf rn sub sub0 ps b = .go (lastGo cf rn sub sub0 ps b) ∨
      ∃ p, bpass.go cf rn sub sub0 ps b = bstep cf rn sub sub0 (lastGo cf rn sub sub0 ps b) p ∧
        ∀ b', bstep cf rn sub sub0 (lastGo cf rn sub sub0 ps b) p ≠ .go b'
  | [], b => .inl (by rw [bpass.go]; rfl)
  | p :: ps, b => by
    rw [bpass.go]
    simp only [lastGo]
    cases h : bstep cf rn sub sub0 b p with
    | go b' => exact bpass_go_last rn sub sub0 ps b'
    | _ => exact .inr ⟨p, by rw [h], fun b' h' => by rw [h] at h'; cases h'⟩

/-- **The chain's prefix facts**: along a pass without witness generators, the annotations and the
creation positions of the last state extend each earlier state's, by visits at later positions, and
so does the ledger. -/
theorem chain_prefix (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), hasW (lastGo cf rn sub sub0 ps b) = false →
      (∃ R, (lastGo cf rn sub sub0 ps b).anns = b.anns ++ R ∧ ∀ x ∈ R, x.1 ∈ ps) ∧
      (∃ E, (lastGo cf rn sub sub0 ps b).epos = b.epos ++ E ∧ ∀ q ∈ E, q ∈ ps) ∧
      (∃ Lr, (lastGo cf rn sub sub0 ps b).L = b.L ++ Lr)
  | [], b, _ => ⟨⟨[], by simp [lastGo], by simp⟩, ⟨[], by simp [lastGo], by simp⟩, ⟨[], by simp [lastGo]⟩⟩
  | p :: ps, b, hW => by
    simp only [lastGo] at hW ⊢
    cases h : bstep cf rn sub sub0 b p with
    | go b' =>
      rw [h] at hW
      simp only
      obtain ⟨⟨R, hR, hRp⟩, ⟨E, hE, hEp⟩, ⟨Lr, hLr⟩⟩ := chain_prefix rn sub sub0 ps b' hW
      have hW' : hasW b' = false := by
        unfold hasW at hW ⊢
        rw [hR, List.any_append, Bool.or_eq_false_iff] at hW
        exact hW.1
      obtain ⟨⟨R1, hR1, hR1p⟩, hE1⟩ := bstep_go_facts h hW'
      obtain ⟨R2, hR2, -⟩ := bstep_go_grow h
      refine ⟨⟨R1 ++ R, by rw [hR, hR1, List.append_assoc], fun x hx => ?_⟩, ?_, ⟨R2 ++ Lr, by
        rw [hLr, hR2, List.append_assoc]⟩⟩
      · rcases List.mem_append.mp hx with hx | hx
        · rw [hR1p x hx]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hRp x hx)
      · rcases hE1 with hE1 | hE1
        · exact ⟨E, by rw [hE, hE1], fun q hq => List.mem_cons_of_mem _ (hEp q hq)⟩
        · refine ⟨p :: E, by rw [hE, hE1]; simp, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hEp q hq)
    | _ => exact ⟨⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩, ⟨[], by simp⟩⟩

/-- **The symbols' values' rule**, read off the pass's last state `F`: entry `t`'s value from the
shadow with the symbols below `t`. -/
noncomputable def Gsym (κ'' : K₀ →+* L) (S : ExpLog L) (C : CExp L) (evW : LW K → L) (X : L) (e₀ : ExprK K₀) (F : BSt K₀ K) (t : ℕ)
    (s : List L) : L :=
  if h : t < F.L.length then
    symVal C F.L[t] ((shadow κ'' S C evW X e₀ (padTo s t) F.epos F.anns).ent.getD t (0, 0))
  else 0

theorem Gsym_agree (F : BSt K₀ K) (t : ℕ) (s s' : List L) (h : AgreeBelow s s' t) :
    Gsym κ'' S C evW X e₀ F t s = Gsym κ'' S C evW X e₀ F t s' := by
  have : padTo s t = padTo s' t := by
    unfold padTo; congr 1; funext i; exact h i i.isLt
  simp only [Gsym, this]

/-- **The walk along a pass before the first witness generator**: from an invariant state, the
pass's last `go` state keeps the invariant, given the symbols' values by the rule. -/
theorem walk_W (hι : Function.Injective cf.ι) (hcomp : Compat S C)
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X) {rn : BRun K} (hshift : rn.shift = [])
    (s : List L) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), WInv cf κ'' S C evW X e₀ s b → AnnR κ'' S X e₀ b.anns →
      b.epos.length = b.L.length →
      (∀ pa ∈ b.anns, ∀ q ∈ ps, pa.1 < q) → ps.Pairwise (· < ·) →
      hasW (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b) = false →
      (∀ t, b.L.length ≤ t → t < (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b).L.length →
        s.getD t 0 = Gsym κ'' S C evW X e₀ (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b) t s) →
      Nonempty (WInv cf κ'' S C evW X e₀ s (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b)) ∧
        (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b).epos.length =
          (lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b).L.length
  | [], b, W, _, hep, _, _, _, _ => ⟨⟨W⟩, hep⟩
  | p :: ps, b, W, hAR, hep, hpos, hsort, hW, hfix => by
    simp only [lastGo] at hW hfix ⊢
    cases h : bstep cf rn (e₀.mapC cf.ι).subterms e₀.subterms b p
    case go b' =>
      rw [h] at hW hfix
      simp only at hW hfix ⊢
      set F := lastGo cf rn (e₀.mapC cf.ι).subterms e₀.subterms ps b'
      obtain ⟨⟨R, hR, hRp⟩, ⟨E, hE, hEp⟩, ⟨Lr, hLr⟩⟩ := chain_prefix rn _ _ ps b' hW
      have hW' : hasW b' = false := by
        unfold hasW at hW ⊢
        rw [hR, List.any_append, Bool.or_eq_false_iff] at hW
        exact hW.1
      obtain ⟨⟨R1, hR1, hR1p⟩, -⟩ := bstep_go_facts h hW'
      have hsort' := List.pairwise_cons.mp hsort
      -- positions of `b'`'s visits are at most `p`, below every later position
      have hpos' : ∀ pa ∈ b'.anns, ∀ q ∈ ps, pa.1 < q := by
        intro pa hpa q hq
        rw [hR1] at hpa
        rcases List.mem_append.mp hpa with hpa | hpa
        · exact hpos pa hpa q (List.mem_cons_of_mem _ hq)
        · rw [hR1p pa hpa]; exact hsort'.1 q hq
      have hb'E : ∀ pa ∈ b'.anns, pa.1 ∉ E := fun pa hpa hE' =>
        lt_irrefl _ (hpos' pa hpa _ (hEp _ hE'))
      obtain ⟨⟨W'⟩, hep'⟩ := (bstep_W hι hcomp hdiv hAR hdef hshift W hep
        (fun pa hpa h' => lt_irrefl _ (h' ▸ hpos pa hpa p List.mem_cons_self)) h
        (fun h' => absurd h' (by simp [hW']))).2
        (fun hi hlen' => by
          have hF := hfix b.L.length le_rfl (by rw [hLr, List.length_append]; omega)
          rw [hF, Gsym, dif_pos (by rw [hLr, List.length_append]; omega)]
          rw [List.getElem_of_eq hLr, List.getElem_append_left hi]
          congr 1
          have hdec : shadow κ'' S C evW X e₀ (padTo s b.L.length) F.epos F.anns =
              R.foldl (shStep κ'' S C evW X e₀ (padTo s b.L.length) (b'.epos ++ E))
                (shadow κ'' S C evW X e₀ (padTo s b.L.length) b'.epos b'.anns) := by
            unfold shadow
            rw [hR, hE, List.foldl_append, shadow_epos_list κ'' S C evW X e₀ _ b'.epos E b'.anns _ hb'E]
          rw [hdec]
          exact fold_ent_prefix κ'' S C evW X e₀ _ _ R _ _ hlen')
      have hLb : b.L.length ≤ b'.L.length := by
        obtain ⟨R2, hR2, -⟩ := bstep_go_grow h
        rw [hR2, List.length_append]; omega
      exact walk_W hι hcomp hdiv hdef hshift s ps b' W' (bstep_AnnR hι hdef h hAR) hep' hpos' hsort'.2 hW
        (fun t ht ht' => hfix t (le_trans hLb ht) ht')
    all_goals
      rw [h] at hW hfix
      simp only
      exact ⟨⟨W⟩, hep⟩

end Walk

/-! ## The `undefined` exits before the first witness generator -/

section Exits

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {C : CExp L} {evW : LW K → L} {X : L} {e₀ : ExprK K₀}
  {s : List L}

/-- **`logConstAnn`'s `undefined`**: `κ₀² = 1`, `κ₀ ≠ 1`, and `κ₀ = κ` or `κ₀ · Πσⱼ^{nⱼ} = κ` over the exp
entries. -/
theorem logConstAnn_undef {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    (h : logConstAnn cf b N k κ = .error .undefined) :
    ∃ κ0 : K, κ0 ^ 2 = 1 ∧ κ0 ≠ 1 ∧ (κ0 = κ ∨ ∃ n : List ℤ, κ0 * ((b.L.zipIdx.filterMap
      (fun ei => match ei.1 with | .expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none)).zip n).foldr
        (fun en acc => zpowB en.1.2 en.2 * acc) 1 = κ) := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals simp only at *
  all_goals rename_i hchk hne hsq
  all_goals first
    | exact ⟨_, hsq, hne, .inr ⟨_, hchk.2⟩⟩
    | exact ⟨_, hsq, hne, .inl rfl⟩

/-- The exp entries' symbols are read in `P`. -/
theorem exSym_P {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) (hcomp : Compat S C)
    (hCS : ∀ x ∈ C.A, x ∈ S.A) :
    ∀ x ∈ b.L.zipIdx.filterMap (fun ei => match ei.1 with
        | .expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none),
      LvlK.cst b.s.n x.2 ∈ W.P.A ∧ F W.P (LvlK.cst b.s.n x.2) ∈ S.P := by
  intro x hx
  obtain ⟨⟨e, i⟩, hei, hx⟩ := List.mem_filterMap.mp hx
  obtain ⟨hi, he⟩ := List.mem_zipIdx' hei
  cases e with
  | logK _ _ _ _ => simp at hx
  | expK j a =>
    simp only [Option.some.injEq] at hx
    subst hx
    obtain ⟨-, h2, -, -, h5, h6⟩ := W.hled i hi
    rw [← he] at h2 h5 h6
    have hm := S.E_mem _ (hCS _ h5)
    rw [← hcomp.hE _ (hCS _ h5), h6] at hm
    exact ⟨h2, hm⟩

theorem prodE_P {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) :
    ∀ (ex : List (ℕ × K)), (∀ x ∈ ex, LvlK.cst b.s.n x.2 ∈ W.P.A ∧ F W.P (LvlK.cst b.s.n x.2) ∈ S.P) →
      ∀ n : List ℤ, LvlK.cst b.s.n ((ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1) ∈ W.P.A ∧
        F W.P (LvlK.cst b.s.n ((ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1)) ∈ S.P
  | [], _, n => by simp only [List.zip_nil_left, List.foldr_nil, map_one]; exact ⟨W.P.A.one_mem, by rw [F_one]; exact one_mem_P S⟩
  | _ :: _, _, [] => by simp only [List.zip_nil_right, List.foldr_nil, map_one]; exact ⟨W.P.A.one_mem, by rw [F_one]; exact one_mem_P S⟩
  | x :: ex, h, z :: n => by
    rw [List.zip_cons_cons, List.foldr_cons, zpowB_eq, map_mul, map_zpow₀]
    obtain ⟨g1, g2⟩ := prodE_P W ex (fun y hy => h y (List.mem_cons_of_mem _ hy)) n
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    obtain ⟨hz, hzv⟩ := zpow_mem h1 z (fun _ => S.P_ne_zero _ h2)
    exact ⟨W.P.A.mul_mem hz g1, by rw [F_mul hz g1, hzv]; exact mul_mem_P S (zpow_mem_P S h2 z) g2⟩

/-- **The `κ₀ = −1` exit is unreachable** at an invariant state: `κ̂ = b̂ᴺ/Πρ̂ᵏ` and the exp
symbols are in `P`, so `κ̂₀` is, and `−1 ∉ P`. -/
theorem logRw_undef_W (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    (hcomp : Compat S C) (hCS : ∀ x ∈ C.A, x ∈ S.A)
    {b bf : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {p : ℕ} {c : ExprK K}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some (.log c))
    (h : bstep.logRw cf (e₀.mapC cf.ι).subterms e₀.subterms b p c = .fail .undefined bf) : False := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  unfold bstep.logRw at h
  dsimp only at h
  split at h
  · cases h
  rename_i v hg
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
  rename_i κ hκ
  split at h
  swap
  · unfold BSt.apply at h; split at h <;> cases h
  rename_i w hl
  simp only [BR.fail.injEq] at h
  obtain ⟨rfl, -⟩ := h
  obtain ⟨κ0, hsq, hne, hk0⟩ := logConstAnn_undef hl
  have hm1 : κ0 = -1 := by
    have : (κ0 - 1) * (κ0 + 1) = 0 := by ring_nf; rw [hsq]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact eq_neg_of_add_eq_zero_left h1
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i b₀
  subst he
  have hP : b₀.eval κ'' S X ∈ S.P := hdef _ (List.mem_of_getElem? hn₀)
  obtain ⟨hv, hvv⟩ := W.child hι hn₀ (by simp [ExprK.children]) hg
  have hρ : ∀ j, b.s.T.rad j ∈ W.P.A := fun j => (W.hθ j).2.1
  have hρP : ∀ j, F W.P (b.s.T.rad j) ∈ S.P := fun j => by
    have hA := hCS _ (W.hθ j).2.2.2.2.1
    rw [← (W.hθ j).2.2.2.2.2, hcomp.hE _ hA]; exact S.E_mem _ hA
  obtain ⟨hR0, hR0v⟩ := radProd_memF W.P (vecOf (List.map (fun j => ((denL r : ℚ) * r j).num)
    (List.finRange b.s.n)) b.s.n) hρ (fun j => S.P_ne_zero _ (hρP j))
  have hRP : F W.P (radProdK (vecOf (List.map (fun j => ((denL r : ℚ) * r j).num)
      (List.finRange b.s.n)) b.s.n) b.s.T.rad) ∈ S.P := by
    rw [hR0v, zprod]
    exact Finset.prod_induction _ (· ∈ S.P) (fun a b ha hb => mul_mem_P S ha hb) (one_mem_P S)
      (fun j _ => zpow_mem_P S (hρP j) _)
  have hκe := constOfK_spec hκ
  have hvN := LocalSpecF.pow_mem hv (denL r)
  have hR0ne := S.P_ne_zero _ hRP
  obtain ⟨hRi, hRiv⟩ := inv_mem hR0 hR0ne
  have hκA : LvlK.cst b.s.n κ ∈ W.P.A := by
    rw [hκe, npowB_eq, div_eq_mul_inv]; exact W.P.A.mul_mem hvN.1 hRi
  have hκP : F W.P (LvlK.cst b.s.n κ) ∈ S.P := by
    rw [hκe, npowB_eq, div_eq_mul_inv, F_mul hvN.1 hRi, hvN.2, hRiv, hvv]
    exact mul_mem_P S (npow_mem_P S hP _) (inv_mem_P S hRP)
  have hκ0P : F W.P (LvlK.cst b.s.n κ0) ∈ S.P := by
    rcases hk0 with rfl | ⟨n, hn'⟩
    · exact hκP
    · obtain ⟨hE0, hEP⟩ := prodE_P W _ (exSym_P W hcomp hCS) n
      obtain ⟨hEi, hEiv⟩ := inv_mem hE0 (S.P_ne_zero _ hEP)
      have : LvlK.cst b.s.n κ0 = LvlK.cst b.s.n κ * (LvlK.cst b.s.n
          ((List.filterMap (fun ei => match ei.1 with
            | LedgerE.expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none) b.L.zipIdx).zip n |>.foldr
              (fun en acc => zpowB en.1.2 en.2 * acc) 1))⁻¹ := by
        have hne0 : LvlK.cst b.s.n ((List.filterMap (fun ei => match ei.1 with
            | LedgerE.expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none) b.L.zipIdx).zip n |>.foldr
              (fun en acc => zpowB en.1.2 en.2 * acc) 1) ≠ 0 := fun h0 =>
          S.P_ne_zero _ hEP (by rw [h0, F_zero])
        rw [← hn', map_mul]; field_simp
      rw [this, F_mul hκA hEi, hEiv]
      exact mul_mem_P S hκP (inv_mem_P S hEP)
  rw [hm1, map_neg, map_one] at hκ0P
  have hneg : F W.P (-1 : LvlK K b.s.n) = -1 := by
    rw [F_neg W.P.A.one_mem, F_one]
  rw [hneg] at hκ0P
  exact ExpLog.neg_one_not_mem_P S hκ0P

theorem pushF_fold_ne_undef (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (p : ℕ) (rn : BRun K) :
    ∀ (ws : List (LW K)) (r : BR K₀ K) (bf : BSt K₀ K), (∀ b, r ≠ .fail .undefined b) →
      ws.foldl (pushF cf sub sub0 p rn) r ≠ .fail .undefined bf
  | [], r, bf, hr => hr bf
  | u :: ws, r, bf, hr => by
    rw [List.foldl_cons]
    refine pushF_fold_ne_undef sub sub0 p rn ws _ bf fun b h' => ?_
    unfold pushF at h'
    cases r with
    | go bb =>
      dsimp only at h'
      repeat' (split at h')
      all_goals cases h'
    | _ => exact hr b h'

theorem logRw_fail_st {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b bf : BSt K₀ K} {p : ℕ}
    {c : ExprK K} {w : RefuseC} (h : bstep.logRw cf sub sub0 b p c = .fail w bf) : bf = b := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; rfl) | skip
  all_goals unfold BSt.apply at h; split at h <;> cases h; rfl

/-- A formal zero under `inv`, `zpow` (negative) or `log` is the actual child's value. -/
theorem undef_zero (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {p : ℕ} {node c : ExprK K}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some node) (hc : c ∈ node.children)
    (hg : b.s.get (posOf (e₀.mapC cf.ι).subterms c) = some 0) :
    ∃ node₀, e₀.subterms[p]? = some node₀ ∧ node = node₀.mapC cf.ι ∧
      ∀ c₀ ∈ node₀.children, c = c₀.mapC cf.ι → c₀.eval κ'' S X = 0 := by
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  refine ⟨node₀, hn₀, he, fun c₀ hc₀ hcc => ?_⟩
  subst hcc
  obtain ⟨-, hvv⟩ := W.child hι hn₀ hc₀ hg
  rw [← hvv, F_zero]

theorem undef_inv (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {p : ℕ} {c : ExprK K} {v : LvlK K b.s.n}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some (.inv c)) (hg : b.s.get (posOf (e₀.mapC cf.ι).subterms c) = some v)
    (h0 : v = 0) : False := by
  subst h0
  obtain ⟨node₀, hn₀, he, hz⟩ := undef_zero hι hdef W hn (by simp [ExprK.children]) hg
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i c₀
  exact (hdef _ (List.mem_of_getElem? hn₀) : ExprK.LocalOK κ'' S X (.inv c₀))
    (hz c₀ (by simp [ExprK.children]) he)

theorem undef_zpow (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {p : ℕ} {c : ExprK K} {z : ℤ} {v : LvlK K b.s.n}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some (.zpow c z))
    (hg : b.s.get (posOf (e₀.mapC cf.ι).subterms c) = some v) (h0 : z < 0 ∧ v = 0) : False := by
  obtain ⟨hz0, rfl⟩ := h0
  obtain ⟨node₀, hn₀, he, hz⟩ := undef_zero hι hdef W hn (by simp [ExprK.children]) hg
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i c₀ z₀
  obtain ⟨he, rfl⟩ := he
  exact (hdef _ (List.mem_of_getElem? hn₀) : ExprK.LocalOK κ'' S X (.zpow c₀ z)) hz0
    (hz c₀ (by simp [ExprK.children]) he)

theorem undef_log (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {p : ℕ} {c : ExprK K} {v : LvlK K b.s.n}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some (.log c)) (hg : b.s.get (posOf (e₀.mapC cf.ι).subterms c) = some v)
    (h0 : v = 0) : False := by
  subst h0
  obtain ⟨node₀, hn₀, he, hz⟩ := undef_zero hι hdef W hn (by simp [ExprK.children]) hg
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i c₀
  exact S.P_ne_zero _ (hdef _ (List.mem_of_getElem? hn₀) : ExprK.LocalOK κ'' S X (.log c₀))
    (hz c₀ (by simp [ExprK.children]) he)

theorem apply_ne_undef {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b bf : BSt K₀ K} {p : ℕ}
    {a : AnnC K} {Lg : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a Lg a0 gen ev epos base = .fail .undefined bf) : False := by
  unfold BSt.apply at h; split at h <;> cases h

/-- **No `undefined` refusal at an invariant state.** -/
theorem bstep_undef_W (hι : Function.Injective cf.ι) (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    (hcomp : Compat S C) (hCS : ∀ x ∈ C.A, x ∈ S.A) {rn : BRun K} {b bf : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {p : ℕ}
    (h : bstep cf rn (e₀.mapC cf.ι).subterms e₀.subterms b p = .fail .undefined bf)
    (hWf : hasW bf = false) : False := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (simp only [BR.fail.injEq, reduceCtorEq, false_and] at h; done) | skip
  all_goals first
    | (apply undef_inv hι hdef W <;> assumption)
    | (apply undef_zpow hι hdef W <;> assumption)
    | (apply undef_log hι hdef W <;> assumption)
    | exact logRw_undef_W hι hdef hcomp hCS W ‹_› h
    | exact apply_ne_undef h
    | exact apply_ne_undef (‹BSt.apply _ _ _ _ _ _ _ _ _ _ _ _ = _›.trans h)
    | skip
  -- after a split: the pushes fail only `internal`, or push nothing
  all_goals first
    | exact pushF_fold_ne_undef (cf := cf) _ _ p rn _ _ bf (by intro b h'; cases h') h
    | skip
  all_goals
    have hfold' : List.foldl (pushF cf (e₀.mapC cf.ι).subterms e₀.subterms p rn) _ _ = _ := ‹List.foldl _ _ _ = _›
    first
      | (rename_i bb _
         have hbf := logRw_fail_st h
         subst hbf
         obtain ⟨-, hno⟩ := pushF_fold_noW (cf := cf) _ _ p rn _ _ bf hfold'
         obtain ⟨h1, h2, h3, h4⟩ := hno hWf
         exact logRw_undef_W hι hdef hcomp hCS (W.congr h1 h2 h3 h4) ‹_› h)

end Exits

end Risch.TB.W0
