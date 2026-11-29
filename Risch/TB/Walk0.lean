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

variable (κ'' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) (Lg : List (LedgerE K))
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

/-- **One shadow step.** -/
def shStep (acc : Sh L) (pa : ℕ × AnnC K) : Sh L :=
  let p := pa.1
  let cnt := acc.ent.length
  let created := epos.getD cnt (p + 1) = p
  match pa.2 with
  | .genL _ => ⟨acc.th ++ [S.Lg (chAct κ'' S X e₀ p)], acc.rd ++ [chAct κ'' S X e₀ p], acc.ent⟩
  | .genE d c _ m =>
    let qv := zsum m (acc.ent.map (·.1))
    let t := (chAct κ'' S X e₀ p - qv + zsum c acc.th) / (d : L)
    ⟨acc.th ++ [t], acc.rd ++ [S.E t], acc.ent⟩
  | .rwE k m =>
    if created then
      ⟨acc.th, acc.rd, acc.ent ++
        [((chAct κ'' S X e₀ p - zsum k acc.th) / ((m.getD cnt 1 : ℤ) : L), s.getD cnt 0)]⟩
    else acc
  | .rwL N k m =>
    if created then
      ⟨acc.th, acc.rd, acc.ent ++
        [(s.getD cnt 0, chAct κ'' S X e₀ p ^ N / (zprd k acc.rd * zprd m (acc.ent.map (·.2))))]⟩
    else acc
  | _ => acc

/-- **The shadow** of a run's annotations. -/
def shadow (anns : List (ℕ × AnnC K)) : Sh L :=
  anns.foldl (shStep κ'' S X e₀ s epos) ⟨[], [], []⟩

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
    (hp : pa.1 ≠ p) :
    shStep κ'' S X e₀ s (epos ++ [p]) acc pa = shStep κ'' S X e₀ s epos acc pa := by
  unfold shStep
  simp only [getD_append_single_ne epos p pa.1 _ hp]

theorem shadow_epos (s : List L) (epos : List ℕ) (p : ℕ) :
    ∀ (anns : List (ℕ × AnnC K)) (acc : Sh L), (∀ pa ∈ anns, pa.1 ≠ p) →
      anns.foldl (shStep κ'' S X e₀ s (epos ++ [p])) acc = anns.foldl (shStep κ'' S X e₀ s epos) acc
  | [], _, _ => rfl
  | pa :: anns, acc, h => by
    rw [List.foldl_cons, List.foldl_cons, shStep_epos κ'' S X e₀ s epos p acc pa
      (h pa (List.mem_cons_self ..))]
    exact shadow_epos s epos p anns _ fun pa' hpa' => h pa' (List.mem_cons_of_mem _ hpa')

theorem shadow_snoc (s : List L) (epos : List ℕ) (anns : List (ℕ × AnnC K)) (pa : ℕ × AnnC K) :
    shadow κ'' S X e₀ s epos (anns ++ [pa]) = shStep κ'' S X e₀ s epos (shadow κ'' S X e₀ s epos anns) pa := by
  unfold shadow; rw [List.foldl_append]; rfl

/-- The shadow after one more visit, with the creation positions kept (`epos' = epos`) or extended by
this visit's position. -/
theorem shadow_step (s : List L) (epos : List ℕ) (anns : List (ℕ × AnnC K)) (p : ℕ) (a : AnnC K)
    (hpos : ∀ pa ∈ anns, pa.1 ≠ p) (new : Bool) :
    shadow κ'' S X e₀ s (if new then epos ++ [p] else epos) (anns ++ [(p, a)]) =
      shStep κ'' S X e₀ s (if new then epos ++ [p] else epos) (shadow κ'' S X e₀ s epos anns) (p, a) := by
  rw [shadow_snoc]
  congr 1
  cases new
  · rfl
  · exact shadow_epos κ'' S X e₀ s epos p anns _ hpos

/-- **The created flag**: with one creation position per entry, a visit creates the next entry iff
its position was just appended. -/
theorem created_iff (epos : List ℕ) (cnt p : ℕ) (h : epos.length = cnt) (new : Bool) :
    ((if new then epos ++ [p] else epos).getD cnt (p + 1) = p) ↔ new = true := by
  cases new
  · simp only [if_false, Bool.false_eq_true, iff_false]
    rw [List.getD_eq_default _ _ (le_of_eq h)]; omega
  · simp only [if_true, iff_true]
    rw [List.getD_append_right _ _ _ _ (le_of_eq h), h, Nat.sub_self]; rfl

/-- The value a new entry gives its symbol: `E(â)` for an exp entry, `Lg(b̂)` for a log entry. -/
def symVal (ent : LedgerE K) (v : L × L) : L :=
  match ent with
  | .expK .. => S.E v.1
  | .logK .. => S.Lg v.2

end Shadow

/-! ## The walk's invariant -/

section WInv

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable (cf : BCfg K₀ K) (κ'' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) (s : List L)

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
    F P (b.s.T.theta j) = (shadow κ'' S X e₀ s b.epos b.anns).th.getD j 0 ∧
    F P (b.s.T.rad j) = (shadow κ'' S X e₀ s b.epos b.anns).rd.getD j 0 ∧
    F P (b.s.T.theta j) ∈ S.A ∧ S.E (F P (b.s.T.theta j)) = F P (b.s.T.rad j)
  hled : ∀ i (hi : i < b.L.length), LvlK.cst b.s.n (b.L[i].a cf.σ) ∈ P.A ∧
    LvlK.cst b.s.n (b.L[i].b cf.σ) ∈ P.A ∧
    F P (LvlK.cst b.s.n (b.L[i].a cf.σ)) = ((shadow κ'' S X e₀ s b.epos b.anns).ent.getD i (0, 0)).1 ∧
    F P (LvlK.cst b.s.n (b.L[i].b cf.σ)) = ((shadow κ'' S X e₀ s b.epos b.anns).ent.getD i (0, 0)).2 ∧
    F P (LvlK.cst b.s.n (b.L[i].a cf.σ)) ∈ S.A ∧
    S.E (F P (LvlK.cst b.s.n (b.L[i].a cf.σ))) = F P (LvlK.cst b.s.n (b.L[i].b cf.σ))
  hsh : ∀ j : Fin b.s.n, b.s.shF j = 0
  hshl : b.s.sh.length = b.s.n
  hlen : (shadow κ'' S X e₀ s b.epos b.anns).th.length = b.s.n ∧
    (shadow κ'' S X e₀ s b.epos b.anns).rd.length = b.s.n ∧
    (shadow κ'' S X e₀ s b.epos b.anns).ent.length = b.L.length

variable {cf κ'' S X e₀ s}

/-- The invariant as the visit lemma's, with the level specialization's own constants as base. -/
theorem WInv.toR {b : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b) (C : CExp L) (hcomp : Compat S C) :
    ∃ I : SpecInvR (constsOf W.P) κ'' e₀ S C X b.s, I.P = W.P := by
  refine ⟨⟨W.P, W.hx, fun c hc => ⟨hc, (constsOf_F W.P hc).2.symm⟩, W.hval, fun j => ?_⟩, rfl⟩
  obtain ⟨h1, h2, -, -, h5, h6⟩ := W.hθ j
  have h0 : (0 : K) ∈ (constsOf W.P).A := (constsOf W.P).A.zero_mem
  refine ⟨h1, h2, hcomp.hA _ h5, ?_⟩
  rw [W.hsh j, F_zero, C.E_zero, mul_one, hcomp.hE _ h5, h6]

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
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {X : L} {e₀ : ExprK K₀} {s : List L}

/-- **A set-shaped visit keeps the invariant**, given the new specialization (with the old one's
constants and generators' values) and the shadow's step (an entry added with its facts, or none). -/
theorem W_set {b : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b) (C : CExp L) (hcomp : Compat S C)
    {p : ℕ} {v : LvlK K b.s.n} (I' : SpecInvR (constsOf W.P) κ'' e₀ S C X (b.s.set p v))
    (hth : ∀ j : Fin b.s.n, F I'.P (b.s.T.theta j) = F W.P (b.s.T.theta j))
    (b' : BSt K₀ K) (hbs : b'.s = b.s.set p v)
    (hsh' : (shadow κ'' S X e₀ s b'.epos b'.anns).th = (shadow κ'' S X e₀ s b.epos b.anns).th ∧
      (shadow κ'' S X e₀ s b'.epos b'.anns).rd = (shadow κ'' S X e₀ s b.epos b.anns).rd)
    (hent : ((shadow κ'' S X e₀ s b'.epos b'.anns).ent = (shadow κ'' S X e₀ s b.epos b.anns).ent ∧
        b'.L = b.L) ∨
      ∃ e vv, (shadow κ'' S X e₀ s b'.epos b'.anns).ent = (shadow κ'' S X e₀ s b.epos b.anns).ent ++ [vv] ∧
        b'.L = b.L ++ [e] ∧ LvlK.cst b.s.n (e.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (e.b cf.σ) ∈ W.P.A ∧
        F W.P (LvlK.cst b.s.n (e.a cf.σ)) = vv.1 ∧ F W.P (LvlK.cst b.s.n (e.b cf.σ)) = vv.2 ∧
        vv.1 ∈ S.A ∧ S.E vv.1 = vv.2) :
    Nonempty (WInv cf κ'' S X e₀ s b') := by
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
      rw [← e1, hθj, hcomp.hE _ h5, h6]
    refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
    · exact hθj.trans (h3.trans (by rw [hsh'.1]))
    · exact hrad.trans (h4.trans (by rw [hsh'.2]))
    · exact hθj ▸ h5
    · exact (congrArg S.E hθj).trans (h6.trans hrad.symm)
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
      · exact (congrArg S.E g2).trans (h6.trans g4.symm)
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
        · exact (congrArg S.E g2).trans (h6.trans g4.symm)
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
        · exact (congrArg S.E (g2.trans hav)).trans (hE.trans (g4.trans hbv).symm)
  · refine ⟨?_, ?_, ?_⟩
    · rw [hsh'.1]; exact W.hlen.1
    · rw [hsh'.2]; exact W.hlen.2.1
    · rcases hent with ⟨he, hL⟩ | ⟨e, vv, he, hL, -⟩
      · rw [he, hL]; exact W.hlen.2.2
      · rw [he, hL, List.length_append, List.length_append, W.hlen.2.2]; rfl

/-- **A push-shaped visit keeps the invariant** (`genL`, `genE` with no shift): the old generators
keep their values, the new one reads `τ` (real), its radical `E(τ)`; the shadow adds both. -/
theorem W_push {b : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b) (C : CExp L) (hcomp : Compat S C)
    {st : StepK K b.s.n} {p : ℕ} {f : LvlK K (b.s.n + 1) → LvlK K (b.s.n + 1)}
    (I' : SpecInvR (constsOf W.P) κ'' e₀ S C X (b.s.push st p 0 f))
    (hth : ∀ j : Fin b.s.n, F I'.P ((b.s.T.snoc st).theta (Fin.castSucc j)) = F W.P (b.s.T.theta j))
    {τ : L} (hτ : F I'.P ((b.s.T.snoc st).theta (Fin.last b.s.n)) = τ) (hτA : τ ∈ S.A)
    (b' : BSt K₀ K) (hbs : b'.s = b.s.push st p 0 f)
    (hsh' : (shadow κ'' S X e₀ s b'.epos b'.anns).th = (shadow κ'' S X e₀ s b.epos b.anns).th ++ [τ] ∧
      (shadow κ'' S X e₀ s b'.epos b'.anns).rd = (shadow κ'' S X e₀ s b.epos b.anns).rd ++ [S.E τ] ∧
      (shadow κ'' S X e₀ s b'.epos b'.anns).ent = (shadow κ'' S X e₀ s b.epos b.anns).ent)
    (hL : b'.L = b.L) : Nonempty (WInv cf κ'' S X e₀ s b') := by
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
      have hrad : F I'.P ((b.s.T.snoc st).rad (Fin.last b.s.n)) = S.E τ := by
        rw [← e1, hτ, hcomp.hE _ hτA]
      refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
      · exact hτ.trans (by rw [hsh'.1, Fin.val_last, List.getD_append_right _ _ _ _ (le_of_eq hthl),
          hthl, Nat.sub_self]; rfl)
      · exact hrad.trans (by rw [hsh'.2.1, Fin.val_last, List.getD_append_right _ _ _ _
          (le_of_eq hrdl), hrdl, Nat.sub_self]; rfl)
      · exact hτ ▸ hτA
      · exact (congrArg S.E hτ).trans hrad.symm
    · intro g1 g2 e1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hθ i
      have hθi := hth i
      have hrad : F I'.P ((b.s.T.snoc st).rad (Fin.castSucc i)) = F W.P (b.s.T.rad i) := by
        rw [← e1, hθi, hcomp.hE _ h5, h6]
      refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
      · exact hθi.trans (h3.trans (by rw [hsh'.1, Fin.val_castSucc,
          List.getD_append _ _ _ _ (by rw [hthl]; exact i.isLt)]))
      · exact hrad.trans (h4.trans (by rw [hsh'.2.1, Fin.val_castSucc,
          List.getD_append _ _ _ _ (by rw [hrdl]; exact i.isLt)]))
      · exact hθi ▸ h5
      · exact (congrArg S.E hθi).trans (h6.trans hrad.symm)
  · intro i hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
    obtain ⟨g1, g2⟩ := hcar _ h1
    obtain ⟨g3, g4⟩ := hcar _ h2
    refine ⟨g1, g3, ?_, ?_, ?_, ?_⟩
    · exact g2.trans (h3.trans (by rw [hsh'.2.2]))
    · exact g4.trans (h4.trans (by rw [hsh'.2.2]))
    · exact g2 ▸ h5
    · exact (congrArg S.E g2).trans (h6.trans g4.symm)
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
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {X : L} {e₀ : ExprK K₀} {s : List L}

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
theorem led_visit {b : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b) (C : CExp L) (hcomp : Compat S C)
    {Lg : List (LedgerE K)}
    (hLg : ∀ ent ∈ Lg, LvlK.cst b.s.n (ent.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (ent.b cf.σ) ∈ W.P.A ∧
      F W.P (LvlK.cst b.s.n (ent.a cf.σ)) ∈ S.A ∧
      S.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ))) :
    ∀ ent ∈ Lg, ent.a cf.σ ∈ (constsOf W.P).A ∧ ent.b cf.σ ∈ (constsOf W.P).A ∧
      F (constsOf W.P) (ent.a cf.σ) ∈ C.A ∧
      FlagIdC C ent (F (constsOf W.P) (ent.a cf.σ)) (F (constsOf W.P) (ent.b cf.σ)) := by
  intro ent hent
  obtain ⟨h1, h2, h3, h4⟩ := hLg ent hent
  rw [(constsOf_F W.P h1).2, (constsOf_F W.P h2).2]
  have hA := hcomp.hA _ h3
  refine ⟨h1, h2, hA, ?_⟩
  have hE : C.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ)) := by
    rw [hcomp.hE _ h3, h4]
  cases ent with
  | logK i c bb ab =>
    cases ab with
    | false => exact hE
    | true =>
      show C.E (2 * _) = _ ^ 2
      rw [two_mul, C.E_add _ hA _ hA, hE, sq]
  | expK => exact hE


/-- `Σ mₗaₗ` is real when every entry's `a` is. -/
theorem combA_real {P0 : Const.LocalSpec (0 : Derivation ℤ K K) L} (σ : List K) :
    ∀ (Lg : List (LedgerE K)), (∀ ent ∈ Lg, ent.a σ ∈ P0.A ∧ F P0 (ent.a σ) ∈ S.A) →
      ∀ m : List ℤ, combA σ Lg m ∈ P0.A ∧ F P0 (combA σ Lg m) ∈ S.A
  | [], _, m => by simp only [combA, List.zip_nil_left, List.foldr_nil]; exact ⟨P0.A.zero_mem, by rw [F_zero]; exact S.A.zero_mem⟩
  | _ :: _, _, [] => by simp only [combA, List.zip_nil_right, List.foldr_nil]; exact ⟨P0.A.zero_mem, by rw [F_zero]; exact S.A.zero_mem⟩
  | ent :: Lg, h, z :: m => by
    obtain ⟨g1, g2⟩ := combA_real σ Lg (fun e he => h e (List.mem_cons_of_mem _ he)) m
    obtain ⟨h1, h2⟩ := h ent List.mem_cons_self
    have hc : combA σ (ent :: Lg) (z :: m) = (z : K) * ent.a σ + combA σ Lg m := by
      simp [combA, List.zip_cons_cons, List.foldr_cons]
    have hza : (z : K) * ent.a σ ∈ P0.A := P0.A.mul_mem (intCast_mem P0.A z) h1
    rw [hc]
    refine ⟨P0.A.add_mem hza g1, ?_⟩
    rw [F_add hza g1, F_mul (intCast_mem P0.A z) h1, F_intCast]
    exact S.A.add_mem (by rw [← zsmul_eq_mul]; exact S.A.zsmul_mem h2 z) g2

/-- A set-shaped annotation that creates nothing leaves the shadow unchanged. -/
theorem shStep_keep (s : List L) (epos : List ℕ) (acc : Sh L) (p : ℕ) (a : AnnC K)
    (ha : ∀ h, a ≠ .genL h) (hb : ∀ d c q m, a ≠ .genE d c q m)
    (hnc : ¬ (epos.getD acc.ent.length (p + 1) = p)) :
    shStep κ'' S X e₀ s epos acc (p, a) = acc := by
  unfold shStep
  cases a with
  | genL h => exact absurd rfl (ha h)
  | genE d c q m => exact absurd rfl (hb d c q m)
  | rwE k m => dsimp only; rw [if_neg hnc]
  | rwL N k m => dsimp only; rw [if_neg hnc]
  | _ => rfl

/-- **One visit before the first witness generator keeps the walk's invariant.** `new` says whether
the visit creates a ledger entry (its position is appended to `epos`); the new entry's constants are
supplied with the shadow's values. -/
theorem apply_W (hι : Function.Injective cf.ι) (C : CExp L) (hcomp : Compat S C)
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b b' : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b) {p : ℕ} {a : AnnC K} {Lg : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {base : List (Piece K × Bool)} (new : Bool)
    (hap : b.apply cf (e₀.mapC cf.ι).subterms e₀.subterms p a Lg a0 gen ev
      (if new then b.epos ++ [p] else b.epos) base = .go b')
    (ha : ∀ u h, a ≠ .genW u h) (hgL : ∀ h, a = .genL h → h = 0)
    (hpos : ∀ pa ∈ b.anns, pa.1 ≠ p) (hepos : b.epos.length = b.L.length)
    (hLg : (new = false ∧ Lg = b.L) ∨ (new = true ∧ ∃ e vv, Lg = b.L ++ [e] ∧
      (shStep κ'' S X e₀ s (b.epos ++ [p]) (shadow κ'' S X e₀ s b.epos b.anns) (p, a)).ent =
        (shadow κ'' S X e₀ s b.epos b.anns).ent ++ [vv] ∧
      (shStep κ'' S X e₀ s (b.epos ++ [p]) (shadow κ'' S X e₀ s b.epos b.anns) (p, a)).th =
        (shadow κ'' S X e₀ s b.epos b.anns).th ∧
      (shStep κ'' S X e₀ s (b.epos ++ [p]) (shadow κ'' S X e₀ s b.epos b.anns) (p, a)).rd =
        (shadow κ'' S X e₀ s b.epos b.anns).rd ∧
      LvlK.cst b.s.n (e.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (e.b cf.σ) ∈ W.P.A ∧
      F W.P (LvlK.cst b.s.n (e.a cf.σ)) = vv.1 ∧ F W.P (LvlK.cst b.s.n (e.b cf.σ)) = vv.2 ∧
      vv.1 ∈ S.A ∧ S.E vv.1 = vv.2)) :
    Nonempty (WInv cf κ'' S X e₀ s b') ∧ b'.epos.length = b'.L.length := by
  obtain ⟨hv, hanns, hLb'⟩ := apply_fields hap
  have hep := apply_epos hap
  have hcnt : (shadow κ'' S X e₀ s b.epos b.anns).ent.length = b.L.length := W.hlen.2.2
  -- the ledger the visit reads, with its facts
  have hLfacts : ∀ ent ∈ Lg, LvlK.cst b.s.n (ent.a cf.σ) ∈ W.P.A ∧
      LvlK.cst b.s.n (ent.b cf.σ) ∈ W.P.A ∧ F W.P (LvlK.cst b.s.n (ent.a cf.σ)) ∈ S.A ∧
      S.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ)) := by
    have hold : ∀ ent ∈ b.L, LvlK.cst b.s.n (ent.a cf.σ) ∈ W.P.A ∧
        LvlK.cst b.s.n (ent.b cf.σ) ∈ W.P.A ∧ F W.P (LvlK.cst b.s.n (ent.a cf.σ)) ∈ S.A ∧
        S.E (F W.P (LvlK.cst b.s.n (ent.a cf.σ))) = F W.P (LvlK.cst b.s.n (ent.b cf.σ)) := by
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
  obtain ⟨I, hIP⟩ := W.toR C hcomp
  have hP0 : ∀ c₀, cf.ι c₀ ∈ (constsOf W.P).A ∧ F (constsOf W.P) (cf.ι c₀) = κ'' c₀ := fun c₀ => by
    obtain ⟨h1, h2⟩ := W.hconst c₀
    exact ⟨h1, (constsOf_F W.P h1).2.trans h2⟩
  have hshA : ∀ j, b.s.shF j ∈ (constsOf W.P).A ∧ F (constsOf W.P) (b.s.shF j) ∈ C.A := fun j => by
    rw [W.hsh j]; exact ⟨(constsOf W.P).A.zero_mem, by rw [F_zero]; exact C.A.zero_mem⟩
  have hnew : ∀ h', a = .genL h' → h' ∈ (constsOf W.P).A ∧ F (constsOf W.P) h' ∈ C.A := by
    intro h' ha'
    rw [hgL h' ha']; exact ⟨(constsOf W.P).A.zero_mem, by rw [F_zero]; exact C.A.zero_mem⟩
  have hthA : ∀ j, F W.P (b.s.T.theta j) ∈ S.A := fun j => (W.hθ j).2.2.2.2.1
  have hzθ : ∀ k : List ℤ, (zcomb (vecOf k b.s.n) fun j => F W.P (b.s.T.theta j)) ∈ S.A := fun k =>
    S.A.sum_mem fun j _ => by rw [← zsmul_eq_mul]; exact S.A.zsmul_mem (hthA j) _
  have hzsh : ∀ k : List ℤ, F (constsOf W.P) (zcomb (vecOf k b.s.n) b.s.shF) = 0 := fun k => by
    have : zcomb (vecOf k b.s.n) b.s.shF = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [W.hsh j, mul_zero]
    rw [this, F_zero]
  have hLreal : ∀ ent ∈ Lg, ent.a cf.σ ∈ (constsOf W.P).A ∧ F (constsOf W.P) (ent.a cf.σ) ∈ S.A :=
    fun ent hent => ⟨(hLfacts ent hent).1, by
      rw [(constsOf_F W.P (hLfacts ent hent).1).2]; exact (hLfacts ent hent).2.2.1⟩
  have hrwL : ∀ N k m b₀, a = .rwL N k m → e₀.subterms[p]? = some (.log b₀) →
      rwLComb (P0 := constsOf W.P) I.P cf.σ Lg k m ∈ S.A ∨
        rwLComb (P0 := constsOf W.P) I.P cf.σ Lg k m = (N : L) * S.Lg (b₀.eval κ'' S X) := by
    intro N k m b₀ _ _
    left
    unfold rwLComb
    rw [hIP, hzsh k, sub_zero]
    exact S.A.add_mem (hzθ k) (combA_real cf.σ Lg hLreal m).2
  generalize hs' : b'.s = s' at hv
  have hV := (visitC_ok ha hv).2
  obtain ⟨I', ⟨hnle, hth⟩, hnθ⟩ := SpecInvR.visit hι hcomp hdef hP0 (led_visit W C hcomp hLfacts) hV
    W.hshl hshA hnew I hrwL
  rw [hIP] at hth hnθ
  have hshb' : shadow κ'' S X e₀ s b'.epos b'.anns =
      shStep κ'' S X e₀ s (if new then b.epos ++ [p] else b.epos)
        (shadow κ'' S X e₀ s b.epos b.anns) (p, a) := by
    rw [hep, hanns]; exact shadow_step κ'' S X e₀ s b.epos b.anns p a hpos new
  -- the epos invariant
  have hepos' : b'.epos.length = b'.L.length := by
    rw [hep, hLb']
    rcases hLg with ⟨rfl, rfl⟩ | ⟨rfl, e, vv, rfl, -⟩
    · exact hepos
    · simp [hepos]
  refine ⟨?_, hepos'⟩
  -- a set-shaped visit: the shadow's generators unchanged; its entries unchanged or one more
  have hkeep : (∀ h, a ≠ .genL h) → (∀ d c q m, a ≠ .genE d c q m) →
      ((shadow κ'' S X e₀ s b'.epos b'.anns).th = (shadow κ'' S X e₀ s b.epos b.anns).th ∧
        (shadow κ'' S X e₀ s b'.epos b'.anns).rd = (shadow κ'' S X e₀ s b.epos b.anns).rd) ∧
      (((shadow κ'' S X e₀ s b'.epos b'.anns).ent = (shadow κ'' S X e₀ s b.epos b.anns).ent ∧
          b'.L = b.L) ∨
        ∃ e vv, (shadow κ'' S X e₀ s b'.epos b'.anns).ent =
            (shadow κ'' S X e₀ s b.epos b.anns).ent ++ [vv] ∧
          b'.L = b.L ++ [e] ∧ LvlK.cst b.s.n (e.a cf.σ) ∈ W.P.A ∧ LvlK.cst b.s.n (e.b cf.σ) ∈ W.P.A ∧
          F W.P (LvlK.cst b.s.n (e.a cf.σ)) = vv.1 ∧ F W.P (LvlK.cst b.s.n (e.b cf.σ)) = vv.2 ∧
          vv.1 ∈ S.A ∧ S.E vv.1 = vv.2) := by
    intro hnL hnE
    rw [hshb', hLb']
    rcases hLg with ⟨rfl, rfl⟩ | ⟨rfl, e, vv, rfl, h1, h2, h3, h4⟩
    · have hnc : ¬ (b.epos.getD (shadow κ'' S X e₀ s b.epos b.anns).ent.length (p + 1) = p) := by
        rw [hcnt, ← hepos]
        exact fun h' => by simpa using (created_iff b.epos b.epos.length p rfl false).mp h'
      simp only [if_false, Bool.false_eq_true]
      rw [shStep_keep s b.epos _ p a hnL hnE hnc]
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
    · refine W_push W C hcomp I' (fun j => hth j) hτ (S.Lg_mem _ hP) b' hs' ?_ (hLb'.trans hLL)
      rw [hshb']
      simp [shStep, hch, S.E_Lg _ hP]
    · cases h
  case genE b₁ vb d c q m hn hb hd hlen hq =>
    have hnf := hnonew.2 d c q m rfl
    subst hnf
    obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
    cases node₀ <;> simp [ExprK.mapC] at he
    rename_i b₀
    subst he
    have hAS : b₀.eval κ'' S X ∈ S.A := hdef _ (List.mem_of_getElem? hn₀)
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
    have hcr := comb_read W.P cf.σ b.L (shadow κ'' S X e₀ s b.epos b.anns).ent hcnt
      (fun i hi => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
        refine ⟨h1, h2, h3, h4, ?_⟩
        rw [← h4, ← h6]; exact S.P_ne_zero _ (S.E_mem _ h5)) m
    have hqv : F (constsOf W.P) q = zsum m ((shadow κ'' S X e₀ s b.epos b.anns).ent.map (·.1)) := by
      rw [hqc, (constsOf_F W.P hcr.1).2, hcr.2.1]
    have hzc : (zcomb (vecOf c b.s.n) fun j => F W.P (b.s.T.theta j)) =
        zsum c (shadow κ'' S X e₀ s b.epos b.anns).th := by
      rw [← zcomb_vecOf c _ hlen.1 W.hlen.1]
      congr 1; funext j; exact (W.hθ j).2.2.1
    have hqA : F (constsOf W.P) q ∈ S.A := by
      rw [hqc]; exact (combA_real cf.σ b.L (fun ent hent => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
        obtain ⟨h1, -, -, -, h5, -⟩ := W.hled i hi
        exact ⟨h1, by rw [(constsOf_F W.P h1).2]; exact h5⟩) m).2
    have hτA : (b₀.eval κ'' S X - F (constsOf W.P) q +
        zcomb (vecOf c b.s.n) fun j => F W.P (b.s.T.theta j)) / (d : L) ∈ S.A :=
      hdiv _ (S.A.add_mem (S.A.sub_mem hAS hqA) (hzθ c)) d (Nat.pos_of_ne_zero hd)
    refine W_push W C hcomp I' (fun j => hth j) hτ hτA b' hs' ?_ hLb'
    rw [hshb']
    simp only [Bool.false_eq_true, ite_false, shStep, hch]
    rw [hqv, hzc]
    simp
  all_goals
    exact W_set W C hcomp I' (fun j => hth j) b' hs'
      (hkeep (by intro h hh; cases hh) (by intro d c q m hh; cases hh)).1
      (hkeep (by intro h hh; cases hh) (by intro d c q m hh; cases hh)).2

end Dispatch

/-! ## The builder's steps before the first witness generator -/

section BStepW

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {X : L} {e₀ : ExprK K₀} {s : List L}

/-- The invariant only reads a state's checker state, annotations, ledger and creation positions. -/
def WInv.congr {b b₂ : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b) (hs : b₂.s = b.s) (ha : b₂.anns = b.anns)
    (hL : b₂.L = b.L) (he : b₂.epos = b.epos) : WInv cf κ'' S X e₀ s b₂ := by
  obtain ⟨s₂, a₂, L₂, e₂, i₂, g₂, v₂, m₂, B₂⟩ := b₂
  simp only at hs ha hL he
  subst hs ha hL he
  exact ⟨W.P, W.hx, W.hconst, W.hsym, W.hval, W.hθ, W.hled, W.hsh, W.hshl, W.hlen⟩

/-- A child's value is the actual value of the input's child. -/
theorem WInv.child (hι : Function.Injective cf.ι) {b : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b)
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

/-- **A new exp entry** (`newE`): its constant `(q + Σkh)/d` reads `(b̂ − Σkθ̂)/d`, the shadow's value,
and its symbol `E` of it (by the symbol values' rule). -/
theorem newE_W (hι : Function.Injective cf.ι) (C : CExp L) (hcomp : Compat S C)
    (hdiv : ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A)
    (hdef : ∀ s' ∈ e₀.subterms, s'.LocalOK κ'' S X)
    {b b' : BSt K₀ K} (W : WInv cf κ'' S X e₀ s b) (hep : b.epos.length = b.L.length)
    {p : ℕ} (hpos : ∀ pa ∈ b.anns, pa.1 ≠ p) {c : ExprK K}
    (hn : (e₀.mapC cf.ι).subterms[p]? = some (.exp c)) {v : LvlK K b.s.n}
    (hg : b.s.get (posOf (e₀.mapC cf.ι).subterms c) = some v) {k : List ℤ} (hk : k.length = b.s.n)
    {q : K} (hq : constOfK (v - combZ (vecOf k b.s.n) b.s.T.theta) = some q) (d : ℕ)
    {m : List ℤ} (hm : m.getD b.L.length 1 = (d : ℤ)) {a : K} (ha : a = (q + b.s.shK k) / (d : K))
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {base : List (Piece K × Bool)}
    (hap : b.apply cf (e₀.mapC cf.ι).subterms e₀.subterms p (.rwE k m)
      (b.L ++ [.expK b.L.length a]) a0 gen ev (b.epos ++ [p]) base = .go b')
    (hR : s.getD b.L.length 0 = S.E ((chAct κ'' S X e₀ p -
      zsum k (shadow κ'' S X e₀ s b.epos b.anns).th) / (d : L))) :
    Nonempty (WInv cf κ'' S X e₀ s b') ∧ b'.epos.length = b'.L.length := by
  have _ : CharZero L := (RingHom.charZero_iff κ''.injective).mp inferInstance
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i b₀
  subst he
  have hAS : b₀.eval κ'' S X ∈ S.A := hdef _ (List.mem_of_getElem? hn₀)
  have hch : chAct κ'' S X e₀ p = b₀.eval κ'' S X := by simp only [chAct, getD_of_getElem?K hn₀]
  obtain ⟨hv, hvv⟩ := W.child hι hn₀ (by simp [ExprK.children]) hg
  have hθ : ∀ j, b.s.T.theta j ∈ W.P.A := fun j => (W.hθ j).1
  obtain ⟨hz, hzv⟩ := combZ_memF W.P (vecOf k b.s.n) hθ
  have hzc : (zcomb (vecOf k b.s.n) fun j => F W.P (b.s.T.theta j)) =
      zsum k (shadow κ'' S X e₀ s b.epos b.anns).th := by
    rw [← zcomb_vecOf k _ hk W.hlen.1]
    congr 1; funext j; exact (W.hθ j).2.2.1
  have hqe : LvlK.cst b.s.n q = v - combZ (vecOf k b.s.n) b.s.T.theta := constOfK_spec hq
  have hq0 : LvlK.cst b.s.n q ∈ W.P.A := by rw [hqe]; exact W.P.A.sub_mem hv hz
  have hqF : F W.P (LvlK.cst b.s.n q) = chAct κ'' S X e₀ p - zsum k (shadow κ'' S X e₀ s b.epos b.anns).th := by
    rw [hqe, F_sub hv hz, hvv, hzv, hzc, hch]
  have hsh0 : b.s.shK k = 0 := shK_zero W.hsh W.hshl k hk
  have hcnt : (shadow κ'' S X e₀ s b.epos b.anns).ent.length = b.L.length := W.hlen.2.2
  -- the entry's constant
  have haF : LvlK.cst b.s.n a ∈ W.P.A ∧
      F W.P (LvlK.cst b.s.n a) = (chAct κ'' S X e₀ p - zsum k (shadow κ'' S X e₀ s b.epos b.anns).th) / (d : L) := by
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
  have hvvA : (chAct κ'' S X e₀ p - zsum k (shadow κ'' S X e₀ s b.epos b.anns).th) / (d : L) ∈ S.A := by
    refine div_mem_S hdiv ?_ d
    rw [hch, ← hzc]
    exact S.A.sub_mem hAS (S.A.sum_mem fun j _ => by
      rw [← zsmul_eq_mul]; exact S.A.zsmul_mem (W.hθ j).2.2.2.2.1 _)
  refine apply_W hι C hcomp hdiv hdef W true (by exact hap) (fun u h hh => by cases hh)
    (fun h hh => by cases hh) hpos hep (.inr ⟨rfl, .expK b.L.length a,
      ((chAct κ'' S X e₀ p - zsum k (shadow κ'' S X e₀ s b.epos b.anns).th) / (d : L),
        s.getD b.L.length 0), rfl, ?_, ?_, ?_, ?_⟩)
  all_goals
    have hcr : (b.epos ++ [p]).getD b.L.length (p + 1) = p :=
      (created_iff b.epos _ p hep true).mpr rfl
  · simp only [shStep, hcnt, hcr, ite_true, hm, Int.cast_natCast]
  · simp only [shStep, hcnt, hcr, ite_true]
  · simp only [shStep, hcnt, hcr, ite_true]
  · obtain ⟨hs1, hs2⟩ := W.hsym b.L.length
    refine ⟨haF.1, hs1, haF.2, hs2, hvvA, ?_⟩
    exact hR.symm

end BStepW

end Risch.TB.W0
