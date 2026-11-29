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

end Risch.TB.W0
