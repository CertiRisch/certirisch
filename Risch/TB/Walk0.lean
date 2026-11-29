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

end Risch.TB.W0
