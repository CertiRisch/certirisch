import Risch.S2b.CompleteOn
import Risch.S2b.RadDyn
import Risch.S2b.RadFree
import Risch.FF.Canon
/-!
# ADR 0064 §16.6: the W spike (the lead, 2026-12-12: time-boxed, on W's risk)

The mirrored walk: the input evaluated a second time, over the free tower, in the structured ring
`R = LvlK K' n [σ_D]`, with values as pairs `(A, B)`. The inclusion `ι_R` (`RP.emb`) is compared with
the checker's `top`. It is run on five inputs (equal on all five), with one negative control (a
perturbed mirror: not equal). Then the simulation lemma is started: `ι_R` is a ring map; the value
invariant `Rel` is kept by `·`, `+`, `⁻¹`, constants and `up`; the split of a constant over `σ_D` is
exact (`split_eval`). Compiles against `main` with no `sorry`.
-/

namespace Risch.S2b.Mirror
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.S2b.RadDyn

/-- `FQ.otherSubD` with a computable structure (same carrier). -/
def subD (m : ℕ) (D : List ℕ) : Subfield (FQ m) where
  carrier := {y | y ∈ FQ.otherSubD m D}
  mul_mem' := fun ha hb => (FQ.otherSubD m D).mul_mem ha hb
  one_mem' := (FQ.otherSubD m D).one_mem
  add_mem' := fun ha hb => (FQ.otherSubD m D).add_mem ha hb
  zero_mem' := (FQ.otherSubD m D).zero_mem
  neg_mem' := fun ha => (FQ.otherSubD m D).neg_mem ha
  inv_mem' := fun _ ha => (FQ.otherSubD m D).inv_mem ha

theorem subD_eq (m : ℕ) (D : List ℕ) : subD m D = FQ.otherSubD m D := by ext; rfl

abbrev KF (m : ℕ) (D : List ℕ) := ↥(subD m D)

def repT : FQRep := fun x => Risch.FF.repCanon x

def toKF (rep : FQRep) {m : ℕ} (D : List ℕ) (y : FQ m) : Option (KF m D) :=
  if h : ∀ v ∈ D, freeOfVar rep v y = true then some ⟨y, freeOfVar_memOtherD rep D h⟩ else none


variable {m : ℕ} {D : List ℕ}

/-! ## The structured ring `R = LvlK K' n [σ_D]` (sparse, exponent vectors aligned with `D`) -/

abbrev RP (m : ℕ) (D : List ℕ) (n : ℕ) := List (List ℕ × LvlK (KF m D) n)

def RP.norm {n : ℕ} (p : RP m D n) : RP m D n :=
  (p.foldl (fun (acc : RP m D n) t =>
    match acc.find? (·.1 = t.1) with
    | some _ => acc.map fun u => if u.1 = t.1 then (u.1, u.2 + t.2) else u
    | none => acc ++ [t]) []).filter (·.2 ≠ 0)
def RP.c {n : ℕ} (a : LvlK (KF m D) n) : RP m D n := [(D.map fun _ => 0, a)]
def RP.add {n : ℕ} (p q : RP m D n) : RP m D n := p ++ q
def RP.neg {n : ℕ} (p : RP m D n) : RP m D n := p.map fun t => (t.1, -t.2)
def RP.mul {n : ℕ} (p q : RP m D n) : RP m D n :=
  p.flatMap fun s => q.map fun t => (List.zipWith (· + ·) s.1 t.1, s.2 * t.2)
def RP.pow {n : ℕ} (p : RP m D n) : ℕ → RP m D n
  | 0 => RP.c 1
  | k + 1 => RP.mul (RP.pow p k) p
def RP.up {n : ℕ} (p : RP m D n) : RP m D (n + 1) := p.map fun t => (t.1, LvlK.up t.2)

/-- The inclusion `ι_R : R → LvlK (FQ m) n`: `σ_v ↦ cst (fvar v)`, coefficients by `mapF`. -/
def RP.emb {n : ℕ} (p : RP m D n) : LvlK (FQ m) n :=
  (p.map fun t => LvlK.cst n (((D.zip t.1).map fun ve =>
      (if h : ve.1 < m + 1 then FQ.fvar m ⟨ve.1, h⟩ else 0) ^ ve.2).prod) *
    LvlK.mapF (subD m D).subtype n t.2).sum

/-! ## Constants of `FQ m` written over `σ_D` -/

def spToFQ : SP → FQ m
  | .c z => (z : FQ m)
  | .p w ts => spToFQT w ts
where spToFQT (w : ℕ) : List (ℕ × SP) → FQ m
  | [] => 0
  | (e, a) :: ts => (if h : w < m + 1 then FQ.fvar m ⟨w, h⟩ else 0) ^ e * spToFQ a + spToFQT w ts

/-- An `SP` written as a polynomial in the variables `D` with `SP` coefficients. -/
def splitSP (D : List ℕ) : SP → List (List ℕ × SP)
  | .c z => [(D.map fun _ => 0, .c z)]
  | .p w ts => splitT w ts
where splitT (w : ℕ) : List (ℕ × SP) → List (List ℕ × SP)
  | [] => []
  | (e, a) :: ts =>
    (match D.idxOf? w with
      | some i => (splitSP D a).map fun t => (t.1.modify i (· + e), t.2)
      | none => (splitSP D a).map fun t => (t.1, SP.p w [(e, t.2)])) ++ splitT w ts

def constRP (rep : FQRep) (n : ℕ) (y : FQ m) : Option (RP m D n × RP m D n) := do
  let r ← FQOps.rep? rep y
  let f := fun (s : SP) => ((splitSP D s).mapM fun t =>
    (toKF rep D (spToFQ (m := m) t.2)).map fun c => (t.1, LvlK.cst n c))
  let a ← f r.n.val
  let b ← f r.d.val
  pure (RP.norm a, RP.norm b)

/-- A pair free of `σ_D`, as an element of the free tower. -/
def RP.descend {n : ℕ} (ab : RP m D n × RP m D n) : Option (LvlK (KF m D) n) :=
  let deg0 := fun (p : RP m D n) => p.all fun t => t.1.all (· = 0)
  let a := RP.norm ab.1
  let b := RP.norm ab.2
  if deg0 a && deg0 b then
    some ((a.map (·.2)).sum / (b.map (·.2)).sum) else none

/-! ## The mirrored walk -/

structure MSt (m : ℕ) (D : List ℕ) where
  n : ℕ
  T : TowerK (KF m D) n
  val : List (ℕ × (RP m D n × RP m D n))

def MSt.get (s : MSt m D) (p : ℕ) : Option (RP m D s.n × RP m D s.n) := (s.val.find? (·.1 = p)).map (·.2)
def MSt.set (s : MSt m D) (p : ℕ) (v : RP m D s.n × RP m D s.n) : MSt m D := ⟨s.n, s.T, s.val ++ [(p, v)]⟩
def pmul {n : ℕ} (a b : RP m D n × RP m D n) : RP m D n × RP m D n := (RP.mul a.1 b.1, RP.mul a.2 b.2)
def padd {n : ℕ} (a b : RP m D n × RP m D n) : RP m D n × RP m D n :=
  (RP.add (RP.mul a.1 b.2) (RP.mul b.1 a.2), RP.mul a.2 b.2)
def pc {n : ℕ} (a : LvlK (KF m D) n) : RP m D n × RP m D n := (RP.c a, RP.c 1)
def pinv {n : ℕ} (a : RP m D n × RP m D n) : RP m D n × RP m D n := (a.2, a.1)
def pzpow {n : ℕ} (a : RP m D n × RP m D n) (z : ℤ) : RP m D n × RP m D n :=
  if 0 ≤ z then (RP.pow a.1 z.toNat, RP.pow a.2 z.toNat) else (RP.pow a.2 z.natAbs, RP.pow a.1 z.natAbs)

def MSt.push (s : MSt m D) (st : StepK (KF m D) s.n) (p : ℕ)
    (f : RP m D (s.n + 1) × RP m D (s.n + 1)) : MSt m D :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, (pv.2.1.up, pv.2.2.up))) ++ [(p, f)]⟩

/-- One mirrored visit (values only; the run's checks are not repeated). -/
def mvisit (rep : FQRep) (σ : List (FQ m)) (L : List (LedgerE (FQ m))) (sub : List (ExprK (FQ m)))
    (s : MSt m D) (p : ℕ) (a : AnnC (FQ m)) : Option (MSt m D) := do
  let node ← sub[p]?
  let ch (c : ExprK (FQ m)) := s.get (posOf sub c)
  match node, a with
  | .x, .plain => pure (s.set p (pc (LvlK.x s.n)))
  | .cst c, .plain => pure (s.set p (← constRP rep s.n c))
  | .add b c, .plain => pure (s.set p (padd (← ch b) (← ch c)))
  | .mul b c, .plain => pure (s.set p (pmul (← ch b) (← ch c)))
  | .neg b, .plain => do let v ← ch b; pure (s.set p (RP.neg v.1, v.2))
  | .inv b, .plain => pure (s.set p (pinv (← ch b)))
  | .zpow b z, .plain => pure (s.set p (pzpow (← ch b) z))
  | .log b, .genL h => do
      let v ← RP.descend (← ch b)
      if hv : v = 0 then none else
      let hc ← constRP rep (s.n + 1) h
      pure (s.push (.log v hv) p (padd (pc (LvlK.t s.n)) (RP.neg hc.1, hc.2)))
  | .exp b, .genE d c q mm => do
      let v ← RP.descend (← ch b)
      let qk ← toKF rep D q
      let arg := (v - LvlK.cst s.n qk + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK (KF m D) s.n)
      let cb ← constRP rep (s.n + 1) (combB σ L mm)
      let corr := pmul (pc (LvlK.up (radProdK (fun j => - vecOf c s.n j) s.T.rad))) cb
      pure (s.push (.exp arg) p (pmul (pc (npowB (LvlK.t s.n) d)) corr))
  | .exp _, .rwE k mm => do
      let cb ← constRP rep s.n (combB σ L mm)
      pure (s.set p (pmul (pc (radProdK (vecOf k s.n) s.T.rad)) cb))
  | .log _, .rwL N k mm => do
      let lam ← constRP rep s.n ((combA σ L mm - 0) / (N : FQ m))
      pure (s.set p (padd (pc (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta)) lam))
  | _, _ => none

def mwalk (rep : FQRep) (σ : List (FQ m)) (L : List (LedgerE (FQ m))) (sub : List (ExprK (FQ m)))
    (vs : List (ℕ × AnnC (FQ m))) : Option (MSt m D) :=
  vs.foldlM (fun s pa => mvisit rep σ L sub s pa.1 pa.2) ⟨0, .base, []⟩

/-! ## The spike: the mirror maps to the checker's `top` -/

abbrev E0 := ExprK (FQ 0)
def q (a : ℤ) (b : ℕ := 1) : E0 := .cst (((a : ℚ) / b : ℚ) : FQ 0)
def ex2 : E0 := .exp (.mul .x .x)
def rt (a : ℤ) (b : ℕ) (c : ℤ) : E0 := .exp (.mul (q a b) (.log (q c)))

/-- Build, check, split; mirror the walk over the free tower; compare `ι_R(A)/ι_R(B)` with `top`.
Returns (dependent variables, mirrored level, the comparison). -/
def spike (e₀ : E0) (perturb : Bool := false) : String :=
  let cf := cfFQ repT 0 (nEL e₀)
  match (towerBuilderFQ 0).build repT e₀ with
  | .error _ => "build refused"
  | .ok c =>
    match repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
    | .error e => s!"check: {e}"
    | .ok o =>
      let (free, deps) := splitLedger cf.σ o.ledger
      match gensOf o.ledger free deps with
      | none => "no gens"
      | some (_, ders) =>
        let D := ders.map fun d => symVar 0 d.j
        let sub := (e₀.mapC cf.ι).subterms
        match mwalk (m := 0 + nEL e₀) (D := D) repT cf.σ o.ledger sub c.visit with
        | none => s!"mirror failed (D = {D})"
        | some st =>
          match st.get (sub.length - 1) with
          | none => "no top in the mirror"
          | some ab =>
            if h : o.n = st.n then
              let t : LvlK (FQ (0 + nEL e₀)) st.n := h ▸ o.top
              let v : LvlK (FQ (0 + nEL e₀)) st.n := (if perturb then 2 else 1) * (RP.emb ab.1 / RP.emb ab.2)
              let eq : Bool := @decide (v = t) (instDecidableEqLvlK (FQ (0 + nEL e₀)) st.n v t)
              s!"D = {D}, level {o.n}, monomials {ab.1.length}/{ab.2.length}, mirror = top: {eq}"
            else s!"levels differ {st.n} {o.n}"

-- √2·e^{x²}
#eval spike (.mul (rt 1 2 2) ex2)
-- e^{x²}/(x − √2)
#eval spike (.mul ex2 (.inv (.add .x (.neg (rt 1 2 2)))))
-- 1/(x − √2)
#eval spike (.inv (.add .x (.neg (rt 1 2 2))))
-- e^{x²}/(1 + √2)
#eval spike (.mul ex2 (.inv (.add (q 1) (rt 1 2 2))))
-- √2·√3·e^{x²}
#eval spike (.mul (.mul (rt 1 2 2) (rt 1 2 3)) ex2)

-- negative control: a perturbed mirror is not `top`
#eval spike (.mul ex2 (.inv (.add .x (.neg (rt 1 2 2))))) true

/-! ## The simulation lemma (started): `ι_R` is a ring map on the structured ring -/

section Lemma

/-- The monomial `Π σ_v^{e_v}` in `FQ m`. -/
def mono (D : List ℕ) (e : List ℕ) : FQ m :=
  ((D.zip e).map fun ve => (if h : ve.1 < m + 1 then FQ.fvar m ⟨ve.1, h⟩ else 0) ^ ve.2).prod

theorem emb_eq {n : ℕ} (p : RP m D n) :
    RP.emb p = (p.map fun t => LvlK.cst n (mono D t.1) * LvlK.mapRH (subD m D).subtype n t.2).sum := by
  unfold RP.emb mono; rw [LvlK.mapRH_coe]

theorem emb_add {n : ℕ} (p q : RP m D n) : RP.emb (RP.add p q) = RP.emb p + RP.emb q := by
  simp [RP.add, emb_eq, List.map_append, List.sum_append]

theorem emb_neg {n : ℕ} (p : RP m D n) : RP.emb (RP.neg p) = - RP.emb p := by
  simp only [RP.neg, emb_eq, List.map_map, Function.comp_def, map_neg, mul_neg]
  induction p with
  | nil => simp
  | cons t p ih => simp [ih]; ring

theorem mono_zeros (D : List ℕ) : mono (m := m) D (List.replicate D.length 0) = 1 := by
  unfold mono; induction D with
  | nil => rfl
  | cons v D ih => simpa [List.replicate_succ] using ih

theorem emb_c {n : ℕ} (a : LvlK (KF m D) n) : RP.emb (RP.c a) = LvlK.mapRH (subD m D).subtype n a := by
  simp [RP.c, emb_eq, mono_zeros]

theorem mono_add (D : List ℕ) : ∀ (e₁ e₂ : List ℕ), e₁.length = D.length → e₂.length = D.length →
    mono (m := m) D (List.zipWith (· + ·) e₁ e₂) = mono D e₁ * mono D e₂ := by
  induction D with
  | nil => intro e₁ e₂ h₁ h₂; simp [mono]
  | cons v D ih =>
    intro e₁ e₂ h₁ h₂
    cases e₁ with
    | nil => simp at h₁
    | cons a e₁ =>
      cases e₂ with
      | nil => simp at h₂
      | cons b e₂ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
        have := ih e₁ e₂ h₁ h₂
        simp only [mono, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.prod_cons] at this ⊢
        rw [this, pow_add]; ring

/-- Exponent vectors of the right length. -/
def RP.WF {n : ℕ} (p : RP m D n) : Prop := ∀ t ∈ p, t.1.length = D.length

theorem sum_row {n : ℕ} (s : List ℕ × LvlK (KF m D) n) (hs : s.1.length = D.length) :
    ∀ q : RP m D n, q.WF →
    (q.map fun t => LvlK.cst n (mono D (List.zipWith (· + ·) s.1 t.1)) *
        LvlK.mapRH (subD m D).subtype n (s.2 * t.2)).sum =
      LvlK.cst n (mono D s.1) * LvlK.mapRH (subD m D).subtype n s.2 *
        (q.map fun t => LvlK.cst n (mono D t.1) * LvlK.mapRH (subD m D).subtype n t.2).sum
  | [], _ => by simp
  | t :: q, hq => by
    have ht : t.1.length = D.length := hq t (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    rw [sum_row s hs q (fun u hu => hq u (List.mem_cons_of_mem _ hu)), mono_add D s.1 t.1 hs ht, map_mul,
      map_mul]
    ring

theorem emb_mul {n : ℕ} (p q : RP m D n) (hp : p.WF) (hq : q.WF) :
    RP.emb (RP.mul p q) = RP.emb p * RP.emb q := by
  induction p with
  | nil => simp [RP.mul, emb_eq]
  | cons s p ih =>
    have hs : s.1.length = D.length := hp s (List.mem_cons_self ..)
    have ih' := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
    simp only [RP.mul, List.flatMap_cons, emb_eq, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih' ⊢
    rw [ih', add_mul, List.map_map, Function.comp_def]
    simp only
    rw [sum_row s hs q hq]

theorem emb_up {n : ℕ} (p : RP m D n) : RP.emb (RP.up p) = LvlK.up (RP.emb p) := by
  simp only [RP.up, emb_eq, List.map_map, Function.comp_def, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [map_mul]
  congr 1 <;> first | rfl | rw [LvlK.mapRH_coe, LvlK.mapRH_coe, LvlK.mapF_up]

/-! ### The visit invariant: a value `v` and its pair `(A, B)` with `ι_R A = v · ι_R B`, `ι_R B ≠ 0` -/

def Rel {n : ℕ} (v : LvlK (FQ m) n) (ab : RP m D n × RP m D n) : Prop :=
  ab.1.WF ∧ ab.2.WF ∧ RP.emb ab.1 = v * RP.emb ab.2 ∧ RP.emb ab.2 ≠ 0

theorem Rel.mul {n : ℕ} {v w : LvlK (FQ m) n} {a b : RP m D n × RP m D n} (ha : Rel v a) (hb : Rel w b) :
    Rel (v * w) (pmul a b) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha; obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; simp only [pmul, RP.mul, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨s, hs, u, hu, rfl⟩ := ht; simp [a1 s hs, b1 u hu]
  · intro t ht; simp only [pmul, RP.mul, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨s, hs, u, hu, rfl⟩ := ht; simp [a2 s hs, b2 u hu]
  · simp only [pmul]; rw [emb_mul _ _ a1 b1, emb_mul _ _ a2 b2, a3, b3]; ring
  · simp only [pmul]; rw [emb_mul _ _ a2 b2]; exact mul_ne_zero a4 b4

theorem Rel.add {n : ℕ} {v w : LvlK (FQ m) n} {a b : RP m D n × RP m D n} (ha : Rel v a) (hb : Rel w b) :
    Rel (v + w) (padd a b) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha; obtain ⟨b1, b2, b3, b4⟩ := hb
  have hm : ∀ {p q : RP m D n}, p.WF → q.WF → (RP.mul p q).WF := fun hp hq t ht => by
    simp only [RP.mul, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨s, hs, u, hu, rfl⟩ := ht; simp [hp s hs, hq u hu]
  refine ⟨?_, hm a2 b2, ?_, ?_⟩
  · intro t ht; simp only [padd, RP.add, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hm a1 b2 t ht
    · exact hm b1 a2 t ht
  · simp only [padd]; rw [emb_add, emb_mul _ _ a1 b2, emb_mul _ _ b1 a2, emb_mul _ _ a2 b2, a3, b3]; ring
  · simp only [padd]; rw [emb_mul _ _ a2 b2]; exact mul_ne_zero a4 b4

theorem Rel.inv {n : ℕ} {v : LvlK (FQ m) n} {a : RP m D n × RP m D n} (ha : Rel v a) (hv : v ≠ 0) :
    Rel v⁻¹ (pinv a) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  refine ⟨a2, a1, ?_, ?_⟩
  · simp only [pinv]; rw [a3]; field_simp
  · simp only [pinv]; rw [a3]; exact mul_ne_zero hv a4

theorem Rel.c {n : ℕ} (a : LvlK (KF m D) n) :
    Rel (LvlK.mapRH (subD m D).subtype n a) (pc (D := D) a) := by
  refine ⟨fun t ht => by simp [pc, RP.c] at ht; simp [ht], fun t ht => by simp [pc, RP.c] at ht; simp [ht],
    ?_, ?_⟩
  · simp only [pc]; rw [emb_c, emb_c, map_one, mul_one]
  · simp only [pc]; rw [emb_c, map_one]; exact one_ne_zero

theorem Rel.up {n : ℕ} {v : LvlK (FQ m) n} {a : RP m D n × RP m D n} (ha : Rel v a) :
    Rel (LvlK.up v) (a.1.up, a.2.up) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · simp only [RP.up, List.mem_map] at ht; obtain ⟨s, hs, rfl⟩ := ht; exact a1 s hs
  · simp only [RP.up, List.mem_map] at ht; obtain ⟨s, hs, rfl⟩ := ht; exact a2 s hs
  · simp only; rw [emb_up, emb_up, a3, map_mul]
  · simp only; rw [emb_up]; exact fun h => a4 (LvlK.up.injective (by rw [h, map_zero]))


/-! ### Constants: the split is sound (coefficient level only; any checked representative) -/

theorem mono_modify (D : List ℕ) (hD : D.Nodup) : ∀ (e : List ℕ) (i k : ℕ) (w : ℕ),
    e.length = D.length → D.idxOf? w = some i →
    mono (m := m) D (e.modify i (· + k)) =
      (if h : w < m + 1 then FQ.fvar m ⟨w, h⟩ else 0) ^ k * mono D e := by
  induction D with
  | nil => intro e i k w _ h; simp at h
  | cons v D ih =>
    intro e i k w he h
    cases e with
    | nil => simp at he
    | cons a e =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at he
      rw [List.idxOf?_cons] at h
      by_cases hv : v = w
      · subst hv
        simp only [beq_self_eq_true, if_true, Option.some.injEq] at h
        subst h
        simp only [mono, List.modify_zero_cons, List.zip_cons_cons, List.map_cons, List.prod_cons, pow_add]
        ring
      · simp only [show (v == w) = false from by simpa using hv, Bool.false_eq_true, if_false,
          Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        have := ih (List.nodup_cons.mp hD).2 e j k w he hj
        simp only [mono, List.modify_succ_cons, List.zip_cons_cons, List.map_cons, List.prod_cons] at this ⊢
        rw [this]; ring

/-- The split's exponent vectors have `D`'s length. -/
theorem split_len (D : List ℕ) : ∀ s : SP, ∀ t ∈ splitSP D s, t.1.length = D.length
  | .c z => by intro t ht; simp [splitSP] at ht; simp [ht]
  | .p w ts => splitT_len D w ts
where splitT_len (D : List ℕ) (w : ℕ) : ∀ ts : List (ℕ × SP), ∀ t ∈ splitSP.splitT D w ts,
    t.1.length = D.length
  | [] => by intro t ht; simp [splitSP.splitT] at ht
  | (e, a) :: ts => by
    intro t ht
    simp only [splitSP.splitT, List.mem_append] at ht
    rcases ht with ht | ht
    · split at ht
      · simp only [List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        simp [split_len D a u hu]
      · simp only [List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        simp [split_len D a u hu]
    · exact splitT_len D w ts t ht

/-- **The split is exact**: `Σ σ^e · c_e = s` (evaluated). -/
theorem split_eval (D : List ℕ) (hD : D.Nodup) : ∀ s : SP,
    ((splitSP D s).map fun t => mono (m := m) D t.1 * spToFQ t.2).sum = spToFQ s
  | .c z => by simp [splitSP, mono_zeros]
  | .p w ts => by simp only [splitSP, spToFQ]; exact splitT_eval D hD w ts
where splitT_eval (D : List ℕ) (hD : D.Nodup) (w : ℕ) : ∀ ts : List (ℕ × SP),
    ((splitSP.splitT D w ts).map fun t => mono (m := m) D t.1 * spToFQ t.2).sum = spToFQ.spToFQT w ts
  | [] => by simp [splitSP.splitT, spToFQ.spToFQT]
  | (e, a) :: ts => by
    simp only [splitSP.splitT, List.map_append, List.sum_append, spToFQ.spToFQT]
    rw [splitT_eval D hD w ts]
    congr 1
    have ha := split_eval D hD a
    split
    · rename_i i hi
      simp only [List.map_map, Function.comp_def]
      rw [← ha, show ∀ (r : FQ m) (l : List (List ℕ × SP)) (f : List ℕ × SP → FQ m),
        r * (l.map f).sum = (l.map fun b => r * f b).sum from fun r l f => (List.sum_map_mul_left l f r).symm]
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [mono_modify D hD t.1 i e w (split_len D a t ht) hi]; ring
    · simp only [List.map_map, Function.comp_def]
      rw [← ha, show ∀ (r : FQ m) (l : List (List ℕ × SP)) (f : List ℕ × SP → FQ m),
        r * (l.map f).sum = (l.map fun b => r * f b).sum from fun r l f => (List.sum_map_mul_left l f r).symm]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [spToFQ, spToFQ.spToFQT, add_zero]; ring

end Lemma
