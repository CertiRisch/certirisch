import Risch.Build.Model

/-!
# ADR 0008, S2: certificates, the checker and the reports (D3–D6)

Moved from the signed-off draft (ADR 0008 v3, Appendix A; signed off 2026-11-09, with the
`κ = −1` rule) unchanged, apart from section structure:

* **D3** `Ann`, `RepCert`: witnesses only.
* **D4** `St`, `visitOne`, `walk`, `regularB`, `RepOut`, `repOf` (helpers `vecOf`, `combZ`,
  `posOf`): the checker computes the tower and every value from `e` and the witnesses.
* **D5** `Report`, `ReportCert`, `ReportKind`, `ReportOut`, `citable`, `checkReport` (helpers
  `gcdL`, `Tower.isLog`).
* **D6** `IsRep`, `ReportOut.Holds`.

Proved here (S2): **`towerModel`** (ADR 0008, signed off): for every checked certificate, the
tower model (`towerExpLog`, `Risch/Build/Model.lean`) makes `e` defined with the computed value.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-! ## D3: certificates (witnesses only) -/

/-- **D3.** The witness at one visited position. `plain`: a node other than `exp`/`log` (no
witness). `gen`: this `exp`/`log` subterm becomes a new tower step. `rw N k`: this subterm is
rewritten over the steps so far: for `exp a`, `N = 1` and `a = Σ kⱼθⱼ`, value `∏ ρⱼ^{kⱼ}`; for
`log u`, `N = 1` and `u = ∏ ρⱼ^{kⱼ}`, value `Σ kⱼθⱼ`. (`N` is kept so that a forged `N ≠ 1`
is visible and rejected; ADR 0008 defers `N ≥ 2`: rescaling for `exp`, and the sign for `log`.)
`k` is a list whose length must be the current level (no trailing entries, rule 9b). -/
inductive Ann where
  | plain
  | gen
  | rw (N : ℕ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D3.** A representation certificate: positions of `e.subterms` in visiting order (children
before parents, each once, all of them), each with its witness. The tower, the values and every
identity are **computed** by the checker (D4); nothing here is problem data. -/
structure RepCert where
  visit : List (ℕ × Ann)
  deriving Repr

/-! ## D4: the checker -/

/-- The checker's state: the tower built so far and the value of each visited position, at the
current top level. -/
structure St where
  n : ℕ
  T : Tower n
  val : List (ℕ × Lvl n)

namespace St

def init : St := ⟨0, .base, []⟩

def get (s : St) (p : ℕ) : Option (Lvl s.n) := (s.val.find? (·.1 = p)).map (·.2)

def getE (s : St) (p : ℕ) : Except String (Lvl s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

def set (s : St) (p : ℕ) (v : Lvl s.n) : St := ⟨s.n, s.T, s.val ++ [(p, v)]⟩

/-- Add a step: every value moves up a level; the position's value is the new generator. -/
def push (s : St) (st : Step s.n) (p : ℕ) : St :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)]⟩

end St

/-- An exponent list as a vector; the length is checked separately. -/
def vecOf (k : List ℤ) (n : ℕ) : Fin n → ℤ := fun j => k.getD j 0

/-- `Σ kⱼ θⱼ` with integer coefficients. -/
def combZ {n : ℕ} (k : Fin n → ℤ) (g : Fin n → Lvl n) : Lvl n := combQ (fun j => (k j : ℚ)) g

/-- The position of a child (subterms are deduplicated, so the index is unique). -/
def posOf (sub : List Expr) (c : Expr) : ℕ := sub.idxOf c

/-- **D4, one visit.** Check the witness `a` at position `p` and extend the state. Every value is
computed from the children's values; every identity is decided exactly in `Lvl` (`DecidableEq`). -/
def visitOne (sub : List Expr) (s : St) (p : ℕ) (a : Ann) : Except String St := do
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : Expr) := s.getE (posOf sub c)
  match node, a with
  | .x, .plain => pure (s.set p (Lvl.x s.n))
  | .rat q, .plain => pure (s.set p (q : Lvl s.n))
  | .add b c, .plain => do pure (s.set p ((← ch b) + (← ch c)))
  | .mul b c, .plain => do pure (s.set p ((← ch b) * (← ch c)))
  | .neg b, .plain => do pure (s.set p (- (← ch b)))
  | .inv b, .plain => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: inverse of 0"
      pure (s.set p v⁻¹)
  | .zpow b k, .plain => do
      let v ← ch b
      if k < 0 ∧ v = 0 then throw s!"position {p}: negative power of 0"
      pure (s.set p (v ^ k))
  | .exp b, .gen => do
      let v ← ch b
      pure (s.push (.exp v) p)
  | .log b, .gen => do
      let v ← ch b
      if h : v = 0 then throw s!"position {p}: log 0" else pure (s.push (.log v h) p)
  | .exp b, .rw N k => do
      let v ← ch b
      if N ≠ 1 then throw s!"position {p}: exp rewrite needs N = 1"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ combZ (vecOf k s.n) s.T.theta then throw s!"position {p}: exp identity fails"
      pure (s.set p (radProd (vecOf k s.n) s.T.rad))
  | .log b, .rw N k => do
      let v ← ch b
      if N ≠ 1 then throw s!"position {p}: log rewrite needs N = 1"
      if k.length ≠ s.n then throw s!"position {p}: exponent length"
      if v ≠ radProd (vecOf k s.n) s.T.rad then throw s!"position {p}: log identity fails"
      pure (s.set p (combZ (vecOf k s.n) s.T.theta))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- **D4.** Run the visits in order. -/
def walk (sub : List Expr) (vs : List (ℕ × Ann)) : Except String St :=
  vs.foldlM (fun s pa => visitOne sub s pa.1 pa.2) St.init

/-- **D4.** Is the tower regular? (ADR 0006's `checkTower`, S6.) -/
def regularB {n : ℕ} (T : Tower n) : Bool :=
  match checkTower T with
  | .regular => true
  | _ => false

/-- **D4.** The checked output: a regular tower, the value of every subterm, and of `e`. -/
structure RepOut where
  n : ℕ
  T : Tower n
  vals : List (ℕ × Lvl n)
  top : Lvl n

/-- **D4.** The representation checker: walk all positions, check regularity, return the tower
and the value of `e` (the last position). -/
def repOf (e : Expr) (c : RepCert) : Except String RepOut := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularB s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

/-! ## D5: reports -/

/-- **D5.** A report's claim at the cited position (unvisited, its children visited):
* `undefined`: the argument of an `inv`, of a negative `zpow` or of a `log` is `0`;
* `logConst N k κ`: `uᴺ = κ·∏ρⱼ^{kⱼ}`, `κ ∈ ℚ`, `κ ≠ 1` (a new constant `log κ`); kind
  **`undefined`** when `κ = −1` (v3): then `−1 ∈ P` would follow, and no structure has that;
* `expConst N k q`: `N·a = q + Σ kⱼθⱼ`, `q ∈ ℚ`, `q ≠ 0` (a new constant `e^q`);
* `expRoot N k`: `N·a = Σ kⱼθⱼ`, `N ≥ 2`, `gcd(N, k) = 1`: `exp(a)ᴺ = ∏ρⱼ^{kⱼ}`; kind
  **`rootOverLog`** if some log step has `N ∤ kⱼ` (an `N`-th root of a product with a log step's
  argument, e.g. `√x`; not a claim that the value is outside `ℚ(x)`: `exp(½·log(x²))` is
  `rootOverLog` and is `±x`), otherwise an **exp pair** (a rescaled exp generator expresses it;
  deferred);
* `logRoot N k`: `uᴺ = ∏ρⱼ^{kⱼ}`, `N ≥ 2`, `gcd(N, k) = 1` (a **log pair**: `log u = Σ (kⱼ/N)θⱼ`
  up to the sign of the root; deferred). -/
inductive Report where
  | undefined
  | logConst (N : ℕ) (k : List ℤ) (κ : ℚ)
  | expConst (N : ℕ) (k : List ℤ) (q : ℚ)
  | expRoot (N : ℕ) (k : List ℤ)
  | logRoot (N : ℕ) (k : List ℤ)
  deriving DecidableEq, Repr

/-- **D5.** A report certificate: the visits before the cited position, the cited position, and
the claim. **The position is a witness** (v2; review M-4): the checker accepts any position that
is unvisited and whose children are all visited, so by itself it does not fix which subterm is
cited; the relation is checked there and is true wherever it is cited. `integrateExpr`'s citation
**is** computed from `e`: it is the builder's (`integrateExpr_report_build`), the next position in
`visitOrder e` (`build_report_order`). v1 computed the position as the first such position in
index order; the builder could then report at a different one (`log 2 + e¹ + e²`: `failed`). -/
structure ReportCert where
  visit : List (ℕ × Ann)
  pos : ℕ
  rep : Report
  deriving Repr

/-- `gcd(N, k₁, …, kₙ)`. -/
def gcdL (N : ℕ) (k : List ℤ) : ℕ := k.foldl (fun g z => Nat.gcd g z.natAbs) N

/-- Whether step `j` is a log step. -/
def Tower.isLog : {n : ℕ} → Tower n → Fin n → Bool
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases true fun i => Tower.isLog T i
  | _, .snoc T (.exp _) => Fin.lastCases false fun i => Tower.isLog T i

/-- The kind of a checked report (computed from the checked data, never supplied). -/
inductive ReportKind where
  | undefined | logConst | expConst | rootOverLog | expPair | logPair
  deriving DecidableEq, Repr

/-- **D5.** The checked output of a report. -/
structure ReportOut where
  n : ℕ
  T : Tower n
  vals : List (ℕ × Lvl n)
  pos : ℕ
  kind : ReportKind

/-- **D5.** May position `p` be cited: in range, unvisited, and every child visited? -/
def citable (sub : List Expr) (s : St) (p : ℕ) : Bool :=
  (s.get p).isNone && (sub[p]?.map fun e => e.children.all fun c => (s.get (posOf sub c)).isSome)
      == some true

/-- **D5.** The report checker. -/
def checkReport (e : Expr) (w : ReportCert) : Except String ReportOut := do
  let sub := e.subterms
  let s ← walk sub w.visit
  if !regularB s.T then throw "the tower is not regular"
  let p := w.pos
  if !citable sub s p then throw "the cited position is visited, out of range, or has a child not visited"
  let some node := sub[p]? | throw "the cited position is out of range"
  let ch (c : Expr) := s.getE (posOf sub c)
  let out (k : ReportKind) : ReportOut := ⟨s.n, s.T, s.val, p, k⟩
  match w.rep, node with
  | .undefined, .inv b => do
      if (← ch b) ≠ 0 then throw "undefined: the argument is not 0"
      pure (out .undefined)
  | .undefined, .zpow b k => do
      if ¬ (k < 0 ∧ (← ch b) = 0) then throw "undefined: not a negative power of 0"
      pure (out .undefined)
  | .undefined, .log b => do
      if (← ch b) ≠ 0 then throw "undefined: the argument is not 0"
      pure (out .undefined)
  | .logConst N k κ, .log b => do
      let v ← ch b
      if N = 0 ∨ k.length ≠ s.n ∨ κ = 1 ∨ κ = 0 ∨ gcdL N k ≠ 1 then throw "logConst: shape"
      if v ^ N ≠ (κ : Lvl s.n) * radProd (vecOf k s.n) s.T.rad then throw "logConst: identity fails"
      -- v3 (re-review M-1): `κ = −1` would put `−1 = uᴺ/∏ρᵏ` in `P`, which no structure allows
      -- (`ExpLog.neg_one_not_mem_P`): the cited subterm is defined nowhere
      pure (out (if κ = -1 then .undefined else .logConst))
  | .expConst N k q, .exp b => do
      let v ← ch b
      if N = 0 ∨ k.length ≠ s.n ∨ q = 0 ∨ gcdL N k ≠ 1 then throw "expConst: shape"
      if (N : Lvl s.n) * v ≠ (q : Lvl s.n) + combZ (vecOf k s.n) s.T.theta then
        throw "expConst: identity fails"
      pure (out .expConst)
  | .expRoot N k, .exp b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "expRoot: shape"
      if (N : Lvl s.n) * v ≠ combZ (vecOf k s.n) s.T.theta then throw "expRoot: identity fails"
      let kv := vecOf k s.n
      let alg := (List.finRange s.n).any fun j => Tower.isLog s.T j && (kv j % (N : ℤ) != 0)
      pure (out (if alg then .rootOverLog else .expPair))
  | .logRoot N k, .log b => do
      let v ← ch b
      if N < 2 ∨ k.length ≠ s.n ∨ gcdL N k ≠ 1 then throw "logRoot: shape"
      if v = 0 ∨ v ^ N ≠ radProd (vecOf k s.n) s.T.rad then throw "logRoot: identity fails"
      pure (out .logPair)
  | _, _ => throw "the report does not fit the cited node"

/-! ## D6: what the reports mean (statements) -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **D6.** `φ` represents the visited subterms: a differential ring hom from the top level,
`x ↦ X`, each visited position's value to the subterm's value. -/
def IsRep (sub : List Expr) {n : ℕ} (T : Tower n) (vals : List (ℕ × Lvl n)) (S : ExpLog L)
    (X : L) (φ : Lvl n →+* L) : Prop :=
  (∀ a, φ (T.D a) = (φ a)′) ∧ φ (Lvl.x n) = X ∧
    ∀ pv ∈ vals, φ pv.2 = (sub.getD pv.1 .x).eval S X

/-- **D6.** The claim of a checked report, in `S` at `X`, for `e` defined there. `undefined`
claims that `e` is defined nowhere (stated separately, `report_undefined`). The others give a
representation of the visited subterms and the relation at the cited subterm. -/
def ReportOut.Holds (e : Expr) (o : ReportOut) (r : Report) (S : ExpLog L) (X : L) : Prop :=
  ∃ φ : Lvl o.n →+* L, IsRep e.subterms o.T o.vals S X φ ∧
    match r, e.subterms.getD o.pos .x with
    | .logConst N k κ, .log b =>
        ∃ c ∈ S.A, c′ = 0 ∧ S.E c = κ ∧
          (N : L) * S.Lg (b.eval S X) = c + φ (combZ (vecOf k o.n) o.T.theta)
    | .expConst N k q, .exp b =>
        (q : L) ∈ S.A ∧ (S.E (b.eval S X)) ^ N = S.E q * φ (radProd (vecOf k o.n) o.T.rad)
    | .expRoot N k, .exp b =>
        2 ≤ N ∧ (S.E (b.eval S X)) ^ N = φ (radProd (vecOf k o.n) o.T.rad)
    | .logRoot N k, .log b =>
        2 ≤ N ∧ (b.eval S X) ^ N = φ (radProd (vecOf k o.n) o.T.rad) ∧
          (N : L) * S.Lg (b.eval S X) = φ (combZ (vecOf k o.n) o.T.theta)
    | _, _ => True

end Meaning

/-! ## The walk: what a successful visit does (used by `towerModel` and Rep) -/

/-- The successful outcomes of `visitOne` at position `p`, one per checker branch. -/
inductive Visited (sub : List Expr) (s : St) (p : ℕ) : St → Prop
  | x : sub[p]? = some .x → Visited sub s p (s.set p (Lvl.x s.n))
  | rat (q : ℚ) : sub[p]? = some (.rat q) → Visited sub s p (s.set p (q : Lvl s.n))
  | add (b c : Expr) (vb vc : Lvl s.n) : sub[p]? = some (.add b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      Visited sub s p (s.set p (vb + vc))
  | mul (b c : Expr) (vb vc : Lvl s.n) : sub[p]? = some (.mul b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      Visited sub s p (s.set p (vb * vc))
  | neg (b : Expr) (vb : Lvl s.n) : sub[p]? = some (.neg b) → s.get (posOf sub b) = some vb →
      Visited sub s p (s.set p (-vb))
  | inv (b : Expr) (vb : Lvl s.n) : sub[p]? = some (.inv b) → s.get (posOf sub b) = some vb →
      vb ≠ 0 → Visited sub s p (s.set p vb⁻¹)
  | zpow (b : Expr) (k : ℤ) (vb : Lvl s.n) : sub[p]? = some (.zpow b k) →
      s.get (posOf sub b) = some vb → (k < 0 → vb ≠ 0) → Visited sub s p (s.set p (vb ^ k))
  | expGen (b : Expr) (vb : Lvl s.n) : sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb →
      Visited sub s p (s.push (.exp vb) p)
  | logGen (b : Expr) (vb : Lvl s.n) (h : vb ≠ 0) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb → Visited sub s p (s.push (.log vb h) p)
  | expRw (b : Expr) (vb : Lvl s.n) (k : List ℤ) : sub[p]? = some (.exp b) →
      s.get (posOf sub b) = some vb → k.length = s.n → vb = combZ (vecOf k s.n) s.T.theta →
      Visited sub s p (s.set p (radProd (vecOf k s.n) s.T.rad))
  | logRw (b : Expr) (vb : Lvl s.n) (k : List ℤ) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb → k.length = s.n → vb = radProd (vecOf k s.n) s.T.rad →
      Visited sub s p (s.set p (combZ (vecOf k s.n) s.T.theta))

set_option linter.unusedSimpArgs false in
/-- **A successful visit** is one of the checker's branches, at an unvisited position. -/
theorem visitOne_ok {sub : List Expr} {s s' : St} {p : ℕ} {a : Ann}
    (h : visitOne sub s p a = .ok s') : s.get p = none ∧ Visited sub s p s' := by
  unfold visitOne at h
  by_cases hv : (s.get p).isSome
  · simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hv, Bool.false_eq_true, ite_false] at h
    refine ⟨Option.not_isSome_iff_eq_none.mp hv, ?_⟩
    cases hn : sub[p]? with
    | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
    | some node =>
      simp only [hn] at h
      cases node <;> cases a
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case x.plain => cases h; exact .x hn
      case rat.plain q => cases h; exact .rat q hn
      case add.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [St.getE, hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .add b c _ _ hn hb hc
      case mul.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [St.getE, hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .mul b c _ _ hn hb hc
      case neg.plain b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .neg b _ hn hb
      case inv.plain b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .inv b _ hn hb h0
      case zpow.plain b k =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .zpow b k _ hn hb (fun hk h0' => h0 ⟨hk, h0'⟩)
      case exp.gen b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .expGen b _ hn hb
      case log.gen b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .logGen b _ h0 hn hb
      case exp.rw b N k =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h1 h2 h3
        cases h; exact .expRw b _ k hn hb h2 h3
      case log.rw b N k =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h1 h2 h3
        cases h; exact .logRw b _ k hn hb h2 h3

/-- **Induction along the walk**: a property of states that holds initially and is kept by every
successful visit holds at the end. -/
theorem walk_induction {sub : List Expr} (Q : St → Prop)
    (hstep : ∀ s p s', s.get p = none → Visited sub s p s' → Q s → Q s') :
    ∀ (vs : List (ℕ × Ann)) (s₀ s : St), Q s₀ →
      vs.foldlM (fun s pa => visitOne sub s pa.1 pa.2) s₀ = .ok s → Q s
  | [], s₀, s, h0, h => by
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h; exact h0
  | pa :: vs, s₀, s, h0, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases h1 : visitOne sub s₀ pa.1 pa.2 with
    | error m => rw [h1] at h; cases h
    | ok s₁ =>
      rw [h1] at h
      obtain ⟨hn, hv⟩ := visitOne_ok h1
      exact walk_induction Q hstep vs s₁ s (hstep _ _ _ hn hv h0) h

theorem walk_induction' {sub : List Expr} (Q : St → Prop) (h0 : Q St.init)
    (hstep : ∀ s p s', s.get p = none → Visited sub s p s' → Q s → Q s')
    {vs : List (ℕ × Ann)} {s : St} (h : walk sub vs = .ok s) : Q s :=
  walk_induction Q hstep vs St.init s h0 h

/-! ## Subterms: structure lemmas -/

namespace Expr

/-- A size that decreases to children. -/
def size : Expr → ℕ
  | .x | .rat _ => 1
  | .add a b | .mul a b => a.size + b.size + 1
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => a.size + 1

theorem mem_allSub_self (e : Expr) : e ∈ e.allSub := by
  cases e <;> simp [allSub]

theorem size_le_of_mem_allSub {s : Expr} : ∀ {e : Expr}, s ∈ e.allSub → s.size ≤ e.size
  | .x, h | .rat _, h => by simp [allSub] at h; subst h; exact le_rfl
  | .add a b, h | .mul a b, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | rfl
    · have := size_le_of_mem_allSub h; simp only [size]; omega
    · have := size_le_of_mem_allSub h; simp only [size]; omega
    · exact le_rfl
  | .neg a, h | .inv a, h | .zpow a _, h | .exp a, h | .log a, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := size_le_of_mem_allSub h; simp only [size]; omega
    · exact le_rfl

theorem allSub_trans {s e' : Expr} (hs : s ∈ e'.allSub) : ∀ {e : Expr}, e' ∈ e.allSub → s ∈ e.allSub
  | .x, h | .rat _, h => by simp [allSub] at h; subst h; exact hs
  | .add a b, h | .mul a b, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with (h | h) | rfl
    · exact .inl (.inl (allSub_trans hs h))
    · exact .inl (.inr (allSub_trans hs h))
    · simpa only [allSub, List.mem_append, List.mem_singleton] using hs
  | .neg a, h | .inv a, h | .zpow a _, h | .exp a, h | .log a, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact .inl (allSub_trans hs h)
    · simpa only [allSub, List.mem_append, List.mem_singleton] using hs

theorem child_mem_allSub {c e : Expr} (h : c ∈ e.children) : c ∈ e.allSub := by
  cases e <;> simp [children, allSub] at h ⊢ <;>
    rcases h with rfl | rfl <;> simp [mem_allSub_self]

/-- A child of a subterm is a subterm. -/
theorem child_mem_subterms {e e' c : Expr} (he : e' ∈ e.subterms) (hc : c ∈ e'.children) :
    c ∈ e.subterms := by
  rw [mem_subterms] at he ⊢
  exact allSub_trans (child_mem_allSub hc) he

/-- `e` is the last subterm. -/
theorem subterms_last (e : Expr) : ∃ l, e.subterms = l ++ [e] := by
  have key : ∀ (acc : List Expr), e ∉ acc → ∃ l, ins e acc = l ++ [e] := by
    intro acc h; exact ⟨acc, by simp [ins, h]⟩
  have hnot : ∀ c ∈ e.children, e ∉ c.allSub := by
    intro c hc hm
    have h1 := size_le_of_mem_allSub hm
    cases e <;> simp [children] at hc <;> rcases hc with rfl | rfl <;> simp [size] at h1 <;> try omega
  cases e with
  | x => exact ⟨[], rfl⟩
  | rat q => exact ⟨[], rfl⟩
  | add a b =>
    refine key _ ?_
    rw [mem_post, mem_post]; simp only [List.not_mem_nil, false_or, not_or]
    exact ⟨hnot a (by simp [children]), hnot b (by simp [children])⟩
  | mul a b =>
    refine key _ ?_
    rw [mem_post, mem_post]; simp only [List.not_mem_nil, false_or, not_or]
    exact ⟨hnot a (by simp [children]), hnot b (by simp [children])⟩
  | neg a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | inv a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | zpow a k => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | exp a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | log a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))

theorem getElem?_subterms_last (e : Expr) : e.subterms[e.subterms.length - 1]? = some e := by
  obtain ⟨l, hl⟩ := subterms_last e
  rw [hl]; simp

end Expr

/-- The position of a member is its index. -/
theorem getElem?_posOf {sub : List Expr} {c : Expr} (h : c ∈ sub) : sub[posOf sub c]? = some c := by
  unfold posOf
  exact List.getElem?_idxOf h

/-! ## States: `get` under `set` and `push` -/

namespace St

theorem mem_val_of_get {s : St} {q : ℕ} {w : Lvl s.n} (h : s.get q = some w) : (q, w) ∈ s.val := by
  unfold get at h
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : pv.1 = q := by simpa using List.find?_some hf
    obtain ⟨a, b⟩ := pv
    simp only at h2 h; subst h2; subst h; exact h1

theorem get_set_of {s : St} {p q : ℕ} {v w : Lvl s.n} (h : s.get q = some w) :
    (s.set p v).get q = some w := by
  unfold get set at *
  simp only [List.find?_append]
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv => rw [hf] at h; simpa using h

theorem get_push_of {s : St} {st : Step s.n} {p q : ℕ} {w : Lvl s.n} (h : s.get q = some w) :
    (s.push st p).get q = some (Lvl.up w) := by
  unfold get at h
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have e1 : List.find? ((fun x : ℕ × Lvl (s.n + 1) => decide (x.1 = q)) ∘
        fun pv : ℕ × Lvl s.n => (pv.1, Lvl.up pv.2)) s.val = some pv := by
      rw [← hf]; rfl
    show Option.map (·.2) (List.find? (fun x => decide (x.1 = q))
      (s.val.map (fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)])) = some (Lvl.up w)
    rw [List.find?_append, List.find?_map, e1]
    simp [h]

end St

/-! ## The tower model and the walk (`towerModel`) -/

theorem combZ_eq_zcomb {n : ℕ} (k : Fin n → ℤ) (g : Fin n → Lvl n) : combZ k g = zcomb k g := by
  unfold combZ combQ zcomb
  simp only [Rat.cast_intCast]

theorem radProd_eq_zprod {n m : ℕ} (k : Fin m → ℤ) (g : Fin m → Lvl n) : radProd k g = zprod k g :=
  rfl

theorem Tower.theta_castSucc {n : ℕ} (T : Tower n) (st : Step n) (i : Fin n) :
    (T.snoc st).theta i.castSucc = Lvl.up (T.theta i) := by
  cases st <;> simp [Tower.theta]

theorem Tower.rad_castSucc {n : ℕ} (T : Tower n) (st : Step n) (i : Fin n) :
    (T.snoc st).rad i.castSucc = Lvl.up (T.rad i) := by
  cases st <;> simp [Tower.rad]

theorem zcomb_snoc {L : Type*} [Field L] {m : ℕ} (k : Fin m → ℤ) (c : ℤ) (g : Fin (m + 1) → L) :
    zcomb (Fin.snoc k c : Fin (m + 1) → ℤ) g = zcomb k (fun i => g i.castSucc) + c * g (Fin.last m) := by
  unfold zcomb; rw [Fin.sum_univ_castSucc]; simp

theorem zprod_snoc {L : Type*} [Field L] {m : ℕ} (k : Fin m → ℤ) (c : ℤ) (g : Fin (m + 1) → L) :
    zprod (Fin.snoc k c : Fin (m + 1) → ℤ) g = zprod k (fun i => g i.castSucc) * g (Fin.last m) ^ c := by
  unfold zprod; rw [Fin.prod_univ_castSucc]; simp

theorem up_zcomb {n : ℕ} (T : Tower n) (st : Step n) (k : Fin n → ℤ) :
    Lvl.up (zcomb k T.theta) = zcomb (Fin.snoc k 0 : Fin (n + 1) → ℤ) (T.snoc st).theta := by
  rw [zcomb_snoc]
  simp only [Tower.theta_castSucc, Int.cast_zero, zero_mul, add_zero]
  unfold zcomb; simp [map_sum]

theorem up_zprod {n : ℕ} (T : Tower n) (st : Step n) (k : Fin n → ℤ) :
    Lvl.up (zprod k T.rad) = zprod (Fin.snoc k 0 : Fin (n + 1) → ℤ) (T.snoc st).rad := by
  rw [zprod_snoc]
  simp only [Tower.rad_castSucc, zpow_zero, mul_one]
  unfold zprod; simp [map_prod]

theorem zcomb_unit {n : ℕ} (g : Fin (n + 1) → Lvl (n + 1)) :
    zcomb (Fin.snoc 0 1 : Fin (n + 1) → ℤ) g = g (Fin.last n) := by
  rw [zcomb_snoc]; simp [zcomb]

theorem zprod_unit {n : ℕ} (g : Fin (n + 1) → Lvl (n + 1)) :
    zprod (Fin.snoc 0 1 : Fin (n + 1) → ℤ) g = g (Fin.last n) := by
  rw [zprod_snoc]; simp [zprod]

/-- The local invariant of `towerModel`: each value is its node's value over its children's
values, and an `exp`/`log` value is a product/combination of the tower's `ρ`/`θ` (at the state's
own level). -/
def LocalAt (sub : List Expr) {n : ℕ} (g : ℕ → Option (Lvl n)) (θ ρ : Fin n → Lvl n) (p : ℕ)
    (v : Lvl n) : Prop :=
  match sub[p]? with
  | some .x => v = Lvl.x n
  | some (.rat q) => v = (q : Lvl n)
  | some (.add b c) => ∃ vb vc, g (posOf sub b) = some vb ∧ g (posOf sub c) = some vc ∧ v = vb + vc
  | some (.mul b c) => ∃ vb vc, g (posOf sub b) = some vb ∧ g (posOf sub c) = some vc ∧ v = vb * vc
  | some (.neg b) => ∃ vb, g (posOf sub b) = some vb ∧ v = -vb
  | some (.inv b) => ∃ vb, g (posOf sub b) = some vb ∧ vb ≠ 0 ∧ v = vb⁻¹
  | some (.zpow b k) => ∃ vb, g (posOf sub b) = some vb ∧ (k < 0 → vb ≠ 0) ∧ v = vb ^ k
  | some (.exp b) => ∃ vb, g (posOf sub b) = some vb ∧ ∃ k : Fin n → ℤ, vb = zcomb k θ ∧ v = zprod k ρ
  | some (.log b) => ∃ vb, g (posOf sub b) = some vb ∧ ∃ k : Fin n → ℤ, vb = zprod k ρ ∧ v = zcomb k θ
  | none => False

/-- `LocalAt` is carried along a ring hom that maps the `θ`/`ρ` combinations along. -/
theorem LocalAt.map {sub : List Expr} {n m : ℕ} {g : ℕ → Option (Lvl n)} {g' : ℕ → Option (Lvl m)}
    {θ ρ : Fin n → Lvl n} {θ' ρ' : Fin m → Lvl m} (f : Lvl n →+* Lvl m)
    (hg : ∀ q w, g q = some w → g' q = some (f w)) (hx : f (Lvl.x n) = Lvl.x m)
    (hθ : ∀ k : Fin n → ℤ, ∃ k' : Fin m → ℤ, f (zcomb k θ) = zcomb k' θ' ∧ f (zprod k ρ) = zprod k' ρ')
    {p : ℕ} {v : Lvl n} (h : LocalAt sub g θ ρ p v) : LocalAt sub g' θ' ρ' p (f v) := by
  unfold LocalAt at h ⊢
  rcases hp : sub[p]? with _ | node
  · rw [hp] at h; exact h
  rw [hp] at h
  cases node with
  | x => simp only at h ⊢; rw [h, hx]
  | rat q => simp only at h ⊢; rw [h, map_ratCast]
  | add b c =>
    obtain ⟨vb, vc, hb, hc, rfl⟩ := h
    exact ⟨_, _, hg _ _ hb, hg _ _ hc, map_add f _ _⟩
  | mul b c =>
    obtain ⟨vb, vc, hb, hc, rfl⟩ := h
    exact ⟨_, _, hg _ _ hb, hg _ _ hc, map_mul f _ _⟩
  | neg b =>
    obtain ⟨vb, hb, rfl⟩ := h
    exact ⟨_, hg _ _ hb, map_neg f _⟩
  | inv b =>
    obtain ⟨vb, hb, h0, rfl⟩ := h
    exact ⟨_, hg _ _ hb, (map_ne_zero f).mpr h0, map_inv₀ f _⟩
  | zpow b k =>
    obtain ⟨vb, hb, h0, rfl⟩ := h
    exact ⟨_, hg _ _ hb, fun hk => (map_ne_zero f).mpr (h0 hk), map_zpow₀ f _ _⟩
  | exp b =>
    obtain ⟨vb, hb, k, rfl, rfl⟩ := h
    obtain ⟨k', h1, h2⟩ := hθ k
    exact ⟨_, hg _ _ hb, k', h1, h2⟩
  | log b =>
    obtain ⟨vb, hb, k, rfl, rfl⟩ := h
    obtain ⟨k', h1, h2⟩ := hθ k
    exact ⟨_, hg _ _ hb, k', h2, h1⟩

/-- The invariant on a state. -/
def LocalInv (sub : List Expr) (s : St) : Prop :=
  ∀ pv ∈ s.val, LocalAt sub s.get s.T.theta s.T.rad pv.1 pv.2

theorem LocalInv.set {sub : List Expr} {s : St} (h : LocalInv sub s) (p : ℕ) (v : Lvl s.n)
    (hv : LocalAt sub (s.set p v).get s.T.theta s.T.rad p v) : LocalInv sub (s.set p v) := by
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  swap
  · rw [List.mem_singleton.mp hpv]; exact hv
  · exact LocalAt.map (RingHom.id _) (fun q w hw => St.get_set_of hw) rfl
      (fun k => ⟨k, rfl, rfl⟩) (h pv hpv)

theorem LocalInv.push {sub : List Expr} {s : St} (h : LocalInv sub s) (st : Step s.n) (p : ℕ)
    (hv : LocalAt sub (s.push st p).get (s.T.snoc st).theta (s.T.snoc st).rad p (Lvl.t s.n)) :
    LocalInv sub (s.push st p) := by
  intro pv hpv
  change pv ∈ s.val.map (fun pv => (pv.1, Lvl.up pv.2)) ++ [(p, Lvl.t s.n)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  swap
  · rw [List.mem_singleton.mp hpv]; exact hv
  obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
  exact LocalAt.map Lvl.up (fun q w hw => St.get_push_of hw) rfl
    (fun k => ⟨_, up_zcomb s.T st k, up_zprod s.T st k⟩) (h pv0 hpv0)

/-- Every successful visit keeps the invariant. -/
theorem LocalInv.visit {sub : List Expr} {s s' : St} {p : ℕ} (hv : Visited sub s p s')
    (h : LocalInv sub s) : LocalInv sub s' := by
  cases hv with
  | x hn => exact h.set _ _ (by unfold LocalAt; rw [hn]; rfl)
  | rat q hn => exact h.set _ _ (by unfold LocalAt; rw [hn]; rfl)
  | add b c vb vc hn hb hc =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, vc, St.get_set_of hb, St.get_set_of hc, rfl⟩)
  | mul b c vb vc hn hb hc =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, vc, St.get_set_of hb, St.get_set_of hc, rfl⟩)
  | neg b vb hn hb => exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, St.get_set_of hb, rfl⟩)
  | inv b vb hn hb h0 =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, St.get_set_of hb, h0, rfl⟩)
  | zpow b k vb hn hb h0 =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, St.get_set_of hb, h0, rfl⟩)
  | expGen b vb hn hb =>
    refine h.push _ _ ?_
    unfold LocalAt; rw [hn]
    refine ⟨_, St.get_push_of hb, Fin.snoc 0 1, ?_, ?_⟩
    · show Lvl.up vb = zcomb (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp vb)).theta
      rw [zcomb_unit]; simp
    · show Lvl.t s.n = zprod (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp vb)).rad
      rw [zprod_unit]; simp [Tower.rad]
  | logGen b vb h0 hn hb =>
    refine h.push _ _ ?_
    unfold LocalAt; rw [hn]
    refine ⟨_, St.get_push_of hb, Fin.snoc 0 1, ?_, ?_⟩
    · show Lvl.up vb = zprod (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log vb h0)).rad
      rw [zprod_unit]; simp [Tower.rad]
    · show Lvl.t s.n = zcomb (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log vb h0)).theta
      rw [zcomb_unit]; simp
  | expRw b vb k hn hb hk hid =>
    exact h.set _ _ (by
      unfold LocalAt; rw [hn]
      exact ⟨vb, St.get_set_of hb, vecOf k s.n, by rw [hid, combZ_eq_zcomb]; rfl, radProd_eq_zprod _ _⟩)
  | logRw b vb k hn hb hk hid =>
    exact h.set _ _ (by
      unfold LocalAt; rw [hn]
      exact ⟨vb, St.get_set_of hb, vecOf k s.n, by rw [hid, radProd_eq_zprod]; rfl, combZ_eq_zcomb _ _⟩)

theorem LocalInv.init (sub : List Expr) : LocalInv sub St.init := by
  intro pv h; cases h

/-- **At the end, in the tower model**: every visited value is its subterm's value, and the subterm
is defined. -/
theorem LocalInv.eval {e : Expr} {s : St} (hT : IsRegularTower s.T) (h : LocalInv e.subterms s) :
    letI : Differential (Lvl s.n) := ⟨s.T.D⟩
    ∀ (e' : Expr) (p : ℕ) (v : Lvl s.n), (p, v) ∈ s.val → e.subterms[p]? = some e' →
      e'.Defined (towerExpLog s.T hT) (Lvl.x s.n) ∧ e'.eval (towerExpLog s.T hT) (Lvl.x s.n) = v := by
  letI : Differential (Lvl s.n) := ⟨s.T.D⟩
  intro e'
  induction e' with
  | x =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    exact ⟨trivial, this.symm⟩
  | rat q =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    exact ⟨trivial, this.symm⟩
  | add b c ihb ihc =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, vc, hb, hc, rfl⟩ := this
    have hmem := List.mem_of_getElem? hp
    have hb' := ihb _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    have hc' := ihc _ _ (St.mem_val_of_get hc)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    exact ⟨⟨hb'.1, hc'.1⟩, by simp only [Expr.eval, hb'.2, hc'.2]⟩
  | mul b c ihb ihc =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, vc, hb, hc, rfl⟩ := this
    have hmem := List.mem_of_getElem? hp
    have hb' := ihb _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    have hc' := ihc _ _ (St.mem_val_of_get hc)
      (getElem?_posOf (Expr.child_mem_subterms hmem (by simp [Expr.children])))
    exact ⟨⟨hb'.1, hc'.1⟩, by simp only [Expr.eval, hb'.2, hc'.2]⟩
  | neg b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    exact ⟨hb'.1, by simp only [Expr.eval, hb'.2]⟩
  | inv b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, h0, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    exact ⟨⟨hb'.1, by rw [hb'.2]; exact h0⟩, by simp only [Expr.eval, hb'.2]⟩
  | zpow b k ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, h0, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    exact ⟨⟨hb'.1, by rw [hb'.2]; exact h0⟩, by simp only [Expr.eval, hb'.2]⟩
  | exp b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, k, rfl, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    refine ⟨⟨hb'.1, ?_⟩, ?_⟩
    · rw [hb'.2]; exact ofFamilies_mem_A k
    · simp only [Expr.eval]; rw [hb'.2]; exact ofFamilies_E k
  | log b ih =>
    intro p v hpv hp
    have := h _ hpv; unfold LocalAt at this; rw [hp] at this
    obtain ⟨vb, hb, k, rfl, rfl⟩ := this
    have hb' := ih _ _ (St.mem_val_of_get hb)
      (getElem?_posOf (Expr.child_mem_subterms (List.mem_of_getElem? hp) (by simp [Expr.children])))
    refine ⟨⟨hb'.1, ?_⟩, ?_⟩
    · rw [hb'.2]; exact ofFamilies_mem_P k
    · simp only [Expr.eval]; rw [hb'.2]; exact ofFamilies_Lg k

theorem regularB_iff {n : ℕ} (T : Tower n) : regularB T = true ↔ IsRegularTower T := by
  rw [← checkTower_regular_iff]
  unfold regularB
  split <;> simp_all

/-- What `repOf` checked. -/
theorem repOf_ok {e : Expr} {c : RepCert} {o : RepOut} (h : repOf e c = .ok o) :
    ∃ s : St, walk e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      IsRegularTower s.T ∧ ∃ v, s.get (e.subterms.length - 1) = some v ∧
      o = ⟨s.n, s.T, s.val, v⟩ := by
  unfold repOf at h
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
          exact ⟨s, rfl, hl, (regularB_iff _).mp hr, v, hv, rfl⟩
      · simp [hl, hr, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hl, throw, throwThe, MonadExceptOf.throw] at h

/-- **`towerModel` (ADR 0008, signed off; proved in S2).** For every checked certificate, the tower
model on the computed tower's own field (`towerExpLog`: `A = ℤ-span θ`, `P = {∏ ρᵏ}`) makes `e`
defined, with the computed value. Non-vacuity of Rep: the checker accepts no certificate whose
expression is defined nowhere. -/
theorem towerModel (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    letI : Differential (Lvl o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (Lvl o.n), e.Defined S (Lvl.x o.n) ∧ e.eval S (Lvl.x o.n) = o.top := by
  obtain ⟨s, hw, -, hreg, v, hv, rfl⟩ := repOf_ok h
  have hinv : LocalInv e.subterms s :=
    walk_induction' (LocalInv e.subterms) (LocalInv.init _) (fun _ _ _ _ hv h => h.visit hv) hw
  exact ⟨towerExpLog s.T hreg, hinv.eval hreg e _ v (St.mem_val_of_get hv)
    (Expr.getElem?_subterms_last e)⟩
