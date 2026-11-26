import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ
import Risch.Analytic.Complex

/-!
# ADR 0055 (draft v2): the complete Lean tower builder, definitions and statements

**Draft, not signed off.** v1's decisions (2026-11-22: D1 (a) `RepCertC` beside `RepCertK`; D2 (a)
formal symbols that must cancel, with a specialization theorem; D3 (a) completeness under its own
stop trigger; D4 `rootOverLog` with a proved meaning), amended by the decisions on the completeness
spike (2026-11-23): (1) unbounded symbols, `tooMany` removed (`J` = the input's exp/log count);
(2) log arguments split into a squarefree coprime base, with the witness annotation `genW`;
(3) restarts refused as `outOfClass` only with a proved meaning, otherwise `outOfScope`;
(4) TB-S8′ (`ValidC ∧ InTransClass ∧ (SF ∨ independence) ⇒ built`); symbols that avoid every known
relation (TB-S10, TB-S11, with CE1b as the control).

- TB-D1 lifts; TB-D2 the ledger; TB-D2b (v2) witness expressions `LW`.
- TB-D3 `AnnC` (v2: `genW`), `RepCertC`, `DescentC`.
- TB-D4 `visitC`, `walkC`, `repOfC`: the checker (v2: the `genW` clause).
- TB-D5 `buildC` (v2: `decompLv`, `splitIn` for the base; `solveZ`, `logConstAnn` for the constants;
  `loopA` with the restart refusals; `traceC`; `nEL`; `ledgerFreeB`), `RefuseC` (v2).
- TB-D6 `integrateC`, `ResultC`.
- TB-D7 `QDiv`, `LedgerConsistent`, `LedgerDefined`, `LedgerValues`, `SpecDefined`, (v2) `WLogs`,
  `LedgerFree`, `ResultC.Hyp`, `ResultC.Holds`.
- TB-D8 `ValidC`, `ChainTrans`, `InTransClass`, (v2) `SFb`, `SFrun`, `IndepRun`,
  `RefuseC.Meaning`, `symsFQ`, `FQOps.opsFQ`, `cfFQ`, `buildFQ`, `TowerBuilderFQ`.
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D1: lifts -/

namespace FQL

variable {k : ℕ}

/-- The same sparse polynomial, read with more variables. -/
def liftP (j : ℕ) (a : PolyK k) : PolyK (k + j) := ⟨a.val, a.wf, SP.varsBelow_mono (by omega) a.bd⟩

def liftPair (j : ℕ) (x : FQpair k) : FQpair (k + j) := ⟨liftP j x.n, liftP j x.d, x.hd⟩

/-- Cross-multiplication is decided on the sparse polynomials alone (`relB`), so it is the same
before and after the lift. -/
theorem liftPair_resp (j : ℕ) (x y : FQpair k) (h : (FQpair.setoid k).r x y) :
    (FQpair.setoid (k + j)).r (liftPair j x) (liftPair j y) :=
  (FQpair.relB_iff _ _).mp ((FQpair.relB_iff x y).mpr h)

/-- **TB-D1.** The inclusion `FQ k → FQ (k + j)` (the parameters keep their indices). -/
def liftFn (j : ℕ) : FQ k → FQ (k + j) := Quotient.map (liftPair j) (liftPair_resp j)

/-- **TB-S0a (statement).** The lift is a ring hom. Plan: `toFrac (liftFn j x)` is `x`'s
fraction renamed along `Fin.castLE` (`rename_denK`), a ring hom on `FractionRing`; `toFrac` is
injective (`toFrac_injective`). -/
theorem liftFn_hom (j : ℕ) :
    liftFn (k := k) j 1 = 1 ∧ (∀ x y, liftFn (k := k) j (x * y) = liftFn j x * liftFn j y) ∧
      liftFn (k := k) j 0 = 0 ∧ (∀ x y, liftFn (k := k) j (x + y) = liftFn j x + liftFn j y) := by
  sorry

end FQL

section Map

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

open CompPoly CPolynomial in
/-- Coefficient map of a computable polynomial along a function (`Σ φ(cᵢ)·Xⁱ`). -/
def polyMapF {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (φ : A → B)
    (p : CPolynomial A) : CPolynomial B :=
  (List.range (p.natDegree + 1)).foldr (fun i acc => CPolynomial.C (φ (p.coeff i)) * CPolynomial.X ^ i + acc) 0

/-- **TB-D1.** Coefficient map of reduced fractions (numerator over denominator, in `Frac K'`). -/
def Frac.mapF (φ : K → K') (f : Frac K) : Frac K' :=
  Frac.ofP (polyMapF φ f.1.num) / Frac.ofP (polyMapF φ f.1.den)

/-- **TB-D1.** The coefficient map through the levels. -/
def LvlK.mapF (φ : K → K') : (n : ℕ) → LvlK K n → LvlK K' n
  | 0 => Frac.mapF φ
  | n + 1 => Frac.mapF (LvlK.mapF φ n)

/-- **TB-S0b (statement).** Along a ring hom, `LvlK.mapF` is a ring hom commuting with `up`, `x`,
`t` and the constants (plan: `toRF (Frac.mapF φ f) = RatFunc.map φ (toRF f)` via
`toPoly_mapRingHom` and `polyMapF = mapRingHom`; `toRF` is injective; induction on `n`). -/
theorem LvlK.mapF_hom (φ : K →+* K') (n : ℕ) :
    ∃ ψ : LvlK K n →+* LvlK K' n, ⇑ψ = LvlK.mapF φ n ∧ ψ (LvlK.x n) = LvlK.x n ∧
      ∀ c, ψ (LvlK.cst n c) = LvlK.cst n (φ c) := by
  sorry

/-- **TB-D1.** The coefficient map of a tower (a step `log u` whose image is `0` cannot occur
along a ring hom, TB-S0b; it is mapped to `exp 0`, which `towEq` then rejects). -/
def TowerK.mapF (φ : K → K') : {n : ℕ} → TowerK K n → TowerK K' n
  | 0, .base => .base
  | _, .snoc T (.log u _) =>
    let u' := LvlK.mapF φ _ u
    if h : u' = 0 then .snoc (TowerK.mapF φ T) (.exp 0)
    else .snoc (TowerK.mapF φ T) (.log u' h)
  | _, .snoc T (.exp b) => .snoc (TowerK.mapF φ T) (.exp (LvlK.mapF φ _ b))

/-- The steps' kinds (`true` for exp). -/
def stepKinds : {n : ℕ} → TowerK K' n → List Bool
  | 0, .base => []
  | _, .snoc T (.log _ _) => stepKinds T ++ [false]
  | _, .snoc T (.exp _) => stepKinds T ++ [true]

/-- **TB-D4. The descent's tower test:** the same kinds of steps and the same `wⱼ` (`u′/u` for a
log step, `b′` for an exp step), i.e. the same derivation on the levels. The steps' data
themselves may differ by constants (an exp step `exp(r·t − r·σ/n)` descends to `exp(r·t)`): a
generator is realized up to a constant anyway (TB-S2). -/
def towEq {n : ℕ} (T₀ T : TowerK K' n) : Bool :=
  stepKinds T₀ == stepKinds T && List.ofFn T₀.w == List.ofFn T.w

end Map

/-! ## TB-D2: the ledger of constant symbols -/

/-- **TB-D2.** One fact about a symbol `σᵢ` (`i < J`, the symbols supplied with the run). -/
inductive LedgerE (K : Type) where
  /-- `E(c·σᵢ) = b`, `c ≠ 0`, `b ≠ 0`: `σᵢ` stands for `Lg b / c`. -/
  | logK (i : ℕ) (c b : K)
  /-- `σᵢ = E(a)`: `σᵢ` stands for the new constant `e^a`. -/
  | expK (i : ℕ) (a : K)
  deriving DecidableEq

section Ledger

variable {K : Type} [Field K] [DecidableEq K]

/-- The exponent side `a` of an entry (`c·σᵢ` or `a`). -/
def LedgerE.a (σ : List K) : LedgerE K → K
  | .logK i c _ => c * σ.getD i 0
  | .expK _ a => a

/-- The value side `b` of an entry (`b` or `σᵢ`). -/
def LedgerE.b (σ : List K) : LedgerE K → K
  | .logK _ _ b => b
  | .expK i _ => σ.getD i 0

/-- `Σ mᵢ aᵢ` and `Π bᵢ^{mᵢ}`: an integer combination of the ledger and its exponential. -/
def combA (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => (em.2 : K) * em.1.a σ + acc) 0

def combB (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => em.1.b σ ^ em.2 * acc) 1

/-- Well-formed ledger: each symbol has exactly one entry, in order (entry `i` is about `σᵢ`),
`c ≠ 0`, `b ≠ 0`, and at most `J` entries. So every reading of the symbols that the meaning uses is
determined by the entries (TB-S7). -/
def ledgerOK (J : ℕ) (L : List (LedgerE K)) : Bool :=
  L.length ≤ J &&
    (L.zipIdx).all fun ⟨e, i⟩ => match e with
      | .logK j c b => j == i && c != 0 && b != 0
      | .expK j _ => j == i

end Ledger

/-! ## TB-D2b (v2): witness expressions -/

/-- **TB-D2b (v2).** A witness element of a level, written over `x`, the generators `tᵢ` (tower
step `i`, 0-based) and constants: level-independent data (rule 9c: a witness, evaluated by the
checker, never a problem instance). -/
inductive LW (K : Type) where
  | x
  | t (i : ℕ)
  | cst (c : K)
  | add (a b : LW K)
  | mul (a b : LW K)
  | inv (a : LW K)
  deriving DecidableEq

section LWEval

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The generator of tower step `i` at level `n` (`0` when `i ≥ n`). -/
def LvlK.genAt (n i : ℕ) : LvlK K n :=
  if h : i + 1 < n + 1 then LvlK.gens n ⟨i + 1, h⟩ else 0

/-- **TB-D2b (v2).** The checker's reading of a witness at level `n`. -/
def LW.eval (n : ℕ) : LW K → LvlK K n
  | .x => LvlK.x n
  | .t i => LvlK.genAt n i
  | .cst c => LvlK.cst n c
  | .add a b => a.eval n + b.eval n
  | .mul a b => a.eval n * b.eval n
  | .inv a => (a.eval n)⁻¹

/-- `vⁱ` as a witness. -/
def LW.pow (v : LW K) (i : ℕ) : LW K := (List.replicate i v).foldr .mul (.cst 1)

/-- A polynomial as a witness (`Σ f(cᵢ)·vⁱ`). -/
def LW.ofPolyWith {R : Type} [Zero R] (f : R → LW K) (v : LW K) (p : Poly R) : LW K :=
  (List.range (p.natDegree + 1)).foldr (fun i acc => .add (.mul (f (p.coeff i)) (v.pow i)) acc)
    (.cst 0)

/-- **TB-D2b (v2).** A level element as a witness (untrusted serializer: the checker evaluates it
back). -/
def LW.ofLvl : (n : ℕ) → LvlK K n → LW K
  | 0, v =>
    let f : Frac K := v
    .mul (LW.ofPolyWith .cst .x f.1.num) (.inv (LW.ofPolyWith .cst .x f.1.den))
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    .mul (LW.ofPolyWith (LW.ofLvl n) (.t n) f.1.num) (.inv (LW.ofPolyWith (LW.ofLvl n) (.t n) f.1.den))

/-- Map the constants of a witness (untrusted: `none` if a constant has no preimage). -/
def LW.mapO {K₀ : Type} (g : K → Option K₀) : LW K → Option (LW K₀)
  | .x => some .x
  | .t i => some (.t i)
  | .cst c => (g c).map .cst
  | .add a b => do pure (.add (← a.mapO g) (← b.mapO g))
  | .mul a b => do pure (.mul (← a.mapO g) (← b.mapO g))
  | .inv a => do pure (.inv (← a.mapO g))

end LWEval

/-! ## TB-D3: the certificate -/

/-- **TB-D3.** Per position. The witnesses are integers, rationals' numerators and constants of
`K'`; none is problem data (rule 9c): each is checked against values the checker computes. -/
inductive AnnC (K : Type) where
  | plain
  /-- A new log step `log v` (`v` the child's value, computed); the node's value is `t − h`
  (`h` a constant: the generator stands for the log shifted by `h`). -/
  | genL (h : K)
  /-- A new exp step `exp((v − q + Σ cⱼθⱼ)/d)`; the node's value is `tᵈ·Πρⱼ^{−cⱼ}·Πbᵢ^{mᵢ}`.
  Checked: `d ≥ 1`, `q − Σ cⱼhⱼ = Σ mᵢaᵢ` (the constant it drops is a ledger combination). -/
  | genE (d : ℕ) (c : List ℤ) (q : K) (m : List ℤ)
  /-- (Ledger vectors `m` may be shorter than the ledger: missing entries are `0`.)
  An exp rewrite: `v = Σ kⱼθⱼ + q` (`q` computed), `q + Σ kⱼhⱼ = Σ mᵢaᵢ`; value
  `Πρⱼ^{kⱼ}·Πbᵢ^{mᵢ}`. -/
  | rwE (k : List ℤ) (m : List ℤ)
  /-- A log rewrite: `vᴺ = (Πbᵢ^{mᵢ})·Πρⱼ^{kⱼ}`, `N ≥ 1`; value
  `Σ (kⱼ/N)θⱼ + (Σ mᵢaᵢ − Σ kⱼhⱼ)/N`. -/
  | rwL (N : ℕ) (k : List ℤ) (m : List ℤ)
  /-- **(v2, decision 2)** A witness log generator `log u` (`u` a piece of a coprime squarefree
  base of a log argument, evaluated from the witness), shifted by `h`; it takes no position. The
  position it serves is then visited as `rwL`. Checked: `u ≠ 0`; regularity at the end. -/
  | genW (u : LW K) (h : K)
  deriving DecidableEq

/-- **TB-D3.** The descent witness: the tower and the top value over the small field `K₀`; the
checker compares their lifts with what it computed. -/
structure DescentC (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  n : ℕ
  T₀ : TowerK K₀ n
  top₀ : LvlK K₀ n

/-- **TB-D3.** The certificate over `K'` (symbols `σ`, supplied with the run), with an optional
descent to `K₀`. -/
structure RepCertC (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  visit : List (ℕ × AnnC K)
  ledger : List (LedgerE K)
  descent : Option (DescentC K₀)

/-! ## TB-D4: the checker -/

section Checker

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The checker's state: ADR 0018's (tower, values) and each generator's shift `hⱼ` (`0` for exp
steps). -/
structure StC (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  val : List (ℕ × LvlK K n)
  sh : List K

def StC.init : StC K := ⟨0, .base, [], []⟩

def StC.get (s : StC K) (p : ℕ) : Option (LvlK K s.n) := (s.val.find? (·.1 = p)).map (·.2)

def StC.getE (s : StC K) (p : ℕ) : Except String (LvlK K s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

def StC.set (s : StC K) (p : ℕ) (v : LvlK K s.n) : StC K := ⟨s.n, s.T, s.val ++ [(p, v)], s.sh⟩

/-- Push a step; the position's value is `f t` at the new level. -/
def StC.push (s : StC K) (st : StepK K s.n) (p : ℕ) (h : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) : StC K :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))],
    s.sh ++ [h]⟩

/-- **(v2)** Push a witness step: no position gets a value. -/
def StC.pushW (s : StC K) (st : StepK K s.n) (h : K) : StC K :=
  ⟨s.n + 1, s.T.snoc st, s.val.map fun pv => (pv.1, LvlK.up pv.2), s.sh ++ [h]⟩

/-- `Σ kⱼ hⱼ` over the generators. -/
def StC.shK (s : StC K) (k : List ℤ) : K :=
  (k.zip s.sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0

/-- **TB-D4. One visit.** `σ` the symbols, `L` the ledger. -/
def visitC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (s : StC K) (p : ℕ)
    (a : AnnC K) : Except String (StC K) := do
  if let .genW u h := a then
    let uv : LvlK K s.n := u.eval s.n
    if hv : uv = 0 then throw s!"position {p}: witness 0"
    else return s.pushW (.log uv hv) h
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : ExprK K) := s.getE (posOf sub c)
  let lenOK (k : List ℤ) (m : List ℤ) : Bool := k.length == s.n && decide (m.length ≤ L.length)
  match node, a with
  | .x, .plain => pure (s.set p (LvlK.x s.n))
  | .cst c, .plain => pure (s.set p (LvlK.cst s.n c))
  | .add b c, .plain => do pure (s.set p ((← ch b) + (← ch c)))
  | .mul b c, .plain => do pure (s.set p ((← ch b) * (← ch c)))
  | .neg b, .plain => do pure (s.set p (- (← ch b)))
  | .inv b, .plain => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: inverse of 0"
      pure (s.set p v⁻¹)
  | .zpow b z, .plain => do
      let v ← ch b
      if z < 0 ∧ v = 0 then throw s!"position {p}: negative power of 0"
      pure (s.set p (v ^ z))
  | .log b, .genL h => do
      let v ← ch b
      if hv : v = 0 then throw s!"position {p}: log 0"
      else pure (s.push (.log v hv) p h (fun t => t - LvlK.cst (s.n + 1) h))
  | .exp b, .genE d c q m => do
      let v ← ch b
      if d = 0 then throw s!"position {p}: scale 0"
      if !lenOK c m then throw s!"position {p}: witness length"
      if q - s.shK c ≠ combA σ L m then throw s!"position {p}: dropped constant not in the ledger"
      let arg := (v - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n)
      let corr := radProdK (fun j => - vecOf c s.n j) s.T.rad * LvlK.cst s.n (combB σ L m)
      pure (s.push (.exp arg) p 0 (fun t => t ^ d * LvlK.up corr))
  | .exp b, .rwE k m => do
      let v ← ch b
      if !lenOK k m then throw s!"position {p}: witness length"
      let some q := constOfK (v - combZ (vecOf k s.n) s.T.theta)
        | throw s!"position {p}: exp identity fails"
      if q + s.shK k ≠ combA σ L m then throw s!"position {p}: exp constant not in the ledger"
      pure (s.set p (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m)))
  | .log b, .rwL N k m => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: log 0"
      if N = 0 then throw s!"position {p}: N = 0"
      if !lenOK k m then throw s!"position {p}: witness length"
      if v ^ N ≠ LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad then
        throw s!"position {p}: log identity fails"
      let lam : K := (combA σ L m - s.shK k) / (N : K)
      pure (s.set p (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta + LvlK.cst s.n lam))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- **TB-D4.** Run the visits in order. -/
def walkC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (vs : List (ℕ × AnnC K)) :
    Except String (StC K) :=
  vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) StC.init

/-- **TB-D4.** The checked output: the tower and values over `K'`, the ledger, and, when the
certificate's descent passes, the tower and top value over `K₀` (the symbols cancelled). -/
structure RepOutC (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K]
    [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  vals : List (ℕ × LvlK K n)
  sh : List K
  top : LvlK K n
  ledger : List (LedgerE K)
  descent : Option (TowerK K₀ n × LvlK K₀ n)

/-- **TB-D4. The checker.** `ι : K₀ →+* K'` the inclusion (`FQL.liftFn 3` for `FQ`), `J` the
number of symbols, `σ` the symbols. The descent is checked (lifts equal, step by step, and the top
value), and the tower over `K₀` must be regular (`regularS`); without a descent, the tower over
`K'` must be regular. -/
def repOfC (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K) :
    Except String (RepOutC K₀ K) := do
  if σ.length ≠ J then throw "symbols"
  if !ledgerOK J c.ledger then throw "the ledger is not well formed"
  let sub := e.subterms
  let s ← walkC σ c.ledger sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  let v ← s.getE (sub.length - 1)
  match c.descent with
  | none =>
    if !regularS s.T then throw "the tower is not regular"
    pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, none⟩
  | some d =>
    if h : d.n = s.n then
      let T₀' : TowerK K₀ s.n := h ▸ d.T₀
      let top₀ : LvlK K₀ s.n := h ▸ d.top₀
      if !towEq (TowerK.mapF ι T₀') s.T then throw "descent: the tower does not match"
      if LvlK.mapF ι s.n top₀ ≠ v then throw "descent: the top value does not match"
      if !regularS T₀' then throw "the tower is not regular"
      pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, some (T₀', top₀)⟩
    else throw "descent: level"

end Checker


/-! ## TB-D5: the builder -/

section MapE
variable {K₀ K : Type} [Field K₀] [Field K]
/-- The integrand over `K'`. -/
def _root_.Risch.M2I.ExprK.mapC (φ : K₀ → K) : ExprK K₀ → ExprK K
  | .x => .x
  | .cst c => .cst (φ c)
  | .add a b => .add (a.mapC φ) (b.mapC φ)
  | .mul a b => .mul (a.mapC φ) (b.mapC φ)
  | .neg a => .neg (a.mapC φ)
  | .inv a => .inv (a.mapC φ)
  | .zpow a z => .zpow (a.mapC φ) z
  | .exp a => .exp (a.mapC φ)
  | .log a => .log (a.mapC φ)

end MapE


/-- **TB-D5 (v2).** Typed refusals (decision 1: `tooMany` removed). -/
inductive RefuseC where
  /-- An inverse of `0`, a negative power of `0` or a `log 0`, in the tower. -/
  | undefined
  /-- An exp whose argument's derivative has a fractional coefficient on a log generator that no
  rescaled or rebased exp generator absorbs (after the coprime-base split, decision 2). -/
  | rootOverLog
  /-- **(v2, decision 3)** The tower's restarts (rescale, rebase) did not settle within the fuel.
  Its meaning (TB-S6, by L5: a restart is never requested in the class) is to be proved; if it
  is not, this reason is replaced by `outOfScope` (decision 3). -/
  | outOfClass
  /-- **(v2, decision 3)** An honest out-of-scope refusal: claims nothing (an algebraic constant
  such as `e^{½ log 2}`, the constants' basis not settling, a non-monomial symbol part). -/
  | outOfScope (why : String)
  /-- The builder's own failure (TB-S8′ says it does not happen under its hypotheses). -/
  | internal (why : String)
  deriving DecidableEq

section Builder

open CompPoly CPolynomial

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D5 (v2).** Untrusted constant operations of a configuration. Each output is checked by
the builder (an exact identity in `K`) before it is used, except `logIndep`, which is a check
itself (sound for `FQ`: TB-S10a). -/
structure ConstOps (K₀ K : Type) where
  /-- A candidate preimage under `ι`. -/
  back : K → Option K₀ := fun _ => none
  /-- A candidate split `κ = κ₀ · Π σₑ^{nₑ}` over the given exp symbols. -/
  splitSym : List K → K → Option (K × List ℤ) := fun _ _ => none
  /-- A candidate relation `κ^N = ± Π bᵢ^{mᵢ}`. -/
  logRel : List K → K → Option (ℕ × List ℤ) := fun _ _ => none
  /-- `true` only if `bs ++ [κ]` is multiplicatively independent modulo `±1`. -/
  logIndep : List K → K → Bool := fun _ _ => false

/-- **TB-D5.** The builder's configuration: the inclusion, the number of symbols, the symbols, the
constant operations. -/
structure BCfg (K₀ K : Type) [Field K₀] [Field K] where
  ι : K₀ → K
  J : ℕ
  σ : List K
  ops : ConstOps K₀ K := {}

/-! ### (v2, decision 2) The coprime squarefree base of the log arguments -/

/-- Polynomials in level `j`'s variable: `x` over `K` (`j = 0`), `tⱼ` over level `j − 1`. -/
def PolyLv (K : Type) [Field K] [DecidableEq K] [CharZero K] : ℕ → Type
  | 0 => Poly K
  | j + 1 => Poly (LvlK K j)

/-- A piece of the base: a level and a monic squarefree polynomial in its variable. -/
abbrev Piece (K : Type) [Field K] [DecidableEq K] [CharZero K] := Σ j : ℕ, PolyLv K j

/-- Yun's squarefree factors with their multiplicities (nonconstant ones). -/
def sqfPieces {F : Type} [Field F] [DecidableEq F] (p : Poly F) : List (Poly F × ℕ) :=
  ((Risch.Poly.yun p).zipIdx.map fun ai => (ai.1, ai.2 + 1)).filter fun ai => 0 < ai.1.natDegree

/-- **TB-D5 (v2).** `v = c · Π pᵢ^{eᵢ}` with monic squarefree pieces level by level (the
numerator's leading coefficient recursed into the level below; reduced denominators are monic). -/
def decompLv : (n : ℕ) → LvlK K n → List (Piece K × ℤ) × K
  | 0, v =>
    let f : Frac K := v
    let lc := f.1.num.leadingCoeff
    ((sqfPieces (C lc⁻¹ * f.1.num)).map (fun ae => (⟨0, ae.1⟩, (ae.2 : ℤ))) ++
      (sqfPieces f.1.den).map (fun ae => (⟨0, ae.1⟩, -(ae.2 : ℤ))), lc)
  | n + 1, v =>
    let f : Frac (LvlK K n) := v
    let lc := f.1.num.leadingCoeff
    let r := decompLv n lc
    ((sqfPieces (C lc⁻¹ * f.1.num)).map (fun ae => (⟨n + 1, ae.1⟩, (ae.2 : ℤ))) ++
      (sqfPieces f.1.den).map (fun ae => (⟨n + 1, ae.1⟩, -(ae.2 : ℤ))) ++ r.1, r.2)

/-- Insert a squarefree polynomial into a coprime squarefree base (flags: covered by the
generators' radicals). Returns the new base, the split parts of covered pieces (each needs a
witness generator) and the parts of the inserted polynomial. -/
def insertF {F : Type} [Field F] [DecidableEq F] :
    List (Poly F × Bool) → Poly F → List (Poly F × Bool) × List (Poly F) × List (Poly F)
  | [], p => if p.natDegree = 0 then ([], [], []) else ([(p, false)], [], [p])
  | (q, cv) :: B, p =>
    if p.natDegree = 0 then ((q, cv) :: B, [], []) else
    let g := gcdMonic q p
    if g.natDegree = 0 then
      let r := insertF B p
      ((q, cv) :: r.1, r.2.1, r.2.2)
    else
      let q' := q / g
      let r := insertF B (p / g)
      let keep := if q'.natDegree = 0 then [] else [(q', cv)]
      ((g, cv) :: keep ++ r.1, (if cv && decide (0 < q'.natDegree) then [g] else []) ++ r.2.1,
        g :: r.2.2)

def insertLv : (j : ℕ) → List (PolyLv K j × Bool) → PolyLv K j →
    List (PolyLv K j × Bool) × List (PolyLv K j) × List (PolyLv K j)
  | 0, B, p => insertF (F := K) B p
  | j + 1, B, p => insertF (F := LvlK K j) B p

def PolyLv.beq : (j : ℕ) → PolyLv K j → PolyLv K j → Bool
  | 0, a, b => decide ((show Poly K from a) = (show Poly K from b))
  | j + 1, a, b => decide ((show Poly (LvlK K j) from a) = (show Poly (LvlK K j) from b))

/-- The base at one level. -/
def baseAt (B : List (Piece K × Bool)) (j : ℕ) : List (PolyLv K j × Bool) :=
  B.filterMap fun pc => if h : pc.1.1 = j then some (h ▸ pc.1.2, pc.2) else none

def setAt (B : List (Piece K × Bool)) (j : ℕ) (L : List (PolyLv K j × Bool)) :
    List (Piece K × Bool) :=
  B.filter (fun pc => pc.1.1 ≠ j) ++ L.map fun ac => (⟨j, ac.1⟩, ac.2)

/-- A piece as a witness (the checker evaluates it at the current level). -/
def pieceLW : (j : ℕ) → PolyLv K j → LW K
  | 0, a => LW.ofLvl 0 (show LvlK K 0 from Frac.ofP (a : Poly K))
  | j + 1, a => LW.ofLvl (j + 1) (show LvlK K (j + 1) from (Frac.ofP (a : Poly (LvlK K j))))

/-- **TB-D5 (v2).** Insert a log argument's pieces into the base. Returns the new base (every part
of the argument covered) and the witnesses to push: split parts of covered pieces and uncovered
parts of the argument, in order. -/
def splitIn (B : List (Piece K × Bool)) : List (Piece K × ℤ) → List (Piece K × Bool) × List (LW K)
  | [] => (B, [])
  | (⟨j, a⟩, _) :: ps =>
    let r := insertLv j (baseAt B j) a
    let unc := r.2.2.filter fun q => (r.1.find? fun bc => PolyLv.beq j bc.1 q).any (!·.2)
    let ws := r.2.1 ++ unc
    let Bj := r.1.map fun bc =>
      if (r.2.2.any fun q => PolyLv.beq j bc.1 q) || (r.2.1.any fun q => PolyLv.beq j bc.1 q)
      then (bc.1, true) else bc
    let rest := splitIn (setAt B j Bj) ps
    (rest.1, ws.map (pieceLW j) ++ rest.2)

/-! ### The builder's state -/

/-- One pass's choices: exp generators' scale and rebase, log generators' shifts, and (v2) the
exp constants' divisors (by the position that created the entry). -/
structure BRun (K : Type) where
  scale : List (ℕ × ℕ) := []
  lc : List (ℕ × List (ℕ × ℤ)) := []
  shift : List (ℕ × K) := []
  ediv : List (ℕ × ℕ) := []
  /-- (v2) No more re-basing of the exp constants: a fractional coefficient adds an entry (the
  ledger is then not free, `ledgerFreeB` says so, and `IndepRun` fails; the build does not). -/
  efix : Bool := false
  /-- (v2, decision 2, on demand) Log positions whose argument is split over the coprime base: a
  later fractional coefficient on their generator requested it (splitting every argument costs
  gcds over `FQ`'s unreduced fractions). -/
  splitAt : List ℕ := []

/-- The mirror over `K₀`: the checker's walk with the same annotations, the symbols read as `0`
(untrusted: it only proposes the descent, which `repOfC` checks by lifting). -/
abbrev Mirror (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] :=
  StC K₀ × List (ℕ × AnnC K₀) × List (LedgerE K₀)

/-- The builder's state. -/
structure BSt (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  s : StC K
  anns : List (ℕ × AnnC K)
  L : List (LedgerE K)
  /-- (v2) The position that created each ledger entry. -/
  epos : List ℕ
  isExp : List Bool
  gpos : List ℕ
  /-- Log-constant events `(position, relation, N, ledger entry)` (for the shifts). -/
  ev : List (ℕ × List ℚ × ℕ × ℕ)
  m0 : Option (Mirror K₀)
  /-- (v2) The coprime squarefree base of the radicals' pieces. -/
  base : List (Piece K × Bool)

inductive BR (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  | go (b : BSt K₀ K)
  /-- A refusal, with the state reached (the trace that SF reads). -/
  | fail (why : RefuseC) (b : Option (BSt K₀ K))
  | rescale (upd : List (ℕ × ℕ × List (ℕ × ℤ)))
  /-- (v2) The exp constants' basis is refined: entry created at a position, divided further. -/
  | rescaleE (upd : List (ℕ × ℕ))
  /-- (v2) Split these log positions' arguments over the base (decision 2, on demand). -/
  | rescaleS (ps : List ℕ)

def lookD {α : Type} (l : List (ℕ × α)) (p : ℕ) (d : α) : α :=
  ((l.find? (·.1 = p)).map (·.2)).getD d

def unitV (n i : ℕ) (z : ℤ) : List ℤ := (List.range n).map fun j => if j = i then z else 0

/-- **(v2)** `Q` in the `ℤ`-span of the ledger's exponents (`Σ mᵢaᵢ`), exactly: `spanQS` over the
constants, then integrality (the ledger's exponents are `ℚ`-independent, TB-S10). -/
def solveZ (σ : List K) (L : List (LedgerE K)) (Q : K) : Option (List ℤ) :=
  let as := L.map (·.a σ)
  match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
  | some r => if (List.finRange as.length).all (fun j => (r j).den == 1) then
      some ((List.finRange as.length).map fun j => (r j).num) else none
  | none => none

/-- The mirror's value at a position, read at the main walk's level (or nothing). -/
def BSt.get0 (b : BSt K₀ K) (q : ℕ) : Option (LvlK K₀ b.s.n) :=
  b.m0.bind fun m => if h : m.1.n = b.s.n then (m.1.get q).map (h ▸ ·) else none

/-- Apply the checker's own step with the builder's annotation, and the mirror's. -/
def BSt.apply (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (a : AnnC K) (L : List (LedgerE K)) (a0 : Option (AnnC K₀ × List (LedgerE K₀)))
    (gen : Option Bool) (ev : List (ℕ × List ℚ × ℕ × ℕ)) (epos : List ℕ)
    (base : List (Piece K × Bool)) : BR K₀ K :=
  match visitC cf.σ L sub b.s p a with
  | .ok s' =>
    let m0' : Option (Mirror K₀) := do
      let (s0, an0, _) ← b.m0
      let (a0, L0) ← a0
      match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
      | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
      | .error _ => none
    .go ⟨s', b.anns ++ [(p, a)], L, epos, b.isExp ++ (gen.map ([·])).getD [],
      b.gpos ++ (gen.map fun _ => [p]).getD [], ev, m0', base⟩
  | .error m => .fail (.internal m) (some b)

/-- **(v2)** The log-constant step: `vᴺ = κ·Πρᵏ`. The symbol part of `κ` is split off over the
exp entries, a relation with the log entries is used when one is checked, else a new entry
(decision: log constants over a base of their arguments; TB-S10). -/
def logConstAnn (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) :
    Option (AnnC K × List (LedgerE K) × Bool) :=
  let L := b.L
  let ex := L.zipIdx.filterMap fun ei => match ei.1 with
    | .expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none
  let lg := L.zipIdx.filterMap fun ei => match ei.1 with
    | .logK _ _ bb => some (ei.2, bb) | _ => none
  let prodE (n : List ℤ) : K := (ex.zip n).foldr (fun en acc => en.1.2 ^ en.2 * acc) 1
  let (κ0, nE) : K × List ℤ := match cf.ops.splitSym (ex.map (·.2)) κ with
    | some (κ0, n) => if n.length = ex.length ∧ κ0 * prodE n = κ then (κ0, n)
        else (κ, ex.map fun _ => 0)
    | none => (κ, ex.map fun _ => 0)
  let place (lgm : List ℤ) (exm : List ℤ) (len : ℕ) : List ℤ :=
    (List.range len).map fun i =>
      (((lg.zip lgm).find? (·.1.1 = i)).map (·.2)).getD
        ((((ex.zip exm).find? (·.1.1 = i)).map (·.2)).getD 0)
  if κ0 = 1 then some (.rwL N k (place [] nE L.length), L, false)
  else if κ0 ^ 2 = 1 then
    some (.rwL (2 * N) (k.map (2 * ·)) (place [] (nE.map (2 * ·)) L.length), L, false)
  else
    let rel : Option (ℕ × List ℤ) := match cf.ops.logRel (lg.map (·.2)) κ0 with
      | some (N2, m) =>
        if 0 < N2 ∧ m.length = lg.length ∧
            κ0 ^ (2 * N2) = ((lg.zip m).foldr (fun bm acc => bm.1.2 ^ bm.2 * acc) 1) ^ 2
        then some (N2, m) else none
      | none => none
    match rel with
    | some (N2, m) =>
      some (.rwL (2 * N * N2) (k.map (2 * N2 * ·))
        (place (m.map (2 * ·)) (nE.map (2 * N2 * ·)) L.length), L, false)
    | none =>
      if L.length < cf.J then
        let i := L.length
        let L' := L ++ [.logK i 1 κ0]
        some (.rwL N k (place [] nE L'.length |>.set i 1), L', true)
      else none

/-- **TB-D5 (v2). One step of the builder.** -/
def bstep (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (b : BSt K₀ K) (p : ℕ) : BR K₀ K :=
  let s := b.s
  let ch (c : ExprK K) := s.get (posOf sub c)
  let ch0 (c : ExprK K) := b.get0 (posOf sub c)
  let L := b.L
  let L0 : Option (List (LedgerE K₀)) := b.m0.map (·.2.2)
  let same (a0 : AnnC K₀) : Option (AnnC K₀ × List (LedgerE K₀)) := L0.map (a0, ·)
  let ap (a : AnnC K) (a0 : Option (AnnC K₀ × List (LedgerE K₀))) (gen : Option Bool) :=
    b.apply cf sub sub0 p a L a0 gen b.ev b.epos b.base
  match sub[p]? with
  | none => .fail (.internal "range") (some b)
  | some node =>
  match node with
  | .inv c => match ch c with
    | some v => if v = 0 then .fail .undefined (some b) else ap .plain (same .plain) none
    | none => .fail (.internal "child") (some b)
  | .zpow c z => match ch c with
    | some v => if z < 0 ∧ v = 0 then .fail .undefined (some b) else ap .plain (same .plain) none
    | none => .fail (.internal "child") (some b)
  | .exp c => match ch c with
    | none => .fail (.internal "child") (some b)
    | some v =>
      match spanQS s.T.w (s.T.D v) with
      | none =>
        let d := lookD rn.scale p 1
        let cs := lookD rn.lc p []
        let cv : List ℤ := (List.range s.n).map fun j =>
          if b.isExp.getD j false then 0 else lookD cs (b.gpos.getD j 0) 0
        let q : K := ((ch0 c).bind fun v0 => constOfK (v - LvlK.mapF cf.ι s.n v0)).getD 0
        let try1 := (solveZ cf.σ L (q - s.shK cv)).map fun m => AnnC.genE d cv q m
        let try2 := (solveZ cf.σ L (0 - s.shK cv)).map fun m => AnnC.genE d cv 0 m
        match try1 <|> try2 with
        | some a =>
          let a0 : AnnC K₀ := match a with
            | .genE d cv _ m => .genE d cv 0 m
            | _ => .plain
          -- (v2) the exp generator's radical `t` covers the piece `X` at the new level
          match b.apply cf sub sub0 p a L (same a0) (some true) b.ev b.epos b.base with
          | .go b' => .go ⟨b'.s, b'.anns, b'.L, b'.epos, b'.isExp, b'.gpos, b'.ev, b'.m0,
              b'.base ++ [(⟨s.n + 1, (X : Poly (LvlK K s.n))⟩, true)]⟩
          | r => r
        | none => .fail (.internal "genE: ledger") (some b)
      | some r =>
        let bad := (List.finRange s.n).filter fun j => (r j).den ≠ 1
        let badL := bad.filter fun j => !(b.isExp.getD j.1 false)
        let badE := bad.filter fun j => b.isExp.getD j.1 false
        let unsplit := (badL.map fun l => b.gpos.getD l.1 0).filter fun g => !(rn.splitAt.contains g)
        if unsplit ≠ [] then .rescaleS unsplit.eraseDups
        else if badL ≠ [] then
          let tryE (e : Fin s.n) : Option (ℕ × ℕ × List (ℕ × ℤ)) :=
            let q := (r e).den
            let pe := (r e).num
            (badL.foldr (fun l acc => acc.bind fun cl =>
              ((List.range q).find? fun (c : ℕ) => ((r l - (pe : ℚ) / q * (c : ℚ)).den = 1)).map
                fun c => (b.gpos.getD l.1 0, (c : ℤ)) :: cl) (some [])).map
              fun cl => (b.gpos.getD e.1 0, q, cl)
          match badE.findSome? tryE with
          | some u => .rescale [u]
          | none => .fail .rootOverLog (some b)
        else if bad ≠ [] then .rescale (bad.map fun j => (b.gpos.getD j.1 0, (r j).den, []))
        else
          let k : List ℤ := (List.finRange s.n).map fun j => (r j).num
          match constOfK (v - combZ (vecOf k s.n) s.T.theta) with
          | none => .fail (.internal "exp: not a constant") (some b)
          | some q =>
            let Q := q + s.shK k
            let as := L.map (·.a cf.σ)
            let newE : BR K₀ K :=
              if L.length < cf.J then
                let i := L.length
                let a := Q / ((lookD rn.ediv p 1 : ℕ) : K)
                let L' := L ++ [.expK i a]
                let m := unitV L'.length i ((lookD rn.ediv p 1 : ℕ) : ℤ)
                let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
                  let L0 ← L0
                  let v0 ← ch0 c
                  let m0 ← b.m0
                  if h : m0.1.n = s.n then
                    let q0 ← constOfK (v0 - combZ (vecOf k s.n) (h ▸ m0.1.T.theta))
                    pure (.rwE k m, L0 ++ [.expK i (q0 / ((lookD rn.ediv p 1 : ℕ) : K₀))])
                  else none
                b.apply cf sub sub0 p (.rwE k m) L' a0 none b.ev (b.epos ++ [p]) b.base
              else .fail (.internal "ledger full") (some b)
            match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
            | some rr =>
              let fr := (List.finRange as.length).filter fun j => (rr j).den ≠ 1
              if fr = [] then
                let m := (List.finRange as.length).map fun j => (rr j).num
                ap (.rwE k m) (same (.rwE k m)) none
              else if !rn.efix && !(fr.any (fun j => match L.getD j.1 (.expK 0 0) with
                  | .logK .. => true | _ => false)) then
                .rescaleE (fr.map fun j => (b.epos.getD j.1 0, (rr j).den))
              else
                -- an algebraic constant (a fractional multiple of a log constant, `e^{½ log 2}`), or
                -- re-basing given up: a new entry, the ledger not free (decision 1: no refusal)
                newE
            | none => newE
  | .log c => match ch c with
    | none => .fail (.internal "child") (some b)
    | some v =>
      if v = 0 then .fail .undefined (some b) else
      match spanQS s.T.w (s.T.D v / v) with
      | none =>
        if !(rn.splitAt.contains p) then
          ap (.genL (lookD rn.shift p 0)) (same (.genL 0)) (some false)
        else
        -- (v2, decision 2) split the argument over the coprime squarefree base
        let dc := decompLv s.n v
        let sp := splitIn b.base dc.1
        match dc.1, sp.2 with
        | [(_, 1)], [_] =>
          -- a single new piece: the argument itself is the generator (v1's `genL`)
          match b.apply cf sub sub0 p (.genL (lookD rn.shift p 0)) L (same (.genL 0)) (some false)
              b.ev b.epos sp.1 with
          | r => r
        | _, ws =>
          -- push the witness generators, then visit the position as a rewrite (next pass of
          -- `bstep` at the same position, now in span)
          let push : BR K₀ K := ws.foldl (fun acc u => match acc with
            | .go bb =>
              let uv : LvlK K bb.s.n := u.eval bb.s.n
              if uv = 0 then acc else
              match spanQS bb.s.T.w (bb.s.T.D uv / uv) with
              | some _ => acc
              | none =>
                let a0 := (u.mapO cf.ops.back).map fun u0 => (AnnC.genW u0 0)
                match visitC cf.σ bb.L sub bb.s p (.genW u (lookD rn.shift p 0)) with
                | .ok s' =>
                  let m0' : Option (Mirror K₀) := do
                    let (s0, an0, L0) ← bb.m0
                    let a0 ← a0
                    match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
                    | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
                    | .error _ => none
                  .go ⟨s', bb.anns ++ [(p, AnnC.genW u (lookD rn.shift p 0))], bb.L, bb.epos,
                    bb.isExp ++ [false], bb.gpos ++ [p], bb.ev, m0', bb.base⟩
                | .error m => .fail (.internal m) (some bb)
            | r => r) (.go ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0, sp.1⟩)
          match push with
          | .go bb => logRw cf sub sub0 bb p c
          | r => r
      | some _ => logRw cf sub sub0 b p c
  | _ => ap .plain (same .plain) none
where
  /-- The log position as a rewrite (in span). -/
  logRw (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K) (p : ℕ)
      (c : ExprK K) : BR K₀ K :=
    let s := b.s
    match s.get (posOf sub c) with
    | none => .fail (.internal "child") (some b)
    | some v =>
      match spanQS s.T.w (s.T.D v / v) with
      | none => .fail (.internal "split: still not in span") (some b)
      | some r =>
        let N := denL r
        let k : List ℤ := (List.finRange s.n).map fun j => ((N : ℚ) * r j).num
        match constOfK (v ^ N / radProdK (vecOf k s.n) s.T.rad) with
        | none => .fail (.internal "log: not a constant") (some b)
        | some κ =>
          match logConstAnn cf b N k κ with
          | none => .fail (.internal "ledger full") (some b)
          | some (a, L', isNew) =>
            let L0 := b.m0.map (·.2.2)
            let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
              let L0 ← L0
              if isNew then
                let v0 ← b.get0 (posOf sub c)
                let m0 ← b.m0
                if h : m0.1.n = s.n then
                  let κ0 ← constOfK (v0 ^ N / radProdK (vecOf k s.n) (h ▸ m0.1.T.rad))
                  match a with
                  | .rwL N' k' m' => pure (.rwL N' k' m', L0 ++ [.logK L0.length 1 κ0])
                  | _ => none
                else none
              else match a with
                | .rwL N' k' m' => pure (.rwL N' k' m', L0)
                | _ => none
            let ev := if isNew then b.ev ++ [(p, List.ofFn r, N, b.L.length)] else b.ev
            let epos := if isNew then b.epos ++ [p] else b.epos
            b.apply cf sub sub0 p a L' a0 none ev epos b.base

/-- One pass over the positions (post-order), with a starting ledger and mirror ledger. -/
def bpass (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (L : List (LedgerE K)) (epos : List ℕ) (L0 : Option (List (LedgerE K₀))) : BR K₀ K :=
  let rec go : List ℕ → BSt K₀ K → BR K₀ K
    | [], b => .go b
    | p :: ps, b =>
      match bstep cf rn sub sub0 b p with
      | .go b' => go ps b'
      | r => r
  go (List.range sub.length)
    ⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩

def mergeScale (old : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)))
    (upd : List (ℕ × ℕ × List (ℕ × ℤ))) : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)) :=
  upd.foldl (fun (sc, lc) (p, d', c') =>
    let d := lookD sc p 1
    let c := lookD lc p []
    let keys := (c.map (·.1) ++ c'.map (·.1)).eraseDups
    let cNew := keys.map fun g => (g, lookD c g 0 + (d : ℤ) * lookD c' g 0)
    ((sc.filter (·.1 ≠ p)) ++ [(p, d * d')], (lc.filter (·.1 ≠ p)) ++ [(p, cNew)])) old

def mergeE (old : List (ℕ × ℕ)) (upd : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  upd.foldl (fun acc pd => (acc.filter (·.1 ≠ pd.1)) ++ [(pd.1, lookD acc pd.1 1 * pd.2)]) old

/-- The log generators' shifts that absorb pass 1's log constants (the prototype's choice: a log
generator in the relation, or a log generator whose `K`-multiple is an exp generator's argument). -/
def shiftsOf (cf : BCfg K₀ K) (b : BSt K₀ K) : List (ℕ × K) :=
  b.ev.foldl (fun acc (_, r, N, i) =>
    let c := cf.σ.getD i 0
    let ws := List.ofFn b.s.T.w
    let idx := (List.range r.length).filter fun j => r.getD j 0 ≠ 0
    let cand := idx.findSome? fun j =>
      if b.isExp.getD j false then none else
      let g := b.gpos.getD j 0
      if acc.any (·.1 = g) then none else some (g, c / ((N : K) * (r.getD j 0 : K)))
    let cand := cand <|> idx.findSome? fun j =>
      if !(b.isExp.getD j false) then none else
      (List.range j).findSome? fun l =>
        if b.isExp.getD l false then none else
        let g := b.gpos.getD l 0
        if acc.any (·.1 = g) then none else
        match ws[j]?, ws[l]? with
        | some wj, some wl =>
          if wl = 0 then none else
          match constOfK (wj / wl) with
          | some mm => if mm = 0 then none else
              some (g, c / ((N : K) * (r.getD j 0 : K) * mm))
          | none => none
        | _, _ => none
    match cand with
    | some gs => acc ++ [gs]
    | none => acc) []

/-- The certificate from a finished pass; the descent is the mirror's tower and top value. -/
def BSt.cert (cf : BCfg K₀ K) (sub : List (ExprK K)) (b : BSt K₀ K) : RepCertC K₀ K :=
  let dsc : Option (DescentC K₀) := do
    let (s0, _, _) ← b.m0
    let v0 ← s0.get (sub.length - 1)
    let v ← b.s.get (sub.length - 1)
    if h : s0.n = b.s.n then
      if towEq (TowerK.mapF cf.ι (h ▸ s0.T)) b.s.T && LvlK.mapF cf.ι b.s.n (h ▸ v0) == v then
        pure ⟨s0.n, s0.T, v0⟩
      else none
    else none
  ⟨b.anns, b.L, dsc⟩

/-- **TB-D5 (v2).** Pass 1 with its restarts (tower rescale/rebase; exp constants' basis), at most
`12`. Returns the outcome, the choices, and whether a tower restart happened. -/
def loopA (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → BR K₀ K × BRun K × Bool
  | 0, rn, tw => (.fail .outOfClass none, rn, tw)
  | fuel + 1, rn, tw =>
    match bpass cf rn sub sub0 [] [] (some []) with
    | .rescale upd =>
      let sc := mergeScale (rn.scale, rn.lc) upd
      loopA cf sub sub0 fuel { rn with scale := sc.1, lc := sc.2 } true
    | .rescaleS ps => loopA cf sub sub0 fuel { rn with splitAt := rn.splitAt ++ ps } tw
    | .rescaleE upd =>
      if fuel = 0 then
        -- re-basing given up: one more pass adding entries (no refusal on constants)
        let rn' := { rn with efix := true }
        match bpass cf rn' sub sub0 [] [] (some []) with
        | .rescale _ | .rescaleE _ | .rescaleS _ => (.fail .outOfClass none, rn', true)
        | r => (r, rn', tw)
      else loopA cf sub sub0 fuel { rn with ediv := mergeE rn.ediv upd } tw
    | r => (r, rn, tw)

/-- **TB-D5 (v2). The builder with its trace.** Pass 1 with its restarts; if it met log constants,
pass 2 with the shifts that absorb them (pass 1's ledger kept); pass 2's certificate when its mirror
gives a descent, else pass 1's; the result re-checked by `repOfC` (a failure is `internal`). The
trace is pass 1's last state (finished or refused), which SF and the independence hypothesis read
(TB-D8). -/
def buildCT (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    Except RefuseC (RepCertC K₀ K) × Option (BSt K₀ K) :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  let checked (c : RepCertC K₀ K) : Except RefuseC (RepCertC K₀ K) :=
    match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
    | .ok _ => .ok c
    | .error m => .error (.internal s!"checker: {m}")
  match loopA cf sub sub0 12 {} false with
  | (.fail w b, _, _) => (.error w, b)
  | (.rescale _, _, _) | (.rescaleE _, _, _) | (.rescaleS _, _, _) => (.error (.internal "rescale"), none)
  | (.go b1, rn, _) =>
    let c1 := b1.cert cf sub
    if b1.ev = [] then (checked c1, some b1) else
    match bpass cf { rn with shift := shiftsOf cf b1 } sub sub0 b1.L b1.epos
        (b1.m0.map (·.2.2)) with
    | .go b2 =>
      let c2 := b2.cert cf sub
      (if c2.descent.isSome then checked c2 else checked c1, some b1)
    | _ => (checked c1, some b1)

/-- **TB-D5 (v2). The builder.** -/
def buildC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Except RefuseC (RepCertC K₀ K) := (buildCT cf e₀).1

/-- **TB-D5 (v2). The trace** (TB-D8's SF and independence read it). -/
def traceC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Option (BSt K₀ K) := (buildCT cf e₀).2

/-- **TB-D5 (v2).** The number of exp/log subterms: the symbols the run is given (decision 1;
each position adds at most one ledger entry). -/
def nEL (e : ExprK K₀) : ℕ :=
  (e.subterms.filter fun s => match s with | .exp _ | .log _ => true | _ => false).length

/-- **TB-D5 (v2). The ledger-freedom check** (decision: symbols avoid every known relation): the log
entries' arguments are certified independent one by one (`logIndep`), and the exponents (the exp
entries' `a`, the log entries' `c·σᵢ`) are `ℚ`-independent (`spanQS`, exact). -/
def ledgerFreeB (cf : BCfg K₀ K) (L : List (LedgerE K)) : Bool :=
  let bs := L.filterMap fun e => match e with | .logK _ _ bb => some bb | _ => none
  let as := L.map (·.a cf.σ)
  (List.range bs.length).all (fun i => cf.ops.logIndep (bs.take i) (bs.getD i 0)) &&
    (List.range as.length).all fun i =>
      let pre := as.take i
      (spanQS (k := 0) (fun j : Fin pre.length => LvlK.cst 0 (pre.get j))
        (LvlK.cst 0 (as.getD i 0))).isNone

end Builder


/-! ## TB-D6: the run -/

section Run

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D6.** The run's data: the inclusion, the builder's configuration. -/
structure RunC (K₀ K : Type) [Field K₀] [Field K] where
  cf : BCfg K₀ K

/-- **TB-D6.** The answer. -/
inductive ResultC (e₀ : ExprK K₀) (R : RunC K₀ K) where
  /-- ADR 0044's run answered (conservativity: tried first, unchanged). -/
  | viaP (r : ParamResult e₀)
  /-- The symbols cancelled: S2's run on the tower and top value over `K₀` (a log tower). -/
  | ranAbs (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  /-- Not absorbed: S2's run over `K'`, the remaining symbols generic parameters (decision 1 (b)). -/
  | ranGen (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- A checked representation with an exp step: S2b's (ADR 0051). Claims nothing yet. -/
  | toS2b (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  | refused (why : RefuseC)
  /-- The builder's certificate failed the checker (claims nothing). -/
  | unchecked (m : String)

/-- **TB-D6. The run.** ADR 0044's run first (`buildS`); on its refusal, the tower builder. -/
def integrateC (R : RunC K₀ K) (e₀ : ExprK K₀) : ResultC e₀ R :=
  match integrateP buildS e₀ with
  | .ran c o h hL r => .viaP (.ran c o h hL r)
  | .refused _ =>
    let e := e₀.mapC R.cf.ι
    match buildC R.cf e₀ with
    | .error w => .refused w
    | .ok c =>
      match h : repOfC R.cf.ι R.cf.J R.cf.σ e c with
      | .error m => .unchecked m
      | .ok o =>
        match hd : o.descent with
        | some (T₀, top₀) =>
          if logTowerB T₀ then .ranAbs c o h T₀ top₀ hd (rischK₀ PD checkTowerS T₀ top₀)
          else .toS2b c o h
        | none =>
          if logTowerB o.T then .ranGen c o h hd (rischK₀ PD checkTowerS o.T o.top)
          else .toS2b c o h

end Run


/-! ## TB-D7: what an answer means -/

section Meaning

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **TB-D7.** The structure's `A` contains the constants and is closed under division by positive
integers (true in ADR 0037/0040's germ models; a rescaled exp generator `exp(a/d)` needs it). -/
def QDiv (C : Type u) [Field C] [Algebra C L] (S : ExpLog L) : Prop :=
  (∀ c : C, algebraMap C L c ∈ S.A) ∧ ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A

/-- **TB-D7.** A reading of `K'` agrees with the ledger: each entry's `E(a) = b` holds. -/
def LedgerConsistent (σ : List K) (Lg : List (LedgerE K)) (κ' : K →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, algebraMap C L (κ' (ent.a σ)) ∈ S.A ∧
    S.E (algebraMap C L (κ' (ent.a σ))) = algebraMap C L (κ' (ent.b σ))

/-- **TB-D7.** The ledger's data lie in `K₀` and, read by `κ`, each `log` entry's `b` lies in
`S.P` (its log is defined). -/
def LedgerDefined (ι : K₀ → K) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, match ent with
    | .logK _ c b => ∃ c₀ b₀, ι c₀ = c ∧ ι b₀ = b ∧ κ c₀ ≠ 0 ∧ algebraMap C L (κ b₀) ∈ S.P
    | .expK _ a => ∃ a₀, ι a₀ = a

/-- **TB-D7.** `s` are the symbols' values the ledger determines: `sᵢ = Lg b / c` for a `log`
entry, `sᵢ = E a` for an `exp` entry; a symbol with no entry is `0`. -/
def LedgerValues (ι : K₀ → K) (J : ℕ) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L)
    (s : List C) : Prop :=
  s.length = J ∧ ∀ i < J, match Lg[i]? with
    | some (.logK _ c b) => ∀ c₀ b₀, ι c₀ = c → ι b₀ = b →
        algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) = S.Lg (algebraMap C L (κ b₀))
    | some (.expK _ a) => ∀ a₀, ι a₀ = a → algebraMap C L (s.getD i 0) = S.E (algebraMap C L (κ a₀))
    | none => s.getD i 0 = 0

open CompPoly CPolynomial in
/-- Every coefficient in `K` of a level element (numerators and denominators, through the
levels). -/
def coeffsF : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n)

/-- **TB-D7. Where the specialization is defined** (the lead's "or the statement says where"):
a subring `R` of `K'` with a ring hom to `C` that reads `K₀` by `κ` and the symbols as `s`, and
contains every coefficient of the walk's values, the shifts, and the ledger's data. Reduced
fractions have monic denominators, so only these coefficients' denominators can vanish. -/
def SpecDefined (ι : K₀ → K) (σ : List K) (o : RepOutC K₀ K) (κ : K₀ →+* C) (s : List C) : Prop :=
  ∃ (R : Subring K) (ψ : R →+* C),
    (∀ c₀, ∃ h : ι c₀ ∈ R, ψ ⟨_, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∃ h : σ.getD i 0 ∈ R, ψ ⟨_, h⟩ = s.getD i 0) ∧
    (∀ pv ∈ o.vals, ∀ c ∈ coeffsF o.n pv.2, c ∈ R) ∧ (∀ h ∈ o.sh, h ∈ R)

/-- **TB-D7 (v2).** The certificate has a witness generator (decision 2). -/
def RepCertC.hasW (c : RepCertC K₀ K) : Bool :=
  c.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false

/-- **TB-D7 (v2).** Logarithmic primitives exist: a witness generator `genW u h` is realized as a
primitive of `u′/u`. **Open for the review:** germ models satisfy it only for `u` without a zero or
pole at the point; the precise hypothesis (per realized witness) is a decision for the lead. -/
def WLogs (L : Type u) [Field L] [Differential L] : Prop := ∀ y : L, y ≠ 0 → ∃ ℓ : L, ℓ′ * y = y′

/-- The log entries' arguments `bᵢ` and the exp entries' exponents `aⱼ`. -/
def logBs (Lg : List (LedgerE K)) : List K :=
  Lg.filterMap fun e => match e with | .logK _ _ b => some b | _ => none

def expAs (Lg : List (LedgerE K)) : List K :=
  Lg.filterMap fun e => match e with | .expK _ a => some a | _ => none

/-- **TB-D7 (v2). A free ledger** (decision: symbols avoid every known relation): the log entries'
arguments are multiplicatively independent modulo `±1`, and the exponents (`c·σᵢ` for log
entries, `a` for exp entries) are `ℚ`-linearly independent in `K'`. -/
def LedgerFree (σ : List K) (Lg : List (LedgerE K)) : Prop :=
  (∀ m : Fin (logBs Lg).length → ℤ, (∏ i, (logBs Lg).get i ^ m i) ^ 2 = 1 → m = 0) ∧
  (∀ r : Fin (Lg.map (·.a σ)).length → ℚ, ∑ i, (r i : K) * (Lg.map (·.a σ)).get i = 0 → r = 0)

/-- **TB-D7.** The answer's claim. `κ` reads `K₀`; `κ'` reads `K'` (used by `ranGen` only). -/
def ResultC.Holds {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) (X : L) :
    ResultC e₀ R → Prop
  | .viaP r => r.Holds κ S X
  | .ranAbs _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .ranGen _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .toS2b .. | .refused _ | .unchecked _ => True

/-- **TB-D7. The hypotheses an answer needs, per kind** (the statement says where): `ranAbs`
needs the ledger's data defined, the symbols' values, and the specialization defined; `ranGen`
needs a reading `κ'` of `K'` extending `κ` and consistent with the ledger (the remaining symbols as
generic parameters: decision 1 (b)). -/
def ResultC.Hyp {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) :
    ResultC e₀ R → Prop
  | .ranAbs c o _ _ _ _ _ => QDiv C S ∧ LedgerDefined R.cf.ι o.ledger κ S ∧
      (∃ s, LedgerValues R.cf.ι R.cf.J o.ledger κ S s ∧ SpecDefined R.cf.ι R.cf.σ o κ s) ∧
      (c.hasW = false ∨ WLogs L)
  | .ranGen c o _ _ _ => QDiv C S ∧ (∃ κ' : K →+* C, (∀ c₀, κ' (R.cf.ι c₀) = κ c₀) ∧
      LedgerConsistent R.cf.σ o.ledger κ' S) ∧ (c.hasW = false ∨ WLogs L)
  | _ => True

end Meaning

/-! ## TB-D8: the class (stated without the builder) and the interface -/

section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

open Risch.Analytic in
/-- **TB-D8.** Valid: defined in some germ model at a real point, with a structure meeting `QDiv`
(as ADR 0053's `TanValid`). -/
def ValidC (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ) (S : ExpLog (M (r : ℂ))), QDiv ℂ S ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ))

/-- **TB-D8.** The exp/log subterms form a transcendental chain: in post-order, each exp or log
subterm's value is in the field generated over the constants by `X` and the earlier subterms'
values, or transcendental over it (never algebraic of degree `≥ 2`). -/
def ChainTrans {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (σ' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) : Prop :=
  ∀ p < e₀.subterms.length, (match e₀.subterms.getD p .x with
      | .exp _ | .log _ => True
      | _ => False) →
    let F := IntermediateField.adjoin C
      (insert X {y | ∃ q < p, y = (e₀.subterms.getD q .x).eval σ' S X})
    let v := (e₀.subterms.getD p .x).eval σ' S X
    IsAlgebraic F v → v ∈ F

open Risch.Analytic in
/-- **TB-D8. The transcendental class:** in some germ model (generic parameter values, `QDiv`)
where `e₀` is defined, its exp/log subterms form a transcendental chain. -/
def InTransClass (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ) (S : ExpLog (M (r : ℂ))), QDiv ℂ S ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) e₀

/-- **TB-D8 (v2). SF on a trace:** every `wⱼ` of the tower reached lifts from `K₀` (no symbol reaches
the tower's derivation; §3.2 of the spike). -/
def SFb (cf : BCfg K₀ K) (b : BSt K₀ K) : Prop :=
  ∀ j : Fin b.s.n, ∃ w₀ : LvlK K₀ b.s.n, LvlK.mapF cf.ι b.s.n w₀ = b.s.T.w j

/-- **TB-D8 (v2).** SF on the run's trace (`traceC`: pass 1's last state, finished or refused). -/
def SFrun (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  ∃ b, traceC cf e₀ = some b ∧ SFb cf b

/-- **(v2, measurement)** A computable reading of SF on a trace: every coefficient of every `wⱼ` has
a checked preimage under `ι` (`back`). Used by the reach measurement only. -/
def sfB (cf : BCfg K₀ K) (b : BSt K₀ K) : Bool :=
  (List.finRange b.s.n).all fun j => (coeffsF b.s.n (b.s.T.w j)).all fun c => (cf.ops.back c).isSome

/-- **TB-D8 (v2). The independence hypothesis on the trace:** a reading of `K'` extending `κ` and
consistent with the trace's ledger exists, i.e. the ledger's actual values are algebraically
independent over `κ(K₀)` (never refuted by a known relation: TB-S10, TB-S11). -/
def IndepRun {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] (cf : BCfg K₀ K) (e₀ : ExprK K₀)
    (κ : K₀ →+* C) (S : ExpLog L) : Prop :=
  ∃ b, traceC cf e₀ = some b ∧ ∃ κ' : K →+* C, (∀ c₀, κ' (cf.ι c₀) = κ c₀) ∧
    LedgerConsistent cf.σ b.L κ' S

open Risch.Analytic in
/-- **TB-D8 (v2). What a refusal claims.** `rootOverLog`, `outOfClass`: in every germ model where
`e₀` is defined (with `QDiv`) and the trace is SF or independent there, the chain is not
transcendental (decision 3: `outOfClass` keeps this meaning only if it is proved; otherwise it
becomes `outOfScope`). `outOfScope`: nothing. `internal`: `False`. -/
def RefuseC.Meaning (cf : BCfg K₀ K) (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog | .outOfClass => ∀ (κ : K₀ →+* ℂ) (r : ℝ) (S : ExpLog (M (r : ℂ))), QDiv ℂ S →
      e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) →
      (SFrun cf e₀ ∨ IndepRun cf e₀ κ S) →
      ¬ ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) e₀
  | .outOfScope _ => True
  | .internal _ => False

end Class

/-! ## The configuration over `FQ k` (v2: `J` symbols, `J` the input's exp/log count) -/

/-- **TB-D8 (v2).** The symbols `σᵢ = c_{k+1+i}` of `FQ (k + J)`. -/
def symsFQ (k J : ℕ) : List (FQ (k + J)) :=
  (List.range J).map fun i => if h : k + 1 + i < k + J + 1 then FQ.fvar (k + J) ⟨k + 1 + i, h⟩ else 0

namespace FQOps

open Risch.FF

instance {k : ℕ} : Inhabited (FQpair k) := ⟨FQpair.zero⟩

/-- A representative (untrusted proposer: every use is checked by `FQ.mk r = x` first). -/
unsafe def repOfImpl {k : ℕ} (x : FQ k) : FQpair k := Quot.unquot x

@[implemented_by repOfImpl] opaque repOf {k : ℕ} (x : FQ k) : FQpair k

/-- A checked representative. -/
def rep? {k : ℕ} (x : FQ k) : Option (FQpair k) :=
  let r := repOf x
  if FQ.mk r = x then some r else none

mutual
/-- Evaluation of a sparse polynomial at a rational point. -/
def evalSP (pt : ℕ → ℚ) : SP → ℚ
  | .c z => z
  | .p v ts => evalTs pt v ts
def evalTs (pt : ℕ → ℚ) (v : ℕ) : List (ℕ × SP) → ℚ
  | [] => 0
  | (d, a) :: ts => evalSP pt a * pt v ^ d + evalTs pt v ts
end

/-- The value of a checked representative at a point (`none` if its denominator vanishes). -/
def evalAt {k : ℕ} (pt : ℕ → ℚ) (x : FQ k) : Option ℚ := do
  let r ← rep? x
  let d := evalSP pt r.d.val
  if d = 0 then none else some (evalSP pt r.n.val / d)

/-- The points tried (two). -/
def points : List (ℕ → ℚ) := [fun i => (3 + 2 * i : ℚ), fun i => (7 + 5 * i : ℚ)]

/-- One refinement step of a list of naturals toward a coprime base: the first pair with a common
factor `g > 1` is replaced by `g`, `a/g`, `b/g` (ones dropped). -/
def refineStep (xs : List ℕ) : Option (List ℕ) :=
  let xs := xs.filter (· > 1)
  (List.range xs.length).findSome? fun i => (List.range xs.length).findSome? fun j =>
    if i < j then
      let a := xs.getD i 1; let b := xs.getD j 1; let g := Nat.gcd a b
      if g > 1 then
        some (((xs.eraseIdx j).eraseIdx i ++ [g, a / g, b / g]).filter (· > 1))
      else none
    else none

/-- A coprime base of the naturals `> 1` in `xs` (gcd refinement, fuel; untrusted: every use checks
the reconstruction). -/
def cbase : ℕ → List ℕ → List ℕ
  | 0, xs => xs.filter (· > 1)
  | fuel + 1, xs => match refineStep xs with
    | some ys => cbase fuel ys
    | none => (xs.filter (· > 1)).eraseDups

/-- The multiplicity of `f > 1` in `n ≥ 1`. -/
def multB : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, f, n => if f > 1 ∧ n > 0 ∧ n % f = 0 then multB fuel f (n / f) + 1 else 0

/-- Exponent vectors of nonzero rationals over a coprime base of their numerators and denominators
(signs dropped), as elements of `ℚ(x)` (`Σ eᵢ xⁱ`) so that `spanQS` decides their `ℚ`-span exactly;
`none` unless every rational is reconstructed exactly from its vector. -/
def expVecs (qs : List ℚ) : Option (List (LvlK ℚ 0)) :=
  let ns := qs.flatMap fun q => [q.num.natAbs, q.den]
  let ps := cbase (8 * ns.length * ns.length + 8) ns
  let e (f n : ℕ) : ℕ := multB (Nat.log 2 n + 1) f n
  let ok := qs.all fun q =>
    (ps.map fun f => f ^ e f q.num.natAbs).prod = q.num.natAbs ∧
      (ps.map fun f => f ^ e f q.den).prod = q.den
  if !ok then none else
  some <| qs.map fun q => (ps.zipIdx.map fun pi =>
    LvlK.cst 0 ((((e pi.1 q.num.natAbs : ℤ) - (e pi.1 q.den : ℤ) : ℤ) : ℚ)) * LvlK.x 0 ^ pi.2).sum

/-- Independence of `bs ++ [κ]` certified at a point: every exponent vector outside the span of the
earlier ones (sound: TB-S10a). -/
def indepAt {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  match (bs ++ [κ]).mapM (evalAt pt) with
  | none => false
  | some qs =>
    if qs.any (· = 0) then false else
    match expVecs qs with
    | none => false
    | some vs =>
    (List.range vs.length).all fun i =>
      let pre := vs.take i
      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD i 0)).isNone

/-- A candidate relation `κ^N = ± Π bᵢ^{mᵢ}` from a point (checked by the builder). -/
def relAt {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Option (ℕ × List ℤ) := do
  let qs ← (bs ++ [κ]).mapM (evalAt pt)
  if qs.any (· = 0) then none else
  let vs ← expVecs qs
  let pre := vs.take bs.length
  let r ← spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)
  let N := denL r
  let m := (List.finRange pre.length).map fun j => ((N : ℚ) * r j).num
  if 0 < N ∧ κ ^ (2 * N) = ((bs.zip m).foldr (fun bm acc => bm.1 ^ bm.2 * acc) 1) ^ 2 then
    pure (N, m) else none

/-- The variable of a symbol (its representative `c_v`). -/
def varOf {k : ℕ} (x : FQ k) : Option ℕ :=
  match (repOf x).n.val with
  | .p v [(1, .c 1)] => some v
  | _ => none

mutual
/-- The order of a sparse polynomial in variable `v` (coefficients have smaller variables). -/
def ordV (v : ℕ) : SP → ℕ
  | .c _ => 0
  | .p w ts => if w = v then ordD ts else if w < v then 0 else ordTs v ts
def ordD : List (ℕ × SP) → ℕ
  | [] => 0
  | [(d, _)] => d
  | (d, _) :: ts => min d (ordD ts)
def ordTs (v : ℕ) : List (ℕ × SP) → ℕ
  | [] => 0
  | [(_, a)] => ordV v a
  | (_, a) :: ts => min (ordV v a) (ordTs v ts)
end

/-- **(v2)** The FQ constant operations (untrusted proposers; `logIndep` is a sound check). -/
def opsFQ (k J : ℕ) : ConstOps (FQ k) (FQ (k + J)) where
  back x := do
    let r ← rep? x
    if h : SP.wfB r.n.val = true ∧ SP.bdB (k + 1) r.n.val = true ∧ SP.wfB r.d.val = true ∧
        SP.bdB (k + 1) r.d.val = true then
      let y : FQ k := FQ.mk ⟨⟨r.n.val, SP.wfB_sound h.1, SP.bdB_sound h.2.1⟩,
        ⟨r.d.val, SP.wfB_sound h.2.2.1, SP.bdB_sound h.2.2.2⟩, r.hd⟩
      if FQL.liftFn J y = x then some y else none
    else none
  splitSym syms κ := do
    let r ← rep? κ
    let vs ← syms.mapM varOf
    let n : List ℤ := vs.map fun v => (ordV v r.n.val : ℤ) - (ordV v r.d.val : ℤ)
    pure (κ / ((syms.zip n).foldr (fun sn acc => sn.1 ^ sn.2 * acc) 1), n)
  logRel bs κ := points.findSome? fun pt => relAt pt bs κ
  logIndep bs κ := points.any fun pt => indepAt pt bs κ

end FQOps

/-- **TB-D8 (v2).** The run over `FQ k` with `J` symbols. -/
def cfFQ (k J : ℕ) : BCfg (FQ k) (FQ (k + J)) := ⟨FQL.liftFn J, J, symsFQ k J, FQOps.opsFQ k J⟩

/-- **TB-D8 (v2).** The builder over `FQ k`, with as many symbols as the input has exp/log
subterms (decision 1). -/
def buildFQ (k : ℕ) (e₀ : ExprK (FQ k)) : Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀))) :=
  buildC (cfFQ k (nEL e₀)) e₀

open Risch.Analytic in
/-- **TB-D8 (v2). The interface over `FQ k`** (ADR 0052 decision 5; the symbol field depends on the
input, decision 1). -/
structure TowerBuilderFQ (k : ℕ) where
  build : (e₀ : ExprK (FQ k)) → Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀)))
  checked : ∀ e₀ c, build e₀ = .ok c →
    ∃ o, repOfC (cfFQ k (nEL e₀)).ι (nEL e₀) (cfFQ k (nEL e₀)).σ (e₀.mapC (cfFQ k (nEL e₀)).ι) c = .ok o
  complete : ∀ e₀ (κ : FQ k →+* ℂ) (r : ℝ) (S : ExpLog (M (r : ℂ))), QDiv ℂ S →
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) →
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) e₀ →
    (SFrun (cfFQ k (nEL e₀)) e₀ ∨ IndepRun (cfFQ k (nEL e₀)) e₀ κ S) → ∃ c, build e₀ = .ok c
  refused_meaning : ∀ e₀ why, build e₀ = .error why → why.Meaning (cfFQ k (nEL e₀)) e₀
  ledger_free : ∀ e₀ c, build e₀ = .ok c → ledgerFreeB (cfFQ k (nEL e₀)) c.ledger = true →
    LedgerFree (symsFQ k (nEL e₀)) c.ledger

/-! ## Statements (TB-S0a–TB-S11). Each is `sorry` in the draft. -/

section Statements

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-S1. The checker, generic symbols.** Without a descent, a checked certificate gives a tower
regular over `K'`, a value for every subterm, and, for every reading `κ'` of `K'` consistent with
the ledger, in every `QDiv` structure where `e` is defined (and, when the certificate has witness
generators, `WLogs`), a differential embedding sending each subterm's value to its evaluation.
Plan: ADR 0018's walk induction; a shifted log generator is `Lg u + κ'(h)`; (v2) a witness
generator `genW u h` is a primitive of `φ(u)′/φ(u)` plus `κ'(h)` (`WLogs`), and the position it
serves is a rewrite, compared through `E` (injective on `A`); a `genE` generator is
`E(ρ(arg))`. -/
theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    (hW : c.hasW = false ∨ WLogs L) :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      QDiv C S → LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  sorry

/-- **TB-S2. The specialization theorem (D2).** With a descent, at the actual values: for every
reading `κ` of `K₀` and every `QDiv` structure where `e₀` is defined, with the ledger's data and
the specialization defined (and `WLogs` when the certificate has witness generators), the tower
over `K₀` has a differential embedding sending the top value over `K₀` to `e₀`'s evaluation. No
hypothesis on the symbols' values. Plan: as v1 (the walk's identities hold in `K'`; `ψ` on `R`
specializes them; generators of `T₀` realized from the subterms' values; `towEq`, TB-S0b). -/
theorem repOfC_specialize (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)
    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)
    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hQ : QDiv C S) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hsp : SpecDefined ι σ o κ s)
    (hW : c.hasW = false ∨ WLogs L)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧
      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧
      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X := by
  sorry

/-- **TB-S3. The run is sound, both answers**, under the hypotheses its kind needs (`Hyp`). Plan: as
v1 (ADR 0044's P-S5 with `RealizationK` from TB-S1/TB-S2). -/
theorem integrateC_sound (R : RunC K₀ K) (ιh : K₀ →+* K) (hι : ⇑ιh = R.cf.ι) (e₀ : ExprK K₀)
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) (hyp : (integrateC R e₀).Hyp κ S) :
    (integrateC R e₀).Holds κ S X := by
  sorry

/-- **TB-S4. Conservativity (rule 14, checklist item 11).** Where ADR 0044's run answers, the run
answers the same. -/
theorem integrateC_viaP (R : RunC K₀ K) (e₀ : ExprK K₀) (c : RepCertK) (o : RepOutK K₀)
    (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true) (r : RischResultK o.T o.top)
    (hP : integrateP buildS e₀ = .ran c o h hL r) :
    integrateC R e₀ = .viaP (.ran c o h hL r) := by
  sorry

/-- **TB-S5. The builder's certificates pass the checker.** Plan: `buildC` re-checks its result. -/
theorem buildC_checked (cf : BCfg K₀ K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o := by
  sorry

/-- **TB-S6 (v2). Refusals mean what they say** over `FQ k` with `nEL e₀` symbols: `undefined` ↦
`e₀` defined in no germ model; `rootOverLog`, `outOfClass` ↦ out of the transcendental class
wherever the trace is SF or independent (L5: after the coprime-base split, a fractional
coefficient is algebraic of degree `≥ 2` over `F_p`; a restart is requested only then);
`outOfScope` ↦ nothing; `internal` never (the ledger holds `nEL e₀` entries, one per position at
most). -/
theorem buildFQ_refused_meaning (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildFQ k e₀ = .error why) : why.Meaning (cfFQ k (nEL e₀)) e₀ := by
  sorry

/-- **TB-S7 (v2). Non-vacuity (checklist item 10)** for absorbed certificates without witness
generators: a germ model with generic parameter values where every hypothesis of `ranAbs` holds.
(With witness generators, `WLogs` fails in germ models: open, decisions for the lead v2.) -/
theorem absorbed_nonvacuous (k : ℕ) (e₀ : ExprK (FQ k)) (hv : ValidC e₀)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hW : c.hasW = false)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ k (nEL e₀)).ι (nEL e₀) (cfFQ k (nEL e₀)).σ (e₀.mapC (cfFQ k (nEL e₀)).ι) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :
    ∃ (κ : FQ k →+* ℂ) (r : ℝ) (S : ExpLog (Risch.Analytic.M (r : ℂ))), QDiv ℂ S ∧
      e₀.Defined ((algebraMap ℂ _).comp κ) S (Risch.Analytic.X (r : ℂ)) ∧
      LedgerDefined (cfFQ k (nEL e₀)).ι o.ledger κ S ∧
      ∃ s, LedgerValues (cfFQ k (nEL e₀)).ι (nEL e₀) o.ledger κ S s ∧
        SpecDefined (cfFQ k (nEL e₀)).ι (cfFQ k (nEL e₀)).σ o κ s := by
  sorry

open Risch.Analytic in
/-- **TB-S8′ (v2, decision 4). Completeness.** In a germ model (`QDiv`) where `e₀` is defined and its
chain is transcendental, if the trace is SF or the independence hypothesis holds there, the
builder returns a certificate. Plan (spike §4.2): invariants I1–I4 along pass 1 (regularity,
purity of `⟨ρ⟩·K'^×` from the coprime squarefree base, the realization, its image generating
`F_p`); at an exp position a fractional coefficient contradicts `ChainTrans` (L5), so pass 1 does
not restart; constants never fail (`nEL e₀` symbols); `undefined` contradicts `Defined`; the
re-check passes (L7). -/
theorem buildFQ_complete (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (S : ExpLog (M (r : ℂ))) (hQ : QDiv ℂ S)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) e₀)
    (hsi : SFrun (cfFQ k (nEL e₀)) e₀ ∨ IndepRun (cfFQ k (nEL e₀)) e₀ κ S) :
    ∃ c, buildFQ k e₀ = .ok c := by
  sorry

/-- **TB-S10a (v2).** The FQ independence check is sound: at a point where every value is defined
and nonzero, independent exponent vectors give multiplicative independence modulo `±1`. Plan:
`rep?` checks `FQ.mk r = x`; evaluation at the point is a ring hom on the subring where the
representatives' denominators do not vanish; `Π qᵢ^{mᵢ} = ±1` gives `Σ mᵢ eᵢ = 0` (unique
factorization, `Nat.factorization`; the encoded vectors' `spanQS_spec`). -/
theorem logIndepFQ_sound (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J))
    (h : (FQOps.opsFQ k J).logIndep bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 → m = 0 := by
  sorry

/-- **TB-S10 (v2). The ledger-freedom check is sound** (decision: symbols avoid every known
relation). Plan: TB-S10a for the log entries (incrementally: independence of each against the
earlier ones gives independence of all), `spanQS_spec` for the exponents. -/
theorem ledgerFreeB_sound (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : ledgerFreeB (cfFQ k J) Lg = true) : LedgerFree (symsFQ k J) Lg := by
  sorry

/-- **TB-S11 (v2). No known relation refutes the independence hypothesis.** A free ledger whose data
lie in `K₀` has, in every structure where its log entries are defined, `ℚ`-independent logs
`S.Lg (κ bᵢ)`, and `ℚ`-independent exponents `κ aⱼ`. (Logs of distinct primes are the special case
of the ledger `[logK 0 1 p₀, logK 1 1 p₁, …]`.) A relation between the two families, or an
algebraic relation, is a transcendence question (Schanuel): the hypothesis `IndepRun` states its
absence. Plan: `Σ rᵢ Lg bᵢ = 0` gives `Π bᵢ^{Nrᵢ} = E(0) = 1` (`E_add`, `E_Lg`), so `Nr = 0` by
freedom (κ injective on the field `K₀`); the exponents by `κ` injective and `ι` injective. -/
theorem ledgerFree_values (ιh : K₀ →+* K) (σ : List K) (Lg : List (LedgerE K))
    (hF : LedgerFree σ Lg) {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (κ : K₀ →+* C) (S : ExpLog L) (hLD : LedgerDefined ιh Lg κ S) :
    (∀ bs₀ : List K₀, bs₀.map ιh = logBs Lg → ∀ r : Fin bs₀.length → ℚ,
      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i))) = 0 → r = 0) ∧
    (∀ as₀ : List K₀, as₀.map ιh = expAs Lg → ∀ r : Fin as₀.length → ℚ,
      ∑ i, (r i : C) * κ (as₀.get i) = 0 → r = 0) := by
  sorry

/-- **TB-S9 (v2). The interface (ADR 0052 decision 5):** the builder over `FQ k` is a
`TowerBuilderFQ`. -/
def towerBuilderFQ (k : ℕ) : TowerBuilderFQ k where
  build := buildFQ k
  checked := fun e₀ c h => buildC_checked (cfFQ k (nEL e₀)) e₀ c h
  complete := fun e₀ κ r S hQ hdef hch hsi => buildFQ_complete k e₀ κ r S hQ hdef hch hsi
  refused_meaning := fun e₀ why h => buildFQ_refused_meaning k e₀ why h
  ledger_free := fun e₀ _ _ hf => ledgerFreeB_sound k (nEL e₀) _ hf

end Statements

end Risch.TB
