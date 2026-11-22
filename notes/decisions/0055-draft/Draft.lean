import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ
import Risch.Analytic.Complex

/-!
# ADR 0055 (draft v1): the complete Lean tower builder, definitions and statements

**Draft, not signed off.** The lead's decisions on v0.1 (2026-11-22): D1 (a) a new certificate
`RepCertC` beside ADR 0018's `RepCertK` (`repOfK`, `repOfS` and their statements untouched);
D2 (a) formal constant symbols that must cancel in the top value, with a specialization theorem
for both answers (the δ-test is a measurement only); D3 (a) one ADR, completeness under its own stop
trigger; D4 `rootOverLog` refused with a proved meaning; `FQ (k + 3)`.

- TB-D1 `FQL.liftFn`, `Frac.mapF`, `LvlK.mapF`, `TowerK.mapF`: the inclusion `FQ k → FQ (k + j)`
  and its extension to the levels and towers (computable coefficient maps; their ring-hom
  properties are TB-S0a, TB-S0b).
- TB-D2 `LedgerE`, `Ledger.a`, `Ledger.b`, `Ledger.comb`: the constant symbols' ledger. A symbol
  `σᵢ` (an element of `K'`, `FQ.fvar (k+3) (k+1+i)` for `FQ`) stands for a constant of the
  structure; an entry records one fact `E(a) = b` about it: `logK i c b` (`E(c·σᵢ) = b`: `σᵢ` is
  `Lg b / c`) or `expK i a` (`σᵢ = E(a)`).
- TB-D3 `AnnC`, `RepCertC`, `DescentC`: the certificate (witnesses only, rule 9c): per position an
  annotation; the ledger; optionally a descent (the tower and the top value over the small field).
- TB-D4 `visitC`, `walkC`, `repOfC`: the checker. Every value, the tower and every identity are
  computed from `e` and the witnesses; identities are decided in `LvlK K' n`.
- TB-D5 `buildC`, `RefuseC`: the builder (untrusted where it searches, but its refusals carry
  meanings) and its typed refusals.
- TB-D6 `integrateC`, `ResultC`, `ResultC.Holds`: the run on log towers (S2b takes the exp towers)
  and what an answer means.
- TB-D7 `QDiv`, `Ledger.Consistent`, `Ledger.Defined`, `SpecDefined`: the meaning's hypotheses.
- TB-D8 `ChainTrans`, `InTransClass`, `ValidC`, `NeedsMore`, `RefuseC.Meaning`, `CompleteOnC`: the
  class, stated without the builder, and the interface (ADR 0052 decision 5).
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

/-- `Σ kⱼ hⱼ` over the generators. -/
def StC.shK (s : StC K) (k : List ℤ) : K :=
  (k.zip s.sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0

/-- **TB-D4. One visit.** `σ` the symbols, `L` the ledger. -/
def visitC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (s : StC K) (p : ℕ)
    (a : AnnC K) : Except String (StC K) := do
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


/-- **TB-D5.** Typed refusals. -/
inductive RefuseC where
  /-- An inverse of `0`, a negative power of `0` or a `log 0`, in the tower. -/
  | undefined
  /-- An exp whose argument's derivative is a rational combination with a fractional coefficient on
  a log step that no rescaled or rebased exp generator absorbs: an `N`-th root of a log step's
  argument (ADR 0018's `rootOverLog`). -/
  | rootOverLog
  /-- More than `J` new constants. -/
  | tooMany
  /-- The builder's own failure (the completeness statement says it does not happen). -/
  | internal (why : String)
  deriving DecidableEq

section Builder

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D5.** The builder's configuration: the inclusion, the number of symbols, the symbols. -/
structure BCfg (K₀ K : Type) [Field K₀] [Field K] where
  ι : K₀ → K
  J : ℕ
  σ : List K

/-- One pass's choices: exp generators' scale and rebase (by position), log generators' shifts. -/
structure BRun (K : Type) where
  scale : List (ℕ × ℕ) := []
  lc : List (ℕ × List (ℕ × ℤ)) := []
  shift : List (ℕ × K) := []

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
  isExp : List Bool
  gpos : List ℕ
  /-- Log-constant events `(position, relation, N, ledger entry)` (for the shifts). -/
  ev : List (ℕ × List ℚ × ℕ × ℕ)
  m0 : Option (Mirror K₀)

inductive BR (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  | go (b : BSt K₀ K)
  | fail (why : RefuseC)
  | rescale (upd : List (ℕ × ℕ × List (ℕ × ℤ)))

def lookD {α : Type} (l : List (ℕ × α)) (p : ℕ) (d : α) : α :=
  ((l.find? (·.1 = p)).map (·.2)).getD d

/-- Integer combinations of the ledger (untrusted search: one entry, `|m| ≤ 6`). -/
def solveA (σ : List K) (L : List (LedgerE K)) (Q : K) : Option (List ℤ) :=
  if Q = 0 then some (L.map fun _ => 0) else
  (List.range L.length).findSome? fun i =>
    ([1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6] : List ℤ).findSome? fun z =>
      let m := (List.range L.length).map fun j => if j = i then z else 0
      if combA σ L m = Q then some m else none

def solveB (σ : List K) (L : List (LedgerE K)) (κ : K) : Option (List ℤ) :=
  if κ = 1 then some (L.map fun _ => 0) else
  (List.range L.length).findSome? fun i =>
    ([1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6] : List ℤ).findSome? fun z =>
      let m := (List.range L.length).map fun j => if j = i then z else 0
      if combB σ L m = κ then some m else none

def unitV (n i : ℕ) (z : ℤ) : List ℤ := (List.range n).map fun j => if j = i then z else 0

/-- The mirror's value at a position, read at the main walk's level (or nothing). -/
def BSt.get0 (b : BSt K₀ K) (q : ℕ) : Option (LvlK K₀ b.s.n) :=
  b.m0.bind fun m => if h : m.1.n = b.s.n then (m.1.get q).map (h ▸ ·) else none

/-- Apply the checker's own step with the builder's annotation, and the mirror's. -/
def BSt.apply (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (a : AnnC K) (L : List (LedgerE K)) (a0 : Option (AnnC K₀ × List (LedgerE K₀)))
    (gen : Option Bool) (ev : List (ℕ × List ℚ × ℕ × ℕ)) : BR K₀ K :=
  match visitC cf.σ L sub b.s p a with
  | .ok s' =>
    let m0' : Option (Mirror K₀) := do
      let (s0, an0, _) ← b.m0
      let (a0, L0) ← a0
      match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
      | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
      | .error _ => none
    .go ⟨s', b.anns ++ [(p, a)], L, b.isExp ++ (gen.map ([·])).getD [],
      b.gpos ++ (gen.map fun _ => [p]).getD [], ev, m0'⟩
  | .error m => .fail (.internal m)

/-- **TB-D5. One step of the builder.** -/
def bstep (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (b : BSt K₀ K) (p : ℕ) : BR K₀ K :=
  let s := b.s
  let ch (c : ExprK K) := s.get (posOf sub c)
  let ch0 (c : ExprK K) := b.get0 (posOf sub c)
  let L := b.L
  let L0 : Option (List (LedgerE K₀)) := b.m0.map (·.2.2)
  let same (a0 : AnnC K₀) : Option (AnnC K₀ × List (LedgerE K₀)) := L0.map (a0, ·)
  match sub[p]? with
  | none => .fail (.internal "range")
  | some node =>
  match node with
  | .inv c => match ch c with
    | some v => if v = 0 then .fail .undefined
      else b.apply cf sub sub0 p .plain L (same .plain) none b.ev
    | none => .fail (.internal "child")
  | .zpow c z => match ch c with
    | some v => if z < 0 ∧ v = 0 then .fail .undefined
      else b.apply cf sub sub0 p .plain L (same .plain) none b.ev
    | none => .fail (.internal "child")
  | .exp c => match ch c with
    | none => .fail (.internal "child")
    | some v =>
      match spanQS s.T.w (s.T.D v) with
      | none =>
        let d := lookD rn.scale p 1
        let cs := lookD rn.lc p []
        let cv : List ℤ := (List.range s.n).map fun j =>
          if b.isExp.getD j false then 0 else lookD cs (b.gpos.getD j 0) 0
        -- the symbols' part of `v`: its difference from the mirror's value, when constant
        let q : K := ((ch0 c).bind fun v0 => constOfK (v - LvlK.mapF cf.ι s.n v0)).getD 0
        let try1 := (solveA cf.σ L (q - s.shK cv)).map fun m => AnnC.genE d cv q m
        let try2 := (solveA cf.σ L (0 - s.shK cv)).map fun m => AnnC.genE d cv 0 m
        match try1 <|> try2 with
        | some a =>
          let a0 : AnnC K₀ := match a with
            | .genE d cv _ m => .genE d cv 0 m
            | _ => .plain
          b.apply cf sub sub0 p a L (same a0) (some true) b.ev
        | none => .fail (.internal "genE: ledger")
      | some r =>
        let bad := (List.finRange s.n).filter fun j => (r j).den ≠ 1
        let badL := bad.filter fun j => !(b.isExp.getD j.1 false)
        let badE := bad.filter fun j => b.isExp.getD j.1 false
        if badL ≠ [] then
          let tryE (e : Fin s.n) : Option (ℕ × ℕ × List (ℕ × ℤ)) :=
            let q := (r e).den
            let pe := (r e).num
            (badL.foldr (fun l acc => acc.bind fun cl =>
              ((List.range q).find? fun (c : ℕ) => ((r l - (pe : ℚ) / q * (c : ℚ)).den = 1)).map
                fun c => (b.gpos.getD l.1 0, (c : ℤ)) :: cl) (some [])).map
              fun cl => (b.gpos.getD e.1 0, q, cl)
          match badE.findSome? tryE with
          | some u => .rescale [u]
          | none => .fail .rootOverLog
        else if bad ≠ [] then .rescale (bad.map fun j => (b.gpos.getD j.1 0, (r j).den, []))
        else
          let k : List ℤ := (List.finRange s.n).map fun j => (r j).num
          match constOfK (v - combZ (vecOf k s.n) s.T.theta) with
          | none => .fail (.internal "exp: not a constant")
          | some q =>
            let Q := q + s.shK k
            match solveA cf.σ L Q with
            | some m => b.apply cf sub sub0 p (.rwE k m) L (same (.rwE k m)) none b.ev
            | none =>
              if L.length < cf.J then
                let i := L.length
                let L' := L ++ [.expK i Q]
                let m := unitV L'.length i 1
                -- the mirror's entry: its own constant `q₀`
                let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
                  let L0 ← L0
                  let v0 ← ch0 c
                  let m0 ← b.m0
                  if h : m0.1.n = s.n then
                    let q0 ← constOfK (v0 - combZ (vecOf k s.n) (h ▸ m0.1.T.theta))
                    pure (.rwE k m, L0 ++ [.expK i q0])
                  else none
                b.apply cf sub sub0 p (.rwE k m) L' a0 none b.ev
              else .fail .tooMany
  | .log c => match ch c with
    | none => .fail (.internal "child")
    | some v =>
      if v = 0 then .fail .undefined else
      match spanQS s.T.w (s.T.D v / v) with
      | none =>
        b.apply cf sub sub0 p (.genL (lookD rn.shift p 0)) L (same (.genL 0)) (some false) b.ev
      | some r =>
        let N := denL r
        let k : List ℤ := (List.finRange s.n).map fun j => ((N : ℚ) * r j).num
        match constOfK (v ^ N / radProdK (vecOf k s.n) s.T.rad) with
        | none => .fail (.internal "log: not a constant")
        | some κ =>
          match solveB cf.σ L κ with
          | some m => b.apply cf sub sub0 p (.rwL N k m) L (same (.rwL N k m)) none b.ev
          | none =>
            if L.length < cf.J then
              let i := L.length
              let L' := L ++ [.logK i 1 κ]
              let m := unitV L'.length i 1
              let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
                let L0 ← L0
                let v0 ← ch0 c
                let m0 ← b.m0
                if h : m0.1.n = s.n then
                  let κ0 ← constOfK (v0 ^ N / radProdK (vecOf k s.n) (h ▸ m0.1.T.rad))
                  pure (.rwL N k m, L0 ++ [.logK i 1 κ0])
                else none
              b.apply cf sub sub0 p (.rwL N k m) L' a0 none (b.ev ++ [(p, List.ofFn r, N, i)])
            else .fail .tooMany
  | _ => b.apply cf sub sub0 p .plain L (same .plain) none b.ev

/-- One pass over the positions (post-order), with a starting ledger and mirror ledger. -/
def bpass (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (L : List (LedgerE K)) (L0 : Option (List (LedgerE K₀))) : BR K₀ K :=
  let rec go : List ℕ → BSt K₀ K → BR K₀ K
    | [], b => .go b
    | p :: ps, b =>
      match bstep cf rn sub sub0 b p with
      | .go b' => go ps b'
      | r => r
  go (List.range sub.length) ⟨StC.init, [], L, [], [], [], L0.map fun L0 => (StC.init, [], L0)⟩

def mergeScale (old : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)))
    (upd : List (ℕ × ℕ × List (ℕ × ℤ))) : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)) :=
  upd.foldl (fun (sc, lc) (p, d', c') =>
    let d := lookD sc p 1
    let c := lookD lc p []
    let keys := (c.map (·.1) ++ c'.map (·.1)).eraseDups
    let cNew := keys.map fun g => (g, lookD c g 0 + (d : ℤ) * lookD c' g 0)
    ((sc.filter (·.1 ≠ p)) ++ [(p, d * d')], (lc.filter (·.1 ≠ p)) ++ [(p, cNew)])) old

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

/-- **TB-D5. The builder.** Pass 1 with rescaling and rebasing restarts (at most 12); if it met
log constants, pass 2 with the shifts that absorb them (pass 1's ledgers kept); pass 2's
certificate when its mirror gives a descent, else pass 1's; the result is re-checked by `repOfC`
(a failure is `internal`, which TB-S8 says does not happen). -/
def buildC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Except RefuseC (RepCertC K₀ K) :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  let rec loopA : ℕ → List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)) →
      BR K₀ K × (List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)))
    | 0, sc => (.fail (.internal "restarts"), sc)
    | fuel + 1, sc =>
      match bpass cf { scale := sc.1, lc := sc.2 } sub sub0 [] (some []) with
      | .rescale upd => loopA fuel (mergeScale sc upd)
      | r => (r, sc)
  let checked (c : RepCertC K₀ K) : Except RefuseC (RepCertC K₀ K) :=
    match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
    | .ok _ => .ok c
    | .error m => .error (.internal s!"checker: {m}")
  match loopA 12 ([], []) with
  | (.fail w, _) => .error w
  | (.rescale _, _) => .error (.internal "rescale")
  | (.go b1, sc) =>
    let c1 := b1.cert cf sub
    if b1.ev = [] then checked c1 else
    match bpass cf { scale := sc.1, lc := sc.2, shift := shiftsOf cf b1 } sub sub0 b1.L
        (b1.m0.map (·.2.2)) with
    | .go b2 =>
      let c2 := b2.cert cf sub
      if c2.descent.isSome then checked c2 else checked c1
    | _ => checked c1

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
  | .ranAbs _ o _ _ _ _ _ => QDiv C S ∧ LedgerDefined R.cf.ι o.ledger κ S ∧
      ∃ s, LedgerValues R.cf.ι R.cf.J o.ledger κ S s ∧ SpecDefined R.cf.ι R.cf.σ o κ s
  | .ranGen _ o _ _ _ => QDiv C S ∧ ∃ κ' : K →+* C, (∀ c₀, κ' (R.cf.ι c₀) = κ c₀) ∧
      LedgerConsistent R.cf.σ o.ledger κ' S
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

/-- **TB-D8.** Some certificate with this configuration's symbols passes the checker. -/
def RepWith (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  ∃ c o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o

/-- **TB-D8. What a refusal claims.** `internal` claims `False`: TB-S8 says it never happens. -/
def RefuseC.Meaning (cf : BCfg K₀ K) (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => ¬ InTransClass e₀
  | .tooMany => ¬ RepWith cf e₀
  | .internal _ => False

/-- **TB-D8. The interface (ADR 0052 decision 5):** a builder whose certificates pass the checker,
complete on the class (with enough symbols), and whose refusals mean what they say. -/
structure TowerBuilder (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] where
  cf : BCfg K₀ K
  build : ExprK K₀ → Except RefuseC (RepCertC K₀ K)
  checked : ∀ e₀ c, build e₀ = .ok c → ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o
  complete : ∀ e₀, ValidC e₀ → InTransClass e₀ → RepWith cf e₀ → ∃ c, build e₀ = .ok c
  refused_meaning : ∀ e₀ why, build e₀ = .error why → why.Meaning cf e₀

end Class

/-! ## The configuration over `FQ k` -/

/-- **TB-D8.** The symbols `σᵢ = c_{k+1+i}` of `FQ (k + 3)`. -/
def symsFQ (k : ℕ) : List (FQ (k + 3)) :=
  [FQ.fvar (k + 3) ⟨k + 1, by omega⟩, FQ.fvar (k + 3) ⟨k + 2, by omega⟩,
    FQ.fvar (k + 3) ⟨k + 3, by omega⟩]

/-- **TB-D8.** The run over `FQ k` with `FQ (k + 3)` (the lead: `FQ(k+3)`). -/
def cfFQ (k : ℕ) : BCfg (FQ k) (FQ (k + 3)) := ⟨FQL.liftFn 3, 3, symsFQ k⟩

/-! ## Statements (TB-S1–TB-S9; TB-S0a, TB-S0b above). Each is `sorry` in the draft. -/

section Statements

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-S1. The checker, generic symbols.** Without a descent, a checked certificate gives a tower
regular over `K'`, a value for every subterm, and, for every reading `κ'` of `K'` consistent with
the ledger, in every `QDiv` structure where `e` is defined, a differential embedding sending each
subterm's value to its evaluation (ADR 0044's P-S4 with shifted log generators, rescaled and
rebased exp generators, and the ledger's constants). Plan: ADR 0018's walk induction; a shifted log
generator is realized as `Lg u + κ'(h)`; a `genE` generator as `E(ρ(arg))` (`QDiv` puts `ρ(arg)` in
`A`); `rwE`, `rwL` by `E_add`, `Lg_E`, `E` injective on `A`, and the ledger's `E(a) = b`. -/
theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      QDiv C S → LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  sorry

/-- **TB-S2. The specialization theorem (D2).** With a descent (the symbols cancel from the tower
and the top value), at the actual values: for every reading `κ` of `K₀` and every `QDiv`
structure where `e₀` is defined, with the ledger's data defined and the specialization defined
(`SpecDefined`, at the symbols' values `s` the ledger determines), the tower over `K₀` has a
differential embedding sending the top value over `K₀` to `e₀`'s evaluation. No hypothesis on the
symbols' values (independence) is needed. Plan: the walk's identities hold in `K'`; `ψ` on `R`
specializes them (reduced fractions have monic denominators; the inverted values map to the
inverted subterms' values, nonzero by `Defined`); the generators of `T₀` are realized from the
subterms' values as in TB-S1 at `s`; the descent's lifts are equal (`towEq`, TB-S0b). -/
theorem repOfC_specialize (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)
    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)
    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hQ : QDiv C S) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hsp : SpecDefined ι σ o κ s)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧
      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧
      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X := by
  sorry

/-- **TB-S3. The run is sound, both answers**, under the hypotheses its kind needs (`Hyp`): ADR
0044's answers unchanged (`viaP`); an absorbed answer (`ranAbs`) at the actual values by TB-S2 and
`rischK₀_sound` (the antiderivative is over `K₀`: no symbol, so no denominator can vanish; a
`notElementary` answer is about the tower over `K₀` realized at the actual values, so no
constant-extension argument is needed); a generic answer (`ranGen`) by TB-S1 and `rischK₀_sound`
over `K'`. Plan: as ADR 0044's P-S5, with `RealizationK` built from TB-S1/TB-S2's embedding on the
field the subterms generate (`hgen`). -/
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

/-- **TB-S5. The builder's certificates pass the checker.** Plan: `buildC` re-checks its result
(`checked`); an error is `internal`. -/
theorem buildC_checked (cf : BCfg K₀ K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o := by
  sorry

/-- **TB-S6. Refusals mean what they say** (over `FQ k`, `FQ (k + 3)`): `undefined` ↦ `e₀` is
defined in no germ model; `rootOverLog` ↦ outside the transcendental class (D4: an `N`-th root of
a log step's argument is algebraic of degree `≥ 2` over the earlier values in every model,
Cor. 9.3.1); `tooMany` ↦ no certificate with three symbols passes; `internal` never. Plan: TP-S8's
pattern; `rootOverLog` by the structure theorem `deriv_isLogDerivRadical_iffS` and the rebasing
lemma (a fractional log coefficient no exp denominator absorbs gives `xⁿ`-type roots: `u^{1/N}`
with `N ∤` the coefficient); `tooMany` needs TB-S8's exchange argument. -/
theorem buildC_refused_meaning (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildC (cfFQ k) e₀ = .error why) : why.Meaning (cfFQ k) e₀ := by
  sorry

/-- **TB-S7. Non-vacuity (checklist item 10).** A valid input with an absorbed certificate has a
germ model with generic parameter values in which every hypothesis of `ranAbs` holds. Plan: real
germ models at a positive point (`realS`, ADR 0037) with parameter values algebraically independent
and positive (so every ledger `b` is in `P`), avoiding the countably many values where a
coefficient's denominator vanishes at the symbols' values (TP-S7b's argument). -/
theorem absorbed_nonvacuous (k : ℕ) (e₀ : ExprK (FQ k)) (hv : ValidC e₀) (c : RepCertC (FQ k) (FQ (k + 3)))
    (o : RepOutC (FQ k) (FQ (k + 3)))
    (h : repOfC (cfFQ k).ι (cfFQ k).J (cfFQ k).σ (e₀.mapC (cfFQ k).ι) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :
    ∃ (κ : FQ k →+* ℂ) (r : ℝ) (S : ExpLog (Risch.Analytic.M (r : ℂ))), QDiv ℂ S ∧
      e₀.Defined ((algebraMap ℂ _).comp κ) S (Risch.Analytic.X (r : ℂ)) ∧
      LedgerDefined (cfFQ k).ι o.ledger κ S ∧
      ∃ s, LedgerValues (cfFQ k).ι 3 o.ledger κ S s ∧ SpecDefined (cfFQ k).ι (cfFQ k).σ o κ s := by
  sorry

/-- **TB-S8. Completeness (D3: under its own stop trigger).** A valid input in the class that some
certificate with three symbols represents gets a certificate from the builder. Plan: the exchange
argument (ADR 0055 §B5): the subterms' values have a transcendence basis among them;
`stepCheckS_spec` and `checkTowerS_regular_iff` identify it step by step in post-order; the lattice
step realizes every other exp/log value as a monomial up to a ledger constant; the rebasing loop
terminates within the fuel (each restart multiplies a denominator of the input's relations into an
exp generator); the ledger search finds the constants' combinations. -/
theorem buildC_complete (k : ℕ) (e₀ : ExprK (FQ k)) (hv : ValidC e₀) (hc : InTransClass e₀)
    (hr : RepWith (cfFQ k) e₀) : ∃ c, buildC (cfFQ k) e₀ = .ok c := by
  sorry

/-- **TB-S9. The interface (ADR 0052 decision 5):** the builder over `FQ k` is a `TowerBuilder`. -/
def towerBuilderFQ (k : ℕ) : TowerBuilder (FQ k) (FQ (k + 3)) where
  cf := cfFQ k
  build := buildC (cfFQ k)
  checked := buildC_checked (cfFQ k)
  complete := fun e₀ hv hc hr => buildC_complete k e₀ hv hc hr
  refused_meaning := fun e₀ why h => buildC_refused_meaning k e₀ why h

end Statements

end Risch.TB
