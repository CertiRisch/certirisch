import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ
import Risch.Analytic.Complex
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Analysis.Real.Cardinality

/-!
# ADR 0055 (draft v5): the complete Lean tower builder, definitions and statements

**Draft, not signed off.** v1's decisions (2026-11-22), the decisions on the completeness spike
(2026-11-23), and v3 (the lead's decision on the review of v2, 2026-11-23): the scope is the SF
class only, decided on the input (`sfIn`, rule R1); witness certificates and the conditional
(independence) case move to a later ADR (`withW` claims nothing); H1 a per-certificate `CertInA`
instead of `QDiv`, the classes stated in ADR 0040's `cS`; H2 the fuel computed from the input
(`fuelOf`), a total trace, `outOfScope` at exhaustion (`outOfClass` removed); H4 the representative
of `FQ` an untrusted argument (`FQRep`; no `@[implemented_by]`, ADR 0052 R2(a)); the specialization
by localization inside TB-S2 (`SpecDefined` removed); `ranGen` gated on `ledgerFreeB`; `κ₀ = −1`
refused `undefined`. v4 (the lead's decision on the re-review of v3, 2026-11-24): no cap on the exp
constants' exponent (powers by repeated squaring, `npowB`/`zpowB`, proved equal to `^`); `sfShape`'s
shifted product needs a symbol-free `x`-free factor; the class is `sfIn`, a decidable subclass of
SF; completeness is the builder's; TB-S12's measure `charged`. v5 (the lead's decision on v4's
confirmation, 2026-11-24): TB-S12a about the step (`loopStep`, `Reached`); a tower rescale rescales
every bad exp generator at once; `∃ κ, RealK κ` proved, and the refuse-everything builder refuted
(`refuseAll_not_builder`); `rootOverLog` only on `sfIn` inputs (`outOfScope` off it). Signed off
(the lead's decision on v5's confirmation, 2026-11-25): TB-S12a's plan restated (invariant 2 on exp
generators only, `badE`; invariant 3 with splits and dependent ledgers); TB-S12c (`charged`'s
positions, the fourth invariant of `Reached`); the control in its reason-free form
(`builder_builds_x`: every `TowerBuilderFQ` builds `x`).

- TB-D1 lifts; TB-D2 the ledger; TB-D2b witness expressions `LW`.
- TB-D3 `AnnC`, `RepCertC`, `DescentC`.
- TB-D4 `visitC`, `walkC`, `repOfC`: the checker.
- TB-D1b (v4) `npowB`, `zpowB` (TB-S0c, proved).
- TB-D5 `buildC` (`decompLv`, `splitIn`; `solveZ`, `logConstAnn`; `loopA`, `fuelOf`, `passesC`;
  `traceC`; `nEL`; `ledgerFreeB`), `RefuseC`.
- TB-D6 `integrateC`, `ResultC`.
- TB-D7 `CertInA`, `LedgerConsistent`, `LedgerDefined`, `LedgerValues`, `LedgerFree`,
  `ResultC.Hyp`, `ResultC.Holds`.
- TB-D8 `ValidC`, `ChainTrans`, `InTransClass`, (v3) `SFc`, `sfIn`, `RefuseC.Meaning`, `symsFQ`,
  `FQRep`, `FQOps.opsFQ`, `cfFQ`, `buildFQ`, `TowerBuilderFQ`.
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

/-! ## TB-D1b (v4, re-review H-A): powers by repeated squaring -/

section PowB

/-- **(v4, H-A)** The loop of `npowB`: `acc · baseⁿ`, squaring `base` and halving `n` (tail
recursive; the fuel is the number of binary digits). -/
def npowBGo {M : Type*} [Monoid M] : ℕ → M → M → ℕ → M
  | 0, acc, _, _ => acc
  | f + 1, acc, base, n =>
    if n = 0 then acc else npowBGo f (if n % 2 = 1 then acc * base else acc) (base * base) (n / 2)

/-- **(v4, H-A) `bⁿ` by repeated squaring**: `log₂ n + 1` steps, no deep recursion (v3's cap on the
exp constants' exponent is removed: the review's `e^{1/2} + … + e^{1/37}` needs `t^{2·3·…·37}`). -/
def npowB {M : Type*} [Monoid M] (b : M) (n : ℕ) : M := npowBGo (Nat.log 2 n + 1) 1 b n

/-- **(v4, H-A)** `bᶻ` by repeated squaring. -/
def zpowB {G : Type*} [DivisionRing G] (b : G) : ℤ → G
  | .ofNat n => npowB b n
  | .negSucc n => (npowB b (n + 1))⁻¹

theorem npowBGo_eq {M : Type*} [Monoid M] :
    ∀ (f : ℕ) (acc base : M) (n : ℕ), n < 2 ^ f → npowBGo f acc base n = acc * base ^ n
  | 0, acc, base, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [npowBGo]
  | f + 1, acc, base, n, h => by
    unfold npowBGo
    by_cases hn : n = 0
    · subst hn; simp
    simp only [hn, ↓reduceIte]
    rw [npowBGo_eq f _ _ (n / 2) (by rw [pow_succ] at h; omega)]
    have hsq : (base * base) ^ (n / 2) = base ^ (2 * (n / 2)) := by rw [pow_mul, sq]
    rw [hsq]
    conv_rhs => rw [← Nat.mod_add_div n 2, pow_add]
    split_ifs with h1
    · rw [h1, pow_one, mul_assoc]
    · have h0 : n % 2 = 0 := by omega
      rw [h0, pow_zero, one_mul]

/-- **TB-S0c (v4, proved).** `npowB` is `^`. -/
theorem npowB_eq {M : Type*} [Monoid M] (b : M) (n : ℕ) : npowB b n = b ^ n := by
  rw [npowB, npowBGo_eq _ _ _ _ (Nat.lt_pow_succ_log_self (by norm_num) n), one_mul]

/-- **TB-S0c (v4, proved).** `zpowB` is `^`. -/
theorem zpowB_eq {G : Type*} [DivisionRing G] (b : G) (z : ℤ) : zpowB b z = b ^ z := by
  cases z with
  | ofNat n => simp [zpowB, npowB_eq]
  | negSucc n => simp [zpowB, npowB_eq, zpow_negSucc]

end PowB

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
  (L.zip m).foldr (fun em acc => zpowB (em.1.b σ) em.2 * acc) 1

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
      pure (s.push (.exp arg) p 0 (fun t => npowB t d * LvlK.up corr))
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
      if npowB v N ≠ LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad then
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
  rescaled or rebased exp generator absorbs (after the coprime-base split, decision 2). (v5) Only
  on `sfIn` inputs, where its meaning (out of the post-order transcendental class) is claimed;
  off `sfIn` the run refuses `outOfScope "not sfIn"` instead (review of v4, L-2). -/
  | rootOverLog
  /-- **(v3: decision 3, H2)** An honest out-of-scope refusal: claims nothing. Its reasons: the
  restarts exceed `fuelOf e₀` (TB-S12: never on in-class `sfIn` inputs), and (v5) a would-be
  `rootOverLog` on an input outside `sfIn` (decided on the input). `outOfClass` is
  removed (v3); v3's exponent cap is removed (v4, re-review H-A). -/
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
  /-- (v2, decision 2, on demand) Log positions whose argument is split over the coprime base: a
  later fractional coefficient on their generator requested it (splitting every argument costs
  gcds over `FQ`'s unreduced fractions). -/
  splitAt : List ℕ := []
  /-- (v4, re-review L-1) TB-S12's measure: the (kind, position) each restart is charged to (`0` a
  tower rescale at an exp position, `1` a re-basing at an exp position, `2` a split log position).
  Each restart appends pairs not yet listed (`loopStep_fresh`), and the list has at most
  `2·nEL e₀` pairs (`charged_le`), so the fuel suffices. -/
  charged : List (ℕ × ℕ) := []
  /-- (v4, re-review L-1) The passes used (a measurement output). -/
  passes : ℕ := 1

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
  /-- A refusal, with the state reached (v3, H2: the trace is total). -/
  | fail (why : RefuseC) (b : BSt K₀ K)
  /-- A restart at exp position `p`, with the state reached (v3: kept as the trace if the fuel runs
  out). -/
  | rescale (upd : List (ℕ × ℕ × List (ℕ × ℤ))) (p : ℕ) (b : BSt K₀ K)
  /-- (v2) The exp constants' basis is refined at exp position `p`: entry created at a position,
  divided further. -/
  | rescaleE (upd : List (ℕ × ℕ)) (p : ℕ) (b : BSt K₀ K)
  /-- (v2) Split these log positions' arguments over the base (decision 2, on demand). -/
  | rescaleS (ps : List ℕ) (b : BSt K₀ K)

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
  | .error m => .fail (.internal m) b

/-- **(v2)** The log-constant step: `vᴺ = κ·Πρᵏ`. The symbol part of `κ` is split off over the
exp entries, a relation with the log entries is used when one is checked, else a new entry
(decision: log constants over a base of their arguments; TB-S10). (v3, decision 5, review L1)
`κ₀ = −1` without witness generators is refused `undefined`: then `v`, the `ρⱼ` and the ledger's
`bᵢ` lie in `P`, and `p, −p ∈ P` is impossible in any `ExpLog` (the review's `not_neg_mem_P`). -/
def logConstAnn (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) :
    Except RefuseC (AnnC K × List (LedgerE K) × Bool) :=
  let L := b.L
  let ex := L.zipIdx.filterMap fun ei => match ei.1 with
    | .expK j _ => some (ei.2, cf.σ.getD j 0) | _ => none
  let lg := L.zipIdx.filterMap fun ei => match ei.1 with
    | .logK _ _ bb => some (ei.2, bb) | _ => none
  let prodE (n : List ℤ) : K := (ex.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1
  let (κ0, nE) : K × List ℤ := match cf.ops.splitSym (ex.map (·.2)) κ with
    | some (κ0, n) => if n.length = ex.length ∧ κ0 * prodE n = κ then (κ0, n)
        else (κ, ex.map fun _ => 0)
    | none => (κ, ex.map fun _ => 0)
  let place (lgm : List ℤ) (exm : List ℤ) (len : ℕ) : List ℤ :=
    (List.range len).map fun i =>
      (((lg.zip lgm).find? (·.1.1 = i)).map (·.2)).getD
        ((((ex.zip exm).find? (·.1.1 = i)).map (·.2)).getD 0)
  if κ0 = 1 then .ok (.rwL N k (place [] nE L.length), L, false)
  else if κ0 ^ 2 = 1 then
    if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
      .ok (.rwL (2 * N) (k.map (2 * ·)) (place [] (nE.map (2 * ·)) L.length), L, false)
    else .error .undefined
  else
    let rel : Option (ℕ × List ℤ) := match cf.ops.logRel (lg.map (·.2)) κ0 with
      | some (N2, m) =>
        if 0 < N2 ∧ m.length = lg.length ∧
            npowB κ0 (2 * N2) = ((lg.zip m).foldr (fun bm acc => zpowB bm.1.2 bm.2 * acc) 1) ^ 2
        then some (N2, m) else none
      | none => none
    match rel with
    | some (N2, m) =>
      .ok (.rwL (2 * N * N2) (k.map (2 * N2 * ·))
        (place (m.map (2 * ·)) (nE.map (2 * N2 * ·)) L.length), L, false)
    | none =>
      if L.length < cf.J then
        let i := L.length
        let L' := L ++ [.logK i 1 κ0]
        .ok (.rwL N k (place [] nE L'.length |>.set i 1), L', true)
      else .error (.internal "ledger full")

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
  | none => .fail (.internal "range") b
  | some node =>
  match node with
  | .inv c => match ch c with
    | some v => if v = 0 then .fail .undefined b else ap .plain (same .plain) none
    | none => .fail (.internal "child") b
  | .zpow c z => match ch c with
    | some v => if z < 0 ∧ v = 0 then .fail .undefined b else ap .plain (same .plain) none
    | none => .fail (.internal "child") b
  | .exp c => match ch c with
    | none => .fail (.internal "child") b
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
        | none => .fail (.internal "genE: ledger") b
      | some r =>
        let bad := (List.finRange s.n).filter fun j => (r j).den ≠ 1
        let badL := bad.filter fun j => !(b.isExp.getD j.1 false)
        let badE := bad.filter fun j => b.isExp.getD j.1 false
        let unsplit := (badL.map fun l => b.gpos.getD l.1 0).filter fun g => !(rn.splitAt.contains g)
        if unsplit ≠ [] then .rescaleS unsplit.eraseDups b
        else if badL ≠ [] then
          let tryE (e : Fin s.n) : Option (ℕ × ℕ × List (ℕ × ℤ)) :=
            let q := (r e).den
            let pe := (r e).num
            (badL.foldr (fun l acc => acc.bind fun cl =>
              ((List.range q).find? fun (c : ℕ) => ((r l - (pe : ℚ) / q * (c : ℚ)).den = 1)).map
                fun c => (b.gpos.getD l.1 0, (c : ℤ)) :: cl) (some [])).map
              fun cl => (b.gpos.getD e.1 0, q, cl)
          match badE.findSome? tryE with
          -- (v5, H-2 (b)) every bad exp generator at once: the absorbing one with its log
          -- combination, the others by their denominators, so `p` is charged once
          | some u => .rescale (u :: (badE.filter (fun j => b.gpos.getD j.1 0 ≠ u.1)).map
              fun j => (b.gpos.getD j.1 0, (r j).den, [])) p b
          | none => .fail .rootOverLog b
        else if bad ≠ [] then .rescale (bad.map fun j => (b.gpos.getD j.1 0, (r j).den, [])) p b
        else
          let k : List ℤ := (List.finRange s.n).map fun j => (r j).num
          match constOfK (v - combZ (vecOf k s.n) s.T.theta) with
          | none => .fail (.internal "exp: not a constant") b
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
              else .fail (.internal "ledger full") b
            match spanQS (k := 0) (fun j : Fin as.length => LvlK.cst 0 (as.get j)) (LvlK.cst 0 Q) with
            | some rr =>
              let fr := (List.finRange as.length).filter fun j => (rr j).den ≠ 1
              if fr = [] then
                let m := (List.finRange as.length).map fun j => (rr j).num
                ap (.rwE k m) (same (.rwE k m)) none
              else if !(fr.any (fun j => match L.getD j.1 (.expK 0 0) with
                  | .logK .. => true | _ => false)) then
                .rescaleE (fr.map fun j => (b.epos.getD j.1 0, (rr j).den)) p b
              else
                -- an algebraic constant (a fractional multiple of a log constant, `e^{½ log 2}`):
                -- a new entry, the ledger not free (decision 1: no refusal; v3: `ranGen` is gated
                -- on `ledgerFreeB`, so this certificate's generic answer claims nothing)
                newE
            | none => newE
  | .log c => match ch c with
    | none => .fail (.internal "child") b
    | some v =>
      if v = 0 then .fail .undefined b else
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
                | .error m => .fail (.internal m) bb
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
    | none => .fail (.internal "child") b
    | some v =>
      match spanQS s.T.w (s.T.D v / v) with
      | none => .fail (.internal "split: still not in span") b
      | some r =>
        let N := denL r
        let k : List ℤ := (List.finRange s.n).map fun j => ((N : ℚ) * r j).num
        match constOfK (npowB v N / radProdK (vecOf k s.n) s.T.rad) with
        | none => .fail (.internal "log: not a constant") b
        | some κ =>
          match logConstAnn cf b N k κ with
          | .error w => .fail w b
          | .ok (a, L', isNew) =>
            let L0 := b.m0.map (·.2.2)
            let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
              let L0 ← L0
              if isNew then
                let v0 ← b.get0 (posOf sub c)
                let m0 ← b.m0
                if h : m0.1.n = s.n then
                  let κ0 ← constOfK (npowB v0 N / radProdK (vecOf k s.n) (h ▸ m0.1.T.rad))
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

/-- The empty state a pass starts from. -/
def BSt.init : BSt K₀ K :=
  ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩

/-- **TB-D5 (v3, H2).** The number of exp/log subterms (each adds at most one ledger entry). -/
def nEL (e : ExprK K₀) : ℕ :=
  (e.subterms.filter fun s => match s with | .exp _ | .log _ => true | _ => false).length

/-- **TB-D5 (v3, H2). The fuel, computed from the input:** one pass plus one restart per exp
position (a tower rescale), per log position (a split) and per exp position (a re-basing of the
constants). TB-S12: sufficient on in-class SF inputs. -/
def fuelOf (e : ExprK K₀) : ℕ := 2 * nEL e + 1

/-- **TB-D8 (v3, R1).** The shapes of a subterm's value that the SF class tracks: `P` symbol-free;
`S` symbol-free plus a constant; `F` a constant times symbol-free; `C` an `x`-free value with an
exp or log (a symbol source); `T` anything else. -/
inductive SFc where
  | P | S | F | C | T
  deriving DecidableEq

/-- `x` does not occur. -/
def xFreeE : ExprK K₀ → Bool
  | .x => false
  | .cst _ => true
  | .add a b | .mul a b => xFreeE a && xFreeE b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => xFreeE a

/-- An exp or a log occurs. -/
def hasELE : ExprK K₀ → Bool
  | .x | .cst _ => false
  | .add a b | .mul a b => hasELE a || hasELE b
  | .neg a | .inv a | .zpow a _ => hasELE a
  | .exp _ | .log _ => true

/-- **TB-D8 (v3, R1). The SF shape of each subterm**, computed on the input alone: an abstract
interpretation of where the constant symbols can go. An `x`-free subterm with an exp or log is a
symbol source (`C`); an exp's value is `F` (its argument's constant part becomes a factor); a log's is
`S` (a shift); sums keep `P`/`S`, products keep `P`/`F`, and `S` times an `x`-free **symbol-free**
(`P`) factor stays `S` (v4, re-review H-B: `S × C` is `T`, so `x^{log 3} = exp(log 3 · log x)` and
`exp((x + log 2)·log 3)` are outside: `(p + c)·c′` has the symbol `c′` in its derivative).
The second component: every exp's argument is `P`, `S` or `C` (its derivative is symbol-free) and
every log's argument is `P`, `F` or `C` (its log-derivative is symbol-free). -/
def sfShape : ExprK K₀ → SFc × Bool
  | .x => (.P, true)
  | .cst _ => (.P, true)
  | e@(.add a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a; let (cb, ob) := sfShape b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .S ∨ ca = .C) ∧ (cb = .P ∨ cb = .S ∨ cb = .C) then .S else .T, oa && ob)
  | e@(.mul a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a; let (cb, ob) := sfShape b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .F ∨ ca = .C) ∧ (cb = .P ∨ cb = .F ∨ cb = .C) then .F
     else if (ca = .S ∧ cb = .P ∧ xFreeE b) ∨ (cb = .S ∧ ca = .P ∧ xFreeE a) then .S
     else .T, oa && ob)
  | e@(.neg a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else sfShape a
  | e@(.inv a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.zpow a _) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.exp a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape a
    (.F, oa && (ca = .P || ca = .S || ca = .C))
  | e@(.log a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape a
    (.S, oa && (ca = .P || ca = .F || ca = .C))

/-- **TB-D8 (v3, R1; v4). The class: `sfIn`, a decidable subclass of SF**, decided on the input
alone (no run, producer or oracle): no constant symbol can reach a generator's derivation. It is a
strict subclass (re-review M-1): `exp(exp x)`, `log(log x)`, `exp(x + eˣ)` build symbol-free but are
outside it (an exp's value is always `F`, a log's always `S`); widening it is a recorded follow-up.
TB-S8 and TB-S12 assume it; TB-S8a states that the builder's tower is then symbol-free. -/
def sfIn (e₀ : ExprK K₀) : Bool := (sfShape e₀).2

/-- **TB-D5 (v5, re-review of v4 H-1). One pass of pass 1 and its restart decision**: the outcome
(`inl`: finished or refused), or a restart (`inr`) with the new choices (TB-S12's measure `charged`
grows, `passes` counts), whether it was a tower restart, and the state reached. -/
def loopStep (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (rn : BRun K)
    (tw : Bool) : (BR K₀ K × BRun K × Bool) ⊕ (BRun K × Bool × BSt K₀ K) :=
  match bpass cf rn sub sub0 [] [] (some []) with
  | .rescale upd p b =>
    let sc := mergeScale (rn.scale, rn.lc) upd
    let rn' : BRun K := { rn with scale := sc.1, lc := sc.2 }
    let rn'' : BRun K := { rn' with charged := rn.charged ++ [(0, p)] }
    .inr ({ rn'' with passes := rn.passes + 1 }, true, b)
  | .rescaleS ps b =>
    let rn' : BRun K := { rn with splitAt := rn.splitAt ++ ps }
    let rn'' : BRun K := { rn' with charged := rn.charged ++ ps.map ((2, ·)) }
    .inr ({ rn'' with passes := rn.passes + 1 }, tw, b)
  | .rescaleE upd p b =>
    let rn' : BRun K := { rn with ediv := mergeE rn.ediv upd }
    let rn'' : BRun K := { rn' with charged := rn.charged ++ [(1, p)] }
    .inr ({ rn'' with passes := rn.passes + 1 }, tw, b)
  | r => .inl (r, rn, tw)

/-- **TB-D5 (v4).** Pass 1 with its restarts (tower rescale/rebase; splits; the exp constants'
basis), at most `fuel` passes. Returns the outcome (a refusal carries the last state reached: the
trace is total), the choices (with TB-S12's measure `charged` and the passes used), and whether a
tower restart happened. Fuel exhaustion refuses `outOfScope` (v3, decision 3). (v4, re-review H-A)
No cap on the exp constants' exponent: their powers are computed by repeated squaring
(`npowB`, `zpowB`), and the number of re-basings is bounded by the fuel. -/
def loopA (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → BSt K₀ K → BR K₀ K × BRun K × Bool
  | 0, rn, tw, last => (.fail (.outOfScope "fuel") last, rn, tw)
  | fuel + 1, rn, tw, _ =>
    match loopStep cf sub sub0 rn tw with
    | .inl r => r
    | .inr (rn', tw', b) => loopA cf sub sub0 fuel rn' tw' b

/-- **(v5, re-review of v4 H-1)** The choices pass 1 reaches from `{}` by restarts (`loopStep`'s
`inr` steps). TB-S12a is stated on them. -/
inductive Reached (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) : BRun K → Prop
  | init : Reached cf sub sub0 {}
  | step {rn rn' : BRun K} {tw tw' : Bool} {b : BSt K₀ K} : Reached cf sub sub0 rn →
      loopStep cf sub sub0 rn tw = .inr (rn', tw', b) → Reached cf sub sub0 rn'

/-- **TB-D5 (v3). The builder with its trace.** Pass 1 with its restarts (`fuelOf e₀` passes); if
it met log constants, pass 2 with the shifts that absorb them (pass 1's ledger kept); pass 2's
certificate when its mirror gives a descent, else pass 1's; the result re-checked by `repOfC` (a
failure is `internal`). The trace is pass 1's last state (finished, refused or out of fuel): total
(v3, H2). It is a measurement output only: no statement reads it (v3: SF is `sfIn`, on the input). -/
def buildCT (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Except RefuseC (RepCertC K₀ K) × BSt K₀ K :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  let checked (c : RepCertC K₀ K) : Except RefuseC (RepCertC K₀ K) :=
    match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
    | .ok _ => .ok c
    | .error m => .error (.internal s!"checker: {m}")
  match loopA cf sub sub0 (fuelOf e₀) {} false BSt.init with
  | (.fail w b, _, _) =>
    -- (v5, review of v4 L-2) `rootOverLog` is claimed only on `sfIn` inputs; off it, `outOfScope`
    (.error (if w = .rootOverLog ∧ sfIn e₀ = false then .outOfScope "not sfIn" else w), b)
  | (.rescale _ _ b, _, _) | (.rescaleE _ _ b, _, _) | (.rescaleS _ b, _, _) =>
    (.error (.internal "rescale"), b)
  | (.go b1, rn, _) =>
    let c1 := b1.cert cf sub
    if b1.ev = [] then (checked c1, b1) else
    match bpass cf { rn with shift := shiftsOf cf b1 } sub sub0 b1.L b1.epos
        (b1.m0.map (·.2.2)) with
    | .go b2 =>
      let c2 := b2.cert cf sub
      (if c2.descent.isSome then checked c2 else checked c1, b1)
    | _ => (checked c1, b1)

/-- **TB-D5 (v2). The builder.** -/
def buildC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Except RefuseC (RepCertC K₀ K) := (buildCT cf e₀).1

/-- **(v4, re-review L-1; measurement)** The passes pass 1 used, and TB-S12's measure. -/
def passesC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : ℕ × ℕ :=
  let rn := (loopA cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀) {} false BSt.init).2.1
  (rn.passes, rn.charged.length)

/-- **TB-D5 (v3). The trace** (total; a measurement output). -/
def traceC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : BSt K₀ K := (buildCT cf e₀).2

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

/-- **TB-D6 (v2).** The certificate has a witness generator. -/
def RepCertC.hasW (c : RepCertC K₀ K) : Bool :=
  c.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false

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
  /-- **(v3, H3)** A checked certificate with a witness generator: claims nothing (the later ADR
  realizes witnesses in an extension `L' ⊇ L` and transfers both answers down). -/
  | withW (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  /-- **(v3, decision 6)** No descent and a ledger not certified free (`ledgerFreeB`): `ranGen`'s
  hypothesis would be known false or unknown, so this claims nothing. -/
  | notFree (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  /-- A checked representation with an exp step: S2b's (ADR 0051). Claims nothing yet. -/
  | toS2b (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  | refused (why : RefuseC)
  /-- The builder's certificate failed the checker (claims nothing). -/
  | unchecked (m : String)

/-- **TB-D6 (v3). The run.** ADR 0044's run first (`buildS`); on its refusal, the tower builder; a
witness certificate claims nothing (H3); without a descent, `ranGen` only with a certified-free
ledger (decision 6). -/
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
        if c.hasW then .withW c o h else
        match hd : o.descent with
        | some (T₀, top₀) =>
          if logTowerB T₀ then .ranAbs c o h T₀ top₀ hd (rischK₀ PD checkTowerS T₀ top₀)
          else .toS2b c o h
        | none =>
          if !ledgerFreeB R.cf o.ledger then .notFree c o h
          else if logTowerB o.T then .ranGen c o h hd (rischK₀ PD checkTowerS o.T o.top)
          else .toS2b c o h

end Run


/-! ## TB-D7: what an answer means -/

section Meaning

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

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

/-- **TB-D7 (v3, H1).** What a certificate needs of the structure's domain `A`, instead of v2's
`QDiv` (which no structure with the true exponential on constants satisfies: review H1). A
specialization `ψ` of the polynomials in the symbols over `K₀` (`κ` on `K₀`, `s` the symbols'
values) under which the certificate's shifts and the ledger's exponents lie in `A`, and `A` closed
under division by every scale `d` of the certificate's rescaled exp generators. ADR 0040's `cS r`
meets the last for every `d` (`Ac_div`, proved below) and the first at real parameter values
(TB-S7). -/
def CertInA (ι : K₀ → K) (σ : List K) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (κ : K₀ →+* C)
    (s : List C) (S : ExpLog L) : Prop :=
  ∃ ψ : Subring.closure (Set.range ι ∪ {y | y ∈ σ}) →+* C,
    (∀ c₀ (h : ι c₀ ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ})), ψ ⟨ι c₀, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∀ h : σ.getD i 0 ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}),
      ψ ⟨σ.getD i 0, h⟩ = s.getD i 0) ∧
    (∀ y ∈ o.sh ++ o.ledger.map (·.a σ),
      ∃ h : y ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}), algebraMap C L (ψ ⟨y, h⟩) ∈ S.A) ∧
    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)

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
  | .withW .. | .notFree .. | .toS2b .. | .refused _ | .unchecked _ => True

/-- **TB-D7 (v3). The hypotheses an answer needs, per kind** (the statement says where): `ranAbs`
needs the ledger's data defined, the symbols' values, and `CertInA` (no `QDiv`, no `SpecDefined`: the
specialization is TB-S2a, proved from `Defined`); `ranGen` needs a reading `κ'` of `K'` extending `κ`
and consistent with the ledger (the symbols as generic parameters; the run gives `ranGen` only with
a certified-free ledger), and `CertInA` at `κ'`. -/
def ResultC.Hyp {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) :
    ResultC e₀ R → Prop
  | .ranAbs c o _ _ _ _ _ => LedgerDefined R.cf.ι o.ledger κ S ∧
      ∃ s, LedgerValues R.cf.ι R.cf.J o.ledger κ S s ∧ CertInA R.cf.ι R.cf.σ c o κ s S
  | .ranGen c o _ _ _ => ∃ κ' : K →+* C, (∀ c₀, κ' (R.cf.ι c₀) = κ c₀) ∧
      LedgerConsistent R.cf.σ o.ledger κ' S ∧ CertInA R.cf.ι R.cf.σ c o κ (R.cf.σ.map κ') S
  | _ => True

end Meaning

/-! ## TB-D8: the class (stated without the builder) and the interface -/

section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D8 (v3, H1).** ADR 0040's model is the one the classes are stated in: `cS r` at a real
point, with real parameter values (`ValidC` was modelled on ADR 0053's `TanValid`, which has no
`QDiv`; review H1). -/
def RealK (κ : K₀ →+* ℂ) : Prop := ∀ c, (κ c).im = 0

open Risch.Analytic in
/-- **TB-D8 (v3).** Valid: defined in ADR 0040's `cS r` at a real point, for real parameter values. -/
def ValidC (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))

/-- **TB-D8.** The exp/log subterms form a transcendental chain **in post-order** (v3, review L4:
the class depends on the order of the subterms, as the builder does: `eˣ + e^{x/2}` is outside it,
`e^{x/2} + eˣ` inside): each exp or log subterm's value is in the field generated over the constants
by `X` and the earlier subterms' values, or transcendental over it (never algebraic of degree
`≥ 2`). -/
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
/-- **TB-D8 (v3). The transcendental class (post-order):** defined in `cS r` at real parameter
values, its exp/log subterms form a transcendental chain there. -/
def InTransClass (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀

open CompPoly CPolynomial in
/-- Every coefficient in `K` of a level element (numerators and denominators, through the levels). -/
def coeffsF : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n)

/-- **(v2, measurement)** A computable reading of SF on a trace: every coefficient of every `wⱼ` has
a checked preimage under `ι` (`back`). The reach measurement compares it with `sfIn`. -/
def sfB (cf : BCfg K₀ K) (b : BSt K₀ K) : Bool :=
  (List.finRange b.s.n).all fun j => (coeffsF b.s.n (b.s.T.w j)).all fun c => (cf.ops.back c).isSome

open Risch.Analytic in
/-- **TB-D8 (v5). What a refusal claims.** `undefined`: `e₀` is defined in no `cS r` at real
parameter values. `rootOverLog`: `e₀` is `sfIn` and, wherever it is defined there, its post-order
chain is not transcendental (v5: the `sfIn` part is claimed, not assumed). `outOfScope`: nothing (the fuel). `internal`: `False`. -/
def RefuseC.Meaning (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => sfIn e₀ = true ∧ ∀ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ →
      e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
      ¬ ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀
  | .outOfScope _ => True
  | .internal _ => False

end Class

/-! ## The configuration over `FQ k` (v2: `J` symbols, `J` the input's exp/log count) -/

/-- **TB-D8 (v2).** The symbols `σᵢ = c_{k+1+i}` of `FQ (k + J)`. -/
def symsFQ (k J : ℕ) : List (FQ (k + J)) :=
  (List.range J).map fun i => if h : k + 1 + i < k + J + 1 then FQ.fvar (k + J) ⟨k + 1 + i, h⟩ else 0

/-- **TB-D8 (v3, H4). A representative of `FQ`'s elements: an untrusted argument** of the run (every
use is checked, `FQ.mk r = x`), so `Risch/` needs no `@[implemented_by]` (ADR 0052 R2(a)). The
compiled one (`Quot.unquot`) lives with the runner and the tests, outside `Risch/`; every statement
holds for every representative. -/
abbrev FQRep := ∀ {n : ℕ}, FQ n → FQpair n

namespace FQOps

open Risch.FF

/-- A checked representative. -/
def rep? (rep : FQRep) {k : ℕ} (x : FQ k) : Option (FQpair k) :=
  let r := rep x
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
def evalAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (x : FQ k) : Option ℚ := do
  let r ← rep? rep x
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
def indepAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  match (bs ++ [κ]).mapM (evalAt rep pt) with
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
def relAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) :
    Option (ℕ × List ℤ) := do
  let qs ← (bs ++ [κ]).mapM (evalAt rep pt)
  if qs.any (· = 0) then none else
  let vs ← expVecs qs
  let pre := vs.take bs.length
  let r ← spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)
  let N := denL r
  let m := (List.finRange pre.length).map fun j => ((N : ℚ) * r j).num
  if 0 < N ∧ npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 then
    pure (N, m) else none

/-- The variable of a symbol (its representative `c_v`). -/
def varOf (rep : FQRep) {k : ℕ} (x : FQ k) : Option ℕ :=
  match (rep x).n.val with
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

/-- **(v3)** The FQ constant operations from a representative (untrusted proposers whose outputs
the builder checks; `logIndep` is a sound check for every representative, TB-S10a). -/
def opsFQ (rep : FQRep) (k J : ℕ) : ConstOps (FQ k) (FQ (k + J)) where
  back x := do
    let r ← rep? rep x
    if h : SP.wfB r.n.val = true ∧ SP.bdB (k + 1) r.n.val = true ∧ SP.wfB r.d.val = true ∧
        SP.bdB (k + 1) r.d.val = true then
      let y : FQ k := FQ.mk ⟨⟨r.n.val, SP.wfB_sound h.1, SP.bdB_sound h.2.1⟩,
        ⟨r.d.val, SP.wfB_sound h.2.2.1, SP.bdB_sound h.2.2.2⟩, r.hd⟩
      if FQL.liftFn J y = x then some y else none
    else none
  splitSym syms κ := do
    let r ← rep? rep κ
    let vs ← syms.mapM (varOf rep)
    let n : List ℤ := vs.map fun v => (ordV v r.n.val : ℤ) - (ordV v r.d.val : ℤ)
    pure (κ / ((syms.zip n).foldr (fun sn acc => zpowB sn.1 sn.2 * acc) 1), n)
  logRel bs κ := points.findSome? fun pt => relAt rep pt bs κ
  logIndep bs κ := points.any fun pt => indepAt rep pt bs κ

end FQOps

/-- **TB-D8 (v3).** The run over `FQ k` with `J` symbols and a representative. -/
def cfFQ (rep : FQRep) (k J : ℕ) : BCfg (FQ k) (FQ (k + J)) :=
  ⟨FQL.liftFn J, J, symsFQ k J, FQOps.opsFQ rep k J⟩

/-- **TB-D8 (v3).** The builder over `FQ k`, with as many symbols as the input has exp/log
subterms (decision 1), for a representative `rep` (untrusted, H4). -/
def buildFQ (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) :
    Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀))) :=
  buildC (cfFQ rep k (nEL e₀)) e₀

open Risch.Analytic in
/-- **TB-D8 (v4). The interface over `FQ k`** (ADR 0052 decision 5): for every representative, the
certificates pass the checker; on `sfIn` inputs in the class the builder returns a certificate
(v4, re-review H-A: no run-decided escape; the builder that refuses everything is not an instance,
`0055-draft/v4/negctl/TrivialTB.lean`); refusals mean what they say; a certified-free ledger is free.
This completeness is the **builder's** (a tower is built). Answer-level completeness is S2b's: on
`sfIn` inputs the run may still claim nothing (`withW` for witness certificates, as CE2; `notFree`;
`toS2b` for exp towers; re-review M-2). -/
structure TowerBuilderFQ (k : ℕ) where
  build : FQRep → (e₀ : ExprK (FQ k)) → Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀)))
  checked : ∀ rep e₀ c, build rep e₀ = .ok c →
    ∃ o, repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o
  complete : ∀ rep e₀ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ →
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ →
    sfIn e₀ = true → ∃ c, build rep e₀ = .ok c
  refused_meaning : ∀ rep e₀ why, build rep e₀ = .error why → why.Meaning e₀
  ledger_free : ∀ rep e₀ c, build rep e₀ = .ok c →
    ledgerFreeB (cfFQ rep k (nEL e₀)) c.ledger = true → LedgerFree (symsFQ k (nEL e₀)) c.ledger

/-! ## Statements (TB-S1–TB-S12). Each is `sorry` in the draft, except the germ-model guard. -/

section Statements

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-S1 (v3). The checker, generic symbols.** Without a descent and without witness generators,
a checked certificate gives a tower regular over `K'`, a value for every subterm, and, for every
reading `κ'` of `K'` consistent with the ledger, in every structure where `e` is defined and the
certificate's `CertInA` holds at `κ'`, a differential embedding sending each subterm's value to its
evaluation. Plan: ADR 0018's walk induction; a shifted log generator is `Lg u + κ'(h)`; a `genE`
generator is `E(ρ(arg))`, `ρ(arg) ∈ A` by `CertInA` (the shifts in `A`, `A` closed under `/d`). -/
theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    (hW : c.hasW = false) {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      ∀ κ : K₀ →+* C, (∀ c₀, κ' (ι c₀) = κ c₀) → CertInA ι σ c o κ (σ.map κ') S →
      LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  sorry

/-- **TB-S2a (v3, M2: the specialization step, proved from `Defined`).** Under TB-S2's hypotheses,
the walk's values lie in a subring `R` of the tower over `K'` on which `CertInA`'s `ψ` extends to a
differential ring hom into `L` (`x ↦ X`, each generator to its realized value) sending each
subterm's value to its evaluation. Plan: `σ ∪ {x, tⱼ}` is algebraically independent over `ι(K₀)`
(fresh symbols; the tower regular over `K'`), so `ψ` extends to `A = ι(K₀)[σ][x, tⱼ, tⱼ⁻¹ (exp)]`;
let `R` be `A` localized at the elements with nonzero image (a local ring, closed under the
derivation by induction on the tower: `wⱼ ∈ R`). By induction along the walk every value lies in
`R`. (v4, re-review L-2) Every inverse the checker builds is of a unit of `R`: an inverse or a
negative power of a subterm (its evaluation is nonzero, `Defined`); `rwL`'s `/N` and `genE`'s `/d`
(integers); `combB`'s negative powers of exp symbols (`ψ(σₑ) = E(a)`, a unit) and of log entries'
`b` (`b ∈ P`, nonzero); `radProdK`'s negative powers of exp generators (realized as `E(·)`, units),
in `genE`'s correction and in `rwE`'s and `rwL`'s values; a log generator's `u′/u` (`u` a subterm's
nonzero value). `genE`'s `E(ρ(arg))` is defined by `CertInA`. No coefficient of a reduced representation is needed (v2's `SpecDefined`
asked for them, and they can blow up: `1/(a·x + b)` with `ψ(a) = 0`, review M2). -/
theorem walk_specialize (ι : K₀ → K) (J : ℕ) (σ : List K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o) (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L)
    (hX : X′ = 1) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    ∃ (R : Subring (LvlK K o.n)) (ψ' : R →+* L),
      (∀ a (ha : a ∈ R), ∃ hD : o.T.D a ∈ R, ψ' ⟨_, hD⟩ = (ψ' ⟨a, ha⟩)′) ∧
      ∀ p v, (p, v) ∈ o.vals → ∃ hv : v ∈ R,
        ψ' ⟨v, hv⟩ = (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X := by
  sorry

/-- **TB-S2 (v3). The specialization theorem (D2).** With a descent and without witness generators,
at the actual values: for every reading `κ` of `K₀` and every structure where `e₀` is defined, with
the ledger's data defined, the symbols' values `s` and `CertInA`, the tower over `K₀` has a
differential embedding sending the top value over `K₀` to `e₀`'s evaluation. No hypothesis on the
symbols' values (no `SpecDefined`: TB-S2a). Plan: TB-S2a; the generators of `T₀` are those of the
walk's tower (`towEq`); `ρ := ψ' ∘ mapF ι` on `T₀`, injective as `T₀` is regular (TB-S0b). -/
theorem repOfC_specialize (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)
    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)
    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
    (hW : c.hasW = false)
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧
      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧
      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X := by
  sorry

/-- **TB-S3 (v3). The run is sound, both answers**, under the hypotheses its kind needs (`Hyp`).
Plan: ADR 0044's P-S5 with `RealizationK` from TB-S1/TB-S2 (`withW` and `notFree` claim nothing). -/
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

/-- **TB-S6 (v3). Refusals mean what they say** over `FQ k`, for every representative: `undefined`
↦ `e₀` defined in no `cS r` at real parameter values (a formal zero specializes to zero, TB-S2a's
induction; `κ₀ = −1` by `not_neg_mem_P`); `rootOverLog` ↦ for SF inputs, out of the post-order
transcendental class (L5: after the coprime-base split, a fractional coefficient on a log generator
that no exp generator absorbs is algebraic of degree `≥ 2`); `outOfScope` ↦ nothing; `internal`
never (the ledger holds `nEL e₀` entries, one per position at most). -/
theorem buildFQ_refused_meaning (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildFQ rep k e₀ = .error why) : why.Meaning e₀ := by
  sorry

open Risch.Analytic in
/-- **TB-S7 (v3). Non-vacuity (checklist item 10)** for absorbed certificates without witness
generators: in ADR 0040's `cS r`, at real parameter values where `e₀` is defined, every hypothesis
of `ranAbs` holds. Plan: `LedgerDefined` from `Defined` (the ledger's `b` are subterm values' parts in
`P`); `s` from the ledger; `CertInA`: `ψ` exists as the symbols are fresh variables, the shifts and
exponents are real at real parameter values (the logs of positive reals), so in `Ac` (anchor `0`),
and `Ac_div` for the scales. -/
theorem absorbed_nonvacuous (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hW : c.hasW = false)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :
    LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ (cS r) ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ (cS r) s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s (cS r) := by
  sorry

open Risch.Analytic in
/-- **TB-S8 (v4). The builder's completeness on the class `sfIn`**, for every representative:
where `e₀` is defined in `cS r` at real parameter values, its post-order chain is transcendental,
and `sfIn e₀`, the builder returns a certificate (no exception: v3's exponent cap is removed, re-review
H-A). No hypothesis on the symbols (unconditional). This is the builder's completeness (a tower is
built), not the run's answer's (S2b's; re-review M-2). Plan (spike §4.2, v3): invariants I1–I4 along
pass 1; TB-S8a (the tower symbol-free); a fractional coefficient on an exp generator is absorbed by
a rescale, on an unsplit log generator by a split, on an exp constant by a re-basing, each at most
once per position (TB-S12); a fractional coefficient on a split log generator contradicts
`ChainTrans` (L5); `undefined` contradicts `Defined` (TB-S2a's induction; `not_neg_mem_P`); the
re-check passes (L7). -/
theorem buildFQ_complete (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true) : ∃ c, buildFQ rep k e₀ = .ok c := by
  sorry

/-- **TB-S8a (v3, R1). On SF inputs the tower is symbol-free:** every `wⱼ` of a built certificate's
tower lifts from `K₀` (the abstract interpretation `sfShape` is sound for the walk's values: `P`
values lift from `K₀`; `S`, `F` values are a `P` value plus, times, a constant). -/
theorem sfIn_towerSF (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :
    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j := by
  sorry

/-- **TB-S12a (v5, review of v4 H-1, H-2). Each restart is charged to fresh pairs**, stated about
the step: if `loopStep` restarts from choices reached from `{}` (`Reached`), it appends a nonempty
list of pairs, and the whole list stays duplicate-free. With TB-S12b, `2·nEL e₀ − |charged|`
decreases strictly at every restart. Plan (the ADR's "TB-S12a: freshness (the proof), as signed off"):
(1) a split charges only positions not in `splitAt` (`unsplit`), and `splitAt` only grows; (2) a
tower rescale at `p` makes `p`'s coefficients on every **exp** generator integral at once (v5: every
bad exp generator is rescaled in one restart, H-2 (b)); its log coefficients may stay fractional
(review of v5, M-1: `Ex2`). This is preserved: a rescale multiplies a coefficient by `d`, and a split
or an absorption changes an exp generator's argument only by log-span amounts, so the set of exp
generators is stable (a rational derivative is not in the log-derivative span). `.rescale … p` needs
`badE ≠ []`, so `(0, p)` is never charged again; (3) a re-basing at `p` makes `p`'s exp-constant
coordinates integral; later re-basings multiply an entry's divisor, splits add only log-constant
coordinates (`fr` unchanged), and a later `newE` appends a ledger entry without changing earlier
coordinates, so `(1, p)` is never charged again (review of v5, L-1). -/
theorem loopStep_fresh (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)
    (rn rn' : BRun (FQ (k + nEL e₀))) (tw tw' : Bool) (b : BSt (FQ k) (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn)
    (hstep : loopStep (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
      rn tw = .inr (rn', tw', b)) :
    ∃ new, new ≠ [] ∧ rn'.charged = rn.charged ++ new ∧ rn'.charged.Nodup := by
  sorry

/-- **TB-S12b (v4, re-review L-1). The measure is bounded:** the charged pairs are `(0, p)`, `(1, p)`
for exp positions `p` and `(2, p)` for log positions `p`, without repetition, so at most
`2·nEL e₀`. -/
theorem charged_le (e₀ : ExprK K₀) (rn : BRun K)
    (hc : ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧
      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧
      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c))
    (hnd : rn.charged.Nodup) : rn.charged.length ≤ 2 * nEL e₀ := by
  sorry

/-- **TB-S12c (signed off 2026-11-25, review of v5 L-2). The charged pairs' positions:** the fourth
invariant of `Reached`, `charged_le`'s `hc`. Every pair charged on choices reached from `{}` is at a
position of `e₀`'s subterms of the matching kind: `(2, p)` at a log, `(0, p)` and `(1, p)` at an exp.
Plan: `rescaleS` lists log positions (`gpos` of log generators); `.rescale`/`.rescaleE` carry the exp
position being visited; `(e₀.mapC ι).subterms` and `e₀.subterms` agree position by position. -/
theorem reached_charged_kinds (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (rn : BRun (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn) :
    ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧
      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧
      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c) := by
  sorry

open Risch.Analytic in
/-- **TB-S12 (v3, H2). The fuel suffices on the class.** On SF inputs in the class the run never
exhausts `fuelOf e₀`. Plan: each restart is charged to a position and kind that never restarts
again: a tower rescale fixes its exp position's fractional coefficients for good (later rescales
multiply the scale, keeping integers integral); a split adds at least one new log position to
`splitAt`; a re-basing fixes its exp position's constant coordinates (the entry's divisor is
multiplied, `mergeE`). (v4, v5) The measure: `charged` grows strictly and stays duplicate-free at
each restart from reached choices (TB-S12a, `loopStep_fresh`) and is bounded by `2·nEL e₀`
(TB-S12b, with TB-S12c's positions as its `hc`), so at most `2·nEL e₀` restarts. -/
theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true) : buildFQ rep k e₀ ≠ .error (.outOfScope "fuel") := by
  sorry

/-- **TB-S10a (v3).** The FQ independence check is sound, for every representative: at a point
where every value is defined and nonzero, independent exponent vectors give multiplicative
independence modulo `±1`. Plan: `rep?` checks `FQ.mk r = x`; evaluation at the point is a ring hom
on the subring where the representatives' denominators do not vanish; `Π qᵢ^{mᵢ} = ±1` gives
`Σ mᵢ eᵢ = 0` (unique factorization, `Nat.factorization`; the encoded vectors' `spanQS_spec`). -/
theorem logIndepFQ_sound (rep : FQRep) (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J))
    (h : (FQOps.opsFQ rep k J).logIndep bs κ = true) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 → m = 0 := by
  sorry

/-- **TB-S10 (v3). The ledger-freedom check is sound**, for every representative. Plan: TB-S10a for
the log entries (incrementally), `spanQS_spec` for the exponents. -/
theorem ledgerFreeB_sound (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : ledgerFreeB (cfFQ rep k J) Lg = true) : LedgerFree (symsFQ k J) Lg := by
  sorry

/-- **TB-S11 (v3). No known relation refutes a free ledger's genericity.** A free ledger whose data
lie in `K₀` has, in every structure where its log entries are defined, `ℚ`-independent logs
`S.Lg (κ bᵢ)`, and `ℚ`-independent exponents `κ aⱼ`. (Logs of distinct primes are the special case
`[logK 0 1 p₀, logK 1 1 p₁, …]`.) The relations between the two families with rational right-hand
sides are excluded by Lindemann–Weierstrass (known; v3 wording, review M4); algebraic relations are
the open (Schanuel-type) part, which `ranGen`'s hypothesis states. Plan: `Σ rᵢ Lg bᵢ = 0` gives
`Π bᵢ^{Nrᵢ} = E(0) = 1` (`E_add`, `E_Lg`), so `Nr = 0` by freedom; the exponents by `κ` and `ι`
injective. -/
theorem ledgerFree_values (ιh : K₀ →+* K) (σ : List K) (Lg : List (LedgerE K))
    (hF : LedgerFree σ Lg) {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L]
    [Algebra C L] (κ : K₀ →+* C) (S : ExpLog L) (hLD : LedgerDefined ιh Lg κ S) :
    (∀ bs₀ : List K₀, bs₀.map ιh = logBs Lg → ∀ r : Fin bs₀.length → ℚ,
      ∑ i, (r i : L) * S.Lg (algebraMap C L (κ (bs₀.get i))) = 0 → r = 0) ∧
    (∀ as₀ : List K₀, as₀.map ιh = expAs Lg → ∀ r : Fin as₀.length → ℚ,
      ∑ i, (r i : C) * κ (as₀.get i) = 0 → r = 0) := by
  sorry

/-- **TB-S9 (v3). The interface (ADR 0052 decision 5):** the builder over `FQ k` is a
`TowerBuilderFQ`. -/
def towerBuilderFQ (k : ℕ) : TowerBuilderFQ k where
  build := fun rep => buildFQ rep k
  checked := fun rep e₀ c h => buildC_checked (cfFQ rep k (nEL e₀)) e₀ c h
  complete := fun rep e₀ κ r hκ hdef hch hsf => buildFQ_complete rep k e₀ κ r hκ hdef hch hsf
  refused_meaning := fun rep e₀ why h => buildFQ_refused_meaning rep k e₀ why h
  ledger_free := fun rep e₀ _ _ hf => ledgerFreeB_sound rep k (nEL e₀) _ hf

end Statements

/-! ## The germ-model guard (v3, H1; proved): ADR 0040's `Ac` meets `CertInA`'s division clause
and contains the real constants -/

section Guard

open Risch.Analytic

/-- **Guard (v3, H1; proved).** `cS r`'s domain is closed under division by a positive integer:
the imaginary part's anchor `u 0 ∈ ℚ` stays rational. So `CertInA`'s division clause holds in
ADR 0040's model for every certificate. (Its negative control is ADR 0040's `piI_not_mem`: `iπ` is
not in the domain, so v2's `QDiv` fails there; the review's `not_qdiv_cS`.) -/
theorem cS_div (r : ℝ) (d : ℕ) (hd : 0 < d) : ∀ a ∈ (cS r).A, a / (d : M (r : ℂ)) ∈ (cS r).A := by
  rintro _ ⟨f, hf, u, hu, hfu, rfl⟩
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨hua, β, hβ⟩ := hu
  refine ⟨fun z => f z / d, hf.div analyticAt_const hd', fun t => u t / d,
    ⟨hua.div analyticOnNhd_const (fun _ _ => hdR), β / d, by simp [hβ]⟩, ?_, ?_⟩
  · filter_upwards [hfu] with t h
    simp only [Complex.div_natCast_im, h]
  · have hc : (d : M (r : ℂ)) = mk (r : ℂ) (fun _ => (d : ℂ)) (MeromorphicAt.const _ _) :=
      (map_natCast (algebraMap ℂ (M (r : ℂ))) d).symm
    rw [div_eq_mul_inv, hc, mk_inv (r : ℂ) (f := fun _ => (d : ℂ)) analyticAt_const hd', mk_mul]
    rfl

/-- **Guard (v3, H1; proved).** The real constants lie in `cS r`'s domain (anchor `0`): at real
parameter values the ledger's exponents and the shifts (logs of positive reals, divided by
nonzero reals) meet `CertInA`'s membership clause (TB-S7's plan). -/
theorem cS_real (r x : ℝ) : algebraMap ℂ (M (r : ℂ)) (x : ℂ) ∈ (cS r).A :=
  ⟨fun _ => (x : ℂ), analyticAt_const, fun _ => ((0 : ℚ) : ℝ), ImAdm.const 0,
    Filter.Eventually.of_forall fun _ => by simp, rfl⟩

/-- **(v5, review of v4 L-1; proved)** `n` algebraically independent reals exist: a transcendence
basis of `ℝ` over `ℚ` is infinite (were it finite, `ℝ` would be algebraic over a countable ring,
hence countable: `Algebra.IsAlgebraic.cardinalMk_le_max`, `Algebra.cardinalMk_adjoin_le`). -/
theorem exists_algIndep_reals (n : ℕ) : ∃ γ : Fin n → ℝ, AlgebraicIndependent ℚ γ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : s.Infinite := by
    intro hfin
    have := hs.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
    have h2 := Algebra.cardinalMk_adjoin_le ℚ (Set.range ((↑) : s → ℝ))
    have hs' : Cardinal.mk (Set.range ((↑) : s → ℝ)) ≤ Cardinal.aleph0 :=
      (Set.Finite.subset hfin (by rintro _ ⟨y, rfl⟩; exact y.2)).countable.le_aleph0
    have hq : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0 (α := ℚ)
    have h3 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ≤ Cardinal.aleph0 :=
      h2.trans (max_le (max_le hq hs') le_rfl)
    have h4 : Cardinal.mk ℝ ≤ Cardinal.aleph0 := h1.trans (max_le h3 le_rfl)
    rw [Cardinal.mk_real] at h4
    exact absurd h4 (not_le.mpr Cardinal.aleph0_lt_continuum)
  let f : Fin n ↪ s := (Fin.valEmbedding).trans hinf.natEmbedding
  exact ⟨fun i => (f i : ℝ), hs.1.comp f f.injective⟩

/-- **(v5, review of v4 L-1; proved) The class's parameter readings exist:** a real `κ` on `FQ k`
(`FQ.evalFQ_exists` at `k + 1` algebraically independent reals, composed with `ℝ → ℂ`). -/
theorem exists_realK (k : ℕ) : ∃ κ : FQ k →+* ℂ, RealK κ := by
  obtain ⟨γ, hγ⟩ := exists_algIndep_reals (k + 1)
  obtain ⟨κR, -⟩ := Risch.FF.evalFQ_exists k γ hγ
  exact ⟨Complex.ofRealHom.comp κR, fun c => by simp⟩

/-- **(v5, review of v4 L-1; proved) An instance of `complete`'s hypotheses:** `e₀ = x` is defined
in every `cS r`, its chain is transcendental (vacuously: no exp or log subterm), and it is `sfIn`. -/
theorem x_in_class (k : ℕ) (κ : FQ k →+* ℂ) (r : ℝ) :
    (ExprK.x : ExprK (FQ k)).Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) (ExprK.x : ExprK (FQ k)) ∧
    sfIn (ExprK.x : ExprK (FQ k)) = true := by
  refine ⟨trivial, ?_, rfl⟩
  have hs : (ExprK.x : ExprK (FQ k)).subterms = [.x] := rfl
  intro p hp hm
  rw [hs] at hp hm
  have hp0 : p = 0 := by simpa using hp
  subst hp0
  exact absurd hm (by simp)

/-- **(signed off 2026-11-25, review of v5 N-1; proved) The refuse-everything control, reason-free:**
every `TowerBuilderFQ` builds `x`, for every representative (`complete` on `e₀ = x`, with
`exists_realK` and `x_in_class`). So no builder refuses every input, for any refusal pattern. It
replaces v5's `refuseAll_not_builder` (one fixed reason), which follows from it, and v4's
script-only control (`v4/negctl/`). -/
theorem builder_builds_x (k : ℕ) (T : TowerBuilderFQ k) (rep : FQRep) :
    ∃ c, T.build rep .x = .ok c := by
  obtain ⟨κ, hκ⟩ := exists_realK k
  obtain ⟨hd, hc, hs⟩ := x_in_class k κ 0
  exact T.complete rep .x κ 0 hκ hd hc hs

end Guard

end Risch.TB
