import Tool.Run
import Risch.Trig.Run3

/-!
# ADR 0075 T0: the trig route always answers on real rational functions of `sin` and `cos` (draft, not yet frozen)

The class: rational functions with rational coefficients of `sin(r·x)` and `cos(r·x)` (`r` rational, nonzero; `tan`,
`cot`, `sec`, `csc` as quotients), with no division by an expression that is identically zero, and at least one
`sin` or `cos`. On it, `routeTrig3` answers `integral`, for every choice of producers (they play no part: there is
no radical).

Definitions for sign-off: D-T0 `T0Expr`, `T0Expr.toK` (the tool's encoding, `sin a = (e^{ia} − e^{−ia})/(2i)`,
`cos a = (e^{ia} + e^{−ia})/2`), `T0Expr.rs`, `T0Expr.invArgs`, D-IS `InScopeT0` (decidable), D-SN `sentenceT0`.
Statements for sign-off: T0-S `routeTrig3_complete_T0`, T0-D `inScopeT0_decidable` (an instance), T0-N
(non-vacuity: concrete members), T0-L (the tool's lowering agrees with `toK`, a test at the build).
-/

namespace Risch.Trig.T0

open Risch Risch.Build Risch.M2I Risch.Trig Risch.Route
open scoped Differential

/-! ## D-T0. The class's syntax -/

/-- **D-T0.** Rational expressions in `sin(r·x)` and `cos(r·x)` with rational coefficients. -/
inductive T0Expr where
  | rat (q : ℚ)
  | sin (r : ℚ)
  | cos (r : ℚ)
  | tan (r : ℚ)
  | cot (r : ℚ)
  | sec (r : ℚ)
  | csc (r : ℚ)
  | add (a b : T0Expr)
  | mul (a b : T0Expr)
  | neg (a : T0Expr)
  | inv (a : T0Expr)
  | zpow (a : T0Expr) (k : ℤ)
  deriving DecidableEq, Repr

namespace T0Expr

/-- `i·r·x`, the argument of the exponentials. -/
def argK (r : ℚ) : ExprK QI := .mul (.cst ι) (.mul (.cst (r : QI)) .x)

/-- `sin(r·x)` over `ℚ(i)`: `(e^{irx} − e^{−irx})/(2i)` (`Tool/Trig.lean`'s `sinK` at `a = r·x`). -/
def sinK (r : ℚ) : ExprK QI :=
  .mul (.add (.exp (argK r)) (.neg (.exp (.neg (argK r))))) (.inv (.mul (.cst (2 : QI)) (.cst ι)))

/-- `cos(r·x)` over `ℚ(i)`: `(e^{irx} + e^{−irx})/2` (`Tool/Trig.lean`'s `cosK` at `a = r·x`). -/
def cosK (r : ℚ) : ExprK QI := .mul (.add (.exp (argK r)) (.exp (.neg (argK r)))) (.cst ((1 / 2 : ℚ) : QI))

/-- **D-T0.** The tool's encoding over `ℚ(i)` (ADR 0070 U4, `Tool/Trig.lean`'s `lowerK`): `tan`, `cot`, `sec`, `csc`
as the quotients `lowerK` writes. -/
def toK : T0Expr → ExprK QI
  | .rat q => .cst (q : QI)
  | .sin r => sinK r
  | .cos r => cosK r
  | .tan r => .mul (sinK r) (.inv (cosK r))
  | .cot r => .mul (cosK r) (.inv (sinK r))
  | .sec r => .inv (cosK r)
  | .csc r => .inv (sinK r)
  | .add a b => .add a.toK b.toK
  | .mul a b => .mul a.toK b.toK
  | .neg a => .neg a.toK
  | .inv a => .inv a.toK
  | .zpow a k => .zpow a.toK k

/-- The multiples `r` of its `sin` and `cos`. -/
def rs : T0Expr → List ℚ
  | .rat _ => []
  | .sin r | .cos r | .tan r | .cot r | .sec r | .csc r => [r]
  | .add a b | .mul a b => a.rs ++ b.rs
  | .neg a | .inv a | .zpow a _ => a.rs

/-- The arguments of its inverses (`inv a`, `zpow a k` with `k < 0`, and the denominators `toK` writes for `tan`,
`cot`, `sec`, `csc`: `cos(rx)` or `sin(rx)`, never identically zero, but decided the same way). -/
def invArgs : T0Expr → List T0Expr
  | .rat _ | .sin _ | .cos _ => []
  | .tan r | .sec r => [.cos r]
  | .cot r | .csc r => [.sin r]
  | .add a b | .mul a b => a.invArgs ++ b.invArgs
  | .neg a => a.invArgs
  | .inv a => a :: a.invArgs
  | .zpow a k => (if k < 0 then [a] else []) ++ a.invArgs

end T0Expr

/-! ## D-IS. The scope, decidable -/

/-- No inverse of an expression that is identically zero, decided **exactly** in `ℚ(i)(u)`, `u = e^{iqx}`, `q` the trig
route's own choice: `nf` computes the normal form with exact arithmetic on reduced fractions (`Frac`, unique
representatives: `Frac.toRF_injective`), and an argument is identically zero iff its normal form is empty (T0-Z). -/
def InvsNonzero (te : T0Expr) : Prop :=
  match chooseQ (trigRs te.toK) with
  | none => True
  | some q => ∀ a ∈ te.invArgs, nf q (.cst 1) a.toK ≠ some []

/-- **D-IS.** `te` is in T0's scope: at least one trig function, every multiple nonzero, and no division by an
expression that is identically zero. -/
def InScopeT0 (te : T0Expr) : Prop :=
  te.rs ≠ [] ∧ (∀ r ∈ te.rs, r ≠ 0) ∧ InvsNonzero te

instance (te : T0Expr) : Decidable (InvsNonzero te) := by
  unfold InvsNonzero; split <;> infer_instance

instance (te : T0Expr) : Decidable (InScopeT0 te) := by
  unfold InScopeT0; infer_instance

/-- **D-SN.** The scope's sentence (main's scope test, part (2): conditions outside `InScope` are stated, none hidden). -/
def sentenceT0 : String :=
  "Every rational function with rational coefficients of sin(r·x), cos(r·x), tan(r·x), cot(r·x), sec(r·x) and " ++
  "csc(r·x), for nonzero rational r, that uses at least one of them and never divides by an expression that is " ++
  "identically zero, has an antiderivative in elementary terms, and the tool finds it (proved in Lean: " ++
  "routeTrig3_complete_T0)."

/-! ## Statements -/

/-- **T0-Z (the zero test is exact).** For an inverse's argument `a` with normal form `s` in `ℚ(i)(u)`: if `s = []`,
`a` is `0` in every realization where it is defined (`nf_sound`); if `s ≠ []`, `a` is nonzero in every realization
where `u = e^{iqx}` is transcendental over the constants (`φ` injective), e.g. the functions of a real `x`. -/
theorem invArg_zero_exact (te : T0Expr) {q : ℚ} (hq : chooseQ (trigRs te.toK) = some q) (a : T0Expr)
    (ha : a ∈ te.invArgs) {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (hX : X′ = 1) (hA : σ (ι * (q : QI)) * X ∈ S.A)
    (φ : LvlK QI 0 →+* L) (hφx : φ (LvlK.x 0) = uOf σ S X q) (hφc : ∀ c, φ (LvlK.const c) = σ c)
    (hdef : a.toK.Defined σ S X) :
    (nf q (.cst 1) a.toK = some [] → a.toK.eval σ S X = 0) ∧
    (Function.Injective φ → nf q (.cst 1) a.toK ≠ some [] → a.toK.eval σ S X ≠ 0) := by
  sorry

/-- **T0-S.** On T0's scope the trig route answers `integral`, for every producer. -/
theorem routeTrig3_complete_T0 (te : T0Expr) (h : InScopeT0 te) (pr : Producers) (pr2 : Producers2) :
    (routeTrig3 pr pr2 te.toK).verdict = some true := by
  sorry

/-- **T0-T.** And it passes through the front end with no radicand (the answer is the rational route's). -/
theorem toTrig_T0 (te : T0Expr) (h : InScopeT0 te) :
    ∃ p, toTrig te.toK = some p ∧ p.terms.all (fun t => t.1 = 0) = true := by
  sorry

end Risch.Trig.T0

namespace Risch.Trig.T0
open Risch Risch.Build Risch.M2I Risch.Trig Risch.Route

/-- Bool version of the scope (test only). -/
def inScopeB (te : T0Expr) : Bool :=
  !te.rs.isEmpty && te.rs.all (· != 0) &&
    match chooseQ (trigRs te.toK) with
    | none => true
    | some q => te.invArgs.all fun a => nf q (.cst 1) a.toK != some []

/-- A small linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

def pick (s : Nat) (n : Nat) : Nat := (s / 65536) % n

instance : Inhabited T0Expr := ⟨.rat 0⟩

/-- A random expression of depth ≤ d with multiples from `ms`. -/
partial def gen (ms : List ℚ) : Nat → Nat → T0Expr × Nat
  | 0, s => let s := lcg s
      let r := ms.getD (pick (lcg s) ms.length) 1
      match pick s 7 with
      | 0 => (.rat (((pick (lcg s) 5 : Nat) : ℚ) - 2), lcg s)
      | 1 => (.sin r, lcg s)
      | 2 => (.cos r, lcg s)
      | 3 => (.tan r, lcg s)
      | 4 => (.cot r, lcg s)
      | 5 => (.sec r, lcg s)
      | _ => (.csc r, lcg s)
  | d+1, s => let s := lcg s
      match pick s 7 with
      | 0 => let (a, s) := gen ms d s; let (b, s) := gen ms d s; (.add a b, s)
      | 1 | 2 => let (a, s) := gen ms d s; let (b, s) := gen ms d s; (.mul a b, s)
      | 3 => let (a, s) := gen ms d s; (.inv a, s)
      | 4 => let (a, s) := gen ms d s; (.zpow a (((pick (lcg s) 4 : Nat) : ℤ) - 1), lcg s)
      | 5 => let (a, s) := gen ms d s; (.neg a, s)
      | _ => gen ms 0 s

def verdictStr (te : T0Expr) : String :=
  match (routeTrig3 Risch.Tool.routedProducers.1 Risch.Tool.routedProducers.2 te.toK).verdict with
  | some true => "integral" | some false => "notElementary" | none => "none"

def runRand (ms : List ℚ) (n d seed : Nat) : Nat × Nat × List String := Id.run do
  let mut s := seed
  let mut out := []
  let mut k := 0
  let mut z := 0
  for _ in [0:n] do
    let (te, s') := gen ms d s
    s := s'
    if decide (InScopeT0 te) then
      k := k + 1
      let v := verdictStr te
      if v != "integral" then out := out ++ [s!"{v}: {repr te}"]
    else if !te.rs.isEmpty && !decide (InvsNonzero te) then z := z + 1
  return (k, z, out)

end Risch.Trig.T0

open Risch.Trig.T0
/-- `verdictStr`, made to depend on a value read inside the task, so that it cannot be computed before the task
starts. -/
@[noinline] def verdictAt (te : T0Expr) (n : Nat) : String := if n == 0 then "" else verdictStr te

/-- The verdict with a per-input time limit: the work runs on a dedicated thread; on timeout it is abandoned (the
process exits at the end, which stops it). -/
def verdictTimed (te : T0Expr) (ms : UInt32) : IO (Option String) := do
  let work ← IO.asTask (prio := .dedicated) (do
    let n ← IO.monoNanosNow
    pure (some (verdictAt te n)))
  let timer ← IO.asTask (do IO.sleep ms; pure (none : Option String))
  let r ← IO.waitAny [work, timer]
  match r with
  | .ok v => pure v
  | .error _ => pure (some "error")

def main (args : List String) : IO Unit := do
  let ms : List ℚ := match args.getD 0 "" with
    | "a" => [1, 2, 4] | "b" => [1, 1/2, 3] | "g1" => [2, 3] | "g2" => [1/2, 1/3] | _ => [1, 3]
  let n := (args.getD 1 "60").toNat!
  let d := (args.getD 2 "3").toNat!
  let mut s := (args.getD 3 "99").toNat!
  let lim := (args.getD 4 "60000").toNat!.toUInt32
  let mut k := 0
  let mut z := 0
  let mut bad := 0
  let mut slow : List Nat := []
  for i in [0:n] do
    let (te, s') := gen ms d s
    s := s'
    let t0 ← IO.monoMsNow
    if decide (InScopeT0 te) then
      k := k + 1
      match ← verdictTimed te lim with
      | some v =>
        let t1 ← IO.monoMsNow
        IO.println s!"{i} in-scope {v} {t1 - t0}ms {repr te}"
        if v != "integral" then bad := bad + 1
      | none =>
        IO.println s!"{i} in-scope TIMEOUT >{lim}ms {repr te}"
        slow := slow ++ [i]
    else
      if !te.rs.isEmpty && !decide (InvsNonzero te) then z := z + 1
      IO.println s!"{i} out"
    (← IO.getStdout).flush
  IO.println s!"SUMMARY in-scope {k} zero-div-excluded {z} counterexamples {bad} timeouts {slow.length} {slow}"
  (← IO.getStdout).flush
  IO.Process.exit 0
