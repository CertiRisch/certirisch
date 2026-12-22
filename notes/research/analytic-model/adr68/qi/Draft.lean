import Risch.Analytic.Coverage3b
import Risch.Analytic.RealForm
import Risch.Analytic.TrigGerm2
import Risch.Printed.Semantics
import Risch.Roots.OfFactor
import Risch.S2b.DynK
import Risch.S2b.E2.DynOrcSound
import Risch.AlgC.F2.Deliver
import Risch.BuildK.Check
import Risch.Trig.T0

/-!
# ADR 0068 §18 (the ℚ(i) path): frozen draft v1, definitions and statements for sign-off

Design: `~/scratch/qi/design.md` (v2, the lead's decisions of 2026-12-21). The transcendental run over
`K = NF (z² + 1)`, GC's probe (ADR 0065 §28.45): `rischK₀E (RunParamsE.dyn (rootSystemNF Pi).toRootFinder)
checkTowerS`.

Definitions for sign-off:
* **QI-D0** `Pi`, `KI = NF Pi`, `ιI = NF.gen`, `PE`.
* **QI-D1** `InQI`: the input fragment of ADR 0072's `DExpr` (x, rationals, + × − ⁻¹, integer powers, exp, log, sin,
  cos, tan, cot, sec, csc; arguments in the fragment).
* **QI-D2** `sinQ`, `cosQ`, `lowerQ`: the lowering to ADR 0018's `ExprK K` (T0's `sinK`/`cosK` shapes, any argument).
* **QI-D3 (v2)** `RebaseW`, `combW`, `basW`, `monoW`, `linW`, `rebase`, `idsW`, `coordsIn`, `chkQ`, `idsZero`: the
  rebasing witness and its check (design §2(d)); each identity `a = Σ mₖ·bₖ` is checked as `0`, separately, in the
  tower built from the identities alone.
* **QI-D4** `QRefuse`, `QResult`; **QI-D5** `runQ` (a provenance body: it fixes the expression the run builds).
* **QI-D6** `cvalκ`, `cvalP`, `LprinK`, `KHypsκ`: AC-1's ℚ(i) reading (`cvalL`, `KHypsK`) with the embedding `κ` as a
  parameter (the existing texts unchanged; `cvalκ_σC` is the bridge).
* **QI-D7** `realFormK`, `RealReadOn`: A6b's real form with coefficients in `K` read by `κ` and a continuous
  argument for every log term.

Statements for sign-off: QI-KB `kbridgeκ`; QI-L1 `lowerQ_isSome`, `lowerQ_none`; QI-L `lowerQ_real`;
QI-RB `rebase_germ`; QI-NEg `runQ_notElementary_germ`; QI-NE `runQ_notElementary_on`; QI-I `runQ_integral_germ`;
QI-RE `runQ_real_on`; QI-NV `runQ_khyps_exist`, `runQ_real_nonvacuous`; QI-CJ `cvalκ_conj`, `realFormK_conj`;
QI-T `runQ_ne_unknown`, `runQ_ne_invalid`, `runQ_ne_buildFailed`; QI-R `runQ_refused`.
-/

set_option autoImplicit false

open Filter Topology
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots
open Risch.M2I Risch.Analytic Risch.Printed
open Risch.Build (ExpLog)
open scoped Differential

noncomputable section

namespace Risch.Analytic.QI

/-! ## QI-D0: the field and the run's parameters -/

/-- `z² + 1`. -/
def mi : PQ := ofList [1, 0, 1]
theorem mid : 2 ≤ mi.natDegree := by decide +kernel
/-- **QI-D0.** `ℚ(i)` as GC's number field `NF (z² + 1)`. -/
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid (zcertOf mi) (by decide +kernel)
/-- **QI-D0.** -/
abbrev KI := NF Pi
/-- **QI-D0.** The generator, `i` under the tool's embedding. -/
def ιI : KI := NF.gen
/-- **QI-D0.** The run's parameters: S2b's `dyn` with the number-field root system (GC's probe). -/
def PE : RunParamsE KI := RunParamsE.dyn (rootSystemNF Pi).toRootFinder

end Risch.Analytic.QI

end

namespace Risch.Analytic.QI

open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig

/-! ## QI-D1: the fragment -/

/-- **QI-D1.** The input fragment: `x`, rationals, `+ × − ⁻¹`, integer powers, `exp`, `log` and the six trigonometric
functions, with arguments in the fragment. No `π`, parameters, `|·|`, rational powers, `⌊·⌋`, inverse or hyperbolic
functions, or algebraic constants. -/
def InQI : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => InQI a && InQI b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => InQI a
  | _ => false

/-! ## QI-D2: the lowering -/

section Lower

variable {K : Type} [Field K]

/-- **QI-D2.** `sin a = (e^{ιa} − e^{−ιa})/(2ι)` (T0's `sinK` at any argument). -/
def sinQ (ι : K) (a : ExprK K) : ExprK K :=
  .mul (.add (.exp (.mul (.cst ι) a)) (.neg (.exp (.neg (.mul (.cst ι) a))))) (.inv (.mul (.cst 2) (.cst ι)))

/-- **QI-D2.** `cos a = (e^{ιa} + e^{−ιa})/2` (T0's `cosK` at any argument). -/
def cosQ (ι : K) (a : ExprK K) : ExprK K :=
  .mul (.add (.exp (.mul (.cst ι) a)) (.exp (.neg (.mul (.cst ι) a)))) (.cst ((1 / 2 : ℚ) : K))

/-- **QI-D2.** The lowering of the fragment; `none` outside it. `tan`, `cot`, `sec`, `csc` as T0's quotients. -/
def lowerQ (ι : K) : DExpr → Option (ExprK K)
  | .x => some .x
  | .rat q => some (.cst (q : K))
  | .add a b => do pure (.add (← lowerQ ι a) (← lowerQ ι b))
  | .mul a b => do pure (.mul (← lowerQ ι a) (← lowerQ ι b))
  | .neg a => do pure (.neg (← lowerQ ι a))
  | .inv a => do pure (.inv (← lowerQ ι a))
  | .zpow a k => do pure (.zpow (← lowerQ ι a) k)
  | .exp a => do pure (.exp (← lowerQ ι a))
  | .log a => do pure (.log (← lowerQ ι a))
  | .sin a => do pure (sinQ ι (← lowerQ ι a))
  | .cos a => do pure (cosQ ι (← lowerQ ι a))
  | .tan a => do let b ← lowerQ ι a; pure (.mul (sinQ ι b) (.inv (cosQ ι b)))
  | .cot a => do let b ← lowerQ ι a; pure (.mul (cosQ ι b) (.inv (sinQ ι b)))
  | .sec a => do pure (.inv (cosQ ι (← lowerQ ι a)))
  | .csc a => do pure (.inv (sinQ ι (← lowerQ ι a)))
  | _ => none

end Lower

/-! ## QI-D3: rebasing (design §2(d)) -/

section Rebase

variable {K : Type} [Field K] [DecidableEq K]

/-- **QI-D3. A rebasing witness** (a producer's choice, rule 9c): the `exp` arguments `aⱼ` it rewrites with their
integer coordinates `mⱼ` over a new basis (`coords`), and the basis itself as **integer combinations of the listed
arguments** (`basis`: `bₖ = Σⱼ nₖⱼ·aⱼ`), so every new exponent is defined wherever the input is. -/
structure RebaseW (K : Type) where
  coords : List (ExprK K × List ℤ)
  basis : List (List ℤ)

/-- **QI-D3.** `Σⱼ nⱼ·aⱼ` over the listed arguments. -/
def combW (w : RebaseW K) (n : List ℤ) : ExprK K :=
  ((w.coords.map (·.1)).zip n).foldr (fun an acc => .add (.mul (.cst (an.2 : K)) an.1) acc) (.cst 0)

/-- **QI-D3.** The basis exponents `bₖ`. -/
def basW (w : RebaseW K) : List (ExprK K) := w.basis.map (combW w)

/-- **QI-D3.** `∏ₖ exp(bₖ)^{mₖ}`. -/
def monoW (w : RebaseW K) (m : List ℤ) : ExprK K :=
  ((basW w).zip m).foldr (fun bk acc => .mul (.zpow (.exp bk.1) bk.2) acc) (.cst 1)

/-- **QI-D3.** `Σₖ mₖ·bₖ`. -/
def linW (w : RebaseW K) (m : List ℤ) : ExprK K :=
  ((basW w).zip m).foldr (fun bk acc => .add (.mul (.cst (bk.2 : K)) bk.1) acc) (.cst 0)

/-- **QI-D3.** Replace every `exp a` with `a` listed in `coords` by its monomial (top-down; other nodes recurse). -/
def rebase (w : RebaseW K) : ExprK K → ExprK K
  | .x => .x
  | .cst c => .cst c
  | .add a b => .add (rebase w a) (rebase w b)
  | .mul a b => .mul (rebase w a) (rebase w b)
  | .neg a => .neg (rebase w a)
  | .inv a => .inv (rebase w a)
  | .zpow a k => .zpow (rebase w a) k
  | .exp a => match w.coords.lookup a with
    | some m => monoW w m
    | none => .exp (rebase w a)
  | .log a => .log (rebase w a)

/-- **QI-D3.** The identities to check: `a − Σₖ mₖ·bₖ` for every listed `a`. -/
def idsW (w : RebaseW K) : List (ExprK K) :=
  w.coords.map fun am => .add am.1 (.neg (linW w am.2))

/-- **QI-D3 (v2).** Every listed argument `a` is the argument of an `exp` node of `k` (so it, and every identity, is
built from subterms of `k`). -/
def coordsIn (w : RebaseW K) (k : ExprK K) : Bool :=
  w.coords.all fun am => decide (ExprK.exp am.1 ∈ k.subterms)

/-- **QI-D3 (v2).** The expression the identities are checked in: the identities alone (not `k`, which the builder
refuses when rebasing is needed). -/
def chkQ (w : RebaseW K) : ExprK K := (idsW w).foldr .add (.cst 0)

variable [CharZero K]

/-- **QI-D3 (v2). The check:** in the tower built from `c` (the run passes `chkQ w`), **each** identity's value is
`0`, separately (two nonzero ones cannot cancel). -/
def idsZero (w : RebaseW K) (c : ExprK K) (o : RepOutK K) : Bool :=
  (idsW w).all fun d => (o.vals.lookup (c.subterms.idxOf d)) == some 0

end Rebase

/-! ## QI-D4, QI-D5: the result and the run -/

section Run

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- **QI-D4.** Why the route refuses. -/
inductive QRefuse (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  | notInFragment
  | report (r : ReportK K)
  | buildFailed

/-- **QI-D4.** The route's answer: the built expression `k'`, its checked representation, and the run's result on
the tower (`integral`, `notElementary`; `unknown` and `invalidTower` never occur: QI-T); or a refusal. -/
inductive QResult (K : Type) [Field K] [DecidableEq K] [CharZero K] [ConstCoords K] where
  | ran (k' : ExprK K) (rc : RepCertK) (o : RepOutK K) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top)
  | refused (why : QRefuse K)

/-- Build `k'` and run. -/
def runOn (P : RunParamsE K) (k' : ExprK K) : QResult K :=
  match buildK k' with
  | .report rw => .refused (.report rw.rep)
  | .failed _ => .refused .buildFailed
  | .rep rc =>
    match h : repOfK k' rc with
    | .error _ => .refused .buildFailed
    | .ok o => .ran k' rc o h (rischK₀E P checkTowerS o.T o.top)

/-- **QI-D5 (v2; a provenance body).** Lower `e` to `k`; with the producer's witness `w = pr k`: if it lists
arguments, all of them `exp` arguments of `k` (`coordsIn`), and every identity is `0` in the tower built from
`chkQ w`, run on `rebase w k`; otherwise run on `k`. If the listed arguments themselves need rebasing (nested
exponentials), `chkQ w` is refused by the builder and the run uses `k` (a typed refusal). The expression the run
builds, so every cited position, is a function of `e` and of the checked witness (rule 9c). -/
def runQ (P : RunParamsE K) (ι : K) (pr : ExprK K → RebaseW K) (e : DExpr) : QResult K :=
  if InQI e then
    match lowerQ ι e with
    | none => .refused .notInFragment
    | some k =>
      let w := pr k
      if w.coords.isEmpty || !coordsIn w k then runOn P k
      else
        let c := chkQ w
        match buildK c with
        | .rep rc =>
          match repOfK c rc with
          | .ok o => if idsZero w c o then runOn P (rebase w k) else runOn P k
          | .error _ => runOn P k
        | _ => runOn P k
  else .refused .notInFragment

end Run

/-! ## QI-D6: the reading with the embedding as a parameter -/

noncomputable section Reading

variable {K : Type} [Field K] [DecidableEq K]

/-- **QI-D6.** AC-1's `cvalL` with the constants read by `κ` (any embedding). -/
def cvalκ (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) : ExprK K → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => κ c
  | .add a b => fun z => cvalκ κ L a z + cvalκ κ L b z
  | .mul a b => fun z => cvalκ κ L a z * cvalκ κ L b z
  | .neg a => fun z => -cvalκ κ L a z
  | .inv a => fun z => (cvalκ κ L a z)⁻¹
  | .zpow a k => fun z => cvalκ κ L a z ^ k
  | .exp a => fun z => Complex.exp (cvalκ κ L a z)
  | .log a => L a

/-- **QI-D6.** The principal reading. -/
def cvalP (κ : K →+* ℂ) : ExprK K → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => κ c
  | .add a b => fun z => cvalP κ a z + cvalP κ b z
  | .mul a b => fun z => cvalP κ a z * cvalP κ b z
  | .neg a => fun z => -cvalP κ a z
  | .inv a => fun z => (cvalP κ a z)⁻¹
  | .zpow a k => fun z => cvalP κ a z ^ k
  | .exp a => fun z => Complex.exp (cvalP κ a z)
  | .log a => fun z => Complex.log (cvalP κ a z)

/-- **QI-D6.** The principal branches. -/
def LprinK (κ : K →+* ℂ) : ExprK K → ℂ → ℂ := fun a z => Complex.log (cvalP κ a z)

/-- **QI-D6.** AC-1's `KHypsK` with `cvalκ κ`. -/
structure KHypsκ (κ : K →+* ℂ) (e : ExprK K) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) : Prop where
  hL : ∀ a, ExprK.log a ∈ e.subterms →
    AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalκ κ L a z
  hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalκ κ L a z₀ ≠ 0
  hexp : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalκ κ L a) z₀,
    mk z₀ (cvalκ κ L a) h.meromorphicAt ∈ D.A
  hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
    mk z₀ (L a) h.meromorphicAt ∈ D.A

/-- The bridge to AC-1's texts: at `κ = σC` the reading is `cvalL`. -/
theorem cvalκ_σC (L : ExprK QI → ℂ → ℂ) : cvalκ σC L = cvalL L := by
  funext e; induction e <;> simp_all [cvalκ, cvalL]

/-- **QI-KB.** AC-1's `kbridge` (A4-K) with the embedding as a parameter: any `κ`, any `e`, any `z₀`, any branches. -/
theorem kbridgeκ (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK K)
    (hk : KHypsκ κ e z₀ L D) :
    e.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalκ κ L e) z₀,
      e.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) = mk z₀ (cvalκ κ L e) hF.meromorphicAt := by
  sorry

end Reading

/-! ## QI-D7: the real form -/

noncomputable section RealForm

open Risch.Analytic.AC3 Risch.Analytic.A6b

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {n : ℕ} {T : TowerK K n} {f : LvlK K n}

/-- **QI-D7.** A6b's real form with log coefficients in `K` read by `κ`, and a continuous argument `θU` for every
log argument (design v2 §3: the principal `Arg` is never used):
`Re V + Σᵢ (Re κ(cᵢ)·log‖Uᵢ‖ − Im κ(cᵢ)·θUᵢ) + Σ_rs Σ_α (Re α·log‖S_α‖ − Im α·θS_α)`. -/
def realFormK (κ : K →+* ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ)
    (θU : LvlK K n → ℝ → ℝ) (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (V t).re + (c.logs.map fun cu => (κ cu.1).re * Real.log ‖U cu.2 t‖ - (κ cu.1).im * θU cu.2 t).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ rs, (α.re * Real.log ‖S rs α t‖ - α.im * θS rs α t)).sum

/-- **QI-D7. The real reading's hypotheses on `J`**: a family of realizations of the tower in the germ fields along
`J` (constants read by `κ`) whose top is represented by the real integrand `F`; representatives of `v`, of every log
argument and of every root-sum term, nonzero on `J`; a **continuous** argument of every log argument and of every
root-sum term at a non-real root. -/
def RealReadOn (κ : K →+* ℂ) (top : LvlK K n) (c : TowerIntegralCertK T top) (J : Set ℝ) (F : ℝ → ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K n →+* M (s : ℂ))) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ) (θU : LvlK K n → ℝ → ℝ)
    (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ) : Prop :=
  (∀ s (hs : s ∈ J), (∀ a, φ s hs (T.D a) = (φ s hs a)′) ∧
    ∀ c₀, φ s hs (LvlK.cst n c₀) = algebraMap ℂ (M (s : ℂ)) (κ c₀)) ∧
  RealRep J (fun s hs => φ s hs top) (fun t => (F t : ℂ)) ∧
  RealRep J (fun s hs => φ s hs c.v) V ∧
  (∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2) ∧ (∀ s ∈ J, U cu.2 s ≠ 0) ∧
    ContArg J (U cu.2) (θU cu.2)) ∧
  (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ rs,
    RealRep J (fun s hs => rootArgK (s : ℂ) (φ s hs) rs α) (S rs α) ∧ (∀ s ∈ J, S rs α s ≠ 0) ∧
    (α.im ≠ 0 → ContArg J (S rs α) (θS rs α)))

end RealForm

/-! ## Statements -/

section Statements

open Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **QI-L1.** The fragment lowers. -/
theorem lowerQ_isSome (ι : K) (e : DExpr) (h : InQI e = true) : (lowerQ ι e).isSome = true := by
  sorry

/-- **QI-L1.** Outside the fragment, nothing is lowered. -/
theorem lowerQ_none (ι : K) (e : DExpr) (h : InQI e = false) : lowerQ ι e = none := by
  sorry

/-- **QI-L (the transfer).** For **either** embedding (`κ ι² = −1`), at a real point where the input is defined
(ADR 0072's `DefinedAt`), the principal reading of the lowered expression is analytic, and on a real neighbourhood
it is the real integrand. -/
theorem lowerQ_real (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (e : DExpr) (k : ExprK K)
    (hk : lowerQ ι e = some k) (s : ℝ) (hs : e.DefinedAt (fun _ => 0) s) :
    AnalyticAt ℂ (cvalP κ k) s ∧ ∀ᶠ t : ℝ in 𝓝 s, cvalP κ k t = (e.val (fun _ => 0) t : ℂ) := by
  sorry

/-- **QI-CJ.** The reading through the conjugate embedding, with conjugated branches, is the conjugate reading
(any `e`, any branches). Shared: GC reuses it. Specific to conjugate embeddings (design v2: for `ℚ(√2)` the other
embedding changes the integrand). -/
theorem cvalκ_conj (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (e : ExprK K) (z : ℂ) :
    cvalκ ((starRingEnd ℂ).comp κ) (fun a z => (starRingEnd ℂ) (L a ((starRingEnd ℂ) z))) e z =
      (starRingEnd ℂ) (cvalκ κ L e ((starRingEnd ℂ) z)) := by
  sorry

/-- **QI-CJ (the real form).** Conjugating the embedding, the representatives and the arguments leaves the real form
unchanged: the real reading does not depend on the choice of `i ↦ ±I`. -/
theorem realFormK_conj {n : ℕ} {T : TowerK K n} {f : LvlK K n} (κ : K →+* ℂ) (c : TowerIntegralCertK T f)
    (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ) (θU : LvlK K n → ℝ → ℝ) (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ)
    (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ) (t : ℝ) :
    realFormK ((starRingEnd ℂ).comp κ) c (fun t => (starRingEnd ℂ) (V t))
        (fun u t => (starRingEnd ℂ) (U u t)) (fun u t => -θU u t)
        (fun rs α t => (starRingEnd ℂ) (S rs ((starRingEnd ℂ) α) t)) (fun rs α t => -θS rs ((starRingEnd ℂ) α) t) t =
      realFormK κ c V U θU S θS t := by
  sorry

variable [ConstCoords K]

/-- **QI-RB (v2).** A passing rebasing witness does not change the reading: if every listed argument is an `exp`
argument of `k` and every identity is `0` in the tower built from `chkQ w`, then under `KHypsκ` for `k` some branches
meet `KHypsκ` for `rebase w k`, with the same germ (any witness: rule 9c). -/
theorem rebase_germ (w : RebaseW K) (k : ExprK K) (hco : coordsIn w k = true) (rc : RepCertK) (o : RepOutK K)
    (h : repOfK (chkQ w) rc = .ok o) (hz : idsZero w (chkQ w) o = true)
    (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsκ κ k z₀ L D) :
    ∃ (L' : ExprK K → ℂ → ℂ), KHypsκ κ (rebase w k) z₀ L' D ∧ ∀ᶠ z in 𝓝 z₀,
      cvalκ κ L' (rebase w k) z = cvalκ κ L k z := by
  sorry

end Statements

/-! ## Statements on the route at `ℚ(i)` -/

section Route

open Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b

/-- **QI-NEg.** A `notElementary` answer: at any `z₀`, for either embedding and any branches and domain meeting
`KHypsκ` for the lowered input, no elementary germ has the input's germ as derivative. -/
theorem runQ_notElementary_germ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary)
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (z₀ : ℂ) (L : ExprK KI → ℂ → ℂ) (D : ExpDomain z₀)
    (hkh : KHypsκ κ k z₀ L D) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧
      g′ = k.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) := by
  sorry

/-- **QI-NE (the headline for `notElementary`).** On any real set `J` containing a point `s` where the input is
defined, no function elementary on `J` has the integrand as derivative on `J` (`f` any analytic function agreeing with
the real integrand near `s`). No embedding appears. -/
theorem runQ_notElementary_on (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by
  sorry

/-- **QI-I.** An `integral` answer: for either embedding `κ` (a parameter; the tool uses `ιI ↦ I`) and any branches
and domain meeting `KHypsκ` for the lowered input, the certificate's antiderivative germ (constants read by `κ`)
differentiates to the input's germ, for every choice of the certificate's branches (AC-3b's `CertGerm`). -/
theorem runQ_integral_germ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true)
    (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (z₀ : ℂ) (L : ExprK KI → ℂ → ℂ) (D : ExpDomain z₀)
    (hkh : KHypsκ κ k z₀ L D) :
    ∃ hF : AnalyticAt ℂ (cvalκ κ L k) z₀, CertGerm z₀ κ o.T o.top c (mk z₀ (cvalκ κ L k) hF.meromorphicAt) := by
  sorry

/-- **QI-RE (the real reading).** An `integral` answer: on any open `J` where the input is defined, with any family
of realizations and representatives meeting `RealReadOn` (continuous arguments for every log term: never the
principal `Arg`), the real form is an antiderivative of the real integrand at every point of `J`. -/
theorem runQ_real_on (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true)
    (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (J : Set ℝ) (hJ : IsOpen J)
    (hdef : ∀ s ∈ J, e.DefinedAt (fun _ => 0) s)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK KI o.n →+* M (s : ℂ))) (V : ℝ → ℂ) (U : LvlK KI o.n → ℝ → ℂ)
    (θU : LvlK KI o.n → ℝ → ℝ) (S : RootSumC KI (LvlK KI o.n) → ℂ → ℝ → ℂ)
    (θS : RootSumC KI (LvlK KI o.n) → ℂ → ℝ → ℝ)
    (hR : RealReadOn κ o.top c J (fun t => e.val (fun _ => 0) t) φ V U θU S θS) :
    ∀ t ∈ J, HasDerivAt (realFormK κ c V U θU S θS) (e.val (fun _ => 0) t) t := by
  sorry

/-- **QI-NV (the integrand's layer).** For an answer that ran, at every real point where the input is defined, the
principal branches and some domain meet `KHypsκ` for the lowered input, for either embedding. -/
theorem runQ_khyps_exist (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top)
    (hr : runQ PE ιI pr e = .ran k' rc o h r)
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (s : ℝ) (hs : e.DefinedAt (fun _ => 0) s) :
    ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D := by
  sorry

/-- **QI-NV (the real reading).** For an `integral` answer with a real point `r` where the input is defined, every
right neighbourhood of `r` contains an open interval on which `RealReadOn` is met (A6b-NV's shape). -/
theorem runQ_real_nonvacuous (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true)
    (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (r : ℝ) (hdef : e.DefinedAt (fun _ => 0) r) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧ ∃ φ V U θU S θS,
      RealReadOn κ o.top c (Set.Ioo a b) (fun t => e.val (fun _ => 0) t) φ V U θU S θS := by
  sorry

/-- **QI-T.** The route never answers `unknown` (GC's `dyn_total_NF` with `rischK₀E_total`). -/
theorem runQ_ne_unknown (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) :
    runQ PE ιI pr e ≠ .ran k' rc o h .unknown := by
  sorry

/-- **QI-T.** The route never answers `invalidTower` (the built tower is regular: `repOfK_sound`). -/
theorem runQ_ne_invalid (pr : ExprK KI → RebaseW KI) (e : DExpr)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (w : TowerRelationK o.T) :
    runQ PE ιI pr e ≠ .ran k' rc o h (.invalidTower w) := by
  sorry

/-- **QI-T.** The builder never fails (ADR 0008 S5's `integrateExpr_ne_failed`, ported to `buildK` over `KI`). -/
theorem runQ_ne_buildFailed (pr : ExprK KI → RebaseW KI) (e : DExpr) :
    runQ PE ιI pr e ≠ .refused .buildFailed := by
  sorry

/-- **QI-R.** Every refusal is typed: outside the fragment exactly when `InQI` fails; otherwise the builder's own
report on the expression the run built (`k` lowered from `e`, or `rebase (pr k) k`: a function of `e` and of the
checked witness, rule 9c), checked by ADR 0018's `checkReportK` (its meaning is `ReportOutK.Holds`). -/
theorem runQ_refused (pr : ExprK KI → RebaseW KI) (e : DExpr) (why : QRefuse KI)
    (hr : runQ PE ιI pr e = .refused why) :
    (why = .notInFragment ∧ InQI e = false) ∨
      ∃ k : ExprK KI, lowerQ ιI e = some k ∧ ∃ k' : ExprK KI, (k' = k ∨ k' = rebase (pr k) k) ∧
        ∃ (w : ReportCertK KI) (out : ReportOutK KI), buildK k' = .report w ∧ why = .report w.rep ∧
          checkReportK k' w = .ok out := by
  sorry

end Route

end Risch.Analytic.QI
