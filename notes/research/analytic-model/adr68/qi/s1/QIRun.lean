import Risch.Analytic.QI.Lower
-- scratch (S1, measure only): the frozen draft v2's QI-D3–D5 verbatim (Q2 is not built yet), to run `runQ`.
set_option autoImplicit false
open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig
namespace Risch.Analytic.QI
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

end Risch.Analytic.QI
