import Risch.Tor.Run
import Risch.ChangeGen
import Risch.Route.Norm
import Risch.G0.Exists
import Risch.G0.Param
import Risch.HypK.Exists

/-!
# ADR 0020 milestone 2 (route S), T8–T12: the halving `u = x²`, `w = x·y`

Signed off as draft v2b (lead, 2026-11-21; `notes/decisions/0020-torsion-genus1-reduction.md`,
Appendix C). The definitions below are Appendix C's text verbatim. The class: `y² = P`,
`P(x) = Q(x²)`, integrand `B·y` with `B(x) = B̃(x²)` and `A = 0`. The run computes the cubic
problem `halve inp` (rule 9c) and runs milestone 1's `checkTor` on it.
-/

universe u

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

local notation "X" => Lvl.x 0

/-! ## T8: halving an even rational function (computed by the run) -/

/-- **T8.** `Σ cᵢ xⁱ` from a coefficient function, up to degree `n`. -/
def polyOf (c : ℕ → ℚ) (n : ℕ) : Lvl 0 :=
  ((List.range (n + 1)).map fun i => (c i : Lvl 0) * X ^ i).sum

/-- **T8.** `g̃` with `g(x) = g̃(x²)` when `g` is even: the even-index coefficients of the
numerator and of the denominator, halved in degree. (Odd-index coefficients are dropped; the
check `subst (x²) g̃ = g` in `checkHalve` decides evenness.) -/
def halfRat (g : Lvl 0) : Lvl 0 :=
  polyOf (fun i => pcoeff g (2 * i)) (pdeg g / 2) / polyOf (fun i => dcoeff g (2 * i)) (ddeg g / 2)

/-- **T8.** The source expression `g·y` of a level-0 element `g`: `g`'s reduced numerator over its
denominator, as ADR 0024's `Risch.Route.lvlXY` (v2, review I-2: shared, not a parallel
`xyPoly`). -/
def xyTimesY (g : Lvl 0) : XYExpr :=
  .mul (Risch.Route.lvlXY g) .y

/-! ## T9: the cubic problem `halve inp` (computed) -/

/-- **T9.** The cubic `u·Q(u)` and its integrand `B̃(u)/(2u) · w`. -/
def halve (inp : HypInput) : HypInput :=
  let B' := halfRat inp.B / (2 * X)
  ⟨X * halfRat inp.P, xyTimesY B', 0, B'⟩

/-! ## T10: the checks and the certificate -/

/-- **T10.** The quartic is halved exactly: the source is the stored `A + B·y` with `A = 0`,
`P = Q(x²)` and `B = B̃(x²)` (decided through G0's computable `subst`). (v2b, re-review L-1: v2's
conjunct `checkSrcH (halve inp)` is dropped; it is identically true, `rev_checkSrcH_halve`, through
`toH_lvlXY`, and `checkTor (halve inp)` runs it anyway.) -/
def checkHalve (inp : HypInput) : Bool :=
  checkSrcH inp && decide (inp.A = 0) &&
  decide (subst (X ^ 2) (halfRat inp.P) = inp.P) &&
  decide (subst (X ^ 2) (halfRat inp.B) = inp.B)

/-- **T10.** The witness: the quartic's curve part (stage 2a's Bézout pair for `P`; for
non-vacuity and consistency only), and milestone 1's certificate **for the computed cubic**
`halve inp` (rule 9c: the sub-problem is computed by the run, never supplied). -/
structure TorHCert where
  curve : HypCert
  tor : TorCert

/-- **T10.** The check: the quartic's curve, the halving, and milestone 1's `checkTor` (T4,
signed off, unchanged) on `halve inp`. -/
def checkHalf (inp : HypInput) (c : TorHCert) : Bool :=
  checkCurve inp c.curve && checkHalve inp && checkTor (halve inp) c.tor

/-! ## T11: the answer and the run -/

/-- **T11.** Why the halved step refused (it claims nothing). -/
inductive TorHRefuse where
  | noCertificate
  | checkFails
  deriving DecidableEq, Repr

/-- **T11.** The answer: milestone 1's when it gives one; else `notElementaryTorH` from a checked
halved certificate; else a refusal. -/
inductive TorHResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : TorResult K inp)
  | notElementaryTorH (c : TorHCert) (h : checkHalf inp c = true)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse) (whyK : HypKRefuse) (whyT : TorRefuse)
      (whyH : TorHRefuse)

/-- **T11.** The run: milestone 1's `rischTor` first (unchanged), then the halved certificate on
its refusals. -/
def rischTorH {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodH : HypInput → Option TorHCert) (inp : HypInput) : TorHResult K inp :=
  match rischTor prodA prodL prodK prodT inp with
  | .refused why whyLog whyK whyT =>
    match prodH inp with
    | none => .refused why whyLog whyK whyT .noCertificate
    | some c =>
      if h : checkHalf inp c = true then .notElementaryTorH c h
      else .refused why whyLog whyK whyT .checkFails
  | r => .base r

/-! ## T12: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **T12.** What an answer means: milestone 1's for its answers; for `notElementaryTorH`, T7's
`notElementaryTor` meaning (no generator, no elementary integral with any constants). -/
def TorHResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : TorHResult K inp → Prop
  | .base r => r.Holds R
  | .notElementaryTorH .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## Helpers for the statements (definitions of the realization on the subfield) -/

/-- `x²` has positive degree (v2, review I-1: from `degX`'s definition through `degX_eq`, so no
kernel normalization of `X ^ 2`). -/
theorem one_le_degX_sq : 1 ≤ degX (X ^ 2) := by
  rw [degX_eq, map_pow, toR0_x, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap]
  simp

/-- `x ↦ x²` on level 0 (G0's `substHom`). -/
noncomputable def sqHom : Lvl 0 →+* Lvl 0 := substHom (X ^ 2) one_le_degX_sq

/-- The scale `s = (2x)⁻¹`, so that `x̃ = x²` has derivative `1` in `Scaled L s`. -/
noncomputable def sH {inp : HypInput} (R : HypRealization inp C L) : L :=
  (2 * R.ev X)⁻¹

/-- `B = C⟮x², x·y⟯ ⊆ Scaled L s`. -/
noncomputable def Bh {inp : HypInput} (R : HypRealization inp C L) :
    IntermediateField C (Scaled L (sH R)) :=
  IntermediateField.adjoin C
    (Set.range (fun g => Scaled.of (R.ev (sqHom g))) ∪ {Scaled.of (R.ev X * R.y)})


end Risch.Tor
