import Risch.Hyp.LogCert
import Risch.G0.Param

/-!
# ADR 0016 (signed off 2026-11-10): several square roots, definitions D1–D9

Verbatim from ADR 0016's Appendix A (draft v2). An integrand in `x` and `k` square roots
`yᵢ = √Pᵢ` (`Pᵢ ∈ ℚ[x]`, squarefree, pairwise coprime, non-constant: independent) is written by the
run as `Σ_S c_S·y_S` (`y_S = ∏_{i∈S} yᵢ`, `c_S ∈ ℚ(x)`, `S` a bitmask) and checked against the
source (`checkSrcQ`). Each component `c_S·y_S` is a single-radical problem `y_S² = R_S`.
`integral` (stage 1): every component certified, the meaning the sum of the certified derivatives
(F3's form). `notElementary` (stage 2): one component refuted by stage 2a's checks. New files only;
no change to `Risch/Hyp/`.
-/

universe u

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

/-! ## D1: the source -/

/-- **D1.** A source expression in `x` and the square roots `y i` (0-based), with rational
constants. -/
inductive XYkExpr where
  | x
  | y (i : ℕ)
  | rat (q : ℚ)
  | add (a b : XYkExpr)
  | neg (a : XYkExpr)
  | mul (a b : XYkExpr)
  | inv (a : XYkExpr)
  | pow (a : XYkExpr) (k : ℕ)
  deriving Repr, Inhabited

/-- **D1.** Its value, given `x` and the roots. -/
def XYkExpr.eval {L : Type u} [Field L] (x : L) (y : ℕ → L) : XYkExpr → L
  | .x => x
  | .y i => y i
  | .rat q => (q : L)
  | .add a b => a.eval x y + b.eval x y
  | .neg a => -a.eval x y
  | .mul a b => a.eval x y * b.eval x y
  | .inv a => (a.eval x y)⁻¹
  | .pow a k => a.eval x y ^ k

/-! ## D2: the input -/

/-- **D2.** The problem: the radicands `P` (`yᵢ² = Pᵢ`), the user's source, and the stored
components `comps` (index `n` = the bitmask of `S`; length `2ᵏ`). All problem data, written by an
untrusted front end; `checkSrcQ` ties `comps` to the source. -/
structure SqInput where
  P : List (Lvl 0)
  src : XYkExpr
  comps : List (Lvl 0)

/-! ## D3: the multiquadratic algebra (bitmask indices) and the source check -/

/-- `R_S = ∏_{i ∈ S} Pᵢ` for the bitmask `n`. -/
def radProd (P : List (Lvl 0)) (n : ℕ) : Lvl 0 :=
  ((List.range P.length).map fun i => if n.testBit i then P.getD i 1 else 1).prod

/-- The `n`-th component (`0` beyond the list). -/
def mqGet (u : List (Lvl 0)) (n : ℕ) : Lvl 0 := u.getD n 0

/-- **D3.** The product in `ℚ(x)[y₁ … y_k]/(yᵢ² − Pᵢ)`: `y_S·y_T = R_{S∩T}·y_{S△T}`. -/
def mqMul (P u v : List (Lvl 0)) : List (Lvl 0) :=
  (List.range (2 ^ P.length)).map fun n =>
    ((List.range (2 ^ P.length)).map fun a =>
      mqGet u a * mqGet v (a ^^^ n) * radProd P (a &&& (a ^^^ n))).sum

/-- A constant `c` (index 0). -/
def mqConst (P : List (Lvl 0)) (c : Lvl 0) : List (Lvl 0) :=
  (List.range (2 ^ P.length)).map fun n => if n = 0 then c else 0

/-- `yᵢ`. -/
def mqY (P : List (Lvl 0)) (i : ℕ) : List (Lvl 0) :=
  (List.range (2 ^ P.length)).map fun n => if n = 2 ^ i then 1 else 0

/-- The number of set bits. -/
def popc (n : ℕ) : ℕ := (List.range (n.log2 + 1)).countP (n.testBit ·)

/-- The conjugate by `yᵢ ↦ −yᵢ` for `i ∈ J`. -/
def mqConj (J : ℕ) (u : List (Lvl 0)) : List (Lvl 0) :=
  u.mapIdx fun a c => if popc (a &&& J) % 2 = 1 then -c else c

/-- **D3.** The inverse, through the conjugates and the norm, **checked**: `none` unless
`u · v = 1` holds (so no Galois theory is needed for soundness). -/
def mqInv? (P u : List (Lvl 0)) : Option (List (Lvl 0)) :=
  let prod := (List.range (2 ^ P.length - 1)).foldl (fun acc j => mqMul P acc (mqConj (j + 1) u))
    (mqConst P 1)
  let nrm := mqGet (mqMul P u prod) 0
  if nrm = 0 then none else
    let v := prod.map (· / nrm)
    if mqMul P u v = mqConst P 1 then some v else none

/-- **D3.** A source expression in the basis `{y_S}`; `none` on an out-of-range root or an
inverse that fails its check. -/
def toMQ (P : List (Lvl 0)) : XYkExpr → Option (List (Lvl 0))
  | .x => some (mqConst P (Lvl.x 0))
  | .y i => if i < P.length then some (mqY P i) else none
  | .rat q => some (mqConst P (q : Lvl 0))
  | .add a b => do
      let u ← toMQ P a; let v ← toMQ P b
      pure ((List.range (2 ^ P.length)).map fun n => mqGet u n + mqGet v n)
  | .neg a => do let u ← toMQ P a; pure (u.map (- ·))
  | .mul a b => do pure (mqMul P (← toMQ P a) (← toMQ P b))
  | .inv a => do mqInv? P (← toMQ P a)
  | .pow a k => do
      let u ← toMQ P a
      pure ((List.range k).foldl (fun acc _ => mqMul P acc u) (mqConst P 1))

/-- **D3.** The source check: the stored components are the source, in the basis `{y_S}`. -/
def checkSrcQ (inp : SqInput) : Bool :=
  inp.comps.length == 2 ^ inp.P.length &&
  match toMQ inp.P inp.src with
  | some u => decide (u = inp.comps)
  | none => false

/-! ## D4: independence -/

/-- **D4.** The independence witness: Bézout pairs for `gcd(Pᵢ, Pᵢ′) = 1` (squarefree) and for
`gcd(Pᵢ, Pⱼ) = 1`, `i < j` (pairwise coprime), in the order of `pairs`. -/
structure IndepCert where
  sq : List (Lvl 0 × Lvl 0)
  cop : List (Lvl 0 × Lvl 0)

/-- The pairs `i < j`. -/
def pairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i => ((List.range k).filter (i < ·)).map fun j => (i, j)

/-- **D4.** Squarefree, non-constant, pairwise coprime polynomial radicands (`k ≥ 1`). Then every
`R_S`, `S ≠ ∅`, is a squarefree non-constant polynomial, so no subset product is a constant times
a square (Q1). -/
def checkIndep (P : List (Lvl 0)) (c : IndepCert) : Bool :=
  decide (1 ≤ P.length) && c.sq.length == P.length && c.cop.length == (pairs P.length).length &&
  (P.zip c.sq).all (fun q => isPoly q.1 && decide (1 ≤ pdeg q.1) && isPoly q.2.1 && isPoly q.2.2 &&
    decide (q.2.1 * q.1 + q.2.2 * D0 q.1 = 1)) &&
  ((pairs P.length).zip c.cop).all (fun q => isPoly q.2.1 && isPoly q.2.2 &&
    decide (q.2.1 * P.getD q.1.1 1 + q.2.2 * P.getD q.1.2 1 = 1))

/-! ## D5: component certificates -/

/-- **D5.** A component's certificate (witnesses only; each check computes the component from
the stored `comps` and `P`). -/
inductive CompCert where
  /-- `c_S = 0`. -/
  | zero
  /-- `S = ∅`: v1's rational certificate for `c_∅`. -/
  | rat (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0))
  /-- A log form on `y_S² = R_S` (ADR 0013's, any degree): `c_S = w′ + w·R′/(2R) + Σ c·logOdd`. -/
  | log (w : Lvl 0) (logs : List LogTerm)
  /-- Genus 0 (`deg R_S ≤ 2`): ADR 0009's parametrization `x = X(t)`, `y_S = Y(t)`, coordinate
  `t = Σ coord[i]·y_Sⁱ`, and v1's certificate for `g = c_S(X)·Y·X′` in `t`. -/
  | g0 (X Y : Lvl 0) (coord : List (Lvl 0)) (v : Lvl 0) (logs : List (ℚ × Lvl 0))
      (roots : List (RootSumX 0))

/-- The component problem `y_S² = R_S` with integrand `c_S·y_S`, as an ADR 0011 input (its
source is not read by the checks used here). -/
def compHyp (inp : SqInput) (n : ℕ) : HypInput :=
  ⟨radProd inp.P n, .rat 0, 0, mqGet inp.comps n⟩

/-- The genus-0 component problem, as an ADR 0009 input at height 0 (only `n`, `a`, `coord` are
read by `checkParam`). -/
def compG0 (inp : SqInput) (n : ℕ) (coord : List (Lvl 0)) : G0Input :=
  ⟨2, radProd inp.P n, coord, ⟨[], .rat 0⟩, 0, Tower.base, 0⟩

/-- **D5.** The check of one component's certificate. -/
def checkComp (inp : SqInput) (n : ℕ) : CompCert → Bool
  | .zero => decide (mqGet inp.comps n = 0)
  | .rat v logs roots => n == 0 && checkTowerIntegral Tower.base (mqGet inp.comps 0) ⟨v, logs, roots⟩
  | .log w logs => n != 0 && checkLog (compHyp inp n) ⟨0, 0, w, logs⟩
  | .g0 X Y coord v logs roots => n != 0 && decide (pdeg (radProd inp.P n) ≤ 2) &&
      checkParam (compG0 inp n coord) ⟨X, Y⟩ &&
      checkTowerIntegral Tower.base (subst X (mqGet inp.comps n) * Y * D0 X) ⟨v, logs, roots⟩

/-! ## D6–D7: the witness, the answer, the run -/

/-- **D6.** The witness: independence, one certificate per component (in index order), and an
optional refutation (a component index and a stage-2a certificate with an inconsistency vector
for `compHyp inp n`). -/
structure SqCert where
  indep : IndepCert
  comps : List CompCert
  refute : Option (ℕ × HypCert)

/-- **D6.** Every component certified. -/
def checkAllComps (inp : SqInput) (c : SqCert) : Bool :=
  c.comps.length == 2 ^ inp.P.length && (c.comps.zipIdx.all fun p => checkComp inp p.2 p.1)

/-- **D6.** The refutation: a non-empty `S` with `deg R_S ≥ 3`, and stage 2a's checks (H8's,
without the source check) with an inconsistency vector on `compHyp inp n`. -/
def checkRefute (inp : SqInput) : ℕ × HypCert → Bool
  | (n, c₂) => n != 0 && decide (n < 2 ^ inp.P.length) &&
      decide (3 ≤ pdeg (radProd inp.P n)) &&
      (let r := compHyp inp n
       checkCurve r c₂ && isPoly (crOf r c₂) && checkInf r c₂ && checkLin r c₂ &&
       match c₂.lin with | .incons _ => true | .sol _ => false)

/-- Why `rischSq` refused (claims nothing). -/
inductive SqRefuse where
  | noCertificate
  | notIndependent
  | sourceMismatch
  | componentRejected
  deriving DecidableEq, Repr

/-- **D6.** The answer. -/
inductive SqResult (inp : SqInput) where
  | integral (c : SqCert)
      (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true)
  /-- **No soundness theorem yet:** Q4's `notElementary` case needs ADR 0016's stage S3 (the
  splitting and descent lemmas); until then nothing proves this answer's meaning, and the shipped
  producer (`scripts/sq_frontend.py`) never supplies a refutation, so it is never reached from it. -/
  | notElementary (c : SqCert) (r : ℕ × HypCert)
      (h : checkIndep inp.P c.indep && checkSrcQ inp && checkRefute inp r = true)
  | refused (why : SqRefuse)

/-- **D7.** The run, for any (untrusted) producer. -/
def rischSq (prod : SqInput → Option SqCert) (inp : SqInput) : SqResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hi : checkIndep inp.P c.indep = true then
      if hs : checkSrcQ inp = true then
        if ha : checkAllComps inp c = true then .integral c (by simp [hi, hs, ha])
        else match c.refute with
          | some r => if hr : checkRefute inp r = true then .notElementary c r (by simp [hi, hs, hr])
              else .refused .componentRejected
          | none => .refused .componentRejected
      else .refused .sourceMismatch
    else .refused .notIndependent

/-! ## D8–D9: realizations and meaning -/

/-- **D8.** A realization: `x′ = 1`, `yᵢ² = Pᵢ(x)` for `i < k`, constants `C`,
`L = C(x, y₀, …, y_{k−1})`. -/
structure SqRealization (inp : SqInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  y : ℕ → L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : ∀ i < inp.P.length, y i ^ 2 = ev (inp.P.getD i 1)
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ev ∪ (fun i => y i) '' {i | i < inp.P.length}) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The source's value. -/
def SqRealization.srcVal {inp : SqInput} (R : SqRealization inp C L) : L :=
  inp.src.eval (R.ev (Lvl.x 0)) R.y

/-- `y_S`. -/
def SqRealization.yS {inp : SqInput} (R : SqRealization inp C L) (n : ℕ) : L :=
  ((List.range inp.P.length).map fun i => if n.testBit i then R.y i else 1).prod

/-- A rational function of `t` evaluated at `z` (numerator over denominator; `0` on a vanishing
denominator). -/
noncomputable def evalAt (C : Type u) [Field C] [CharZero C] [Algebra C L] (z : L) (g : Lvl 0) :
    L :=
  (show Frac ℚ from g).1.num.eval₂ ((algebraMap C L).comp (algebraMap ℚ C)) z /
    (show Frac ℚ from g).1.den.eval₂ ((algebraMap C L).comp (algebraMap ℚ C)) z

/-- v1's certificate read at `t = z` with `L`'s derivation (F3's `certVal`, along `evalAt z`;
root sums over the distinct roots in `C`). -/
noncomputable def certValAt (C : Type u) [Field C] [CharZero C] [Algebra C L] (z : L)
    (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)) : L :=
  letI := Classical.decEq C
  (evalAt C z v)′ +
    (logs.map fun cu => algebraMap C L (cu.1 : C) * Differential.logDeriv (evalAt C z cu.2)).sum +
    (roots.map fun rs =>
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C L α * Differential.logDeriv
          ((CompPoly.CPolynomial.toPoly rs.S).sum fun j a => evalAt C z a * algebraMap C L α ^ j)).sum

/-- **D9.** A component certificate's value in a realization: the derivative of its
antiderivative (the certificate's identity read in `L`). -/
noncomputable def SqRealization.compVal {inp : SqInput} (R : SqRealization inp C L) (n : ℕ) :
    CompCert → L
  | .zero => 0
  | .rat v logs roots => certVal C R.ev (⟨v, logs, roots⟩ : TowerIntegralCert Tower.base 0)
  | .log w logs => (R.ev w * R.yS n)′ +
      (logs.map fun l => ((l.c : ℚ) : L) *
        (Differential.logDeriv (R.ev l.a + R.ev l.b * R.yS n) -
          Differential.logDeriv (R.ev l.a - R.ev l.b * R.yS n))).sum
  | .g0 _ _ coord v logs roots =>
      certValAt C ((coord.zipIdx.map fun p => R.ev p.1 * R.yS n ^ p.2).sum) v logs roots

/-- **D9.** What an answer means. `integral`: the source is the sum of the components' certified
derivatives (F3's form; `HasElementaryIntegral` is the corollary Q4′). `notElementary`: no
elementary integral, with any constants. Refusals claim nothing. -/
def SqResult.Holds {inp : SqInput} (R : SqRealization inp C L) : SqResult inp → Prop
  | .integral c _ =>
      R.srcVal = (c.comps.zipIdx.map fun p => R.compVal p.2 p.1).sum
  | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

end Risch.Sqrt
