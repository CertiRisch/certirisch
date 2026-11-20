import Risch.G0.Defs
import Risch.G0K.Defs

/-!
# ADR 0011 (signed off 2026-11-09): stage 2a definitions E1–E7

Residue-free integrands on `y² = P(x)`, `P ∈ ℚ[x]` squarefree of degree `≥ 3`. The definitions
are ADR 0011's Appendix A (draft v2 = v1's definitions), verbatim; the statements H1–H12 are
proved in `Risch/Hyp/Checks.lean` (S1) and later stages. The integrand is `A + B·y`
(`A, B ∈ ℚ(x)`), stored, and tied to the user's source expression by `checkSrcH`. The odd part
`B·y = c/y` (`c = B·P`) is decided:
- a Hermite witness `h` leaves `c_r/y` with `c_r = (B − (h′ + h·P′/(2P)))·P` a **polynomial**
  (no finite poles of `c_r dx/y`);
- its residue at infinity vanishes (`deg P` odd, or `resInfQ = 0`);
- then `∫ c_r/y` is elementary iff `2P·b′ + P′·b = 2·c_r` has a polynomial solution `b`
  (`deg b ≤ deg c_r + 1 − deg P`), witnessed by `b` or by an inconsistency vector.
-/

universe u

namespace Risch.Hyp

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## Computable helpers on `ℚ(x)` -/

/-- `d/dx` on `ℚ(x)`. -/
def D0 (g : Lvl 0) : Lvl 0 := Tower.base.D g

/-- A reduced fraction is a polynomial iff its (monic) denominator has degree 0. -/
def isPoly (g : Lvl 0) : Bool := (show Frac ℚ from g).1.den.natDegree == 0

/-- The numerator's degree (the degree, for a polynomial). -/
def pdeg (g : Lvl 0) : ℕ := (show Frac ℚ from g).1.num.natDegree

/-- The `i`-th coefficient of the numerator (of the polynomial, when `isPoly`). -/
def pcoeff (g : Lvl 0) (i : ℕ) : ℚ := (show Frac ℚ from g).1.num.coeff i

/-- `xʲ`. -/
def xpow (j : ℕ) : Lvl 0 := Lvl.x 0 ^ j

/-! ## E1: elements of `ℚ(x)[y]/(y² − P)` and the source -/

/-- **E1.** `a + b·y`. -/
structure HElt where
  a : Lvl 0
  b : Lvl 0

/-- **E1.** Arithmetic modulo `y² − P`. -/
def HElt.add (u v : HElt) : HElt := ⟨u.a + v.a, u.b + v.b⟩
def HElt.neg (u : HElt) : HElt := ⟨-u.a, -u.b⟩
def HElt.mul (P : Lvl 0) (u v : HElt) : HElt := ⟨u.a * v.a + u.b * v.b * P, u.a * v.b + u.b * v.a⟩
/-- The inverse through the norm `a² − b²P`; `none` if the norm is `0`. -/
def HElt.inv? (P : Lvl 0) (u : HElt) : Option HElt :=
  let n := u.a ^ 2 - u.b ^ 2 * P
  if n = 0 then none else some ⟨u.a / n, -u.b / n⟩
def HElt.pow (P : Lvl 0) (u : HElt) : ℕ → HElt
  | 0 => ⟨1, 0⟩
  | k + 1 => HElt.mul P (HElt.pow P u k) u

/-- **E1.** A source expression (ADR 0009's `XYExpr`, without generators) written in the basis
`{1, y}`; `none` on a generator or an inverse of an element of norm `0`. -/
def toH (P : Lvl 0) : XYExpr → Option HElt
  | .x => some ⟨Lvl.x 0, 0⟩
  | .y => some ⟨0, 1⟩
  | .gen _ => none
  | .rat q => some ⟨(q : Lvl 0), 0⟩
  | .add a b => do pure (HElt.add (← toH P a) (← toH P b))
  | .neg a => do pure (HElt.neg (← toH P a))
  | .mul a b => do pure (HElt.mul P (← toH P a) (← toH P b))
  | .inv a => do HElt.inv? P (← toH P a)
  | .pow a k => do pure (HElt.pow P (← toH P a) k)

/-! ## E2: the input and the witness -/

/-- **E2.** The problem: the curve `y² = P`, the user's source `src` (in `x`, `y`), and the stored
integrand `A + B·y`. All problem data, written by an untrusted front end. -/
structure HypInput where
  P : Lvl 0
  src : XYExpr
  A : Lvl 0
  B : Lvl 0

/-- **E2.** The linear-system witness: a solution `b`, or an inconsistency vector `λ` (a linear
form on coefficient vectors) for the system computed by the run. -/
inductive LinWit where
  | sol (b : Lvl 0)
  | incons (lam : List ℚ)

/-- **E2.** The witness: a Bézout pair for `gcd(P, P′) = 1` (squarefree), the Hermite part
`h·y`, and the linear-system witness. Witnesses only (rule 9c): every sub-problem (`c_r`, the
system) is computed by the run from the input and these. -/
structure HypCert where
  s : Lvl 0
  t : Lvl 0
  h : Lvl 0
  lin : LinWit

/-! ## E3: the checkers -/

/-- **E3.** The curve: `P` a polynomial of degree `≥ 3` with `s·P + t·P′ = 1`, `s`, `t`
polynomials. -/
def checkCurve (inp : HypInput) (c : HypCert) : Bool :=
  isPoly inp.P && decide (3 ≤ pdeg inp.P) && isPoly c.s && isPoly c.t &&
  decide (c.s * inp.P + c.t * D0 inp.P = 1)

/-- **E3.** The stored integrand is the source, in the basis `{1, y}`. -/
def checkSrcH (inp : HypInput) : Bool :=
  match toH inp.P inp.src with
  | some u => decide (u.a = inp.A ∧ u.b = inp.B)
  | none => false

/-- **E3.** The remainder's numerator `c_r = (B − (h′ + h·P′/(2P)))·P`, so that
`B·y − (h·y)′ = c_r / y`. Computed from the input and the witness `h`. -/
def crOf (inp : HypInput) (c : HypCert) : Lvl 0 :=
  (inp.B - (D0 c.h + c.h * D0 inp.P / (2 * inp.P))) * inp.P

/-- `(1 + e)^{1/2}` and `(1 + e)^{-1/2}` as power series, `e(u) = Σ_{k≥1} e_k uᵏ`, to order `n`. -/
def sqrtSeries (e : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let s := sqrtSeries e n
    let get := fun j => s.getD j 0
    let conv := ((List.range n).map fun j => get (j + 1) * get (n - j))
    s ++ [(e (n + 1) - conv.sum) / 2]

def invSeries (s : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let t := invSeries s n
    t ++ [-(((List.range (n + 1)).map fun j => s.getD (j + 1) 0 * t.getD (n - j) 0).sum)]

/-- **E3.** The residue at infinity of `c dx / y`, up to the factor `±1/√lc(P)`, for `deg P`
even (`d = 2m`): `Σ_{i ≥ m−1} cᵢ · τ_{i−m+1}`, where `τ` is `(P/(lc·x^d))^{−1/2}` in `u = 1/x`.
For `deg P` odd it is not used (a ramified place: the residue is `0` by parity). -/
def resInfQ (P cpoly : Lvl 0) : ℚ :=
  let d := pdeg P
  let m := d / 2
  let lc := pcoeff P d
  let e : ℕ → ℚ := fun k => if k ≤ d then pcoeff P (d - k) / lc else 0
  let n := pdeg cpoly + 2
  let τ := invSeries (sqrtSeries e n) n
  ((List.range (pdeg cpoly + 1)).map fun i =>
    if m ≤ i + 1 then pcoeff cpoly i * τ.getD (i + 1 - m) 0 else 0).sum

/-- **E3.** No residue at infinity: `deg P` odd, or `resInfQ = 0`. -/
def checkInf (inp : HypInput) (c : HypCert) : Bool :=
  pdeg inp.P % 2 == 1 || resInfQ inp.P (crOf inp c) == 0

/-- The operator `b ↦ 2P·b′ + P′·b`. -/
def Lop (P b : Lvl 0) : Lvl 0 := 2 * P * D0 b + D0 P * b

/-- The degree bound `N = deg c_r + 1 − deg P` (as an integer: no unknowns when negative). -/
def degBound (inp : HypInput) (c : HypCert) : ℤ :=
  (pdeg (crOf inp c) : ℤ) + 1 - pdeg inp.P

/-- **E3.** The linear system `Lop P b = 2·c_r`, `b` a polynomial of degree `≤ N`:
- `sol b`: `b` a polynomial of degree `≤ N` and the identity holds;
- `incons λ`: `λ` annihilates every column `Lop P xʲ` (`j ≤ N`) and not the right side. -/
def checkLin (inp : HypInput) (c : HypCert) : Bool :=
  let cr := crOf inp c
  match c.lin with
  | .sol b => isPoly b && decide ((pdeg b : ℤ) ≤ degBound inp c ∨ b = 0) &&
      decide (Lop inp.P b = 2 * cr)
  | .incons lam =>
      let ev := fun g : Lvl 0 => ((lam.zipIdx).map fun p => p.1 * pcoeff g p.2).sum
      (List.range (degBound inp c).toNat.succ).all (fun j =>
        decide (degBound inp c < 0) || ev (Lop inp.P (xpow j)) == 0) &&
      ev (2 * cr) != 0

/-! ## E4–E5: the answer and the run -/

/-- Why `rischHyp` refused. A refusal makes no claim about the integrand. -/
inductive HypRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | hermiteRejected
  | residueAtInfinity
  | linRejected
  deriving DecidableEq, Repr

/-- **E4.** The answer. `integral` and `notElementary` carry the certificate and its checks. -/
inductive HypResult (inp : HypInput) where
  | integral (c : HypCert) (h : checkCurve inp c && checkSrcH inp && isPoly (crOf inp c) &&
      checkInf inp c && checkLin inp c = true) (hb : ∃ b, c.lin = .sol b)
  | notElementary (c : HypCert) (h : checkCurve inp c && checkSrcH inp && isPoly (crOf inp c) &&
      checkInf inp c && checkLin inp c = true) (hl : ∃ lam, c.lin = .incons lam)
  | refused (why : HypRefuse)

/-- **E5.** The run, for any (untrusted) producer. The order of the checks fixes the refusal
reason (H9). -/
def rischHyp (prod : HypInput → Option HypCert) (inp : HypInput) : HypResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hcur : checkCurve inp c = true then
      if hsrc : checkSrcH inp = true then
        if hfin : isPoly (crOf inp c) = true then
          if hinf : checkInf inp c = true then
            if hlin : checkLin inp c = true then
              match hc : c.lin with
              | .sol b => .integral c (by simp [hcur, hsrc, hfin, hinf, hlin]) ⟨b, hc⟩
              | .incons lam => .notElementary c (by simp [hcur, hsrc, hfin, hinf, hlin]) ⟨lam, hc⟩
            else .refused .linRejected
          else .refused .residueAtInfinity
        else .refused .hermiteRejected
      else .refused .sourceMismatch
    else .refused .notCurve

/-! ## E6–E7: meaning -/

/-- **E6.** A realization of the curve in `L` over the constants `C`: `x′ = 1`, `y² = P(x)`,
`L = C(x, y)`. -/
structure HypRealization (inp : HypInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  y : L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : y ^ 2 = ev inp.P
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ev ∪ {y}) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The source integrand's value in a realization. -/
def HypRealization.srcVal {inp : HypInput} (R : HypRealization inp C L) : L :=
  inp.src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)

/-- **A2** (F3, signed off 2026-11-10; ADR 0011's F1). The solution of a linear-system witness (`0` for an
inconsistency vector, which no `integral` answer carries). -/
def LinWit.solVal : LinWit → Lvl 0
  | .sol b => b
  | .incons _ => 0

/-! ## ADR 0011 amendment A (signed off 2026-11-20): the even part's certificate, the complete
certificate, the amended meaning -/

namespace EvenPart

/-- **D-E1** (ADR 0011 amendment A). The even part's antiderivative certificate: v1's `risch` on
the base tower `ℚ(x)`. It always answers `integral` (`baseInt_check`, from
`G0F.risch_base_integral`); the other branches are unreachable and give the empty certificate. -/
def baseInt (A : Lvl 0) : TowerIntegralCert Tower.base A :=
  match risch Tower.base A with
  | .integral ic _ => ic
  | _ => ⟨0, [], []⟩

/-- **D-E2 (Hyp)** (amendment A). The complete certificate of a Hyp `integral` answer: the even
part's certificate and the odd part's antiderivative coefficient `h + b` (the antiderivative is
`∫A + (h + b)·y`). -/
structure HypFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  odd : Lvl 0

/-- **D-E2** (amendment A). The value in a realization of a complete certificate's
antiderivative, differentiated: `(∫A)′ + ((h + b)·y)′`. -/
noncomputable def HypFull.val {inp : HypInput} (R : HypRealization inp C L) (f : HypFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.odd * R.y)′

end EvenPart

open EvenPart

/-- **D-E2** (amendment A). A Hyp answer's complete certificate (`integral` only). -/
def HypResult.fullCert {inp : HypInput} : HypResult inp → Option (HypFull inp)
  | .integral c .. => some ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | _ => none

/-- **E7** (ADR 0011; amended by F3, signed off 2026-11-10; **amended by amendment A, D-E3,
signed off 2026-11-20**). What an answer means, about the **source** integrand evaluated in `x`
and `y`. `integral`: the source names no generator (`srcVal` reads generators as `0`, as ADR
0012's E9; review L-3), and it is the derivative of the complete certificate's antiderivative
`∫A + (h + b)·y` in the realization (`HypFull.val`; the even part `A` is integrated by `baseInt`,
no longer left as an integrand; `HasElementaryIntegral` is the corollary H8′). `notElementary`:
no generator, and no elementary integral with any constants. Refusals claim nothing. -/
def HypResult.Holds {inp : HypInput} (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-- E7's body as signed off before amendment A (F3, 2026-11-10): the even part `A` left as an
integrand. Kept for the equivalence S-E3 (`HypResult.holds_iff_holdsOdd`) and the proofs. -/
def HypResult.HoldsOdd {inp : HypInput} (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev c.lin.solVal) * R.y)′
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True


end Risch.Hyp
