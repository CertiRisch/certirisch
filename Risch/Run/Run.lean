import Risch.Run.Residue
import Risch.Run.S14
import Risch.Rational.FastRoots

/-!
# The executable run on log towers (ADR 0005 P10b)

One level `K(t)`, `Dt = η₀ ∈ K` (a logarithm), generically in `K` (`stepRunG`):
1. Hermite reduction (P4's `hermiteReduceM`): `f = Dg + h + r`;
2. the residue exit: `h = q + a/d`, `R = res_t(d, a − z·Dd)` (`rtResultantM`). If the monic part
   of `R` has a non-constant coefficient, the answer is **no** (`residue_criterion`);
3. the logarithmic part (an **unverified** producer, `logPartX`): rational residues give rational
   logs `(c, gcd(d, a − c·Dd))`; the other residues become one root sum, computed as if the
   cofactor were irreducible (a zero divisor is an internal error; P10c's (b′) producer replaces
   this). Root sums are checked by `rootOkG` inside the run;
4. the remainder `f − Dg − (log part)` must be a polynomial (`ippEntryX`), else an internal error;
5. IntegratePrimitivePolynomial (`ippLoop`): LimitedIntegrate on `lc p` (from the level below),
   checked by `ippCheckX`. Its **no** is `ipp_no`;
6. `down`: the degree-0 remainder `a₀ ∈ K` is integrated one level below.

The pieces are assembled into an S14′ certificate, which `risch` checks with the real
`checkTowerIntegral`. Only the **no** exits need proofs (`Risch.Run.RischSound`).
-/

namespace Risch.Run

open Polynomial CompPoly Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

/-- The result of a run on one level: an integral (the S14′ data), **no**, or an unknown. -/
inductive RunResG (F : Type*) [Field F] [DecidableEq F] where
  | int (v : F) (logs : List (ℚ × F)) (roots : List (RootSumG F))
  | no
  | internalError
  | notYetImplemented

/-! ## The residue test -/

section ResTest

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- "The monic part of `R` has constant coefficients", decided. -/
def monicConstB (R : Poly K) : Bool :=
  (List.range (R.natDegree + 1)).all fun i => decide ((R.coeff i / R.leadingCoeff)′ = 0)

end ResTest

/-! ## The log-part producer (unverified; root sums are checked by the run) -/

section Producer

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- A constant of `K` read as a rational, if it is one (unverified helper). -/
class ToRat (K : Type) where
  toRat? : K → Option ℚ

instance : ToRat ℚ := ⟨some⟩

instance [ToRat K] : ToRat (Frac K) where
  toRat? f :=
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      ToRat.toRat? (f.1.num.coeff 0 / f.1.den.coeff 0)
    else none

/-- Reduction modulo `R` in `K[z]`. -/
def eRed (RK e : Poly K) : Poly K := CPolynomial.modU e RK

/-- An inverse modulo `R` (`none` at a zero divisor). -/
def eInv (RK e : Poly K) : Option (Poly K) :=
  let x := xgcdUFuel (e.val.size + RK.val.size + 1) e RK 1 0 0 1
  if x.1 ≠ 0 ∧ x.1.natDegree = 0 then some (eRed RK (CPolynomial.C (x.1.coeff 0)⁻¹ * x.2.1))
  else none

/-- Polynomials in `t` over `K[z]/(R)`, little-endian, trailing zeros dropped. -/
def tTrim (p : List (Poly K)) : List (Poly K) := (p.reverse.dropWhile (· = 0)).reverse

/-- `p − c·tᵏ·q` over `K[z]/(R)`. -/
def tSubShift (RK : Poly K) (p q : List (Poly K)) (c : Poly K) (k : ℕ) : List (Poly K) :=
  let q' := List.replicate k 0 ++ q.map fun x => eRed RK (c * x)
  let n := max p.length q'.length
  (List.range n).map fun i => eRed RK (p.getD i 0 - q'.getD i 0)

/-- The remainder of `p` by `q` over `K[z]/(R)`. -/
def tRem (RK : Poly K) : ℕ → List (Poly K) → List (Poly K) → Option (List (Poly K))
  | 0, _, _ => none
  | fuel + 1, p, q =>
    let p := tTrim p
    let q := tTrim q
    if p.length < q.length then some p else
    match q.getLast? with
    | none => none
    | some lq =>
      match eInv RK lq with
      | none => none
      | some li =>
        let c := eRed RK (p.getLastD 0 * li)
        tRem RK fuel (tSubShift RK p q c (p.length - q.length)).dropLast q

/-- The monic gcd over `K[z]/(R)` (`none` at a zero divisor). -/
def tGcd (RK : Poly K) : ℕ → List (Poly K) → List (Poly K) → Option (List (Poly K))
  | 0, _, _ => none
  | fuel + 1, p, q =>
    let q := tTrim q
    if q = [] then
      let p := tTrim p
      match p.getLast? with
      | none => none
      | some lp => (eInv RK lp).map fun li => p.map fun x => eRed RK (x * li)
    else
      match tRem RK (p.length + 1) p q with
      | none => none
      | some r => tGcd RK fuel q r

/-- The coefficient lists of `p ∈ K[t]` as constants of `K[z]/(R)`. -/
def tConst (p : Poly K) : List (Poly K) :=
  (List.range (p.natDegree + 1)).map fun i => CPolynomial.C (p.coeff i)

/-- `a − z·B` as a list over `K[z]/(R)`. -/
def tRT (RK a B : Poly K) : List (Poly K) :=
  (List.range (max a.natDegree B.natDegree + 1)).map fun i =>
    eRed RK (CPolynomial.C (a.coeff i) - CPolynomial.X * CPolynomial.C (B.coeff i))

/-- A list over `K[z]/(R)` in `t` as a polynomial in `z` over `K(t)` (transpose). -/
def tToZ (S : List (Poly K)) (r : ℕ) : Poly (Frac K) :=
  CPolynomial.ofArray ((List.range r).map fun j =>
    Frac.mk (RatFn.ofPoly (CPolynomial.ofArray (S.map fun x => x.coeff j).toArray))).toArray

variable [Differential K]

/-- **The root-sum producer** for a cofactor `R` assumed irreducible (unverified): `S = gcd_t(d,
a − z·Dd)` over `K[z]/(R)`, then the D5 evidence by extended Euclid over `K(t)`. -/
def rootSumX (η₀ : K) (a B d : Poly K) (R : Poly ℚ) : Option (RootSumG (Frac K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let RK := toK K R
  let fuel := d.natDegree + 2
  match tGcd RK fuel (tConst d) (tRT RK a B) with
  | none => none
  | some S =>
    let SF := tToZ S R.natDegree
    let RF := toK (Frac K) R
    let x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1
    let y := xgcdUFuel (R.val.size + R.val.size + 1) R (CPolynomial.derivative R) 1 0 0 1
    if x.1 = 0 ∨ x.1.natDegree ≠ 0 ∨ y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
    let P := CPolynomial.X * dz SF * x.2.1
    some ⟨R, SF, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
      x.2.1, x.1.coeff 0, -x.2.2, 1, CPolynomial.modU P RF, CPolynomial.divR P RF⟩

/-- The squarefree part over `ℚ`. -/
def sqfreeQ (R : Poly ℚ) : Poly ℚ :=
  CPolynomial.divR R (CPolynomial.gcdU R (CPolynomial.derivative R))

/-- **The log part** (unverified producer): rational logs for the rational residues, one root sum
for the rest. -/
def logPartX [ToRat K] (η₀ : K) (a B d R : Poly K) :
    Option (List (ℚ × Frac K) × List (RootSumG (Frac K))) :=
  let lc := R.leadingCoeff
  let cs := (List.range (R.natDegree + 1)).map fun i => ToRat.toRat? (R.coeff i / lc)
  if cs.any Option.isNone then none else
  let Rq := sqfreeQ (CPolynomial.ofArray (cs.map fun c => c.getD 0).toArray)
  let rts := Poly.fastRationalRoots Rq
  let logs : List (ℚ × Frac K) := rts.map fun (c : ℚ) =>
    (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (c : K) * B))))
  let lin := rts.foldr (fun c acc => acc * (CPolynomial.X - CPolynomial.C c)) 1
  let rest := CPolynomial.divR Rq lin
  if rest.natDegree = 0 then some (logs, []) else
  (rootSumX η₀ a B d rest).map fun rs => (logs, [rs])

end Producer

/-! ## IntegratePrimitivePolynomial -/

section IPP

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

inductive IppRes (K : Type) [Field K] [DecidableEq K] where
  | done (a₀ : K) (acc : Frac K)
  | no
  | err

/-- `q₀ = c/(m+1)·t^(m+1) + b·t^m`. -/
def ippQ0 (p : Poly K) (b c : K) : Poly K :=
  CPolynomial.C (c / (p.natDegree + 1)) * CPolynomial.X ^ (p.natDegree + 1) +
    CPolynomial.C b * CPolynomial.X ^ p.natDegree

/-- **The IPP loop** (fuel-bounded): reduce `p` by checked `(b, c)` until `deg p = 0`. -/
def ippLoop (η₀ : K) (LI : K → LIAnswer K) : ℕ → Poly K → Frac K → IppRes K
  | 0, _, _ => .err
  | fuel + 1, p, acc =>
    if p.natDegree = 0 then .done (p.coeff 0) acc else
    match ippFromLI (LI p.leadingCoeff) with
    | .reduce b c =>
      if ippCheckX η₀ p b c then
        ippLoop η₀ LI fuel (ippNextX η₀ p b c) (acc + Frac.mk (RatFn.ofPoly (ippQ0 p b c)))
      else .err
    | .notElementary => .no
    | .internalError => .err

end IPP

/-! ## One level -/

section Step

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]

/-- The result of the stages before IPP. -/
inductive LogRes (K : Type) [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K))) (p : Poly K)
  | no
  | err

/-- Hermite, the residue exit, the log part and the IPP entry. -/
def logStage (η₀ : K) (f : Frac K) : LogRes K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let η : Poly K := CPolynomial.C η₀
  let ghr := RatFn.hermiteReduceM η f.1
  let qad := residueInputsX ghr.2.1
  let B := Poly.polyDM η qad.2.2
  let R := rtResultantM qad.2.1 B qad.2.2
  if 0 < qad.2.2.natDegree ∧ monicConstB R = false then .no else
  match logPartX η₀ qad.2.1 B qad.2.2 R with
  | none => .err
  | some (logs, roots) =>
    if roots.all rootOkG = false then .err else
    let v₀ := Frac.mk ghr.1
    let rem : Frac K := f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum -
      (roots.map contribG).sum
    match ippEntryX rem.1 with
    | none => .err
    | some p => .ok v₀ logs roots p

/-- **One log level** `K(t)`, `Dt = η₀`: the stages, then `down` on the degree-0 remainder. -/
def stepRunG (η₀ : K) (LI : K → LIAnswer K) (down : K → RunResG K) (f : Frac K) :
    RunResG (Frac K) :=
  match logStage η₀ f with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots p =>
    match ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | .no => .no
    | .err => .internalError
    | .done a₀ acc =>
      match down a₀ with
      | .int v' logs' roots' =>
        .int (v₀ + acc + Frac.C v') (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumG.map Frac.C))
      | .no => .no
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

end Step

/-! ## The base level `ℚ(x)` -/

/-- `∫ p dx` for `p ∈ ℚ[x]`. -/
def polyIntQ (p : Poly ℚ) : Poly ℚ :=
  CPolynomial.ofArray ((List.range (p.natDegree + 2)).map fun i =>
    if i = 0 then 0 else p.coeff (i - 1) / i).toArray

/-- **The base level** (rational integration; `Dℚ = 0`, `Dx = 1`): the same stages, and the
polynomial part integrated directly. It never answers **no**. -/
def baseRun (f : Frac ℚ) : RunResG (Frac ℚ) :=
  letI : Differential ℚ := ⟨0⟩
  match logStage (1 : ℚ) f with
  | .ok v₀ logs roots p => .int (v₀ + Frac.mk (RatFn.ofPoly (polyIntQ p))) logs roots
  | .no => .internalError
  | .err => .internalError

/-! ## The tower -/

/-- Reading a rational constant at level `n` (unverified helper). -/
def lvlToRat : (n : ℕ) → Lvl n → Option ℚ
  | 0 => ToRat.toRat? (K := Frac ℚ)
  | n + 1 =>
    letI : ToRat (Lvl n) := ⟨lvlToRat n⟩
    ToRat.toRat? (K := Frac (Lvl n))

instance (n : ℕ) : ToRat (Lvl n) := ⟨lvlToRat n⟩

/-- Is every step a logarithm (decided). -/
def _root_.Risch.Tower.isLogB : {n : ℕ} → Tower n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => T.isLogB
  | _, .snoc _ (.exp _) => false

theorem _root_.Risch.Tower.isLogB_iff : {n : ℕ} → (T : Tower n) → (T.isLogB = true ↔ T.IsLogTower)
  | 0, .base => by simp [Tower.isLogB, Tower.IsLogTower]
  | _, .snoc T (.log _ _) => by
    simp only [Tower.isLogB, Tower.IsLogTower]; exact Tower.isLogB_iff T
  | _, .snoc _ (.exp _) => by simp [Tower.isLogB, Tower.IsLogTower]

/-- **The run on a tower** (log steps; an exp step is not yet implemented). -/
def runX : {n : ℕ} → (T : Tower n) → Lvl n → RunResG (Lvl n)
  | 0, .base, f => baseRun f
  | _, .snoc T (.log u _), f =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    stepRunG (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (runX T) f
  | _, .snoc _ (.exp _), _ => .notYetImplemented

end Risch.Run
