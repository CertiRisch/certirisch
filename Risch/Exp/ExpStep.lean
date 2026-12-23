import Risch.Exp.PolyStages
import Risch.Run.Run

/-!
# P11a item 4: the exp step's stages before the Laurent coefficients (executable)

At an exp step `K(θ)`, `Dθ = η₀·θ` (`tp = η₀·θ`), IntegrateHyperexponential (p.163) runs:
1. Hermite in `K(θ)` with `η = tp` (P4's `hermiteReduceM`; special part = powers of `θ`);
2. the residue exit: `R = res_θ(d, a − z·Dd)` (`rtResultantF`) and the criterion
   (`monicConstB`, Thm 5.6.1);
3. the log part: rational residues, and the root sums. The fast path (subresultants) is tried
   first, with the `dynGcd` producer as fallback. Both are the P10 producers with the root-sum
   assembly using the exp derivation (`rootSumOfST tp`);
4. the remainder `f − Dv₀ − Σ logs − Σ roots` must be a **Laurent** polynomial `Σ aᵢθⁱ`
   (`laurentEntryX`), else an internal error.

The result `LogResE.ok v₀ logs roots s a` records the decomposition (the draft's statements
`expLogStage_ok_eq`, `expLogStage_no`, `expLogStage_ne_err` are P11a proof tasks).
-/

namespace Risch.Exp

open Risch Risch.Run CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- `rootSumOfS` with the derivation `Dθ = tp` (P10's has `tp = C η₀`). -/
def rootSumOfST (tp : Poly K) (R : Poly ℚ) (S : List (Poly K)) : Option (RootSumG (Frac K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  let SF := tToZ S R.natDegree
  let RF := toK (Frac K) R
  let x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1
  let y := xgcdUFuel (R.val.size + R.val.size + 1) R (CPolynomial.derivative R) 1 0 0 1
  if x.1 = 0 ∨ x.1.natDegree ≠ 0 ∨ y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
  let P := CPolynomial.X * dz SF * x.2.1
  some ⟨R, SF, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
    x.2.1, x.1.coeff 0, -x.2.2, 1, CPolynomial.modU P RF, CPolynomial.divR P RF⟩

variable [ToRat K]

/-- The `dynGcd` root sums with the derivation `tp`. -/
def rootSumsBT (tp : Poly K) (a B d : Poly K) : ℕ → Poly ℚ → Option (List (RootSumG (Frac K)))
  | 0, _ => none
  | fuel + 1, R =>
    match dynGcd R (d.natDegree + 2) (tConst d) (tRT (toK K R) a B) with
    | .gcd S => (rootSumOfST tp R S).map fun rs => [rs]
    | .split G H =>
      match rootSumsBT tp a B d fuel G, rootSumsBT tp a B d fuel H with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
    | .fail => none

/-- The fast (subresultant) root sum with the derivation `tp` (its evidence is `fastEvid`'s, ADR 0039 amendment F). -/
def rootSumFT (tp : Poly K) (a B d R : Poly K) (Ri : Poly ℚ) : Option (RootSumG (Frac K)) :=
  let RK := toK K Ri
  let m := multIn R RK
  let qT : List (Poly K) := (List.range (max a.natDegree B.natDegree + 1)).map fun i =>
    CPolynomial.C (a.coeff i) - CPolynomial.X * CPolynomial.C (B.coeff i)
  let prs := subresPRS (tConst d) qT
  match prs.find? (fun r => r.length == m + 1) with
  | none => none
  | some G =>
    let Gr := G.map (eRed RK)
    match eInv RK (tLc Gr) with
    | none => none
    | some li =>
      let y := xgcdUFuel (Ri.val.size + Ri.val.size + 1) Ri (CPolynomial.derivative Ri) 1 0 0 1
      if y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
      (fastEvid tp RK (toK (Frac K) Ri) Ri.natDegree d (Gr.map fun e => eRed RK (e * li))).map fun w =>
        ⟨Ri, w.S, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
          w.A, w.B, w.Q, 1, w.g, w.H⟩

/-- The log part with the derivation `tp`; `fast` chooses the root-sum producer. -/
def logPartT (fast : Bool) (tp : Poly K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K) :
    Option (List (ℚ × Frac K) × List (RootSumG (Frac K))) :=
  match readMonic R with
  | none => none
  | some Rm =>
    let Rq := sqfreeQ Rm
    let rts := Poly.fastRationalRoots Rq
    let logs : List (ℚ × Frac K) := rts.map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (c : K) * B))))
    let rest := restQ Rq
    if rest.natDegree = 0 then some (logs, []) else
    if fast then
      ((factorsOf rest (Rs rest)).mapM fun Ri => rootSumFT tp a B d R Ri).map fun rss => (logs, rss)
    else
      ((factorsOf rest (Rs rest)).mapM fun Ri => rootSumsBT tp a B d Ri.natDegree Ri).map
        fun rss => (logs, rss.flatten)

/-- The Laurent coefficients of `f = p/θᵏ` (`none` unless the denominator is a power of `θ`):
`s` the nonzero exponents other than `0`, `a i` the coefficient of `θⁱ`. -/
def laurentEntryX (f : Frac K) : Option (Finset ℤ × (ℤ → K)) :=
  let k := ordX f.1.den
  if f.1.den ≠ CPolynomial.X ^ k then none else
  let p := f.1.num
  let a : ℤ → K := fun j => if 0 ≤ j + k then p.coeff (j + k).toNat else 0
  let s : Finset ℤ := ((List.range (p.natDegree + 1)).filterMap fun i =>
    if p.coeff i ≠ 0 ∧ (i : ℤ) - k ≠ 0 then some ((i : ℤ) - k) else none).toFinset
  some (s, a)

/-- The exp step's stage result: the Laurent remainder `Σ_{i ∈ s ∪ {0}} aᵢ θⁱ`. -/
inductive LogResE (K : Type) [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
      (s : Finset ℤ) (a : ℤ → K)
  | no
  | err

/-- The checks after a log part: root sums pass `rootOkG`, the remainder is Laurent. -/
def expLogTail (tp : Poly K) (f v₀ : Frac K)
    (lr : Option (List (ℚ × Frac K) × List (RootSumG (Frac K)))) : Option (LogResE K) :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  match lr with
  | none => none
  | some (logs, roots) =>
    if roots.all rootOkG = false then none else
    let rem := f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum -
      (roots.map contribG).sum
    (laurentEntryX rem).map fun sa => .ok v₀ logs roots sa.1 sa.2

variable [FastResultant K]

/-- **The exp step's stages** (Hermite, the residue exit, the log part with the fast path first,
the Laurent remainder). -/
def expLogStage (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) : LogResE K :=
  let tp : Poly K := CPolynomial.C η₀ * CPolynomial.X
  let ghr := RatFn.hermiteReduceM tp f.1
  let qad := residueInputsX ghr.2.1
  let a := qad.2.1
  let d := qad.2.2
  let B := Poly.polyDM tp d
  let R := rtResultantF a B d
  if 0 < d.natDegree ∧ monicConstB R = false then .no else
  let v₀ := Frac.mk ghr.1
  match expLogTail tp f v₀ (logPartT true tp Rs a B d R) with
  | some r => r
  | none =>
    match expLogTail tp f v₀ (logPartT false tp Rs a B d R) with
    | some r => r
    | none => .err

end Risch.Exp
