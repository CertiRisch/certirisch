import Risch.Exp.ElemForm0
import Risch.Run.Run

/-!
# P11a (3): the oracles' generic core (one monomial level `K(t)`, `Dt = tp`)

The element-form oracle `expLogDerivX` and P9b (`logDerivO`/`logDerivX`) run, at each monomial
level, the same two steps. Both are stated once here, so their "no" answers are proved once
(ADR 0005 "P11a status 4"):

* **`stripG tp α`**, the logarithmic-derivative test at one level. For `α = Dz/z`, `z ∈ K(t)*`:
  every pole is simple and normal (`gcd(d, Dd) = 1`, `d = den α`), and every residue is an
  integer (the monic `res_t(d, a − y·Dd)` lies in `ℚ[y]` and splits over `ℤ`). Then
  `z₁ = ∏ gcd(d, a − n·Dd)ⁿ`, and `α − Dz₁/z₁ = r` is a polynomial. The result is
  `some (some (z₁, r))`; `some none` means "not a logarithmic derivative"; `none` is an internal
  failure.
* **`candG`**, Lemma 7.3.1's candidate (p.251–253) for `α = m·η + Dv/v`, `m ∈ ℤ`. `B = 0` for
  `δ(t) ≤ 1`, and with `exact` (at `ℚ(x)`, where `Dv/v` is proper) the polynomial parts are
  compared in every degree. The deflation is `gcd(l_n, D l_n)`, against `D` instead of `d/dt`;
  the two agree on normal factors, as in Thm 6.1.2 (`notes/paper-notes.md`).

Both are unverified producers: every `yes` is checked by its caller.
-/

namespace Risch.Exp

open Risch Risch.Run CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

/-- `f` as a polynomial, if its denominator is `1`. -/
def asPoly {K : Type} [Field K] [DecidableEq K] (f : Frac K) : Option (Poly K) :=
  if f.1.den = 1 then some f.1.num else none

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

/-- A constant read as an integer, if it is one. -/
def intOfG (s : K) : Option ℤ :=
  match ToRat.toRat? s with
  | some r => if r.den = 1 then some r.num else none
  | none => none

/-- **The logarithmic-derivative test at one level** (see the module doc). -/
def stripG (tp : Poly K) (α : Frac K) : Option (Option (Frac K × Poly K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  let d := α.1.den
  let a := CPolynomial.modU α.1.num d
  let Dd := Poly.polyDM tp d
  if 0 < (CPolynomial.gcdU d Dd).natDegree then some none else
  let z₁ : Option (Frac K) :=
    if d.natDegree = 0 then some 1 else
    match readMonic (rtResultantF a Dd d) with
    | none => none
    | some Rm =>
      let Rq := sqfreeQ Rm
      let fast := Poly.fastRationalRoots Rq
      let rts := if fast.length = Rq.natDegree then fast else Poly.rationalRoots Rq
      if rts.length ≠ Rq.natDegree ∨ rts.any (fun m => m.den ≠ 1) then none else
      some (rts.foldl (fun acc (m : ℚ) =>
        acc * ofP (CPolynomial.gcdU d (a - CPolynomial.C (m : K) * Dd)) ^ m.num) 1)
  match z₁ with
  | none => some none
  | some z₁ =>
    match asPoly (α - z₁′ / z₁) with
    | some r => some (some (z₁, r))
    | none => none

/-- **Lemma 7.3.1's candidate** (p.251–253) for `α = m·η + Dv/v`, `m ∈ ℤ`, at a level with
`Dt = tp`, `δ(t) ≤ 1` (`special`: the special polynomials are the powers of `t`; `exact`: `Dv/v`
has no polynomial part, as at `ℚ(x)`).
* `some (some M)`: every solution has `m = M`;
* `some none`: there is no solution;
* `none`: p.253's "failed". -/
def candG (exact special : Bool) (tp : Poly K) (η α : Frac K) : Option (Option ℤ) :=
  let d := α.1.den
  let e := η.1.den
  let p := CPolynomial.divR α.1.num d
  let q := CPolynomial.divR η.1.num e
  let C := max p.natDegree q.natDegree
  -- the polynomial parts: `p − m·q` has degree `≤ 0` (`= 0`, i.e. vanishes, with `exact`)
  let lo := if exact then 0 else 1
  if (exact ∧ q ≠ 0) ∨ 0 < q.natDegree then
    let s := q.leadingCoeff⁻¹ * p.coeff q.natDegree
    if (List.range (C + 1)).all (fun i => decide (i < lo) || decide (p.coeff i = s * q.coeff i))
    then some (intOfG s) else some none
  else if (exact ∧ p ≠ 0) ∨ 0 < p.natDegree then some none
  else
    -- `l·α ≡ m·l·η (mod l_s·gcd(l_n, D l_n))`
    let l := Run.lcmX d e
    let k := if special then ordX l else 0
    let ls : Poly K := CPolynomial.X ^ k
    let ln := CPolynomial.divR l ls
    let z := ls * CPolynomial.gcdU ln (Poly.polyDM tp ln)
    if z.natDegree = 0 then none else
    match asPoly (ofP l * α), asPoly (ofP l * η) with
    | some lu, some lw =>
      let r1 := CPolynomial.modU lu z
      let r2 := CPolynomial.modU lw z
      match (List.range z.natDegree).find? (fun i => r2.coeff i ≠ 0) with
      | none => none
      | some i =>
        let s := (r2.coeff i)⁻¹ * r1.coeff i
        if r1 = CPolynomial.C s * r2 then some (intOfG s) else some none
    | _, _ => none

end Risch.Exp
