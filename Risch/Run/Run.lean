import Risch.Run.Residue
import Risch.Run.S14
import Risch.Rational.FastRoots
import Risch.Run.ToRat
import Risch.Run.FastResultant
import Risch.Rational.SubresPRS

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

/-! ## The log-part producer (unverified; root sums are checked by the run)

`ToRat` (the rational reader) is in `Risch/Run/ToRat.lean`. -/

section Producer

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Reduction modulo `R` in `K[z]`. -/
def eRed (RK e : Poly K) : Poly K := CPolynomial.modU e RK

/-- An inverse modulo `R` (`none` at a zero divisor). -/
def eInv (RK e : Poly K) : Option (Poly K) :=
  let x := xgcdUFuel (e.val.size + RK.val.size + 1) e RK 1 0 0 1
  if x.1 ≠ 0 ∧ x.1.natDegree = 0 then some (eRed RK (CPolynomial.C (x.1.coeff 0)⁻¹ * x.2.1))
  else none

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

/-! ### The (b′) producer (ADR 0005 P10c status 7, signed off): dynamic evaluation -/

/-- `R` made monic (`0` stays `0`). -/
def monicQ (R : Poly ℚ) : Poly ℚ := CPolynomial.C R.leadingCoeff⁻¹ * R

/-- **Factor witness check** (P10.9 L-2): every factor nonconstant, and the product of the factors
made monic is `rest`. A failed check discards the witness. -/
def factorWitnessOk (rest : Poly ℚ) (Rs : List (Poly ℚ)) : Bool :=
  decide (Rs ≠ []) && Rs.all (fun Ri => decide (1 ≤ Ri.natDegree)) &&
    decide ((Rs.map monicQ).prod = rest)

/-- The factors used: the checked witness made monic, else `[rest]`. -/
def factorsOf (rest : Poly ℚ) (Rs : List (Poly ℚ)) : List (Poly ℚ) :=
  if factorWitnessOk rest Rs then Rs.map monicQ else [rest]

/-- The product of the linear factors of the rational roots. -/
def linQ (rts : List ℚ) : Poly ℚ :=
  rts.foldr (fun c acc => acc * (CPolynomial.X - CPolynomial.C c)) 1

/-- What is left of `Rq` after its rational roots. -/
def restQ (Rq : Poly ℚ) : Poly ℚ := CPolynomial.divR Rq (linQ (Poly.fastRationalRoots Rq))

/-- The monic part of `R`, read in `ℚ[z]` (`none` if a coefficient is not read). -/
def readMonic [ToRat K] (R : Poly K) : Option (Poly ℚ) :=
  let cs := (List.range (R.natDegree + 1)).map fun i => ToRat.toRat? (R.coeff i / R.leadingCoeff)
  if cs.any Option.isNone then none else
    some (CPolynomial.ofArray (cs.map fun c => c.getD 0).toArray)

/-- The result of a unit test. -/
inductive UnitTest (K : Type) [Field K] [DecidableEq K] where
  | unit (inv : Poly K)
  | split (G H : Poly ℚ)
  | fail

/-- **The unit test** (`c` reduced modulo `R`): an extended gcd of `c` and `R` in `K[z]`. A constant
gcd gives an inverse, **checked**; a non-constant gcd is made monic, read in `ℚ[z]`, and **checked**
(L-3) to be a proper monic divisor with its cofactor. Anything else is `fail`. -/
def unitTest [ToRat K] (R : Poly ℚ) (c : Poly K) : UnitTest K :=
  let RK := toK K R
  let x := xgcdUFuel (c.val.size + RK.val.size + 1) c RK 1 0 0 1
  if x.1 = 0 then .fail else
  if x.1.natDegree = 0 then
    let inv := eRed RK (CPolynomial.C (x.1.coeff 0)⁻¹ * x.2.1)
    if eRed RK (c * inv) = 1 then .unit inv else .fail
  else
    let gm := CPolynomial.C x.1.leadingCoeff⁻¹ * x.1
    match readMonic gm with
    | none => .fail
    | some G =>
      let H := CPolynomial.divR R G
      if G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R then
        .split G H
      else .fail

/-- The result of a dynamic-evaluation step: a value, or the first split met. -/
inductive DynGcd (K : Type) [Field K] [DecidableEq K] where
  | gcd (S : List (Poly K))
  | split (G H : Poly ℚ)
  | fail

/-- The remainder of `p` by `q` over `K[z]/(R)`, leading coefficients unit-tested. -/
def dynRem [ToRat K] (R : Poly ℚ) : ℕ → List (Poly K) → List (Poly K) → DynGcd K
  | 0, _, _ => .fail
  | fuel + 1, p, q =>
    let p := tTrim p
    let q := tTrim q
    if p.length < q.length then .gcd p else
    match q.getLast? with
    | none => .fail
    | some lq =>
      match unitTest R lq with
      | .unit li =>
        let c := eRed (toK K R) (p.getLastD 0 * li)
        dynRem R fuel (tSubShift (toK K R) p q c (p.length - q.length)).dropLast q
      | .split G H => .split G H
      | .fail => .fail

/-- **Euclid in `(K[z]/(R))[t]`** with unit-tested leading coefficients: the gcd made monic, or the
first split. -/
def dynGcd [ToRat K] (R : Poly ℚ) : ℕ → List (Poly K) → List (Poly K) → DynGcd K
  | 0, _, _ => .fail
  | fuel + 1, p, q =>
    let q := tTrim q
    if q = [] then
      let p := tTrim p
      match p.getLast? with
      | none => .fail
      | some lp =>
        match unitTest R lp with
        | .unit li => .gcd (p.map fun x => eRed (toK K R) (x * li))
        | .split G H => .split G H
        | .fail => .fail
    else
      match dynRem R (p.length + 1) p q with
      | .gcd r => dynGcd R fuel q r
      | .split G H => .split G H
      | .fail => .fail

variable [Differential K]

/-- D5's evidence for a gcd `S` over `K[z]/(R)` (the second half of `rootSumX`). -/
def rootSumOfS (η₀ : K) (R : Poly ℚ) (S : List (Poly K)) : Option (RootSumG (Frac K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let SF := tToZ S R.natDegree
  let RF := toK (Frac K) R
  let x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1
  let y := xgcdUFuel (R.val.size + R.val.size + 1) R (CPolynomial.derivative R) 1 0 0 1
  if x.1 = 0 ∨ x.1.natDegree ≠ 0 ∨ y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
  let P := CPolynomial.X * dz SF * x.2.1
  some ⟨R, SF, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
    x.2.1, x.1.coeff 0, -x.2.2, 1, CPolynomial.modU P RF, CPolynomial.divR P RF⟩

/-- **The (b′) root sums**: dynamic evaluation on `R`; on a split, recurse on both factors (fuel is
the split depth; `deg R ≤ fuel` suffices). -/
def rootSumsB [ToRat K] (η₀ : K) (a B d : Poly K) : ℕ → Poly ℚ → Option (List (RootSumG (Frac K)))
  | 0, _ => none
  | fuel + 1, R =>
    match dynGcd R (d.natDegree + 2) (tConst d) (tRT (toK K R) a B) with
    | .gcd S => (rootSumOfS η₀ R S).map fun rs => [rs]
    | .split G H =>
      match rootSumsB η₀ a B d fuel G, rootSumsB η₀ a B d fuel H with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
    | .fail => none

/-- **The (b′) log part**: rational residues, then `rootSumsB` on each checked factor of `rest`. -/
def logPartB [ToRat K] (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K) :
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
    ((factorsOf rest (Rs rest)).mapM fun Ri => rootSumsB η₀ a B d Ri.natDegree Ri).map
      fun rss => (logs, rss.flatten)

/-! ### The fast root-sum path (lead 2026-11-04, ADR 0005 P11.13 item 4)

**Unverified.** `S = gcd_t(d, a − z·B)` over `K[z]/(Rᵢ)` from the **subresultant PRS** of `d` and
`a − z·B` over `K[z]` (Collins), whose coefficients are minors and do not swell as Euclid's over
`K[z]/(R)` does (`dynGcd`, ADR "P10c status 13"). The member of `t`-degree `m` (the multiplicity of
`Rᵢ` in `R`: Lazard–Rioboo–Trager) is reduced mod `Rᵢ` and made monic. `logStageB` uses the result
only if every root sum passes `rootOkG` and the remainder is a polynomial; otherwise it falls back
to `logPartB` (`dynGcd`), on which the totality proofs rest. Nothing here is proved. -/

/-- The multiplicity of `Rᵢ` in `R` (exact divisions, at most `deg R`). -/
def multIn (R : Poly K) (Ri : Poly K) : ℕ := Id.run do
  let mut m := 0
  let mut r := R
  for _ in List.range (R.natDegree + 1) do
    if Ri.natDegree = 0 ∨ r = 0 ∨ CPolynomial.modU r Ri ≠ 0 then break
    r := CPolynomial.divR r Ri
    m := m + 1
  return m

/-- `p / s` over `K[z]/(R)`, for `s` monic in `t` (lists little-endian in `t`): the quotient and the remainder
(unverified; ADR 0039 amendment F). -/
def tDivMonic (RK : Poly K) (p s : List (Poly K)) : List (Poly K) × List (Poly K) := Id.run do
  let s := tTrim s
  let ds := s.length - 1
  let mut r := tTrim p
  let mut q : Array (Poly K) := Array.replicate (r.length - ds) 0
  for _ in List.range (p.length + 1) do
    if r.length < s.length then break
    let k := r.length - s.length
    let c := r.getD (r.length - 1) 0
    q := q.set! k c
    r := tTrim (tSubShift RK r s c k)
  return (q.toList, r)

/-- The fast root sum's evidence for `S` (ADR 0039 amendment F): `S`, `A`, `B`, `Q`, `g`, `H` of a root sum. -/
structure FastEv (L : Type*) [Field L] where
  S : Poly L
  A : Poly L
  B : L
  Q : Poly L
  g : Poly L
  H : Poly L

/-- **The fast root sum's evidence** (ADR 0039 amendment F, 2026-12-21; unverified, shared by the four fast root
sums `rootSumF`, `rootSumFK`, `rootSumFT`, `rootSumFTK`; `tp` is the derivation of `t`, `C η₀` at a log level):
for `S` monic in `t` over `K[z]/(R)` (`RK` is `R` over `K`, `RF` over `K(t)`, `r = deg R`),
`A = d / S` by exact division over `K[z]/(R)` (`none` if the remainder is nonzero) and `B = d`, so `S·A ≡ B`
modulo `R` with `A` a polynomial in `t`; then `Q = (S·A − B)/R`, and `g`, `H` as `rootSumOfS` computes them.
`rootSumOfS` found `A` as `B·S⁻¹` modulo `R` by extended Euclid over `K(t)`, whose coefficients swell (debt
2026-12-19-trig-t0-slow); `rootSumOfS` itself is unchanged (the tail `logPartB` uses it). -/
def fastEvid (tp : Poly K) (RK : Poly K) (RF : Poly (Frac K)) (r : ℕ) (d : Poly K) (S : List (Poly K)) :
    Option (FastEv (Frac K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  let qr := tDivMonic RK (tConst d) S
  if !qr.2.isEmpty then none else
  let SF := tToZ S r
  let AF := tToZ qr.1 r
  let Bk : Frac K := Frac.mk (RatFn.ofPoly d)
  let P := CPolynomial.X * dz SF * AF
  some ⟨SF, AF, Bk, CPolynomial.divR (SF * AF - CPolynomial.C Bk) RF, CPolynomial.modU P RF,
    CPolynomial.divR P RF⟩

/-- **The fast root sum** for one factor `Rᵢ` (unverified; `none` on any failure). Its evidence is
`fastEvid`'s (ADR 0039 amendment F); `u`, `v` are `R`'s Bézout pair, as in `rootSumOfS`. -/
def rootSumF (η₀ : K) (a B d R : Poly K) (Ri : Poly ℚ) :
    Option (RootSumG (Frac K)) :=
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
      (fastEvid (CPolynomial.C η₀) RK (toK (Frac K) Ri) Ri.natDegree d (Gr.map fun e => eRed RK (e * li))).map fun w =>
        ⟨Ri, w.S, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
          w.A, w.B, w.Q, 1, w.g, w.H⟩

/-- **The fast log part** (unverified): `logPartB`'s rational logs, and `rootSumF` per factor. -/
def logPartF [ToRat K] (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ))
    (a B d R : Poly K) : Option (List (ℚ × Frac K) × List (RootSumG (Frac K))) :=
  match readMonic R with
  | none => none
  | some Rm =>
    let Rq := sqfreeQ Rm
    let rts := Poly.fastRationalRoots Rq
    let logs : List (ℚ × Frac K) := rts.map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (c : K) * B))))
    let rest := restQ Rq
    if rest.natDegree = 0 then some (logs, []) else
    ((factorsOf rest (Rs rest)).mapM fun Ri => rootSumF η₀ a B d R Ri).map fun rss => (logs, rss)

/-- `logInputs` from a Hermite result computed once (status 16, option (B); `logInputs` is this
applied to `hermiteReduceM`, by definition). -/
def logInputsH [FastResultant K] (η₀ : K) (ghr : RatFn K × RatFn K × RatFn K) :
    Poly K × Poly K × Poly K × Poly K :=
  let η : Poly K := CPolynomial.C η₀
  let qad := residueInputsX ghr.2.1
  let B := Poly.polyDM η qad.2.2
  (qad.2.1, B, qad.2.2, rtResultantF qad.2.1 B qad.2.2)

/-- The stage's data `(a, B, d, R)`. The resultant is computed by `rtResultantF`
(`FastResultant`; equal to `rtResultantM` by `rtResultantF_eq`, "P10c status 13"). -/
def logInputs [FastResultant K] (η₀ : K) (f : Frac K) : Poly K × Poly K × Poly K × Poly K :=
  logInputsH η₀ (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1)

/-- `logRem` with `v₀` computed once (status 16, (B); `logRem` is this, by definition). -/
def logRemH (η₀ : K) (f v₀ : Frac K) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K))) : Frac K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum - (roots.map contribG).sum

/-- The remainder after Hermite and the log part. -/
def logRem (η₀ : K) (f : Frac K) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K))) :
    Frac K :=
  logRemH η₀ f (Frac.mk (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).1) logs roots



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
  [FastResultant K]

/-- The result of the stages before IPP. -/
inductive LogRes (K : Type) [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K))) (p : Poly K)
  | no
  | err

/-- `logStageTail` with `logInputs` and `v₀` from one Hermite run (status 16, (B)). -/
def logStageTailH (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    (I : Poly K × Poly K × Poly K × Poly K) (v₀ : Frac K) : LogRes K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  match logPartB η₀ Rs I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => .err
  | some (logs, roots) =>
    if roots.all rootOkG = false then .err else
    match ippEntryX (logRemH η₀ f v₀ logs roots).1 with
    | none => .err
    | some p => .ok v₀ logs roots p

/-- The log part by the proved (b′) producer `logPartB`, then the checks (the body of `logStageB`
before the fast path; P10c status 7). -/
def logStageTail (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) : LogRes K :=
  logStageTailH η₀ Rs f (logInputs η₀ f) (Frac.mk (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).1)

/- **The fast path** (P11.13 item 4; unverified producer `logPartF`): its result is used only if
every root sum passes `rootOkG` and the remainder is a polynomial, i.e. only as an `ok`. -/
/-- `logStageFast` with `logInputs` and `v₀` from one Hermite run (status 16, (B)). -/
def logStageFastH (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    (I : Poly K × Poly K × Poly K × Poly K) (v₀ : Frac K) : Option (LogRes K) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  match logPartF η₀ Rs I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => none
  | some (logs, roots) =>
    if roots.all rootOkG = false then none else
    match ippEntryX (logRemH η₀ f v₀ logs roots).1 with
    | none => none
    | some p => some (.ok v₀ logs roots p)

/-- **The fast path** (P11.13 item 4), from `logInputs` and `hermiteReduceM`. -/
def logStageFast (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) : Option (LogRes K) :=
  logStageFastH η₀ Rs f (logInputs η₀ f) (Frac.mk (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).1)


/-- What an accepted fast result is. -/
theorem logStageFast_spec (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) (r : LogRes K)
    (h : logStageFast η₀ Rs f = some r) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
    ∃ logs roots p, r = .ok (Frac.mk (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).1) logs roots p ∧
      logPartF η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
        (logInputs η₀ f).2.2.2 = some (logs, roots) ∧
      (∀ rs ∈ roots, rootOkG rs = true) ∧ ippEntryX (logRem η₀ f logs roots).1 = some p := by
  unfold logStageFast logStageFastH at h
  split at h
  · cases h
  · rename_i logs roots hp
    split_ifs at h with hr
    split at h
    · cases h
    · rename_i p hpe
      cases h
      refine ⟨logs, roots, p, rfl, hp, ?_, hpe⟩
      simpa using hr

/- **Hermite, the residue exit, the log part and the IPP entry** (ADR 0005 P10c status 7, signed off;
the fast path in front, P11.13 item 4): `Rs` is the factor source (any; checked by
`factorWitnessOk`). The fast result is used only as an `ok` that passed the checks; otherwise
`logStageTail`, the signed-off body. -/
/-- `logStageB` from one Hermite run (status 16, (B)): `logInputs`, the fast path, the fallback
and `v₀` all share `ghr`, so the normalization of `f` inside Hermite runs once, not three times.
`logStageB` is this applied to `hermiteReduceM`, by definition. -/
def logStageBH (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    (ghr : RatFn K × RatFn K × RatFn K) : LogRes K :=
  let I := logInputsH η₀ ghr
  let v₀ := Frac.mk ghr.1
  if 0 < I.2.2.1.natDegree ∧ monicConstB I.2.2.2 = false then .no else
  match logStageFastH η₀ Rs f I v₀ with
  | some r => r
  | none => logStageTailH η₀ Rs f I v₀

def logStageB (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) : LogRes K :=
  logStageBH η₀ Rs f (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1)

/-- `logStageB` unfolded, in terms of the one-Hermite pieces (for proofs). -/
theorem logStageB_eq (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) :
    logStageB η₀ Rs f =
      if 0 < (logInputs η₀ f).2.2.1.natDegree ∧ monicConstB (logInputs η₀ f).2.2.2 = false then .no
      else match logStageFast η₀ Rs f with
        | some r => r
        | none => logStageTail η₀ Rs f := rfl

/-- **The stages before IPP** (P10c: `logStageB` with the trivial factor source `[rest]`, P10.7). -/
def logStage (η₀ : K) (f : Frac K) : LogRes K := logStageB η₀ (fun R => [R]) f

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

/-- Is every step a logarithm (decided). -/
def _root_.Risch.Tower.isLogB : {n : ℕ} → Tower n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => T.isLogB
  | _, .snoc _ (.exp _) => false

theorem _root_.Risch.Tower.isLogB_iff : {n : ℕ} → (T : Tower n) → (T.isLogB = true ↔ T.IsLogTower)
  | 0, .base => by simp [Tower.isLogB, Tower.IsLogTower, TowerK.IsLogTower]
  | _, .snoc T (.log _ _) => by
    simp only [Tower.isLogB, Tower.IsLogTower]; exact Tower.isLogB_iff T
  | _, .snoc _ (.exp _) => by simp [Tower.isLogB, Tower.IsLogTower, TowerK.IsLogTower]

/-- **The run on a tower** (log steps; an exp step is not yet implemented). -/
def runX : {n : ℕ} → (T : Tower n) → Lvl n → RunResG (Lvl n)
  | 0, .base, f => baseRun f
  | _, .snoc T (.log u _), f =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    stepRunG (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (runX T) f
  | _, .snoc _ (.exp _), _ => .notYetImplemented

end Risch.Run
