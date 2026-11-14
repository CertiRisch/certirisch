import Risch.Jac.Cantor
import Risch.Tor.Run
import Risch.Rational.RationalRoots
import Mathlib.Data.Nat.Squarefree

/-!
# ADR 0023's definitions J4–J12 (signed off 2026-11-12, v3 final), verbatim

The residue class, the shift menu, the certificate, the checks, the bounded search, the run, and the
meaning; with the two proved helpers the statements use (`checkCurve_of_checkRes`,
`checkCurve_of_checkJac`). J1–J3 are in `Risch/Jac/Cantor.lean`.
-/

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly

/-! ## J4–J6: the curve over `ℚ(√d)`, the residue divisor class, the shift menu -/

/-- `P` (a level-0 polynomial) over `ℚ(√d)`. -/
def polyQF (d : ℚ) [Fact (¬ IsSquare d)] (P : Lvl 0) : Poly (QF d) :=
  ((List.range (pdeg P + 1)).map fun i =>
    CPolynomial.C ((pcoeff P i : ℚ) : QF d) * CPolynomial.X ^ i).sum

/-- `P` over `ℚ`. -/
def polyQ (P : Lvl 0) : Poly ℚ :=
  ((List.range (pdeg P + 1)).map fun i => CPolynomial.C (pcoeff P i) * CPolynomial.X ^ i).sum

/-- The genus `g = (deg P − 1)/2`. -/
def genus (P : Lvl 0) : ℕ := (pdeg P - 1) / 2

/-- **J4.** The residue divisor class `D = Σᵢ nᵢ([Pᵢ] − [ιPᵢ]) ~ Σᵢ 2nᵢ([Pᵢ] − ∞)`, computed from
ADR 0020's places `(αᵢ, βᵢ, nᵢ)` by Cantor over `ℚ(√d)`. -/
def resDiv (P : Lvl 0) (c : TorCert) [Fact (¬ IsSquare c.d)] : MP (QF c.d) :=
  let g := genus P
  let PQ := polyQF c.d P
  c.places.foldl (fun acc pl =>
    cadd g PQ acc (czsmul g PQ ⟨CPolynomial.X - CPolynomial.C pl.α, CPolynomial.C pl.β⟩ (2 * pl.n)))
    MP.zero

/-- **J5.** The shift menu, computed from `P` (rule 9c): `0`, then the 2-torsion classes
`(x − r, 0)` of the rational roots `r` of `P`: `0` if `P(0) = 0`, and `Poly.rationalRoots` (sound:
every listed `r` is a root; complete only when `P(0) ≠ 0`, hence the explicit `0`). -/
def shiftMenu (d : ℚ) [Fact (¬ IsSquare d)] (P : Lvl 0) : List (MP (QF d)) :=
  let roots := ((if (polyQ P).eval 0 = 0 then [(0 : ℚ)] else []) ++
    Poly.rationalRoots (polyQ P)).dedup
  MP.zero :: (roots.map fun r =>
    (⟨CPolynomial.X - CPolynomial.C ((r : ℚ) : QF d), 0⟩ : MP (QF d)))

/-- **J6.** The witnesses of the non-torsion part (rule 9c: witnesses only). -/
structure JacPrime where
  /-- an odd prime of good reduction -/
  p : ℕ
  /-- `s² ≡ d (mod p)`: the degree-1 `𝔭` (`√d ↦ s`) -/
  s : ℕ
  /-- the base multiple -/
  k : ℕ
  /-- the order of `D mod 𝔭` (any `m ≥ 1` whose check passes; not trusted) -/
  m : ℕ
  /-- the index into `shiftMenu` -/
  shift : ℕ

/-- **J6.** The certificate: ADR 0020's residue witnesses (`res.pr`, genus 1's prime, is unused)
and the non-torsion witnesses. -/
structure JacCert where
  res : TorCert
  jp : JacPrime

/-! ## J7–J9: reduction mod `𝔭`, admissibility, the checks -/

/-- **J7.** `a + b√d ↦ a + b·s (mod p)`, if `a`, `b` are `p`-integral. -/
def redQF {d : ℚ} (p s : ℕ) (z : QF d) : Option (ZMod p) :=
  if pInt p z.re && pInt p z.im then some (modP p z.re + modP p z.im * (s : ZMod p)) else none

/-- **J7.** A polynomial's coefficients mod `𝔭` (`none` if one is not `p`-integral). -/
def redCoeffs {d : ℚ} (p s : ℕ) (f : Poly (QF d)) : Option (List (ZMod p)) :=
  ((List.range (f.natDegree + 1)).map fun i => redQF p s (f.coeff i)).mapM id

/-- Horner evaluation of a coefficient list (lowest degree first). -/
def evalList {R : Type} [CommRing R] (cs : List R) (a : R) : R := cs.foldr (fun c acc => c + a * acc) 0

/-- **J8.** Admissibility of `B` mod `𝔭`: `1 ≤ d = deg u_B ≤ g`, `p`-integral, and `ū_B` has `d`
distinct roots in `F_p` (so it is squarefree and split), none a root of `P̄` (so `ū_B` is coprime
to `P̄` and the points are not Weierstrass). Root counting by brute force over `F_p`. -/
def admissible {d : ℚ} [Fact (¬ IsSquare d)] (p s g : ℕ) (Pbar : List (ZMod p)) (B : MP (QF d)) : Bool :=
  match redCoeffs p s B.u, redCoeffs p s B.v with
  | some ub, some _ =>
    let rts := (List.range p).filter fun a => evalList ub (a : ZMod p) == 0
    decide (1 ≤ B.u.natDegree) && decide (B.u.natDegree ≤ g) &&
      decide (rts.length = B.u.natDegree) &&
      rts.all fun a => evalList Pbar (a : ZMod p) != 0
  | _, _ => false

/-- **J8.** `E ≡ B mod 𝔭` (same degree, coefficientwise, both `p`-integral) and `E ≠ B`. -/
def congNe {d : ℚ} [Fact (¬ IsSquare d)] (p s : ℕ) (E B : MP (QF d)) : Bool :=
  decide (E.u.natDegree = B.u.natDegree) &&
  (match redCoeffs p s E.u, redCoeffs p s B.u, redCoeffs p s E.v, redCoeffs p s B.v with
   | some eu, some bu, some ev, some bv =>
     decide (eu = bu) &&
       (List.range (max ev.length bv.length)).all fun i => ev.getD i 0 == bv.getD i 0
   | _, _, _, _ => false) &&
  !(decide (E.u = B.u) && decide (E.v = B.v))

/-- **J9 (v3, M-1′).** Canonical residue witnesses: `d` a squarefree integer (one representative per
quadratic field), and `gcd(nᵢ) = 1` (`D` fixed up to sign; the sign is harmless: `−D` gives `ι`-images,
which `admissible`, `congNe` and `torsionOrder` do not see). Note (re-review N-2″): `decide
(Squarefree n)` evaluates in `#guard`, but the kernel cannot reduce it (`Nat.minSqFac`); a proof of
`checkRes … = true` for a concrete input uses `Nat.squarefree_iff_nodup_primeFactorsList`. -/
def canonRes (res : TorCert) : Bool :=
  decide (res.d.den = 1) && decide (Squarefree res.d.num.natAbs) &&
  ((res.places.foldl (fun a pl => Nat.gcd a pl.n.natAbs) 0) == 1)

/-- **J9 (v3, M-1′ option (a); keyed on `D`, re-review L-2″ (i)).** The residue class `D = resDiv`
is rational: every coefficient of its Mumford pair, as computed by the run, has imaginary part 0 (no
producer lever). This includes a Galois-stable `D` from irrational points. Then `B` and `E` (Cantor
over `ℚ(√d)` from `D` and a rational shift) are rational, and `d` plays no role in the certificate. -/
def ratRes (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] : Bool :=
  let D := resDiv inp.P res
  (List.range (D.u.natDegree + 1)).all (fun i => (D.u.coeff i).im == 0 && (D.v.coeff i).im == 0)

/-- **J9.** The residue part, checked before anything cites `D` (rule 9c): stage 2a's curve check,
`deg P` odd and `≥ 5`, the source, ADR 0020's residue divisor, `d` a non-square, and (v3) the
canonical form `canonRes`. -/
def checkRes (inp : HypInput) (res : TorCert) : Bool :=
  checkCurve inp res.base && decide (Odd (pdeg inp.P)) && decide (5 ≤ pdeg inp.P) &&
  checkSrcH inp && checkDivisor inp res &&
  !(decide (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ))) && canonRes res

/-- **J9.** The base divisor and the shifted multiples, computed by the run. -/
def baseB (inp : HypInput) (c : JacCert) [Fact (¬ IsSquare c.res.d)] : MP (QF c.res.d) :=
  let PQ := polyQF c.res.d inp.P
  let T := (shiftMenu c.res.d inp.P).getD c.jp.shift MP.zero
  cadd (genus inp.P) PQ (cnsmul (genus inp.P) PQ (resDiv inp.P c.res) c.jp.k) T

/-- **J9.** `E = red((k+m)D + T)`. -/
def baseE (inp : HypInput) (c : JacCert) [Fact (¬ IsSquare c.res.d)] : MP (QF c.res.d) :=
  let PQ := polyQF c.res.d inp.P
  let T := (shiftMenu c.res.d inp.P).getD c.jp.shift MP.zero
  cadd (genus inp.P) PQ (cnsmul (genus inp.P) PQ (resDiv inp.P c.res) (c.jp.k + c.jp.m)) T

/-- **J9.** The prime: `p` an odd prime; unless the residue data are rational (v3, M-1′ (a)):
`p ∤ d`, `s² ≡ d`; `P` `p`-integral with `lc(P)` a unit
mod `p` (so `deg P̄ = 2g + 1` is odd, as V7 needs; good reduction is **not** required, v2 M-4),
`m ≥ 1`, the shift in the menu, `B` admissible, `E ≡ B`, `E ≠ B`. -/
def checkJacPrime (inp : HypInput) (c : JacCert) [Fact (¬ IsSquare c.res.d)] : Bool :=
  let p := c.jp.p
  let Pbar := (List.range (pdeg inp.P + 1)).map fun i => modP p (pcoeff inp.P i)
  decide (Nat.Prime p) && decide (p ≠ 2) &&
  (ratRes inp c.res ||
    (pInt p c.res.d && decide (modP p c.res.d ≠ 0) &&
     decide ((c.jp.s : ZMod p) ^ 2 = modP p c.res.d))) &&
  ((List.range (pdeg inp.P + 1)).all fun i => pInt p (pcoeff inp.P i)) &&
  decide (modP p (pcoeff inp.P (pdeg inp.P)) ≠ 0) &&
  decide (1 ≤ c.jp.m) && decide (c.jp.shift < (shiftMenu c.res.d inp.P).length) &&
  admissible p c.jp.s (genus inp.P) Pbar (baseB inp c) &&
  congNe p c.jp.s (baseE inp c) (baseB inp c)

/-- **J9.** The certificate: the residue part, the prime. -/
def checkJac (inp : HypInput) (c : JacCert) : Bool :=
  checkRes inp c.res &&
  if h : ¬ (IsSquare c.res.d.num ∧ IsSquare (c.res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare h
    checkJacPrime inp c
  else false

/-! ## J10–J11: the answer, the characterized `unknown`, the run -/

/-- **J10.** The producer's search record (untrusted; cited by the refusal). -/
structure SearchBounds where
  maxP : ℕ
  maxK : ℕ
  /-- the torsion enumeration's bound: `n·D` is computed for `1 ≤ n ≤ maxN` -/
  maxN : ℕ
  deriving DecidableEq, Repr

/-- **J10.** Why the genus-`g` step refused (it claims nothing). -/
inductive JacRefuse where
  /-- no residue witnesses from the producer -/
  | noResidue
  /-- the residue witnesses fail `checkRes` -/
  | badResidue
  /-- the least `1 ≤ n ≤ maxN` with `(citer g P D n).u = 1` for the computed `D`; then `n·D` is
  principal (V18), so the class's order divides `n` (computational meaning; L-1) -/
  | torsion (n : ℕ)
  /-- no `1 ≤ n ≤ maxN` has `(citer g P D n).u = 1`, and the bounded search, over every prime
  `p ≤ maxP`, every `s ∈ sqrtsFor p inp res`, every shift and every `k ≤ maxK`, **with `m` the computed
  order of `D̄` (`ordMod`, fuel `ordFuel`)**, found no passing certificate; primes where `D̄` is not
  `p`-integral or the fuel runs out are skipped (V13, V14; computational meaning; L-1, L-3′). `D` is
  the canonical residue divisor (`canonRes`: unique up to sign), so the cited search does not depend
  on the producer's choice of `d` or scaling (v3, M-1′) -/
  | noCertificate (b : SearchBounds)
  | checkFails
  deriving DecidableEq, Repr

/-- **J10.** The answer. -/
inductive JacResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : TorResult K inp)
  | notElementaryJac (c : JacCert) (h : checkJac inp c = true)
  | refused (r : TorResult K inp) (whyJ : JacRefuse)

/-- **J11.** The order of `D mod 𝔭` by Cantor over `F_p` (the search's computation of `m`;
untrusted, re-checked by `checkJac`): `firstZero`, one `cadd` per step (v2, M-5). -/
def ordMod (p g : ℕ) [Fact (Nat.Prime p)] (Pbar : Poly (ZMod p)) (Dbar : MP (ZMod p))
    (cap : ℕ) : Option ℕ :=
  firstZero g Pbar Dbar cap 0 MP.zero

/-- **J11 (v2, M-5).** The search's fuel for `ordMod`: `(⌊√p⌋ + 2)^(2g) ≥ (√p + 1)^(2g)`, the
Weil bound on `#J(F_p)` (untrusted: any fuel is sound; V14 cites the computed value). -/
def ordFuel (p g : ℕ) : ℕ := (Nat.sqrt p + 2) ^ (2 * g)

/-- **J11 (v2, M-1).** Every square root of `d` mod `p`, computed by the run: the `s < p` with
`s² ≡ d`, when `p` is odd, `d` `p`-integral and `p ∤ d` (empty for `p = 2`, a ramified or an
inert `p`). Each `s` is one degree-1 prime `𝔭` above `p`. -/
def sqrtsMod (p : ℕ) (d : ℚ) : List ℕ :=
  if decide (p ≠ 2) && pInt p d && decide (modP p d ≠ 0) then
    (List.range p).filter fun s => decide ((s : ZMod p) ^ 2 = modP p d)
  else []

/-- **J11 (v3, M-1′ (a)).** The square roots the search tries at `p`: for rational residue data
`[0]` at every odd `p` (`s` is irrelevant: `redQF` reads only real parts, which are all there is);
otherwise `sqrtsMod p d`. v3 (L-2″ (i)): "rational" is `ratRes`, keyed on the computed `D`. -/
def sqrtsFor (p : ℕ) (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] : List ℕ :=
  if ratRes inp res then (if p ≠ 2 then [0] else []) else sqrtsMod p res.d

/-- **J11.** `P mod p` as a polynomial over `F_p`. -/
def pbarPoly (p : ℕ) [Fact (Nat.Prime p)] (P : Lvl 0) : Poly (ZMod p) :=
  ((List.range (pdeg P + 1)).map fun i => CPolynomial.C (modP p (pcoeff P i)) * CPolynomial.X ^ i).sum

/-- **J11.** The torsion enumeration (complete within its bound, no theorem needed): the least
`1 ≤ n ≤ maxN` with `(citer g P D n).u = 1`, computed exactly over `ℚ(√d)` by one `cadd` per step
(v2, M-5). -/
def torsionOrder (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] (maxN : ℕ) : Option ℕ :=
  firstZero (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) maxN 0 MP.zero

/-- Reduce a Mumford pair mod `𝔭` to a pair over `F_p` (none if not `p`-integral). -/
def redMP {d : ℚ} [Fact (¬ IsSquare d)] (p s : ℕ) [Fact (Nat.Prime p)] (D : MP (QF d)) : Option (MP (ZMod p)) :=
  match redCoeffs p s D.u, redCoeffs p s D.v with
  | some cu, some cv =>
    some ⟨((List.range cu.length).map fun i => CPolynomial.C (cu.getD i 0) * CPolynomial.X ^ i).sum,
          ((List.range cv.length).map fun i => CPolynomial.C (cv.getD i 0) * CPolynomial.X ^ i).sum⟩
  | _, _ => none

/-- **J11.** The bounded search (a provenance body, rule 9c: everything but the residue witnesses
is computed; v2, M-1: the run computes every `s` itself): primes `p ≤ maxP`, every `s ∈ sqrtsMod p d`
(both degree-1 primes above a split `p`), `m` from `ordMod` with fuel `ordFuel`, every shift,
`k ≤ maxK`. v3: the square roots are `sqrtsFor p inp res` (every odd `p` with `s = 0` when `D` is
rational). -/
def searchJac (b : SearchBounds) (inp : HypInput) (res : TorCert) : Option JacCert :=
  if hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) then
  haveI := QF.fact_not_isSquare hd
  ((List.range (b.maxP + 1)).filter Nat.Prime).findSome? fun p =>
    if hp : Nat.Prime p then
      haveI : Fact (Nat.Prime p) := ⟨hp⟩
      (sqrtsFor p inp res).findSome? fun s =>
        match redMP p s (resDiv inp.P res) with
        | none => none
        | some Dbar =>
          match ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuel p (genus inp.P)) with
          | none => none
          | some m =>
            ((List.range (shiftMenu res.d inp.P).length).flatMap fun t =>
              (List.range (b.maxK + 1)).map fun k => (⟨res, ⟨p, s, k, m, t⟩⟩ : JacCert)).find?
              fun c => checkJac inp c
    else none
  else none

/-- **J11.** The run: ADR 0020's `rischTor` first (unchanged); on its refusals, the residue
witnesses `prodR` (checked by `checkRes` before `D` is used), the torsion enumeration
`torsionOrder`, then the bounded search `searchJac b` (v2: no producer for `s`). -/
def rischJac {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds)
    (inp : HypInput) : JacResult K inp :=
  match rischTor prodA prodL prodK prodT inp with
  | r@(.refused ..) =>
    match prodR inp with
    | none => .refused r .noResidue
    | some res =>
      if checkRes inp res then
        if hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) then
          haveI := QF.fact_not_isSquare hd
          match torsionOrder inp res b.maxN with
          | some n => .refused r (.torsion n)
          | none =>
            match searchJac b inp res with
            | none => .refused r (.noCertificate b)
            | some c =>
              if h : checkJac inp c = true then .notElementaryJac c h else .refused r .checkFails
        else .refused r .badResidue
      else .refused r .badResidue
  | r => .base r

/-! ## J12: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **J12.** `notElementaryJac`: the source names no generator and has no elementary integral,
with any constants (ADR 0011's E7, as ADR 0020's T7). Refusals claim nothing. -/
def JacResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : JacResult K inp → Prop
  | .base r => r.Holds R
  | .notElementaryJac .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## The divisor language over `C` (model-free; for the statements) -/

/-- **J12.** The point of a place: `(s(0), y(0))` for a finite place, `none` at `∞`. -/
noncomputable def ptcG {inp : HypInput} (q : Place inp C) : Option (C × C) :=
  if 0 ≤ q.s.order then some (q.s.coeff 0, q.yp.coeff 0) else none

/-- **J12.** `h` has divisor `D` (at the used places of stage 2a's family; model-free version of
ADR 0020's `HasDiv`). -/
def HasDivG {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) (h : L) (D : Option (C × C) → ℤ) : Prop :=
  h ≠ 0 ∧ ∀ q : Place inp C, IsUsed hc q → (q.phi hc R h).order = D (ptcG q)

open Classical in
/-- **J12.** The divisor of a Mumford pair over `ℚ(√d)`, through `σ : ℚ(√d) → C`:
`Σ_{u(a)=0} mult_a(u)·[(a, v(a))] − deg u·[∞]`. -/
noncomputable def mpDiv {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C) (D : MP (QF d)) :
    Option (C × C) → ℤ
  | none => -(D.u.natDegree : ℤ)
  | some (a, b) =>
    let uC := (CPolynomial.toPoly D.u).map σ
    let vC := (CPolynomial.toPoly D.v).map σ
    if uC.eval a = 0 ∧ vC.eval a = b then (Polynomial.rootMultiplicity a uC : ℤ) else 0

section Helpers

open Classical

/-- The curve check inside `checkRes` (a proved helper used by the statements). -/
theorem checkCurve_of_checkRes {inp : HypInput} {res : TorCert} (h : checkRes inp res = true) :
    checkCurve inp res.base = true := by
  simp only [checkRes, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1

/-- The curve check inside `checkJac` (a proved helper used by the statements). -/
theorem checkCurve_of_checkJac {inp : HypInput} {c : JacCert} (h : checkJac inp c = true) :
    checkCurve inp c.res.base = true := by
  simp only [checkJac, checkRes, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1

end Helpers

end Risch.Jac
