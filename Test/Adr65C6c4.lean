import Risch.GC.C6c.CompPrin
import Risch.GC.C6c.PrinPrec
import Risch.GC.C6.C5c.Torsion
import Risch.GC.C6.C5c5.Transfer
import Risch.GC.C5c.RiemannIneq
import Risch.Fac.Rabin
import Risch.Fac.BerlekampSplit
import Risch.NumField.Subset
import Risch.GC.R2Accept
import Risch.GC.C6.Search
import Risch.K0.G5Compat
import Risch.GC.C6c.SemLiouDeg
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6a.Taylor
import Risch.GC.C6a.TaylorEq
import Risch.GC.C6a.Flatten
import Risch.AlgC.F2.Factor
import Risch.Linear.Solve
import Risch.G5.K.ServiceQ
import Risch.NumField.ServiceNF
import Risch.GC.C6c4.Defs
import Risch.GC.C6c4.BaseNF

/-!
# ADR 0065 C6c-4: probes (checklist items 2, 3, 5; rules 9, 9b)

The probe sections of the signed draft v1's `Probes.lean` (`~/scratch/adr65/c6c/d4/frozen-v1/`, sha256 `842e43e4…`),
unchanged, on the built definitions (`Risch.GC.C6c4.Defs`, with C6c-3's from `Risch.GC.C6c3.Defs`): 23 `#guard`s.

Negative control: the draft's `ProbesNeg.lean` flips (`firstP Im 3 5 id 10 == some 5`, the `y_A + 1` base-point
forgery accepted) on this file give exactly two errors (scratch, `~/scratch/adr65/c6c/b4/`).
-/

set_option autoImplicit false

/-! # Probes (checklist items 2, 3, 5; rules 9, 9b) -/

namespace C6c4Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open Risch.GC.K (DegOnePrime degOnePrimeQ leftInvPK)
open Risch.GC.C5b.OverK (checkTubeK checkSepK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (taylorCKc)

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def X : PQ := CPolynomial.X
/-- `y² = x³ + 1` (genus 1; `P = (0, 1)` has order 3). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
/-- `y² = x³ − 2` (genus 1, rank 1; `P = (3, 5)` has infinite order). -/
def Cm : Curve := ⟨2, [-(X ^ 3) + 2, 0]⟩
def Ie : AlgInput := ⟨Ce, [0, 1], X⟩
def Im : AlgInput := ⟨Cm, [0, 1], X - 3⟩

/-- `(baseCheckC, [(p_b, primeTestC … b) | b ∈ bs])` over `K = K′ = ℚ`, `ι = id`, `D′ = degOnePrimeQ`, `k = 1`, on
`inp`'s ℚ residue divisor (multiplicities transformed by `f`), at the base point `(xA, yA)` with `a = aOfY`. -/
def srch (inp : AlgInput) (xA yA : ℚ) (f : Mults → Mults) (bs : List ℕ) : Option (Bool × List (ℕ × Bool)) :=
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := f (divMults (scaleOf Δ) Δ)
      let a := aOfY inp.C B xA yA
      some (baseCheckC inp.C B mc δ xA yA a, bs.map fun b =>
        ((degOnePrimeQ.find b 1).p, primeTestC degOnePrimeQ 1 (RingHom.id ℚ) inp.C B mc Bi mci Bs mcs δ s m xA yA a b))
    | none => none
  | _, _ => none

/-- The probe-only bounded search (the run's `primeSearchC` is `Nat.find`, S7): the first `b < k` passing, and its
prime. -/
def firstP (inp : AlgInput) (xA yA : ℚ) (f : Mults → Mults) (k : ℕ) : Option ℕ :=
  (srch inp xA yA f (List.range k)).bind fun r => (r.2.find? (·.2)).map (·.1)

/-- At an explicit prime `R′` (possibly forged): `[p ≠ 2, goodRedCK, redGateC, witTestAt, primeTestAt]`. -/
def parts (inp : AlgInput) (xA yA : ℚ) (R : DegOnePrime ℚ) [Fact R.p.Prime] : Option (List Bool) :=
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      let a := aOfY inp.C B xA yA
      some [R.p != 2, Risch.GC.C6.goodRedCK R inp.C B mc Bi mci δ, redGateC R inp.C B mc Bi mci Bs mcs δ s m,
        witTestAt R inp.C B mc δ xA yA a, primeTestAt (RingHom.id ℚ) R inp.C B mc Bi mci Bs mcs δ s m xA yA a]
    | none => none
  | _, _ => none

/-- Witness forgeries at `R` (rule 9b): `[tube: honest ε, ε = 0, ε = w₀ (= 1), ε = [], ε over-long;
separator: honest (θ, η), η = 0, η = 1 (also valid: (1 − ε)·1 = 1 − ε), θ = 0; left inverse: honest, L = 0,
L = [], 2·L]`. -/
def wits (inp : AlgInput) (xA yA : ℚ) (R : DegOnePrime ℚ) [Fact R.p.Prime] : Option (List Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ δ =>
    let a := aOfY inp.C B xA yA
    let n := inp.C.n
    let ε := epsC R n mc xA a
    let g := genusC δ
    let M := taylorCKc inp.C B mc xA yA δ g
    let L := leftInvC R g M
    let tube := fun e => checkTubeK R n mc xA a e
    let sep := fun th et => checkSepK R n mc xA a ε th et
    let e0 : List (ZMod R.p) := (List.range n).map fun i => if i = 0 then 1 else 0
    some [tube ε, tube (List.replicate n 0), tube e0, tube [], tube (ε ++ [0]),
      sep (thetaC R n ε) (etaC n ε), sep (thetaC R n ε) (List.replicate n 0), sep (thetaC R n ε) e0,
      sep (List.replicate n 0) (etaC n ε),
      leftInvPK R L M g, leftInvPK R (L.map (·.map fun _ => 0)) M g, leftInvPK R [] M g,
      leftInvPK R (L.map (·.map (2 * ·))) M g]
  | _ => none

/-- End to end: the search's prime (first `b < kb`), then C6c-3's order test at that same prime, `N = 1..kN`. -/
def e2e (inp : AlgInput) (xA yA : ℚ) (kb kN : ℕ) : Option (ℕ × List Bool) :=
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      let a := aOfY inp.C B xA yA
      match (List.range kb).find? (primeTestC degOnePrimeQ 1 (RingHom.id ℚ) inp.C B mc Bi mci Bs mcs δ s m xA yA a) with
      | some b =>
        haveI : Fact (degOnePrimeQ.find b 1).p.Prime := ⟨degOnePrimeQ.prime b 1⟩
        some ((degOnePrimeQ.find b 1).p,
          (List.range kN).map fun i => ordTestC (degOnePrimeQ.find b 1) inp.C B mc Bi mci Bs mcs δ s m (i + 1))
      | none => none
    | none => none
  | _, _ => none

/-- A forged prime: claims `p = 5`, everything integral, every residue `0`. -/
def Rforged : DegOnePrime ℚ := ⟨5, fun _ => true, fun _ => 0⟩
instance : Fact Rforged.p.Prime := ⟨by norm_num [Rforged]⟩

/-! Results. -/
-- (1) `y² = x³ + 1`, `y/x·dx`, base point `A = (0, 1)`: the base checks pass; p = 2 (excluded), 3 (bad
-- reduction) fail; the search answers p = 5
#guard srch Ie 0 1 id [0, 2, 3, 5] == some (true, [(2, false), (3, false), (5, true), (7, true)])
#guard firstP Ie 0 1 id 10 == some 5
-- (2) `y² = x³ − 2`, `y/(x − 3)·dx`, `A = (3, 5)`: p = 5 is skipped (good reduction, but the gate refuses and
-- 5 ∣ D(3) = 100 so the witness rows fail too); the search answers p = 7
#guard srch Im 3 5 id [0, 2, 3, 5] == some (true, [(2, false), (3, false), (5, false), (7, true)])
#guard firstP Im 3 5 id 10 == some 7
#guard parts Im 3 5 (Risch.K0.G5C.Rp 5) == some [true, true, false, false, false]
#guard parts Im 3 5 (Risch.K0.G5C.Rp 7) == some [true, true, true, true, true]
-- (3) end to end: the search's prime, then C6c-3's order there: N = 3 at p = 5 (torsion), N = 7 at p = 7
#guard e2e Ie 0 1 10 6 == some (5, [false, false, true, false, false, true])
#guard e2e Im 3 5 10 8 == some (7, [false, false, false, false, false, false, true, false])
-- (4) forged primes: bad reduction at 3; the forged record `⟨5, true, 0⟩` (fails good reduction and everything after)
-- (at 3 the witness rows pass: 3 ∤ D(0) = 4; only good reduction rejects it)
#guard parts Ie 0 1 (Risch.K0.G5C.Rp 3) == some [true, false, false, true, false]
#guard parts Ie 0 1 Rforged == some [true, false, false, false, false]
-- (5) witness forgeries at p = 5 on `Ie` and p = 7 on `Im`
#guard wits Ie 0 1 (Risch.K0.G5C.Rp 5) ==
  some [true, false, false, false, false, true, false, true, false, true, false, false, false]
#guard wits Im 3 5 (Risch.K0.G5C.Rp 7) ==
  some [true, false, false, false, false, true, false, true, false, true, false, false, false]
-- (6) a degenerate base point: `A = (−1, 0)` is a branch point (`D(−1) = 0`, `F_y = 0`): `baseCheckC` refuses
#guard (srch Ie (-1) 0 id []).map (·.1) == some false
-- a point off the curve: `(0, 2)` (`checkYA` refuses)
#guard (srch Ie 0 2 id []).map (·.1) == some false
-- (7) degenerate divisors: the zero divisor (search unchanged: p = 5); a forged divisor of nonzero degree
-- (negative multiplicities dropped): the gate refuses at every prime tried
#guard firstP Ie 0 1 (fun m => Risch.AlgC.M1.Mults.smul 0 m) 10 == some 5
#guard firstP Ie 0 1 (fun m => ⟨m.fin.map (·.map fun a => max a 0), m.inf⟩) 30 == none
-- (8) genus-0 shape: the 0 × 0 Taylor matrix has the empty left inverse
#guard leftInvPK (Risch.K0.G5C.Rp 5) (leftInvC (Risch.K0.G5C.Rp 5) 0 []) [] 0
end C6c4Probes

/-! # Probes: the extension path (base point over `K′ = NF (flatField …)`, `K = ℚ`, `P = ℚ(i)`) -/

namespace C6c4ProbesExt
open CompPoly Risch Risch.GC Risch.NumField Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord
  Risch.GC.C6c.Srch
open Risch.GC.K (DegOnePrime degOnePrimeNF)

def mi : PQ := ofList [1, 0, 1]
theorem mid : 2 ≤ mi.natDegree := by native_decide
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid (zcertOf mi) (by native_decide)

def X : PQ := CPolynomial.X
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
def Cm : Curve := ⟨2, [-(X ^ 3) + 2, 0]⟩
def Im : AlgInput := ⟨Cm, [0, 1], X - 3⟩

/-- `[baseOKNF x | x < k]` over `P = ℚ(i)`. -/
def baseList (C : Curve) (k : ℕ) : Option (List Bool) :=
  match R2.absIrrDecide C with
  | .accept B mc _ _ δ => some ((List.range k).map fun x => baseOKNF (P := Pi) C B mc δ x)
  | _ => none

/-- The extension search: the least `x` (bounded by `kx`) passing `baseOKNF`, `K′` from it, then
`[(p_b, primeTestC (degOnePrimeNF K′) 1 ι … b) | b < kb]` with `ι = embOf ∘ algebraMap ℚ (NF Pi)`, on `inp`'s ℚ
residue divisor. -/
def srchExt (inp : AlgInput) (kx kb : ℕ) : Option (ℕ × ℕ × List (ℕ × Bool)) :=
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      match (List.range kx).find? (fun x => baseOKNF (P := Pi) inp.C B mc δ x) with
      | some x =>
        let q := fibFacNF (P := Pi) inp.C x
        let f := Risch.GC.C6a.flattenNF q
        if h : Risch.GC.C6a.checkFlat q f = true then
          haveI := (Risch.GC.C6a.checkFlat_sound q f h).1
          let ι := (embOf q f h).comp (algebraMap ℚ (NF Pi))
          let yA : NF (Risch.GC.C6a.flatField f) := NF.ofCPoly f.α
          let CK := CM.mapC ι inp.C
          let BK := CM.mapB ι B
          let a := aOfY CK BK (x : NF _) yA
          some (x, f.M.natDegree, (List.range kb).map fun b =>
            (((degOnePrimeNF (Risch.GC.C6a.flatField f)).find b 1).p,
             primeTestC (degOnePrimeNF (Risch.GC.C6a.flatField f)) 1 ι inp.C B mc Bi mci Bs mcs δ s m
               (x : NF _) yA a b))
        else none
      | none => none
    | none => none
  | _, _ => none

def Ie : AlgInput := ⟨Ce, [0, 1], X⟩

/-- Base-point forgeries over `K′` at the producer's `x` (rule 9b): `[honest, y_A + 1, a with a₁ + 1, a extended by
0, x_A + 1 with the honest y_A, a]`. -/
def baseForge (C : Curve) (x : ℕ) : Option (List Bool) :=
  match R2.absIrrDecide C with
  | .accept B mc _ _ δ =>
    let q := fibFacNF (P := Pi) C x
    let f := Risch.GC.C6a.flattenNF q
    if h : Risch.GC.C6a.checkFlat q f = true then
      haveI := (Risch.GC.C6a.checkFlat_sound q f h).1
      let ι := (embOf q f h).comp (algebraMap ℚ (NF Pi))
      let yA : NF (Risch.GC.C6a.flatField f) := NF.ofCPoly f.α
      let CK := CM.mapC ι C
      let BK := CM.mapB ι B
      let mcK := CM.mapMC ι mc
      let xA : NF (Risch.GC.C6a.flatField f) := (x : NF _)
      let a := aOfY CK BK xA yA
      some [baseCheckC CK BK mcK δ xA yA a, baseCheckC CK BK mcK δ xA (yA + 1) a,
        baseCheckC CK BK mcK δ xA yA (a.set 1 (a.getD 1 0 + 1)), baseCheckC CK BK mcK δ xA yA (a ++ [0]),
        baseCheckC CK BK mcK δ (xA + 1) yA a]
    else none
  | _ => none

-- (9) the base-point producer over `K = ℚ(i)`: x = 0, 1, 2 all pass on both curves (the least is x = 0)
#guard baseList Cm 3 == some [true, true, true]
#guard baseList Ce 3 == some [true, true, true]
-- (10) the extension path, end to end (`K = ℚ`, the residue divisor over ℚ, the base point over `K′`):
-- `y² = x³ − 2` at x = 0: `y² + 2` is irreducible over ℚ(i), `K′ = ℚ(i, √2)` (deg M = 4), whose degree-one primes
-- are p ≡ 1 mod 8: the search answers 17 (then 41)
#guard srchExt Im 3 20 == some (0, 4, (List.replicate 17 (17, true)) ++ (List.replicate 3 (41, true)))
-- `y² = x³ + 1` at x = 0: `y² − 1` splits, the linear factor flattens to `K′ ≅ ℚ(i)` (deg M = 2): p ≡ 1 mod 4, 5
#guard srchExt Ie 3 4 == some (0, 2, List.replicate 4 (5, true))
-- (11) base-point forgeries over `K′`: `y_A + 1`, a perturbed `a₁`, an over-long `a`, a moved `x_A` all refused
#guard baseForge Cm 0 == some [true, false, false, false, false]
#guard baseForge Ce 0 == some [true, false, false, false, false]

end C6c4ProbesExt

/-! ## Item 8 catching tests (§28.26: survivors of the shared harness, `~/scratch/adr65/c6c/ck78/c6c4.json`) -/

namespace C6c4Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open Risch.GC.K (DegOnePrime degOnePrimeQ)

-- (12) `comapF` reads `R′` through `f` (N1, N2): `1/5` is not 5-integral, `1/3` is, with residue `2`
#guard !(comapF (RingHom.id ℚ) (Risch.K0.G5C.Rp 5)).isInt (1 / 5)
#guard (comapF (RingHom.id ℚ) (Risch.K0.G5C.Rp 5)).isInt (1 / 3)
#guard (comapF (RingHom.id ℚ) (Risch.K0.G5C.Rp 5)).res (1 / 3) == 2

/-- `primeTestC` with the service's `k` (`b = 0`): `k = 4` asks for `p ≡ 1 mod 4`, the first being 5, `k = 1` for 2. -/
def srchK (inp : AlgInput) (xA yA : ℚ) (k b : ℕ) : Option (ℕ × Bool) :=
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      some ((degOnePrimeQ.find b k).p,
        primeTestC degOnePrimeQ k (RingHom.id ℚ) inp.C B mc Bi mci Bs mcs δ s m xA yA (aOfY inp.C B xA yA) b)
    | none => none
  | _, _ => none

-- (13) `primeTestC` uses the given `k` (N27): at `b = 0`, `k = 4` tests p = 5 (passes), `k = 1` tests p = 2 (fails)
#guard srchK Ie 0 1 4 0 == some (5, true)
#guard srchK Ie 0 1 1 0 == some (2, false)

/-- `baseCheckC` at `(xA, yA)` with `a = aOfY`. -/
def base (C : Curve) (xA yA : ℚ) : Option Bool :=
  match R2.absIrrDecide C with
  | .accept B mc _ _ δ => some (baseCheckC C B mc δ xA yA (aOfY C B xA yA))
  | _ => none

-- (14) a Weierstrass base point (N16): on the Fermat quartic `x⁴ + y⁴ = 1` (genus 3), `(0, 1)` is a hyperflex,
-- generic (`D(0) ≠ 0`, `F_y ≠ 0`) but Weierstrass (`det taylorCKc = 0`): refused; on `x⁴ + x + y⁴ = 1`, `(0, 1)` passes
-- (honest control)
#guard base ⟨4, [X ^ 4 - 1, 0, 0, 0]⟩ 0 1 == some false
#guard base ⟨4, [X ^ 4 + X - 1, 0, 0, 0]⟩ 0 1 == some true

end C6c4Probes

namespace C6c4ProbesExt
open CompPoly Risch Risch.GC Risch.NumField Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Srch

/-- `y² = x³ − x`: `x = 0, 1` are branch points (`D(x) = 0`), so the least base point is `x = 2`. -/
def Cb : Curve := ⟨2, [-(X ^ 3) + X, 0]⟩

/-- The run's `xASearch` (D7e, `Nat.find` on S9) over `P = ℚ(i)`, behind the acceptance certificate. -/
def xAProbe (C : Curve) : Option ℕ :=
  if hn : 2 ≤ C.n then if hl : C.low.length = C.n then
    match R2.absIrrDecide C with
    | .accept B mc Bi mci δ =>
      if hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true then
        haveI : Fact (Irreducible C.toPolyK) :=
          ⟨R2.irreducible_toPolyK_of_absIrr (Risch.GC.AC.accept_sound C B mc Bi mci δ hA)⟩
        some (xASearch (P := Pi) C hn hl hA)
      else none
    | _ => none
  else none else none

-- (15) the run's `xASearch` (N32): the least `x` passing `baseOKNF` is 0 on `y² = x³ − 2` and `y² = x³ + 1`, and 2 on
-- `y² = x³ − x` (0 and 1 refused)
#guard xAProbe Cm == some 0
#guard xAProbe Ce == some 0
#guard xAProbe Cb == some 2
#guard baseList Cb 3 == some [false, false, true]

end C6c4ProbesExt

/-! ## Item 8 catching tests, second batch (§28.26: the re-run's survivors N15, N17, N18, N19, N21, N25, N28) -/

namespace C6c4Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open Risch.GC.K (DegOnePrime leftInvPK)
open Risch.GC.C5b.OverK (checkTubeK checkSepK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (taylorCKc)

/-- `baseCheckC`'s conjuncts at `(xA, yA)`, `a = aOfY`: `[checkPtAK, checkYA, genericA, det taylorCKc ≠ 0]`. -/
def baseParts (C : Curve) (xA yA : ℚ) : Option (List Bool) :=
  match R2.absIrrDecide C with
  | .accept B mc _ _ δ =>
    let a := aOfY C B xA yA
    some [Risch.GC.C5b.OverK.checkPtAK C.n mc xA a, Risch.GC.C6a.checkYA C B xA a yA,
      Risch.GC.C6a.genericA C B mc xA yA, Risch.GC.K.detK (taylorCKc C B mc xA yA δ (genusC δ)) != 0]
  | _ => none

/-- `y² = x` (genus 0: the Taylor matrix is `0 × 0`, its determinant 1). -/
def Cy : Curve := ⟨2, [-X, 0]⟩

-- (16) `genericA` (N15): the branch point `(0, 0)` of `y² = x` is a character, matches `y_A`, and the empty Taylor
-- determinant is nonzero, so only `genericA` refuses (`D(0) = 0`, `F_y = 0`); honest control: `(1, 1)` passes
#guard baseParts Cy 0 0 == some [true, true, false, true]
#guard base Cy 0 0 == some false
#guard base Cy 1 1 == some true

/-- `witTestAt`'s conjuncts at `p`: `[pIntK xA, a integral, checkTubeK, checkSepK, leftInvPK, witTestAt]`, with
`a := aM (aOfY …)` (a forgery when `aM ≠ id`). -/
def witParts (inp : AlgInput) (xA yA : ℚ) (aM : List ℚ → List ℚ) (p : ℕ) [hp : Fact p.Prime] : Option (List Bool) :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  let R := Risch.K0.G5C.Rp p
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ δ =>
    let a := aM (aOfY inp.C B xA yA)
    let ε := epsC R inp.C.n mc xA a
    let M := taylorCKc inp.C B mc xA yA δ (genusC δ)
    some [Risch.GC.K.pIntK R xA, a.all (Risch.GC.K.pIntK R), checkTubeK R inp.C.n mc xA a ε,
      checkSepK R inp.C.n mc xA a ε (thetaC R inp.C.n ε) (etaC inp.C.n ε),
      leftInvPK R (leftInvC R (genusC δ) M) M (genusC δ), witTestAt R inp.C B mc δ xA yA a]
  | _ => none

/-- `y² = 125x³ + 3`: the point `(1/5, 2)` has `y` integral at 5 and `x` not; its fibre `y² = 4` splits mod 5. -/
def Ip : AlgInput := ⟨⟨2, [-(CPolynomial.C 125 * X ^ 3) - 3, 0]⟩, [0, 1], X⟩
/-- `y³ − y = x` (genus 0): the fibre over 0 is `y³ − y`, with the simple root 0. -/
def It : AlgInput := ⟨⟨3, [-X, -1, 0]⟩, [0, 1, 0], X - 1⟩
/-- `y⁴ = x` (genus 0, n = 4 ≡ 1 mod 3): at `(81, 3)` the producer's `ε` is `w₀ = 1` mod 3. -/
def Iy4 : AlgInput := ⟨⟨4, [-X, 0, 0, 0]⟩, [0, 1, 0, 0], X - 1⟩

-- (17) the witness rows (rule 9b), each forgery refused by exactly one conjunct, each with an honest control:
-- `x_A = 1/5` not 5-integral, every other row passes (N17); at p = 7 all pass
#guard witParts Ip (1 / 5) 2 id 5 == some [false, true, true, true, true, false]
#guard witParts Ip (1 / 5) 2 id 7 == some [true, true, true, true, true, true]
-- `a = (1, 1/5, 0)`: `ā = (1, 0, 0)` is the root 0, and `ε̄` has no weight on the non-integral `a₁`, so only the
-- integrality of `a` refuses (N18); `a = (1, 0, 0)` passes
#guard witParts It 0 0 (fun _ => [1, 1 / 5, 0]) 5 == some [true, false, true, true, true, false]
#guard witParts It 0 0 (fun _ => [1, 0, 0]) 5 == some [true, true, true, true, true, true]
-- at p = 3 the fibre of `y⁴ = x` over 81 is `y⁴` (not étale) and `T̄ε̄ = ā` gives `ε̄ = 1`: idempotent, and the
-- separator check holds (`1 − ε̄ = 0`), but `w̄₁·ε̄ ≠ ā₁·ε̄`: only `checkTubeK` refuses (N19); at p = 5 all pass
#guard witParts Iy4 81 3 id 3 == some [true, true, false, true, true, false]
#guard witParts Iy4 81 3 id 5 == some [true, true, true, true, true, true]
-- `y_A = 1/5` with the honest `a = (1, 1)` of `A = (0, 1)`: the Taylor matrix is `0` mod 5, so only `leftInvPK`
-- refuses (N21); with `y_A = 1` all pass
#guard witParts Ie 0 (1 / 5) (fun _ => [1, 1]) 5 == some [true, true, true, true, false, false]
#guard witParts Ie 0 1 (fun _ => [1, 1]) 5 == some [true, true, true, true, true, true]

/-- `y² = x³ + 24`, `dx/x` (`D = div x`); `A = (1, 5)` is a generic base point over ℚ with `5 ∣ D(1) = 100`. -/
def I24 : AlgInput := ⟨⟨2, [-(X ^ 3) - 24, 0]⟩, [1, 0], X⟩

-- (18) `witTestAt` in `primeTestAt` (N25): at p = 5 the base point passes `baseCheckC`, the prime has good
-- reduction and passes the gate, and only the witness rows refuse; at p = 7 all pass (honest control)
#guard baseParts I24.C 1 5 == some [true, true, true, true]
#guard parts I24 1 5 (Risch.K0.G5C.Rp 5) == some [true, true, true, false, false]
#guard parts I24 1 5 (Risch.K0.G5C.Rp 7) == some [true, true, true, true, true]

/-- `y² = x²(x³ + 1)`: the integral basis is `1, y/x` (`B.den = [1, x]`). -/
def Cd : Curve := ⟨2, [-(X ^ 5) - X ^ 2, 0]⟩

/-- `aOfY` on `C`'s accepted basis. -/
def aY (C : Curve) (xA yA : ℚ) : Option (List ℚ) :=
  match R2.absIrrDecide C with
  | .accept B _ _ _ _ => some (aOfY C B xA yA)
  | _ => none

-- (19) `aOfY` divides by the basis denominators (N28): at `(2, 6)`, `a = (1, 6/2)`, and the base point passes
#guard aY Cd 2 6 == some [1, 3]
#guard base Cd 2 6 == some true

end C6c4Probes
