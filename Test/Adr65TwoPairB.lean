import Risch.GC.C6c3.Hred
import Risch.GC.C6c4.Defs

/-!
# ADR 0065 §28.27 (A): the two-pair amendment's probes of `goodInfCK`, `primeTestAt`, `primeTestC`, `ordTestC`

The second half of `Test/Adr65TwoPair.lean` (split for the 300 s per-file limit); the data and the one-pair
control definitions are repeated from it. Its header follows.

The signed amendment draft's probes (`~/scratch/adr65/c6c/d2p/frozen-v1/Probes.lean`), run against the amended
library: `redGateC`, `ordTestC`, `redAll` take the support's pair at infinity `(Bs, mcs)` (`R2.finite C.atInf`'s)
beside the accepted pair `(Bi, mci)`; `goodInfCK` is new.

* **Regression.** `y⁴ = x² + 1` with `dx/x` and with `dx/(x² + 1)` (genus 1), `y⁴ = x + 2` with `dx/x` (genus 0):
  `Bi ≠ Bs`, `checkMaxAt C.atInf Bs mcs = true` (C6c-4b's `hBs`), and the amended gate passes at 13 and 101.
  `y⁴ = 2x² + 1` with `dx/x` (genus 1, a degree-2 place at infinity splitting at 7 and 17): the same at 7 and 17,
  and separators built through `mci0` fail there.
* **The control.** The one-pair gate (the pre-amendment library text, kept below as `OnePair.redGateC`) refuses
  every regression input at the same primes.
* **Agreement** where `Bi = Bs` (`y² = x³ + 1`, `y/x·dx`; the certificates differ): both gates pass at 5 and 7, and
  the amended `ordTestC` gives the one-pair test's answers (order 3).
* **Forgeries** of the second pair (rule 9b): the accepted pair twice, mixed pairs, `1/p` in `mcs`, `mcs.p`
  perturbed, `Bs`'s denominators doubled, an empty basis; `goodInfCK`, `primeTestAt`, `primeTestC` and the amended
  `ordTestC` on the regression input.
-/

set_option autoImplicit false

namespace Adr65TwoPairTestB

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.NumField
open Risch.GC.K (DegOnePrime degOnePrimeQ)

/-! ### The one-pair gate (the control)

The pre-amendment library texts of C6c-3's D3 `redAll`, D3a `ordTestC` and D3b `redGateC` (verbatim, from the
rule-14 record `~/scratch/adr65/c6c/d2p/frozen-v1/DIFF.md`, "Old"), which the amendment replaced: the reduced support
is built through the accepted `mci0` and checked against the accepted pair `Bi0, mci0`. Kept here only as the
control the regression tests compare against; nothing in the library uses them. -/

namespace OnePair

open Risch.GC.C6c.Ord (irrZp intSuppC redSuppC)

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

/-- The reduced curve, bases and certificates (C6-7a's `redCK`, `redBK`, `redMCK`). -/
def redAll (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) :
    Option (Curve (ZMod R.p) × OrderBasis (ZMod R.p) × MaxCert (ZMod R.p) × OrderBasis (ZMod R.p) ×
      MaxCert (ZMod R.p)) := do
  pure (← Risch.GC.C6.redCK R C, ← Risch.GC.C6.redBK R B, ← Risch.GC.C6.redMCK R mc, ← Risch.GC.C6.redBK R Bi,
    ← Risch.GC.C6.redMCK R mci)

/-- **C6c-3-D3a `ordTestC`. `N·D̄` is principal on `C₀`**: `prinOfC` over `ZMod R.p` (D-C6c-3) on `s̄` lifted to the
precision `precNC` asks for at `N·m̄` (C6c-2's D6). -/
def ordTestC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (N : ℕ) : Bool :=
  match redAll R C B mc Bi mci with
  | some (C0, B0, mc0, Bi0, mci0) =>
    let sm := redSuppC R C0.n mc0 mci0 s m
    let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) sm.2
    (prinOfC C0 B0 mc0 Bi0 δ (liftSuppC C0 sm.1 (precNC C0 B0 Bi0 δ sm.1 mN)) mN).isSome
  | none => false

/-- **C6c-3-D3b `redGateC`. The gate** (all Bool, all computed from `f` and the prime): `p ≠ 2`, `p ∤ n`
(separability mod `p`), good reduction of the curve (`goodRedCK`), `R`-integral support witnesses, `mc0.one` of
length `≤ n` (S6's `hone`, §28.13), the reduced support checked by `checkSuppK irrZp`, its multiplicities shaped,
and `deg D̄ = 0`. -/
def redGateC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (δ : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) : Bool :=
  R.p != 2 && C.n % R.p != 0 && Risch.GC.C6.goodRedCK R C B mc Bi mci δ && intSuppC R s &&
  match redAll R C B mc Bi mci with
  | some (C0, B0, mc0, Bi0, mci0) =>
    let sm := redSuppC R C0.n mc0 mci0 s m
    decide (mc0.one.length ≤ C0.n) && Risch.GC.K.checkSuppK (irrZp R.p) C0 B0 mc0 Bi0 mci0 sm.1 &&
      Risch.GC.K.checkMults sm.1 sm.2 && degWK sm.1 sm.2 == 0
  | none => false

end OnePair

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

def X : PQ := CPolynomial.X

/-- `y⁴ = x² + 1` (genus 1). -/
def Cq2 : Curve := ⟨4, [-(X ^ 2) - 1, 0, 0, 0]⟩
/-- `y⁴ = x + 2` (genus 0). -/
def Cr : Curve := ⟨4, [-X - 2, 0, 0, 0]⟩
/-- `y² = x³ + 1` (genus 1, `Bi = Bs`). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩

/-- The run's data for an input: the accepted pair, the support's pair (`R2.finite C.atInf`), `δ`, the residue
support `s` (`C4.resDivC`) and `m`. -/
structure Dat where
  C : Curve
  B : OrderBasis ℚ
  mc : MaxCert ℚ
  Bi : OrderBasis ℚ
  mci : MaxCert ℚ
  Bs : OrderBasis ℚ
  mcs : MaxCert ℚ
  δ : List ℤ
  s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)
  m : Mults

def dat (C : Curve) (num : List PQ) (den : PQ) : Option Dat :=
  match R2.absIrrDecide C, Risch.GC.R2.finite C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC C B mc (remC ⟨C, num, den⟩ B mc) with
    | some (_, s, Δ) => some ⟨C, B, mc, Bi, mci, Bs, mcs, δ, s, divMults (scaleOf Δ) Δ⟩
    | none => none
  | _, _ => none

def dQ2a : Option Dat := dat Cq2 [1, 0, 0, 0] X
def dQ2b : Option Dat := dat Cq2 [1, 0, 0, 0] (X ^ 2 + 1)
def dR : Option Dat := dat Cr [1, 0, 0, 0] X
def dE : Option Dat := dat Ce [0, 1] X
/-- `y⁴ = 2x² + 1`, `dx/x` (genus 1): `Bi ≠ Bs`, and its place at infinity of degree 2 splits at 7 and 17, so the
reduced separators at infinity go through the certificate (`polyAtCoords … mcs0`). -/
def Cq2b : Curve := ⟨4, [-(2 * X ^ 2) - 1, 0, 0, 0]⟩
def dQ2c : Option Dat := dat Cq2b [1, 0, 0, 0] X

/-- `Bi = Bs` (the bases; the certificates may still differ, as at `y² = x³ + 1`, where `mci.p = t` and
`mcs.p = t + t⁴`). -/
def samePair (d : Dat) : Bool :=
  decide (d.Bi.num = d.Bs.num ∧ d.Bi.den = d.Bs.den)

def Rp (p : ℕ) : DegOnePrime ℚ := Risch.K0.G5C.Rp p

/-- The two-pair (amended) gate at `p`, with a chosen second pair. -/
def gate2With (d : Dat) (Bs : OrderBasis ℚ) (mcs : MaxCert ℚ) (p : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  Risch.GC.C6c.Ord.redGateC (Rp p) d.C d.B d.mc d.Bi d.mci Bs mcs d.δ d.s d.m

/-- The two-pair gate with the run's pair. -/
def gate2 (d : Dat) (p : ℕ) [Fact p.Prime] : Bool := gate2With d d.Bs d.mcs p

/-- The one-pair gate (`OnePair.redGateC`, the pre-amendment library text). -/
def gate1 (d : Dat) (p : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  OnePair.redGateC (Rp p) d.C d.B d.mc d.Bi d.mci d.δ d.s d.m

def ord2 (d : Dat) (p N : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  Risch.GC.C6c.Ord.ordTestC (Rp p) d.C d.B d.mc d.Bi d.mci d.Bs d.mcs d.δ d.s d.m N

def ord2With (d : Dat) (Bs : OrderBasis ℚ) (mcs : MaxCert ℚ) (p N : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  Risch.GC.C6c.Ord.ordTestC (Rp p) d.C d.B d.mc d.Bi d.mci Bs mcs d.δ d.s d.m N

def ord1 (d : Dat) (p N : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  OnePair.ordTestC (Rp p) d.C d.B d.mc d.Bi d.mci d.δ d.s d.m N

def goodInf (d : Dat) (Bs : OrderBasis ℚ) (mcs : MaxCert ℚ) (p : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  Risch.GC.C6c.Ord.goodInfCK (Rp p) d.C Bs mcs

/-- Forged second pairs. -/
def mcsInv (d : Dat) (p : ℕ) : MaxCert ℚ := { d.mcs with a := d.mcs.a + CPolynomial.C (1 / (p : ℚ)) }
def mcsP (d : Dat) : MaxCert ℚ := { d.mcs with p := d.mcs.p * X }
def BsDen2 (d : Dat) : OrderBasis ℚ := ⟨d.Bs.num, d.Bs.den.map (2 * ·)⟩

/-- `primeTestAt` over `K = K′ = ℚ`, `ι = id`, at `p`, base point `(xA, yA)`, `a = aOfY`, with a chosen pair. -/
def pta (d : Dat) (Bs : OrderBasis ℚ) (mcs : MaxCert ℚ) (xA yA : ℚ) (p : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  Risch.GC.C6c.Srch.primeTestAt (RingHom.id ℚ) (Rp p) d.C d.B d.mc d.Bi d.mci Bs mcs d.δ d.s d.m xA yA
    (Risch.GC.C6c.Srch.aOfY d.C d.B xA yA)

/-- `primeTestC` over `degOnePrimeQ` (`k = 1`), at service index `b`, with a chosen pair. -/
def ptc (d : Dat) (Bs : OrderBasis ℚ) (mcs : MaxCert ℚ) (xA yA : ℚ) (b : ℕ) : Bool :=
  Risch.GC.C6c.Srch.primeTestC degOnePrimeQ 1 (RingHom.id ℚ) d.C d.B d.mc d.Bi d.mci Bs mcs d.δ d.s d.m xA yA
    (Risch.GC.C6c.Srch.aOfY d.C d.B xA yA) b

/-- The gate with `redSuppC` through the accepted `mci0` (the separators at infinity on the wrong certificate),
everything else as amended: the `checkSuppK` conjunct only. -/
def gateSepI (d : Dat) (p : ℕ) [hp : Fact p.Prime] : Bool :=
  letI : Fact (Rp p).p.Prime := hp
  match Risch.GC.C6c.Ord.redAll (Rp p) d.C d.B d.mc d.Bi d.mci d.Bs d.mcs with
  | some (C0, B0, mc0, _, mci0, Bs0, mcs0) =>
    Risch.GC.K.checkSuppK (Risch.GC.C6c.Ord.irrZp (Rp p).p) C0 B0 mc0 Bs0 mcs0
      (Risch.GC.C6c.Ord.redSuppC (Rp p) C0.n mc0 mci0 d.s d.m).1
  | none => false

def opt (o : Option Bool) : Bool := o.getD false

/-! ### `goodInfCK` (read by `GateAt.goodS`) -/

#guard opt (dQ2a.map fun d => goodInf d d.Bs d.mcs 13 && goodInf d d.Bs d.mcs 101)
#guard opt (dQ2a.map fun d => !goodInf d d.Bs (mcsInv d 13) 13)
#guard opt (dQ2a.map fun d => !goodInf d d.Bs (mcsP d) 13)
#guard opt (dR.map fun d => goodInf d d.Bs d.mcs 13)

/-! ### `primeTestAt` at a base point over ℚ -/

-- (T1) y⁴ = x² + 1 at A = (0, 1): passes at 13 with the run's pair, refuses with the accepted pair twice
#guard opt (dQ2a.map fun d => pta d d.Bs d.mcs 0 1 13)
#guard opt (dQ2a.map fun d => !pta d d.Bi d.mci 0 1 13)

/-! ### The amended order test terminates on the genus-1 regression input -/

-- (O1) at 13 the order is 1 (`D̄` is principal over 𝔽₁₃)
#guard opt (dQ2a.map fun d => ord2 d 13 1)
-- (O2) genus 0: every degree-0 divisor of `C₀/𝔽_p` is principal, order 1 (at 13; 101 dropped for the 300 s limit)
#guard opt (dR.map fun d => ord2 d 13 1)
-- (O3) a forged `mcs` (`1/p`): `redAll` refuses, so the test answers `false`
#guard opt (dQ2a.map fun d => !ord2With d d.Bs (mcsInv d 13) 13 1)

/-! ### `primeTestC` over `degOnePrimeQ` (primes 2, 2, 3, 5, 5, 7, 7, 11, … at `b = 0, 1, …`) -/

-- (S1) y⁴ = x² + 1 at A = (0, 1): some b < 10 passes with the run's pair; none with the accepted pair twice
#guard opt (dQ2a.map fun d => (List.range 10).any (ptc d d.Bs d.mcs 0 1))
#guard opt (dQ2a.map fun d => !(List.range 10).any (ptc d d.Bi d.mci 0 1))

end Adr65TwoPairTestB
