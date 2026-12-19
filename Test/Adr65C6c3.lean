import Risch.GC.C6c3.Hred

/-!
# ADR 0065 C6c-3 tests (the order over `𝔽_p`, §28.23)

The signed statement draft v1's probes (2026-12-18, `Probes.lean` beside the frozen draft), run against the library,
plus the run's `ordC` (D4) evaluated now that S5 `exists_ordTestC` is proved:
1. torsion end to end (`y² = x³ + 1`, `D = P − P′`, `P = (0, 1)` of order 3) at p = 5, 7;
2. non-torsion over ℚ (`y² = x³ − 2`): the gate refuses the degenerate p = 5; orders 7, 6, 3, 4 at p = 7, 11, 19, 23;
3. the zero divisor; 4. a forged divisor of nonzero degree; 5. `irrZp` honest;
6. forged reduced supports and precision; 7. `irrZp` forgeries; 8. `ordC` (= 3, 3, 6; `none` behind a refused gate).
-/

set_option autoImplicit false

namespace Adr65C6c3Test
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

def X : PQ := CPolynomial.X
/-- `y² = x³ + 1` (genus 1; `P = (0, 1)` has order 3). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
/-- `y² = x³ − 2` (genus 1, rank 1; `P = (3, 5)` has infinite order). -/
def Cm : Curve := ⟨2, [-(X ^ 3) + 2, 0]⟩

/-- `(goodRedCK, redGateC, [ordTestC N | N = 1..k])` on `inp`'s ℚ residue divisor scaled by `c` (or with the
multiplicities replaced by `f m`), at `p`. -/
def ordProbeF (inp : AlgInput) (p : ℕ) [hp : Fact p.Prime] (f : Mults → Mults) (k : ℕ) :
    Option (Bool × Bool × List Bool) :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := f (divMults (scaleOf Δ) Δ)
      let R := Risch.K0.G5C.Rp p
      some (Risch.GC.C6.goodRedCK R inp.C B mc Bi mci δ, redGateC R inp.C B mc Bi mci Bs mcs δ s m,
        (List.range k).map fun i => ordTestC R inp.C B mc Bi mci Bs mcs δ s m (i + 1))
    | none => none
  | _, _ => none

def ordProbe (inp : AlgInput) (p : ℕ) [Fact p.Prime] (k : ℕ) : Option (Bool × Bool × List Bool) :=
  ordProbeF inp p id k

/-- The probe-only bounded search (the run's `ordC` is `Nat.find`, S6): the first `N ≤ k` passing. -/
def firstN (inp : AlgInput) (p : ℕ) [Fact p.Prime] (k : ℕ) : Option ℕ :=
  (ordProbe inp p k).bind fun r => ((r.2.2.zipIdx.find? (·.1)).map (·.2 + 1))

def Ie : AlgInput := ⟨Ce, [0, 1], X⟩
def Im : AlgInput := ⟨Cm, [0, 1], X - 3⟩

-- (1) torsion, end to end over 𝔽₅ and 𝔽₇: `y² = x³ + 1`, `y/x·dx`, `D = P − P′`, `P = (0, 1)` of order 3:
-- the gate passes; N = 1, 2, 4, 5 fail (forged smaller or wrong N), 3 and 6 pass
#guard ordProbe Ie 5 6 == some (true, true, [false, false, true, false, false, true])
#guard ordProbe Ie 7 6 == some (true, true, [false, false, true, false, false, true])
-- (2) non-torsion over ℚ (`y² = x³ − 2`, `y/(x − 3)·dx`, `D = P − P′ ~ 2P`, `P = (3, 5)` of infinite order):
-- at p = 5 the curve has good reduction (`goodRedCK`) but `P̄ = P̄′ = (3, 0)` collide: the gate refuses (degenerate prime)
#guard ordProbe Im 5 2 == some (true, false, [false, false])
-- finite order over every 𝔽_p (the point of S3); the orders of 2P̄ by hand: 7 (p = 7), 6 (11), 3 (19), 4 (23)
#guard ordProbe Im 7 8 == some (true, true, [false, false, false, false, false, false, true, false])
#guard firstN Im 11 8 == some 6
#guard firstN Im 19 8 == some 3
#guard firstN Im 23 8 == some 4
-- (3) degenerate: the zero divisor has order 1
#guard ordProbeF Ie 5 (fun m => Risch.AlgC.M1.Mults.smul 0 m) 2 == some (true, true, [true, true])
-- (4) forged divisor of nonzero degree (negative multiplicities dropped): the gate's degree check refuses
#guard ordProbeF Ie 5 (fun m => ⟨m.fin.map (·.map fun a => max a 0), m.inf⟩) 2 == some (true, false, [false, false])
-- (5) `irrZp`: honest `X² + 1` over 𝔽₃ passes
#guard (irrZp 3).check ((CPolynomial.X : Poly (ZMod 3)) ^ 2 + 1) ((irrZp 3).produce ((CPolynomial.X : Poly (ZMod 3)) ^ 2 + 1))

/-- On the reduced support at `p`: `[checkSuppK s̄ (honest), a place dropped, a place duplicated, a reducible μ,
an empty irreducibility witness, prinOfC unlifted at N, lifted at N, the lifted certificate against (N−1)·m̄,
against N·m̄]`. -/
def gateParts (inp : AlgInput) (p : ℕ) [hp : Fact p.Prime] (N : ℕ) : Option (List Bool) :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      let R := Risch.K0.G5C.Rp p
      match redAll R inp.C B mc Bi mci Bs mcs with
      | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
        let sm := redSuppC R C0.n mc0 mcs0 s m
        let s0 := sm.1
        let chk := fun (t : Risch.GC.K.WSuppK (ZMod p) RabW) =>
          Risch.GC.K.checkSuppK (irrZp p) C0 B0 mc0 Bs0 mcs0 t
        let mapF := fun (g : Risch.GC.K.FibreWK (ZMod p) RabW → Risch.GC.K.FibreWK (ZMod p) RabW) =>
          (⟨s0.fins.map g, s0.inf⟩ : Risch.GC.K.WSuppK (ZMod p) RabW)
        let dropF := mapF fun fw => if 2 ≤ fw.places.length then ⟨fw.π, fw.places.dropLast, []⟩ else fw
        let dupF := mapF fun fw => ⟨fw.π, fw.places ++ fw.places.take 1, fw.sep⟩
        let redμ := mapF fun fw => ⟨fw.π, fw.places.map fun w => { w with μ := w.μ * (CPolynomial.X + 1) }, fw.sep⟩
        let noW := mapF fun fw => ⟨fw.π, fw.places.map fun w => { w with μIrr := [] }, fw.sep⟩
        let mN := Risch.AlgC.M1.Mults.smul (N : ℤ) sm.2
        let sL := liftSuppC C0 s0 (precNC C0 B0 Bi0 δ s0 mN)
        let pcL := prinOfC C0 B0 mc0 Bi0 δ sL mN
        let rest := fun (mm : Mults) => match pcL with
          | some pc => Risch.GC.K.checkPrinRest C0 B0 mc0 sL mm (zeroOnK sL) pc
          | none => false
        some [chk s0, chk dropF, chk dupF, chk redμ, chk noW, (prinOfC C0 B0 mc0 Bi0 δ s0 mN).isSome, pcL.isSome,
          rest (Risch.AlgC.M1.Mults.smul ((N : ℤ) - 1) sm.2), rest mN]
      | none => none
    | none => none
  | _, _ => none

-- (6) forged reduced supports (rule 9b): a dropped place, a duplicated place, a reducible `μ`, an empty Rabin witness
-- are rejected by `checkSuppK irrZp`; precision: unlifted `prinOfC` fails at N = 3, lifted passes; the found certificate
-- fails against (N − 1)·m̄ and passes against N·m̄
#guard gateParts Ie 5 3 == some [true, false, false, false, false, false, true, false, true]
#guard gateParts Im 7 7 == some [true, false, false, false, false, false, true, false, true]
-- (7) `irrZp` forgeries: reducible `X² − 1` with its produced witness, `X² + 1` with no witness, non-monic `2X² + 2`
#guard !(irrZp 3).check ((CPolynomial.X : Poly (ZMod 3)) ^ 2 - 1) ((irrZp 3).produce ((CPolynomial.X : Poly (ZMod 3)) ^ 2 - 1))
#guard !(irrZp 3).check ((CPolynomial.X : Poly (ZMod 3)) ^ 2 + 1) []
#guard !(irrZp 3).check (2 * (CPolynomial.X : Poly (ZMod 3)) ^ 2 + 2) ((irrZp 3).produce ((CPolynomial.X : Poly (ZMod 3)) ^ 2 + 1))

/-- The run's `ordC` (D4, `Nat.find` on S5) on `inp`'s residue divisor at `p`, behind the gate. -/
def ordCProbe (inp : AlgInput) (p : ℕ) [hp : Fact p.Prime] : Option ℕ :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      let R := Risch.K0.G5C.Rp p
      if h : redGateC R inp.C B mc Bi mci Bs mcs δ s m = true then some (ordC R inp.C B mc Bi mci Bs mcs δ s m h) else none
    | none => none
  | _, _ => none

-- (8) the run's `ordC` itself (S5 is proved, so `Nat.find` evaluates): the torsion probe has order 3 at p = 5 and 7,
-- the non-torsion probe has order 6 at p = 11; the gate refuses at the degenerate prime p = 5
#guard ordCProbe Ie 5 == some 3
#guard ordCProbe Ie 7 == some 3
#guard ordCProbe Im 11 == some 6
#guard ordCProbe Im 5 == none

end Adr65C6c3Test

/-! ## Item 8 catching tests (§28.26: survivors of the shared harness, `~/scratch/adr65/c6c/ck78/c6c3.json`) -/

namespace Adr65C6c3Test
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord

instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

-- (9) `irrZp` on constants (degree 0): `1` and `2` are not irreducible, with or without a witness (M2)
#guard !(irrZp 3).check 1 []
#guard !(irrZp 3).check 1 ((irrZp 3).produce 1)
#guard !(irrZp 3).check (CPolynomial.C 2) []
-- (10) `facZp` normalizes before Berlekamp: `2·(X² − 1)` over 𝔽₅ gives the monic factors `X + 4`, `X + 1`, as the
-- monic `X² − 1` does (honest control) (M4)
#guard facZp 5 (CPolynomial.C 2 * ((CPolynomial.X : Poly (ZMod 5)) ^ 2 - 1)) ==
  [(CPolynomial.X : Poly (ZMod 5)) + 4, CPolynomial.X + 1]
#guard facZp 5 ((CPolynomial.X : Poly (ZMod 5)) ^ 2 - 1) == [(CPolynomial.X : Poly (ZMod 5)) + 4, CPolynomial.X + 1]

/-- `intSuppC` at `p` on `inp`'s residue support, after the forgery `g`. -/
def intProbe (inp : AlgInput) (p : ℕ) [hp : Fact p.Prime]
    (g : ∀ {W : Type}, Risch.GC.K.WSuppK ℚ W → Risch.GC.K.WSuppK ℚ W) : Option Bool :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, _) => some (intSuppC (Risch.K0.G5C.Rp p) (g s))
    | none => none
  | _ => none

def q5 : Poly ℚ := CPolynomial.C (1 / 5)
/-- `1/5` added to the first finite fibre's first place's `α`. -/
def fα {W : Type} (s : Risch.GC.K.WSuppK ℚ W) : Risch.GC.K.WSuppK ℚ W :=
  ⟨s.fins.modifyHead (fun fw => ⟨fw.π, fw.places.modifyHead (fun w => { w with α := w.α + q5 }), fw.sep⟩), s.inf⟩
/-- `1/5` added to the first finite fibre's first separator. -/
def fsep {W : Type} (s : Risch.GC.K.WSuppK ℚ W) : Risch.GC.K.WSuppK ℚ W :=
  ⟨s.fins.modifyHead (fun fw => ⟨fw.π, fw.places, fw.sep.modifyHead (fun l => l.modifyHead (· + q5))⟩), s.inf⟩
/-- `1/5` added to the fibre at infinity's first place's `α`. -/
def finfα {W : Type} (s : Risch.GC.K.WSuppK ℚ W) : Risch.GC.K.WSuppK ℚ W :=
  ⟨s.fins, ⟨s.inf.π, s.inf.places.modifyHead (fun w => { w with α := w.α + q5 }), s.inf.sep⟩⟩

-- (11) `intSuppC` (rule 9b): the honest support of the torsion probe is 5-integral; a non-5-integral `α` in a finite
-- fibre (M5, M7, M8), a non-5-integral separator (M6), a non-5-integral `α` at infinity are refused
#guard intProbe Ie 5 id == some true
#guard intProbe Ie 5 fα == some false
#guard intProbe Ie 5 fsep == some false
#guard intProbe Ie 5 finfα == some false

/-- The Fermat cubic `y³ = x³ + 1` (`n = 3`, good reduction at 2). -/
def Cf : Curve := ⟨3, [-(X ^ 3) - 1, 0, 0]⟩
def If : AlgInput := ⟨Cf, [0, 1], X⟩

-- (12) `p ≠ 2` (M14): on `n = 3`, the zero divisor, every other gate conjunct holds at p = 2 (`p ∤ n`, `goodRedCK`, ...),
-- so only `p ≠ 2` refuses; the same divisor passes at p = 5 (honest control)
#guard ordProbeF If 2 (fun m => Risch.AlgC.M1.Mults.smul 0 m) 0 == some (true, false, [])
#guard ordProbeF If 5 (fun m => Risch.AlgC.M1.Mults.smul 0 m) 0 == some (true, true, [])

/-- `(goodRedCK, redGateC, ordTestC 3)` with the certificate's `mc.one` padded by `k` zero coordinates. -/
def padProbe (inp : AlgInput) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) : Option (Bool × Bool × Bool) :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let m := divMults (scaleOf Δ) Δ
      let R := Risch.K0.G5C.Rp p
      let mc' := { mc with one := mc.one ++ List.replicate k 0 }
      some (Risch.GC.C6.goodRedCK R inp.C B mc' Bi mci δ, redGateC R inp.C B mc' Bi mci Bs mcs δ s m,
        ordTestC R inp.C B mc' Bi mci Bs mcs δ s m 3)
    | none => none
  | _, _ => none

-- (13) `mc.one` padded by a zero coordinate (§28.13's S6 `hone`, M18): `goodRedCK` still accepts but the order test
-- fails at N = 3 (the true order), so the gate must refuse, and does; unpadded, all pass (honest control)
#guard padProbe Ie 5 1 == some (true, false, false)
#guard padProbe Ie 5 0 == some (true, true, true)

end Adr65C6c3Test

/-! ## Item 8 catching tests, second batch (§28.26: the re-run's survivors M1, M13, M17, M19, M27) -/

namespace Adr65C6c3Test
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.C6c.Ord

/-- `2X² + 2 = 2·(X² + 1)` over 𝔽₃: irreducible but not monic. -/
def g2 : Poly (ZMod 3) := 2 * (CPolynomial.X : Poly (ZMod 3)) ^ 2 + 2

-- (14) `irrZp` refuses a non-monic irreducible with its own produced witness (M1, rule 9b's non-canonical encoding);
-- non-vacuous: the degree and Rabin conjuncts alone pass on it, so only the monic conjunct refuses
#guard !(irrZp 3).check g2 ((irrZp 3).produce g2)
#guard decide (1 ≤ g2.natDegree) && rabinCheck 3 g2 g2.natDegree ((irrZp 3).produce g2)

/-- `d log(x² − 3)` on `y² = x³ + 1`: the support has a `K`-place of degree 4 over `x² − 3`, which splits mod 7 into
places of degree ≥ 2 in one fibre, so the reduced separators between them are products in the finite basis (`mc0`). -/
def Ie3 : AlgInput := ⟨Ce, [2 * X, 0], X ^ 2 - 3⟩

-- (15) the split `K`-place (M13): at p = 7 the gate passes and `D = div(x² − 3)` has order 1 (separators through
-- `mc0`; through `mci0` `checkSuppK` refuses them)
#guard ordProbe Ie3 7 1 == some (true, true, [true])

/-- `(intSuppC, redGateC, checkSuppK s̄)` at `p` on `inp`'s residue support after the forgery `g`. -/
def gateF (inp : AlgInput) (p : ℕ) [hp : Fact p.Prime]
    (g : ∀ {W : Type}, Risch.GC.K.WSuppK ℚ W → Risch.GC.K.WSuppK ℚ W) : Option (Bool × Bool × Bool) :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s0, Δ) =>
      let s := g s0
      let m := divMults (scaleOf Δ) Δ
      let R := Risch.K0.G5C.Rp p
      match redAll R inp.C B mc Bi mci Bs mcs with
      | some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0) =>
        some (intSuppC R s, redGateC R inp.C B mc Bi mci Bs mcs δ s m,
          Risch.GC.K.checkSuppK (irrZp p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcs0 s m).1)
      | none => none
    | none => none
  | _, _ => none

/-- A non-5-integral separator appended to the first finite fibre, past every pair `redFibre` reads. -/
def junkSep {W : Type} (s : Risch.GC.K.WSuppK ℚ W) : Risch.GC.K.WSuppK ℚ W :=
  ⟨s.fins.modifyHead (fun fw => ⟨fw.π, fw.places, fw.sep ++ [[q5]]⟩), s.inf⟩
/-- `c + 1` in the first finite fibre's first place (integral, but no longer the place's `c`). -/
def cPlus {W : Type} (s : Risch.GC.K.WSuppK ℚ W) : Risch.GC.K.WSuppK ℚ W :=
  ⟨s.fins.modifyHead (fun fw => ⟨fw.π, fw.places.modifyHead (fun w => { w with c := w.c + 1 }), fw.sep⟩), s.inf⟩

-- (16) forged supports at the gate (rule 9b): a non-integral separator outside the range `redFibre` reads leaves the
-- reduced support intact (`checkSuppK` passes), so only `intSuppC` refuses (M17); `c + 1` is integral, and only
-- `checkSuppK` refuses (M19); honest control: all pass
#guard gateF Ie 5 id == some (true, true, true)
#guard gateF Ie 5 junkSep == some (false, false, true)
#guard gateF Ie 5 cPlus == some (true, false, false)

/-- `y² = x³ + 1/25`, `y/x·dx` (`P = (0, 1/5)`, of order 3): not 5-integral, so `redAll` refuses at p = 5. -/
def I25 : AlgInput := ⟨⟨2, [-(X ^ 3) - CPolynomial.C (1 / 25), 0]⟩, [0, 1], X⟩

/-- `(redAll succeeds, [ordTestC N | N = 1..k])` at `p`, with no gate in front. -/
def ordT (inp : AlgInput) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) : Option (Bool × List Bool) :=
  letI : Fact (Risch.K0.G5C.Rp p).p.Prime := hp
  match R2.absIrrDecide inp.C, R2.finite inp.C.atInf with
  | .accept B mc Bi mci δ, some (Bs, mcs) =>
    match C4.resDivC inp.C B mc (remC inp B mc) with
    | some (_, s, Δ) =>
      let R := Risch.K0.G5C.Rp p
      some ((redAll R inp.C B mc Bi mci Bs mcs).isSome,
        (List.range k).map fun i => ordTestC R inp.C B mc Bi mci Bs mcs δ s (divMults (scaleOf Δ) Δ) (i + 1))
    | none => none
  | _, _ => none

-- (17) `ordTestC` behind a refused reduction answers `false` at every N (M27); honest control: at p = 7 the
-- reduction exists and N = 3 passes
#guard ordT I25 5 3 == some (false, [false, false, false])
#guard ordT I25 7 3 == some (true, [false, false, true])

end Adr65C6c3Test
