import Risch.AlgC.M3.RunK1

/-!
# ADR 0065 C7a speed-ups (b) and c3: the factor bodies' `@[csimp]`s against the signed bodies (§29.19)

`rbFactor_eq_S` (`Risch/AlgC/M2/RB/Run2.lean`) and `rbFactorL_eq_S` (`Risch/AlgC/M3/RunK1.lean`) replace the compiled
code of the factor bodies `rbFactor` (M2) and `rbFactorL` (M3's `rbFactor3` over the joined list); each is stated
right after its body, before its caller (`rbAt`, `rbAtL`), so the callers' compiled code calls the fast version
(checked in the generated C, §29.19). Compiled code here calls the fast versions, so the originals are compared
through verbatim copies (`rbFactorOrig`, `rbFactorLOrig`), each proved equal to the signed definition by `rfl` and
compiled here without the `@[csimp]` (its `prinOfK`/`prinOfK3` calls run `prinOfKF`/`prinOfK3F`, §29.12, §29.18).

Samples: `1/((x−2)·(x²+1)^(1/3))` and `1/(x·(x²+1)^(1/3))` on M2's R-B path and
`1/(x·(x³+1)^(1/3))` on `integrateK1`'s (two divisors, 9 unknowns each).
Control (c3): a memo keyed only on the multiplicities at infinity (so it reuses a result for unequal multiplicities)
differs on `1/((x−2)·(x²+1)^(1/3))`.
Control (b): the factor body sharing wrong `y`-powers (each place's reversed) differs on `1/(x·(x²+1)^(1/3))`, whose
factor is principal (on the first sample it still answers `notPrin`, so the control is read where it can differ).
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3 Risch.NumField
  Risch.Linear

namespace Risch.AlgC.M3.Test.C7aShare

/-- Verbatim copy of the signed body `M2.rbFactor`. -/
def rbFactorOrig (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
    (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resField inp i
  let r := resDivNFC F2 inp i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS P r.2.1 fK inp.C h f hf
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK Rp CK r.2.1 gd.2 (ordFuel p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK CK.n (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK F2 P CK r.2.1 prec
    let us := ds.map fun gd =>
      let mN := Mults.smul (N : ℤ) gd.2
      (prinOfK CK s' mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

example : @rbFactorOrig = @M2.rbFactor := rfl

/-- Verbatim copy of the signed body `M3.rbFactorL`. -/
def rbFactorLOrig (inp : AlgInput) (fs : List PQ) (hfs : fs = resFactors3 inp) (i : ℕ)
    [Fact (Irreducible (resFieldL fs i).poly)]
    (h : kumSqf inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resFieldL fs i
  let r := resDivNFL F2 inp fs i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS3 P r.2.1 fK inp.C h f hf (by subst hfs; exact @lenInf3_resDivNFC3 F2 inp i (by assumption) h f hf)
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK3 Rp CK r.2.1 gd.2 (ordFuel3 p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK3 CK.n CK.infExp (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK3 F2 P CK r.2.1 prec
    let us := ds.map fun gd =>
      let mN := Mults.smul (N : ℤ) gd.2
      (prinOfK3 CK s' mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

example : @rbFactorLOrig = @M3.rbFactorL := rfl

/-- Control (b): the M2 factor body sharing each place's `y`-powers in reverse order. -/
def rbFactorBad (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
    (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resField inp i
  let r := resDivNFC F2 inp i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS P r.2.1 fK inp.C h f hf
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK Rp CK r.2.1 gd.2 (ordFuel p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK CK.n (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK F2 P CK r.2.1 prec
    let pre := s'.fins.map fun fw => fw.places.map fun w => (ypowsK CK w (placeT w)).reverse
    let us := ds.map fun gd =>
      let mN := Mults.smul (N : ℤ) gd.2
      (prinOfKP CK s' pre mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

/-- Control (c3): the M2 factor body with a wrong memo, keyed only on the multiplicities at infinity, so a divisor
reuses an earlier divisor's result when their multiplicities differ only at finite places. -/
def rbFactorBadMemo (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
    (h : superM1 inp.C = true) (f : PQ) (hf : superF inp.C = some f) : RBOut :=
  let P := resField inp i
  let r := resDivNFC F2 inp i
  let fK : Poly (NF P) := mapP f
  let p := primeRBS P r.2.1 fK inp.C h f hf
  let Rp := Risch.GC.K.nfAt P p
  let CK := inp.C.baseChange (NF P)
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  let Nks := ds.map fun gd => ordRedK Rp CK r.2.1 gd.2 (ordFuel p CK.n fK.natDegree)
  if Nks.all Option.isSome then
    let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
    let prec := (ds.map fun gd => precNK CK.n (Mults.smul (N : ℤ) gd.2)).foldl max 0
    let s' := supportNK F2 P CK r.2.1 prec
    let pre := supPre CK s'
    let us := memoMap (fun gd : ℕ × Mults => (Mults.smul (N : ℤ) gd.2).inf)
      (fun gd => (prinOfKP CK s' pre (Mults.smul (N : ℤ) gd.2)).map fun pc =>
        aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)) ds
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

/-- c3's memo on the divisors' multiplicities `N·m`, per nonlinear factor of `red inp` (M2): `(divisors, distinct)`. -/
def memoShape (inp : AlgInput) : List (ℕ × ℕ) := Id.run do
  let J := red inp
  let mut out := []
  if h : superM1 J.C = true then
    match hf : superF J.C with
    | none => return out
    | some f =>
      for i in List.range (resFactors J).length do
        if hc : 2 ≤ ((resFactors J).getD i 0).natDegree ∧
            checkIrrZ ((resFactors J).getD i 0) (zcertOf ((resFactors J).getD i 0)) = true then
          let _inst : Fact (Irreducible (resField J i).poly) := factResField J i hc.1 hc.2
          let P := resField J i
          let r := resDivNFC F2 J i
          let fK : Poly (NF P) := mapP f
          let p := primeRBS P r.2.1 fK J.C h f hf
          let Rp := Risch.GC.K.nfAt P p
          let CK := J.C.baseChange (NF P)
          let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
          let Nks := ds.map fun gd => ordRedK Rp CK r.2.1 gd.2 (ordFuel p CK.n fK.natDegree)
          let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
          let ks := ds.map fun gd => multsKey (Mults.smul (N : ℤ) gd.2)
          out := out ++ [(ks.length, (ks.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []).length)]
  return out

/-- Equal factor outcomes (every field, every element's numerator and denominator). -/
def rbEq : RBOut → RBOut → Bool
  | .ok m N gs us, .ok m' N' gs' us' =>
    m == m' && N == N' && gs == gs' && us.length == us'.length &&
      (us.zip us').all fun (x, y) => decide (x.num = y.num) && decide (x.den = y.den)
  | .noOrder, .noOrder => true
  | .notPrin, .notPrin => true
  | _, _ => false

def outStr : RBOut → String
  | .ok _ N _ us => s!"ok N={N} {us.length}"
  | .noOrder => "noOrder"
  | .notPrin => "notPrin"

def qL (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

/-- `1/((x−2)·(x²+1)^(1/3))`, written `y²/((x−2)·(x² + 1))` on `y³ = x² + 1`. -/
def inpM2 : AlgInput := ⟨⟨3, [-(qL [1, 0, 1]), 0, 0]⟩, [0, 0, 1], qL [-2, 1] * qL [1, 0, 1]⟩
/-- `1/(x·(x²+1)^(1/3))` (two divisors, both principal). -/
def inpM2x : AlgInput := ⟨⟨3, [-(qL [1, 0, 1]), 0, 0]⟩, [0, 0, 1], qL [0, 1] * qL [1, 0, 1]⟩
/-- `1/(x·(x³+1)^(1/3))`, written `y²/(x·(x³ + 1))` on `y³ = x³ + 1`. -/
def inpK : AlgInput := ⟨⟨3, [-(qL [1, 0, 0, 1]), 0, 0]⟩, [0, 0, 1], qL [0, 1] * qL [1, 0, 0, 1]⟩

/-- M2: per nonlinear factor of `red inp` (as `rbAt`): `(fast = signed, the control differs, outcome)`. -/
def checksM2 (inp : AlgInput) (bad : Bool) (badMemo : Bool := false) : List (Bool × Bool × String) := Id.run do
  let J := red inp
  let mut out := []
  if h : superM1 J.C = true then
    match hf : superF J.C with
    | none => return out
    | some f =>
      for i in List.range (resFactors J).length do
        if hc : 2 ≤ ((resFactors J).getD i 0).natDegree ∧
            checkIrrZ ((resFactors J).getD i 0) (zcertOf ((resFactors J).getD i 0)) = true then
          let _inst : Fact (Irreducible (resField J i).poly) := factResField J i hc.1 hc.2
          let a := M2.rbFactor J i h f hf
          let o := rbFactorOrig J i h f hf
          let c := (if bad then !rbEq (rbFactorBad J i h f hf) o else true) &&
            (if badMemo then !rbEq (rbFactorBadMemo J i h f hf) o else true)
          out := out ++ [(rbEq a o, c, outStr a)]
  return out

/-- M3 (Kummer): per nonlinear factor of `fs = resFactors3 J`, `J = red (normIn inp)` (as `rbAtL`). -/
def checksK (inp0 : AlgInput) : List (Bool × String) := Id.run do
  let mut out := []
  if kumIn inp0.C = false then return out
  let J := red (normIn inp0)
  if h : kumSqf J.C = true then
    match hf : superF J.C with
    | none => return out
    | some f =>
      for i in List.range (resFactors3 J).length do
        if hc : 2 ≤ ((resFactors3 J).getD i 0).natDegree ∧
            checkIrrZ ((resFactors3 J).getD i 0) (zcertOf ((resFactors3 J).getD i 0)) = true then
          let _inst : Fact (Irreducible (resFieldL (resFactors3 J) i).poly) :=
            factResFieldL (resFactors3 J) i hc.1 hc.2
          let a := M3.rbFactorL J (resFactors3 J) rfl i h f hf
          let o := rbFactorLOrig J (resFactors3 J) rfl i h f hf
          out := out ++ [(rbEq a o, outStr a)]
  return out

-- M2: fast = signed on both samples; the control (wrong shared y-powers) differs where the factor is principal
#guard checksM2 inpM2 false == [(true, true, "notPrin")]
-- c3: on the first sample three divisors, two with equal multiplicities (so the memo reuses one result), and the
-- control (a memo keyed only at infinity, reusing the first divisor's result for the non-principal middle one) differs
#guard memoShape inpM2 == [(3, 2)]
#guard checksM2 inpM2 false (badMemo := true) == [(true, true, "notPrin")]
#guard checksM2 inpM2x true == [(true, true, "ok N=2 2")]
-- M3 (Kummer): fast = signed
#guard checksK inpK == [(true, "ok N=3 2")]

end Risch.AlgC.M3.Test.C7aShare
