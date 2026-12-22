import Risch.AlgC.M3.RunK1

/-!
# ADR 0065 C7a speed-up (a): `prinOfK3_eq_F` against the signed body, on sample inputs (§29.18)

`prinOfK3_eq_F` (`Risch/AlgC/M3/PrinK3Fast.lean`) replaces the compiled code of the signed body M3-D35 `prinOfK3`.
Compiled code here calls the fast version, so the original is compared through a verbatim copy (`prinOfK3Orig`),
proved equal to the signed definition by `rfl` (so the copy is the signed body, not a paraphrase), and compiled here
without the `@[csimp]` (its helper `M2.condAllK` is not replaced). As `Test/Adr65C7aFast.lean` does for `prinOfK`.

Sample: the divisors that milestone 3's Kummer path (`integrateK1`'s R-B branch) builds on `1/(x·(x³+1)^(1/3))`
(residue field of degree 2; two divisors with 9 unknowns each, both principal).
Control: a wrong fast variant (each place's `y`-powers in reverse order) differs from the signed body on the sample.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3 Risch.NumField
  Risch.Linear

namespace Risch.AlgC.M3.Test.C7aFastK3

/-- Verbatim copy of the signed body M3-D35 `prinOfK3`. -/
def prinOfK3Orig {K : Type} [Field K] [DecidableEq K] {W : Type}
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let g := Nat.gcd n mdeg
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let us := M1.unknowns n mdeg δ.natDegree (g * minInf m.inf)
  let col : ℕ × ℕ → List K := fun c =>
    M2.condAllK C s m (M2.monoUK n c.1 c.2) ++ condInfK3 C s m δ.natDegree c
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match M2.invOfK C u δ δ' (g * maxInf m.inf) with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK C.n) (M2.mcPowK C) s m (M2.zeroOnK s) pc then some pc
      else none

/-- The copy is the signed body. -/
example : @prinOfK3Orig = @prinOfK3 := rfl

/-- Control: the columns with each place's `y`-powers in reverse order. -/
def condAllKBad {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K)
    (s : Risch.GC.K.WSuppK K W) (mD : Mults) (u : List (Poly K)) : List K :=
  condAllKP C s (s.fins.map fun fw => fw.places.map fun w => (ypowsK C w (placeT w)).reverse) mD u

def qL (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

/-- `1/(x·(x³+1)^(1/3))`, written `y²/(x·(x³ + 1))` on `y³ = x³ + 1`. -/
def inpK : AlgInput := ⟨⟨3, [-(qL [1, 0, 0, 1]), 0, 0]⟩, [0, 0, 1], qL [0, 1] * qL [1, 0, 0, 1]⟩

def pcKey {K : Type} [Zero K] (pc : Risch.GC.PCert K) : List (Poly K) × List ℕ × List (Poly K) × List ℕ :=
  (pc.u, pc.aexp, pc.u', pc.aexp')

/-- For every nonlinear residue factor on `integrateK1`'s R-B path (as `rbFactorL`): per divisor
`(prinOfK3 = prinOfK3Orig, condAllK = condAllKP on every column, condAllK ≠ condAllKBad on some column,
number of unknowns, prinOfK3 answered)`. -/
def prinChecks (inp0 : AlgInput) : List (Bool × Bool × Bool × ℕ × Bool) := Id.run do
  let mut out := []
  if kumIn inp0.C = false then return out
  let J := red (normIn inp0)
  if h : kumSqf J.C = true then
    let fs := resFactors3 J
    match hf : superF J.C with
    | none => return out
    | some f =>
      for i in List.range fs.length do
        if hc : 2 ≤ (fs.getD i 0).natDegree ∧ checkIrrZ (fs.getD i 0) (zcertOf (fs.getD i 0)) = true then
          let _inst : Fact (Irreducible (resFieldL fs i).poly) := factResFieldL fs i hc.1 hc.2
          let P := resFieldL fs i
          let r := resDivNFL F2 J fs i
          let fK : Poly (NF P) := mapP f
          let p := primeRBS3 P r.2.1 fK J.C h f hf (@lenInf3_resDivNFC3 F2 J i (by assumption) h f hf)
          let Rp := Risch.GC.K.nfAt P p
          let CK := J.C.baseChange (NF P)
          let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
          let Nks := ds.map fun gd => ordRedK3 Rp CK r.2.1 gd.2 (ordFuel3 p CK.n fK.natDegree)
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let prec := (ds.map fun gd => precNK3 CK.n CK.infExp (Mults.smul (N : ℤ) gd.2)).foldl max 0
            let s' := supportNK3 F2 P CK r.2.1 prec
            for gd in ds do
              let mN := Mults.smul (N : ℤ) gd.2
              let a := prinOfK3 CK s' mN
              let b := prinOfK3Orig CK s' mN
              let δ := piPow (s'.fins.map (·.π)) ((s'.fins.zip mN.fin).map fun fd => M2.clearExpK fd.1 fd.2)
              let mdeg := ((Risch.GC.K.superF CK).getD 0).natDegree
              let us := M1.unknowns CK.n mdeg δ.natDegree (Nat.gcd CK.n mdeg * minInf mN.inf)
              let colsOk := us.all fun c =>
                decide (condAllK CK s' mN (monoUK CK.n c.1 c.2) =
                  condAllKP CK s' (supPre CK s') mN (monoUK CK.n c.1 c.2))
              let badDiffers := us.any fun c =>
                !decide (condAllK CK s' mN (monoUK CK.n c.1 c.2) = condAllKBad CK s' mN (monoUK CK.n c.1 c.2))
              out := out ++ [(decide (a.map pcKey = b.map pcKey), colsOk, badDiffers, us.length, a.isSome)]
  return out

/-- `prinOfK3` on `inp`'s divisors: fast = signed (whole answer and every column), the control differs on some
column, and the shape (unknowns per divisor, which divisors are principal) is `shape`. -/
def prinOk (inp : AlgInput) (shape : List (ℕ × Bool)) : Bool :=
  let r := prinChecks inp
  r.all (fun x => x.1 && x.2.1) && r.any (fun x => x.2.2.1) && r.map (fun x => (x.2.2.2.1, x.2.2.2.2)) == shape

def kind {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

-- `1/(x·(x³+1)^(1/3))`: two divisors, 9 unknowns each, both principal
#guard prinOk inpK [(9, true), (9, true)]
-- negative control on `prinOk`'s own reading: a wrong shape is rejected
#guard !prinOk inpK [(9, true), (9, false)]
-- the run, end to end through the fast code
#guard kind (integrateK1 inpK) == "integral 3"

end Risch.AlgC.M3.Test.C7aFastK3
