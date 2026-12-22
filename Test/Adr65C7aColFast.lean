import Risch.AlgC.M3.RunK1

/-!
# ADR 0065 C7a speed-ups c1 and c2: `prinOfKP` / `prinOfK3P` against their bodies before them (§29.20)

c1 builds each monomial column from the places' shared `x`-powers (`M2.condMonoK_eq`), and c2 reads `checkPrinRest`'s
finite orders from the shared `y`-powers (`M2.checkPrinRest_eq_P`). Both change only the untrusted `prinOfKP` and
`prinOfK3P`, which the compiled code runs through `prinOfK_eq_F` and `prinOfK3_eq_F` (re-proved). The reference here
is a verbatim copy of each body as it was before c1 and c2 (main `c5c94e7`: `prinOfKPOld`, `prinOfK3POld`), run inside a
copy of the factor body (`rbFactorM 0`, `rbFactorLM 0`); the compiled signed factor bodies `M2.rbFactor` and
`M3.rbFactorL` run the new code (`Test/Adr65C7aCsimpCalls.lean` checks the compiled calls).

Controls, each a copy of the new body with one fault, must differ where the factor is principal:
- c1 (mode 1): the `x`-powers off by one (the column of `xʲ yⁱ` built from `xʲ⁺¹`'s series);
- c2 (mode 2): the final check reading each place's `y`-powers in reverse order.
Samples as in `Test/Adr65C7aShare.lean`.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3 Risch.NumField
  Risch.Linear

namespace Risch.AlgC.M3.Test.C7aColFast

section Bodies
open Risch.AlgC.M2

/-- Verbatim copy of `M2.prinOfKP` before c1 and c2 (main `c5c94e7`). -/
def prinOfKPOld {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K))))) (m : Mults) :
    Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := m.inf.getD 0 0
  let us := M1.unknowns n mdeg δ.natDegree dinf
  let rows := (condAllKP C s pre m ((List.range n).map fun _ => 0)).length
  let cols : List (List K) := us.map fun c => condAllKP C s pre m (monoUK n c.1 c.2)
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfK C u δ δ' dinf with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK C.n) (mcPowK C) s m (zeroOnK s) pc then some pc else none

/-- The new `M2.prinOfKP` with one fault: `mode = 1` (c1) the `x`-powers off by one; `mode = 2` (c2) the final
check's `y`-powers reversed. -/
def prinOfKPCtl (mode : ℕ) {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K))))) (m : Mults) :
    Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := m.inf.getD 0 0
  let us := M1.unknowns n mdeg δ.natDegree dinf
  let preX := if mode = 1 then s.fins.map (fun fw => fw.places.map fun w =>
    (xpowsK w (placeT w) (xLen us + 1)).tail) else supPreX s (xLen us)
  let rows := (condAllKP C s pre m ((List.range n).map fun _ => 0)).length
  let cols : List (List K) := us.map fun c => condMonoK C s pre preX m c.1 c.2
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfK C u δ δ' dinf with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if checkPrinRestP C (mcPowK C) s (if mode = 2 then pre.map (·.map List.reverse) else pre) m (zeroOnK s) pc then some pc else none

end Bodies

/-- Verbatim copy of `M3.prinOfK3P` before c1 and c2 (main `c5c94e7`). -/
def prinOfK3POld {K : Type} [Field K] [DecidableEq K] {W : Type}
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K))))) (m : Mults) :
    Option (Risch.GC.PCert K) :=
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
    M2.condAllKP C s pre m (M2.monoUK n c.1 c.2) ++ condInfK3 C s m δ.natDegree c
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

/-- The new `M3.prinOfK3P` with one fault (modes as for `prinOfKPCtl`). -/
def prinOfK3PCtl (mode : ℕ) {K : Type} [Field K] [DecidableEq K] {W : Type}
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K))))) (m : Mults) :
    Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let g := Nat.gcd n mdeg
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let us := M1.unknowns n mdeg δ.natDegree (g * minInf m.inf)
  let preX := if mode = 1 then s.fins.map (fun fw => fw.places.map fun w =>
    (M2.xpowsK w (M2.placeT w) (M2.xLen us + 1)).tail) else M2.supPreX s (M2.xLen us)
  let col : ℕ × ℕ → List K := fun c =>
    M2.condMonoK C s pre preX m c.1 c.2 ++ condInfK3 C s m δ.natDegree c
  let rows := (M2.condAllKP C s pre m (M2.monoUK n 0 0) ++ condInfK3 C s m δ.natDegree (0, 0)).length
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
      if M2.checkPrinRestP C (M2.mcPowK C) s (if mode = 2 then pre.map (·.map List.reverse) else pre) m (M2.zeroOnK s) pc then some pc
      else none

/-- The M2 factor body (as `M2.rbFactor`), with `prinOfKPOld` (`mode = 0`) or a control. -/
def rbFactorM (mode : ℕ) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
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
      (if mode = 0 then prinOfKPOld CK s' (supPre CK s') mN else prinOfKPCtl mode CK s' (supPre CK s') mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

/-- The M3 factor body (as `M3.rbFactorL`), with `prinOfK3POld` (`mode = 0`) or a control. -/
def rbFactorLM (mode : ℕ) (inp : AlgInput) (fs : List PQ) (hfs : fs = resFactors3 inp) (i : ℕ)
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
      (if mode = 0 then prinOfK3POld CK s' (supPre CK s') mN else prinOfK3PCtl mode CK s' (supPre CK s') mN).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
    if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
  else .noOrder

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

/-- M2: per nonlinear factor of `red inp` (as `rbAt`): `with `mode = 0` (the compiled `M2.rbFactor` = the old body, outcome), else
(the control = the old body, the control's outcome)`. -/
def checksM2 (inp : AlgInput) (mode : ℕ) : List (Bool × String) := Id.run do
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
          let o := if mode = 0 then a else rbFactorM mode J i h f hf
          out := out ++ [(rbEq (rbFactorM 0 J i h f hf) o, outStr o)]
  return out

/-- M3 (Kummer): per nonlinear factor of `fs = resFactors3 J`, `J = red (normIn inp)` (as `rbAtL`). -/
def checksK (inp0 : AlgInput) (mode : ℕ) : List (Bool × String) := Id.run do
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
          let o := if mode = 0 then a else rbFactorLM mode J (resFactors3 J) rfl i h f hf
          out := out ++ [(rbEq (rbFactorLM 0 J (resFactors3 J) rfl i h f hf) o, outStr o)]
  return out

-- the new code = the old body on every sample (M2 R-B path, both outcomes; M3 Kummer)
#guard checksM2 inpM2 0 == [(true, "notPrin")]
#guard checksM2 inpM2x 0 == [(true, "ok N=2 2")]
#guard checksK inpK 0 == [(true, "ok N=3 2")]
-- the controls differ where the factor is principal
#guard checksM2 inpM2x 1 == [(false, "notPrin")]
#guard checksM2 inpM2x 2 == [(false, "notPrin")]
#guard checksK inpK 1 == [(false, "notPrin")]
#guard checksK inpK 2 == [(false, "notPrin")]

end Risch.AlgC.M3.Test.C7aColFast
