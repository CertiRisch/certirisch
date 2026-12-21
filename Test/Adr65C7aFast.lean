import Risch.AlgC.M2.RB.Run2

/-!
# ADR 0065 C7a speed-up: the two `@[csimp]`s against the signed bodies, on sample inputs

`prinOfK_eq_F` and `remBlocks_eq_F` (`Risch/AlgC/M2/RB/PrinKFast.lean`, `RemFast.lean`) replace the compiled
code of the signed bodies M2-D16 `prinOfK` and M2-D18 `remBlocks`. Compiled code here calls the fast
versions, so the originals are compared through verbatim copies (`prinOfKOrig`, `remBlocksOrig`), each
proved equal to the signed definition by `rfl` (so the copy is the signed body, not a paraphrase), and
compiled here without the `@[csimp]` (its helpers `condAllK`, `ldTerms` are not replaced).

Samples: the divisors and log blocks that milestone 2's R-B path builds on `1/(x·(x²+1)^(1/3))` (residue
field of degree 2, 2 places, 6 unknowns, `2×2` `z`-norm matrices) and `1/((x−2)·(x²+1)^(1/3))` (degree 3).
Controls: a wrong fast variant of each (the `y`-powers in reverse order; the `z`-norm columns shifted by
one power of `z`) is shown to differ from the signed body on the same samples.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField Risch.Linear

namespace Risch.AlgC.M2.Test.C7aFast

/-- Verbatim copy of the signed body M2-D16 `prinOfK`. -/
def prinOfKOrig {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let dinf := m.inf.getD 0 0
  let us := M1.unknowns n mdeg δ.natDegree dinf
  let rows := (condAllK C s m ((List.range n).map fun _ => 0)).length
  let cols : List (List K) := us.map fun c => condAllK C s m (monoUK n c.1 c.2)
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

/-- The copy is the signed body. -/
example : @prinOfKOrig = @prinOfK := rfl

/-- Verbatim copy of the signed body M2-D18 `remBlocks`. -/
def remBlocksOrig (J : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  let n := J.C.n
  let T := (superF J.C).getD 0
  let start := bsub n (gFull J) (ratB n (ratLd2 J)) 1
  blocks.foldl (fun g b =>
    ((factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTerms n T fe.1 cu).foldl
      (fun g ta => bsub n g ta.1 ta.2) g) start

example : @remBlocksOrig = @remBlocks := rfl

/-! ### Controls: wrong fast variants -/

/-- Control: `prinOfKF`'s columns with each place's `y`-powers in reverse order. -/
def condAllKBad {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W] (C : Curve K)
    (s : Risch.GC.K.WSuppK K W) (mD : Mults) (u : List (Poly K)) : List K :=
  condAllKP C s (s.fins.map fun fw => fw.places.map fun w => (ypowsK C w (placeT w)).reverse) mD u

/-- Control: `ldTrF` with the columns `(z^{j+1}·N) mod μ`. -/
def ldTrBad (n : ℕ) (T μ c : PQ) (X : Fin n → ZQ) : BElt :=
  if hn : 0 < n then
    if hd : 0 < μ.natDegree then
      let M := mulMatG n (CPolynomial.C T) X
      let N := M.det
      let w : Fin n → ZQ := fun i => M.adjugate i ⟨0, hn⟩
      let P := (mulMatG n (CPolynomial.C T) (yDer n T X)).mulVec w
      let cs : Array ZQ := ((List.range μ.natDegree).map fun j =>
        (CPolynomial.X ^ (j + 1) * N).modByMonic (zLift μ)).toArray
      let Z : Matrix (Fin μ.natDegree) (Fin μ.natDegree) PQ := fun i j => (cs.getD (j : ℕ) 0).coeff (i : ℕ)
      let S : ZQ := ∑ i : Fin μ.natDegree, CPolynomial.C (Z.adjugate i ⟨0, hd⟩) * CPolynomial.X ^ (i : ℕ)
      ⟨(List.range n).map (fun k => if h : k < n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0),
        pC (n : ℚ) * T * Z.det⟩
    else bZero n
  else bZero n

def remBlocksBad (J : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  let n := J.C.n
  let T := (superF J.C).getD 0
  let start := bsub n (gFull J) (ratB n (ratLd2 J)) 1
  blocks.foldl (fun g b =>
    ((factorQ b.1).flatMap fun fe => b.2.flatMap fun cu =>
      [(ldTrBad n T fe.1 cu.1 (yCoords n T cu.2.num), (1 : ℚ)),
       (ldTrBad n T fe.1 cu.1 (yConst n (zqOf cu.2.den)), -1)]).foldl
      (fun g ta => bsub n g ta.1 ta.2) g) start

/-! ### The samples -/

def qL (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

/-- `1/(a(x)·y)` on `y³ = x² + 1`, written `y²/(a(x)·(x² + 1))`. -/
def inpOver (a : List ℚ) : AlgInput :=
  ⟨⟨3, [-(qL [1, 0, 1]), 0, 0]⟩, [0, 0, 1], qL a * qL [1, 0, 1]⟩

/-- `1/(x·(x²+1)^(1/3))`. -/
def inpX : AlgInput := inpOver [0, 1]
/-- `1/((x−2)·(x²+1)^(1/3))`. -/
def inpX2 : AlgInput := inpOver [-2, 1]

def pcKey {K : Type} [Zero K] (pc : Risch.GC.PCert K) : List (Poly K) × List ℕ × List (Poly K) × List ℕ :=
  (pc.u, pc.aexp, pc.u', pc.aexp')

/-- For every nonlinear residue factor of `red inp` on R-B's path (as `rbFactor`): per divisor
`(prinOfK = prinOfKOrig, condAllK = condAllKP on every column, condAllK ≠ condAllKBad on some column,
number of unknowns, prinOfK answered)`. -/
def prinChecks (inp : AlgInput) : List (Bool × Bool × Bool × ℕ × Bool) := Id.run do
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
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let prec := (ds.map fun gd => precNK CK.n (Mults.smul (N : ℤ) gd.2)).foldl max 0
            let s' := supportNK F2 P CK r.2.1 prec
            for gd in ds do
              let mN := Mults.smul (N : ℤ) gd.2
              let a := prinOfK CK s' mN
              let b := prinOfKOrig CK s' mN
              let δ := piPow (s'.fins.map (·.π)) ((s'.fins.zip mN.fin).map fun fd => clearExpK fd.1 fd.2)
              let us := M1.unknowns CK.n ((Risch.GC.K.superF CK).getD 0).natDegree δ.natDegree (mN.inf.getD 0 0)
              let colsOk := us.all fun c =>
                decide (condAllK CK s' mN (monoUK CK.n c.1 c.2) =
                  condAllKP CK s' (supPre CK s') mN (monoUK CK.n c.1 c.2))
              let badDiffers := us.any fun c =>
                !decide (condAllK CK s' mN (monoUK CK.n c.1 c.2) = condAllKBad CK s' mN (monoUK CK.n c.1 c.2))
              out := out ++ [(decide (a.map pcKey = b.map pcKey), colsOk, badDiffers, us.length, a.isSome)]
  return out

/-- R-B's log blocks for `inp` (as `rbBranch2`), or `[]`. -/
def blocksOf (inp : AlgInput) : List (PQ × List (PQ × AElt)) :=
  let J := red inp
  if h : superM1 J.C = true then
    match hf : superF J.C with
    | none => []
    | some f =>
      match psiOf F2 (resFactors J) with
      | none => []
      | some cs =>
        let outs := (List.range (resFactors J).length).map (rbAt J h f hf)
        logBlocks J cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf) (outs.map RBOut.usOf)
  else []

def beltEq (a b : BElt) : Bool := decide (a.c = b.c) && decide (a.d = b.d)

/-- The largest residue-factor degree among the blocks (non-vacuity: a `z`-norm matrix of size ≥ 2). -/
def maxFactorDeg (bs : List (PQ × List (PQ × AElt))) : ℕ :=
  (bs.flatMap fun b => (factorQ b.1).map fun fe => fe.1.natDegree).foldl max 0

def kind {inp : AlgInput} : AlgResult2 inp → String
  | .integral a => s!"integral {a.blocks.length}"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

/-! ### The checks (one `#guard` per sample: each recomputes R-B's path) -/

/-- `prinOfK` on `inp`'s divisors: fast = signed (whole answer and every column), the control differs on
some column, and the shape (unknowns per divisor, which divisors are principal) is `shape`. -/
def prinOk (inp : AlgInput) (shape : List (ℕ × Bool)) : Bool :=
  let r := prinChecks inp
  r.all (fun x => x.1 && x.2.1) && r.any (fun x => x.2.2.1) && r.map (fun x => (x.2.2.2.1, x.2.2.2.2)) == shape

/-- `remBlocks` on `inp`'s blocks: fast = signed, the control differs, and a factor of degree `≥ d`. -/
def remOk (inp : AlgInput) (d : ℕ) : Bool :=
  let bs := blocksOf inp
  let o := remBlocksOrig (red inp) bs
  maxFactorDeg bs ≥ d && beltEq (remBlocks (red inp) bs) o && !beltEq (remBlocksBad (red inp) bs) o

-- `1/(x·(x²+1)^(1/3))`: two divisors, 6 unknowns each, both principal; factor of degree 2
#guard prinOk inpX [(6, true), (6, true)]
#guard remOk inpX 2
-- `1/((x−2)·(x²+1)^(1/3))`: three divisors, the middle one (6 unknowns) not principal (the `none` answer)
#guard prinOk inpX2 [(1, true), (6, false), (1, true)]
-- negative control on `prinOk`'s own reading: a wrong shape is rejected
#guard !prinOk inpX2 [(1, true), (6, true), (1, true)]

/-! ### The runs (end to end, through the fast code), as before the `@[csimp]`s -/

#guard kind (integrateM2 inpX) == "integral 3"
#guard kind (integrateM2 inpX2) == "notElementary"

end Risch.AlgC.M2.Test.C7aFast
