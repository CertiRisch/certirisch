import Risch.GC.C6c.PrinFast
import Risch.GC.R2Decide

/-!
# class C speed-up (made for the old ℚ run, removed in ADR 0065 §28.59) D2 (the lead, 2026-12-21): `prinOfC_eq_F` on real supports

`Risch/GC/C6c/PrinFast.lean` proves `prinOfC = prinOfCF` (columns from per-place tables `x(t)ˡ·Eⱼ`, `mulXP`) and makes
compiled code run `prinOfCF` (`@[csimp] prinOfC_eq_F`). These guards build the run's own data (the accepted `B`, `mc`,
`Bi`, `δ`; C4's `resDivC` support over `ℚ`, or C6a's `resDivCK` support over `Kᵢ = ℚ[z]/(Rᵢ)`; the support lifted to
`precNC`, as `ratBranchC0` and `rbFactorC0` do) and compare, on every unknown `xˡ·Bⱼ` of `unkC`, the fast column
(`colFastPF`) with the original (`condAllC ++ condInfC`), and the whole answer of `prinOfCF` with `prinCorePF` run on
the original columns (`prinCorePF` is not rewritten by the `@[csimp]`). Negative control: the same tables built with
`x(t)`'s constant term `α` replaced by `α + 1` (`mulXPBad`) differ from the original on the same supports, so the comparison is not
vacuous.
-/

namespace McSpeedPrin
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.K Risch.NumField

variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-- The original column of `xˡ·Bⱼ` (`prinOfC`'s body). -/
def colOld (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : WSuppK K W) (m : Mults) (M dδ : ℕ)
    (c : ℕ × ℕ) : List K :=
  condAllC C B s m (deltaC s m) (monoUK C.n c.1 c.2) ++ condInfC C Bi δs s m M dδ (monoUK C.n c.1 c.2)

/-- Negative control: `x(t)·S` with `x(t)`'s constant term `α` replaced by `α + 1` (it reaches coefficient 0, which
every place reads, including places at infinity, where `α = 0`). -/
def mulXPBad (w : PlaceWK K W) (T : ℕ) (S : List (Poly K)) : List (Poly K) :=
  let A := S.toArray
  (List.range T).map fun j =>
    nred w.μ ((w.α + 1) * A.getD j 0 + if w.e ≤ j then w.c * A.getD (j - w.e) 0 else 0)

def tabBad (D : Curve K) (B : OrderBasis K) (w : PlaceWK K W) (J : ℕ → ℕ) : Array (Array (List (Poly K))) :=
  ((List.range D.n).map fun j => M4.P6.iterArr (mulXPBad w (truncPF w)) (basePF D B w j) (J j)).toArray

/-- `colFastPF` with the control's tables. -/
def colBad (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : WSuppK K W) (m : Mults) (M dδ : ℕ)
    (c : ℕ × ℕ) : List K :=
  let J : ℕ → ℕ := fun j => ((M : ℤ) - δs.getD j 0).toNat
  ((finsPF C B δs s m M).flatMap fun p => colTabPF C B p.1 p.2.1 J (tabBad C B p.1 J) c.1 c.2 (monoUK C.n c.1 c.2)) ++
    (infsPF C Bi δs s m M dδ).flatMap fun p =>
      if c.2 ≤ J c.1 then colTabPF C.atInf Bi p.1 p.2.1 J (tabBad C.atInf Bi p.1 J) c.1 (J c.1 - c.2)
        (uStarC C.n M δs (monoUK C.n c.1 c.2))
      else condVecB C.atInf Bi p.1 p.2.1 (uStarC C.n M δs (monoUK C.n c.1 c.2))

/-- `(unknowns, fast columns agree, control columns agree, answers agree, answer found)`. -/
def compare (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ) (s : WSuppK K W)
    (m : Mults) : ℕ × Bool × Bool × Bool × Bool :=
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let M := boundC δ.natDegree m
  -- the columns are compared on a wider range than the run's (`M + 3`: entries `l ≤ M − δⱼ + 3`, and their reversed
  -- indices at infinity); `colFastPF_eq` holds for every `M`, and the run's `M` alone gives few unknowns here
  let us := unkC C.n (M + 3) δs
  let old := us.map (colOld C B Bi δs s m (M + 3) δ.natDegree)
  let fast := us.map (colFastPF C B Bi δs s m (M + 3) δ.natDegree)
  let bad := us.map (colBad C B Bi δs s m (M + 3) δ.natDegree)
  let a1 := prinCorePF C mc δs s m B (colOld C B Bi δs s m)
  let a2 := prinOfCF C B mc Bi δs s m
  let key : Option (PCert K) → Option (List (Poly K) × List (Poly K)) := fun o => o.map fun pc => (pc.u, pc.u')
  (us.length, decide (fast = old), decide (bad = old), decide (key a1 = key a2), a2.isSome)

/-- Over `ℚ`: `ratBranchC0`'s data. -/
def overQ (inp : AlgInput) : Option (ℕ × Bool × Bool × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    (C4.resDivC inp.C B mc (remC inp B mc)).map fun (_, s, Δ) =>
      let m₁ := divMults (scaleOf Δ) Δ
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m₁)
      compare inp.C B mc Bi δ s' m₁
  | _ => none

/-- Over `Kᵢ`: `rbFactorC0`'s data for the first nonlinear certified factor, its first coordinate. -/
def overK (inp : AlgInput) : Option (ℕ × Bool × Bool × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi _ δ =>
    let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
    match (List.range Rs.length).find? (fun i => 2 ≤ (Rs.getD i 0).natDegree &&
        checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0))) with
    | none => none
    | some i =>
      if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
        haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
        let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
        let CK := inp.C.baseChange (NF P)
        let BK : OrderBasis (NF P) := OrderBasis.bc B
        let mcK : MaxCert (NF P) := MaxCert.bc mc
        let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
        match C6a.resDivCK inp.C B mc (remC inp B mc) i with
        | none => none
        | some (_, s, mDs) =>
          match mDs with
          | [] => none
          | Δ :: _ =>
            let m₁ := divMults (scaleOf Δ) Δ
            let s' := liftSuppC CK s (precNC CK BK BiK δ s m₁)
            some (compare CK BK mcK BiK δ s' m₁)
      else none
  | _ => none

def X : PQ := CPolynomial.X
/-- `y² = x`, `dx/(x² + 1)`: residues `±i/2`, `Kᵢ = ℚ(i)`. -/
def I1 : AlgInput := ⟨⟨2, [-X, 0]⟩, [1], X ^ 2 + 1⟩
/-- `y² = x`, `dx/(x − 1)` (rational residues: `resDivC`'s ℚ support). -/
def I4 : AlgInput := ⟨⟨2, [-X, 0]⟩, [1], X - 1⟩

/-- `y² = x² + 1`, `dx/(x² + 2)`: residue field `ℚ(√−2)`-like quadratic. -/
def J2 : AlgInput := ⟨⟨2, [-(X ^ 2 + 1), 0]⟩, [1], X ^ 2 + 2⟩

-- the fast columns and answers agree with the original; the control's columns do not; an answer is found
#guard (overQ I4).map (fun r => r.1 > 1 && r.2.1 && !r.2.2.1 && r.2.2.2.1 && r.2.2.2.2) == some true
#guard (overK I1).map (fun r => r.1 > 1 && r.2.1 && !r.2.2.1 && r.2.2.2.1 && r.2.2.2.2) == some true
#guard (overK J2).map (fun r => r.1 > 1 && r.2.1 && !r.2.2.1 && r.2.2.2.1 && r.2.2.2.2) == some true

end McSpeedPrin
