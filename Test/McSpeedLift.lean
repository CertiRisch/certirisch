import Risch.GC.C6c.Defs
import Risch.GC.R2Decide

/-!
# class C speed-up (made for the old ℚ run, removed in ADR 0065 §28.59) D1 (the lead, 2026-12-21): `liftWN_eq_F` on real supports

`Risch/GC/C4/LiftFast.lean` proves `liftW1F = liftW1` and makes `liftWN` run `liftWNF` in compiled code
(`@[csimp] liftWN_eq_F`). These guards run the fast lift and a local copy of the original loop (`liftWNO`, calling
`liftW1` directly, which the `@[csimp]` does not touch) on the places of real supports, over `ℚ` (C4's `resDivC`
support) and over a number field (C6a's `resDivCK` support over `Kᵢ = ℚ[z]/(Rᵢ)`), and compare every place's lifted
`ys`, `z0` and `M`. Negative control: a fast step with Horner's leading term dropped (`liftW1Bad`) differs from the
original on the same supports, so the comparison is not vacuous.
-/

namespace McSpeedLift
open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c Risch.GC.K Risch.NumField

/-- The original loop, calling `liftW1` (not rewritten by the `@[csimp]` on `liftWN`). -/
def liftWNO {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) : PlaceWK K W → ℕ → PlaceWK K W
  | w, 0 => w
  | w, k + 1 => liftWNO D (liftW1 D w) k

/-- Negative control: `gRow0` without the leading term (`a_n = 1`): a wrong `f`. -/
def liftW1Bad {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) (w : PlaceWK K W) : PlaceWK K W :=
  let w1 : PlaceWK K W := { w with ys := w.ys ++ [w.z0], M := w.M + 1 }
  let T := w1.M + 2
  let g := (List.range D.n).reverse.foldl (fun acc i =>
    sadd T (smul' w.μ T acc ((List.range T).map (lget w1.ys))) (sevalQ w.μ T (coefA D i) (w1.xs T))) []
  { w1 with z0 := nred w.μ (-(lget g w1.M) * w.dinv) }

def liftWNBad {K : Type} [Field K] [DecidableEq K] {W : Type} (D : Curve K) : PlaceWK K W → ℕ → PlaceWK K W
  | w, 0 => w
  | w, k + 1 => liftWNBad D (liftW1Bad D w) k

/-- A place's lifted data. -/
def key {K : Type} [Zero K] {W : Type} (w : PlaceWK K W) : List (Poly K) × Poly K × ℕ := (w.ys, w.z0, w.M)

/-- Every place of `s` (finite ones on `C`, those at infinity on `C.atInf`): `step` agrees with the original. -/
def agrees {K : Type} [Field K] [DecidableEq K] {W : Type} (step : Curve K → PlaceWK K W → ℕ → PlaceWK K W)
    (C : Curve K) (s : WSuppK K W) (N : ℕ) : Bool :=
  (s.fins.flatMap (·.places)).all (fun w => decide (key (step C w N) = key (liftWNO C w N))) &&
    s.inf.places.all (fun w => decide (key (step C.atInf w N) = key (liftWNO C.atInf w N)))

/-- The number of places compared. -/
def nplaces {K : Type} [Zero K] {W : Type} (s : WSuppK K W) : ℕ :=
  (s.fins.flatMap (·.places)).length + s.inf.places.length

/-- Over `ℚ`: `resDivC`'s support of `inp`. `(places, fast agrees, control agrees)`. -/
def overQ (inp : AlgInput) (N : ℕ) : Option (ℕ × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    (C4.resDivC inp.C B mc (remC inp B mc)).map fun (_, s, _) =>
      (nplaces s, agrees liftWNF inp.C s N, agrees liftWNBad inp.C s N)
  | _ => none

/-- Over `Kᵢ`: `resDivCK`'s support for the first nonlinear certified factor. `(places, fast agrees, control agrees)`. -/
def overK (inp : AlgInput) (N : ℕ) : Option (ℕ × Bool × Bool) :=
  match R2.absIrrDecide inp.C with
  | .accept B mc _ _ _ =>
    let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
    match (List.range Rs.length).find? (fun i => 2 ≤ (Rs.getD i 0).natDegree &&
        checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0))) with
    | none => none
    | some i =>
      if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
        haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
        let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
        let CK := inp.C.baseChange (NF P)
        (C6a.resDivCK inp.C B mc (remC inp B mc) i).map fun (_, s, _) =>
          (nplaces s, agrees liftWNF CK s N, agrees liftWNBad CK s N)
      else none
  | _ => none

def X : PQ := CPolynomial.X
/-- `y² = x`, `dx/(x² + 1)`: residues `±i/2`, `Kᵢ = ℚ(i)`. -/
def I1 : AlgInput := ⟨⟨2, [-X, 0]⟩, [1], X ^ 2 + 1⟩
/-- The node `y² + x²(1 + x) = 0`, `y/x² dx`. -/
def I2 : AlgInput := ⟨⟨2, [X ^ 2 + X ^ 3, 0]⟩, [0, 1], X ^ 2⟩
/-- `y⁴ = 1 − x`, `y/(x + 1) dx` (Rubi 1.1.1.2 #1034's curve, quartic residue factor). -/
def I3 : AlgInput := ⟨⟨4, [X - 1, 0, 0, 0]⟩, [0, 1], X + 1⟩
/-- `y² = x`, `dx/(x − 1)` (rational residues: `resDivC`'s ℚ support; the place over `x = 1` has a non-trivial `y`-series, so the control differs there). -/
def I4 : AlgInput := ⟨⟨2, [-X, 0]⟩, [1], X - 1⟩

-- over a number field: the fast lift agrees with the original on every place, and the control does not
#guard (overK I1 4).map (fun r => r.1 > 0 && r.2.1 && !r.2.2) == some true
#guard (overK I2 4).map (fun r => r.1 > 0 && r.2.1 && !r.2.2) == some true
#guard (overK I3 3).map (fun r => r.1 > 0 && r.2.1 && !r.2.2) == some true
-- over ℚ
#guard (overQ I4 5).map (fun r => r.1 > 0 && r.2.1 && !r.2.2) == some true
-- N = 0: no step, trivially equal (and the control too)
#guard (overK I1 0).map (fun r => r.2.1 && r.2.2) == some true

end McSpeedLift
