import Risch

/-!
# ADR 0060 stage S5a: tests of `prinOf3` (M3-D27 v2), `prinOfK3`, `ordRedK3`, `precP3`, `precPK3`

The signed-off drafts' tests (§11q, `Tests6.lean`, 44 `#guard`s; the mutation spec
`~/scratch/adr60/s5/mutants6.json`, 26/26 caught). Curves: `y² = x⁴ + 1` (`g = 2`), `y² = x³ + 1` (`g = 1`,
milestone 1's fixtures), `y³ = x³ + 1` (a degree-2 place at infinity), `y⁴ = x⁶ + 1` (`e = 2`, `r' = 1`),
`y² = (x² + x)² + 1` (`rev f ≠ f`), `y⁶ = 4x² + 1` (`e = 3`, `r' = 2`, `θ = ∓2`). Orders are checked by two
routes: `ordRedK3` over `𝔽_p`, and the least multiple `prinOf3` finds principal. The S1b stand-in
(`prinOf3S1b`) is compared at `g = 1` (equal) and on the refuted data (misses).
-/

namespace Risch.AlgC.M3.T60S5
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M3 Risch.AlgC.F2

def q (cs : List ℚ) : PQ := Risch.JacK.ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
/-- `y² = x⁴ + 1`: `g = 2` places at infinity, `θ = 1` (`∞₊`, `y ~ x²`) then `θ = −1`. -/
def C₀ : Curve := sup 2 (q [1, 0, 0, 0, 1])
def s0 : WSupp := ⟨[], fibreInfOf3 C₀⟩
def sK : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert) := Risch.GC.K.WSupp.toK s0
/-- `y² = x³ + 1` (`g = 1`), milestone 1's fixtures over `x = 2` (`y = ±3`). -/
def C3 : Curve := ⟨2, [q [-1, 0, 0, -1], 0]⟩
def sN (N : ℕ) : WSupp := ⟨[fibreOfN factorSystemNF C3 (q [-2, 1]) N], fibreInfOf3 C3⟩
/-- `y² = x⁴ + 1` with the fibre over `x = 2` (one place, `y = ±√17`). -/
def sF (N : ℕ) : WSupp := ⟨[fibreOfN factorSystemNF C₀ (q [-2, 1]) N], fibreInfOf3 C₀⟩
/-- `y³ = x³ + 1` (`g = 3`): places at infinity over the factors `Y − 1`, `Y² + Y + 1` of `Y³ − 1`. -/
def Cc : Curve := sup 3 (q [1, 0, 0, 1])
def sc : WSupp := ⟨[], fibreInfOf3 Cc⟩
def scK : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert) := Risch.GC.K.WSupp.toK sc
def Rq (p : ℕ) : Risch.GC.K.DegOnePrime ℚ := Risch.K0.G5C.Rp p

/-- The new `prinOf3`'s answer passes its self-check, or is `none`. -/
def okP (C : Curve) (s : WSupp) (mD : Mults) : Option Bool :=
  (prinOf3 C s mD).map fun pc => checkPrinP3 C s mD (Mults.zeroOn s) pc
/-- The S1b stand-in's answer. -/
def okPold (C : Curve) (s : WSupp) (mD : Mults) : Option Bool :=
  (Risch.AlgC.M3.prinOf3S1b C s mD).map fun pc => checkPrinP3 C s mD (Mults.zeroOn s) pc
def certU (pc : Option PCert) : Option (List (List ℚ)) := pc.map fun pc => pc.u.map fun a => (List.range 4).map a.coeff
/-- The least `k ≤ K` with `k·D` principal by the new `prinOf3` (an independent route to the order). -/
def firstPrin (C : Curve) (s : WSupp) (mD : Mults) (K : ℕ) : Option ℕ :=
  ((List.range K).map (· + 1)).find? fun k => (okP C s (Mults.smul k mD)).isSome

-- the supports are checked
#guard checkSuppP3 C₀ s0 && checkSuppP3 C₀ (sF 6) && checkSuppP3 Cc sc && (List.range 4).all fun i => checkSuppP3 C3 (sN (i + 2))
#guard (s0.inf.places.length, sc.inf.places.map (·.μ.natDegree), (sF 6).fins.map fun f => f.places.map fun w => (w.e, w.μ.natDegree)) ==
  (2, [1, 2], [[(1, 2)]])

/-! ### `prinOf3` (M3-D27 v2) -/
-- (T1) `±2(∞₊ − ∞₋) = div(y ∓ x²)` found, with `u = y − x²`; `D = 0` found
#guard [okP C₀ s0 ⟨[], [2, -2]⟩, okP C₀ s0 ⟨[], [-2, 2]⟩, okP C₀ s0 ⟨[], [0, 0]⟩] == [some true, some true, some true]
#guard certU (prinOf3 C₀ s0 ⟨[], [2, -2]⟩) == some [[0, 0, -1, 0], [1, 0, 0, 0]]
-- (T2) honest `none`: `±(∞₊ − ∞₋)` is not principal (genus 1)
#guard [okP C₀ s0 ⟨[], [1, -1]⟩, okP C₀ s0 ⟨[], [-1, 1]⟩] == [none, none]
-- (T3) the stand-in fails T1 (the S4 refutation's data)
#guard [okPold C₀ s0 ⟨[], [2, -2]⟩, okPold C₀ s0 ⟨[], [-2, 2]⟩] == [none, none]
-- (T4) a finite fibre and both places at infinity: `a = (y − x²)/(x − 2)`, its mirror, its inverse;
-- `P − ∞₊ − ∞₋`-type shift by `∞₋ − ∞₊` is not principal; the stand-in misses `a`
#guard [6, 8].all fun N => [precP3 C₀ (sF N) ⟨[[-1]], [3, -1]⟩, okP C₀ (sF N) ⟨[[-1]], [3, -1]⟩ == some true,
  okP C₀ (sF N) ⟨[[-1]], [-1, 3]⟩ == some true, okP C₀ (sF N) ⟨[[1]], [-3, 1]⟩ == some true,
  okP C₀ (sF N) ⟨[[-1]], [2, 0]⟩ == none, okPold C₀ (sF N) ⟨[[-1]], [3, -1]⟩ == none].all id
-- (T5) degenerate: equal multiplicities at infinity (`a = 1/(x − 2)`): no rows at infinity, found
#guard okP C₀ (sF 6) ⟨[[-1]], [1, 1]⟩ == some true && okP C₀ (sF 6) ⟨[[1]], [-1, -1]⟩ == some true
-- (T6) degenerate `g = 1`: the new body is the stand-in's on milestone 1's fixtures (answers and certificate)
#guard [(sN 4, (⟨[[-3, -3]], [6]⟩ : Mults)), (sN 4, ⟨[[3, 3]], [-6]⟩), (sN 8, ⟨[[3, -3]], [0]⟩), (sN 8, ⟨[[1, -1]], [0]⟩),
  (sN 2, ⟨[[0, 0]], [0]⟩), (sN 3, ⟨[[-3, -3]], [6]⟩)].all fun sm => okP C3 sm.1 sm.2 == okPold C3 sm.1 sm.2 &&
    certU (prinOf3 C3 sm.1 sm.2) == certU (Risch.AlgC.M3.prinOf3S1b C3 sm.1 sm.2)
#guard [okP C3 (sN 4) ⟨[[-3, -3]], [6]⟩, okP C3 (sN 8) ⟨[[3, -3]], [0]⟩, okP C3 (sN 8) ⟨[[1, -1]], [0]⟩] == [some true, some true, none]
-- (T7) `g = 3`, a degree-2 place at infinity: `D = −2∞₁ + ∞₂ = div((x − y)⁻¹)`: `k·D` found while `precP3`
-- holds (`k ≤ 3`); `precP3` fails exactly where the fixed-precision fibre is too short (`k ≥ 4`), though `precP` holds
#guard (List.range 6).map (fun k => (precP3 Cc sc ⟨[], [-2 * (k + 1 : ℤ), k + 1]⟩, okP Cc sc ⟨[], [-2 * (k + 1 : ℤ), k + 1]⟩)) ==
  [(true, some true), (true, some true), (true, some true), (false, none), (false, none), (false, none)]
#guard (List.range 6).all fun k => precP Cc sc ⟨[], [-2 * (k + 1 : ℤ), k + 1]⟩

/-! ### `precP3` (M3-D27p) -/
-- (T8) `g = 1`: `precP3` agrees with `precP` on the fixtures (at the fibres' own precision); the sweep over
-- precisions 0–12 at infinity is T8s (below, §11w)
#guard [(sN 4, (⟨[[-3, -3]], [6]⟩ : Mults)), (sN 3, ⟨[[-3, -3]], [6]⟩), (sN 8, ⟨[[3, -3]], [0]⟩), (sN 2, ⟨[[3, 3]], [-6]⟩)].all
  fun sm => precP C3 sm.1 sm.2 == precP3 C3 sm.1 sm.2
#guard (List.range 6).map (fun k => precP3 C₀ s0 ⟨[], [2 * (k + 1 : ℤ), -2 * (k + 1 : ℤ)]⟩) == [true, true, false, false, false, false]

/-! ### `prinOfK3` (M3-D35) and `precPK3` -/
#guard [(prinOfK3 C₀ sK ⟨[], [2, -2]⟩).isSome, (prinOfK3 C₀ sK ⟨[], [-2, 2]⟩).isSome,
  (prinOfK3 C₀ sK ⟨[], [0, 0]⟩).isSome, (prinOfK3 C₀ sK ⟨[], [1, -1]⟩).isSome] == [true, true, true, false]
#guard (Risch.AlgC.M2.prinOfK C₀ sK ⟨[], [2, -2]⟩).isSome == false
#guard (List.range 6).map (fun k => precPK3 Cc scK ⟨[], [-2 * (k + 1 : ℤ), k + 1]⟩) == [true, true, true, false, false, false]
#guard (List.range 3).all fun k => (prinOfK3 Cc scK ⟨[], [-2 * (k + 1 : ℤ), k + 1]⟩).isSome

/-! ### `ordRedK3` (M3-D36) -/
-- (T9) unequal multiplicities that only the loose bound with rows decides: `∞₂ − ∞₁` has order 2
-- (`2(∞₊ − ∞₋) = div(y − x²)`, `∞₊ − ∞₋` not principal: T1, T2); `ordRedK` (loose, no rows) answers 1
#guard [5, 13].map (fun p => ordRedK3 (Rq p) C₀ sK ⟨[], [-1, 1]⟩ 10) == [some 2, some 2]
#guard [5, 13].map (fun p => ordRedK3 (Rq p) C₀ sK ⟨[], [1, -1]⟩ 10) == [some 2, some 2]
#guard [5, 13].map (fun p => Risch.AlgC.M2.ordRedK (Rq p) C₀ sK ⟨[], [-1, 1]⟩ 10) == [some 1, some 1]
-- (T10) `D = 0` has order 1; the answer agrees with the independent route through `prinOf3`
#guard ordRedK3 (Rq 5) C₀ sK ⟨[], [0, 0]⟩ 10 == some 1
#guard firstPrin C₀ s0 ⟨[], [-1, 1]⟩ 4 == some 2
-- (T11) `g = 3`: `−2∞₁ + ∞₂` is principal (order 1), by both routes
#guard [7, 13].map (fun p => ordRedK3 (Rq p) Cc scK ⟨[], [-2, 1]⟩ 20) == [some 1, some 1]
#guard firstPrin Cc sc ⟨[], [-2, 1]⟩ 3 == some 1
-- (T12) degenerate `g = 1`: `ordRedK3` is `ordRedK` (`P₊ − P₋`, order 3; `D = 0`)
#guard [7, 13].all fun p => [(⟨[[1, -1]], [0]⟩ : Mults), ⟨[[0, 0]], [0]⟩, ⟨[[-1, 1]], [0]⟩].all fun m =>
  ordRedK3 (Rq p) C3 (Risch.GC.K.WSupp.toK (sN 8)) m 30 == Risch.AlgC.M2.ordRedK (Rq p) C3 (Risch.GC.K.WSupp.toK (sN 8)) m 30
#guard ordRedK3 (Rq 7) C3 (Risch.GC.K.WSupp.toK (sN 8)) ⟨[[1, -1]], [0]⟩ 30 == some 3

/-! ### Several pieces (`e = 2`, `r' = 1`) and a non-palindromic `f` -/
/-- `y⁴ = x⁶ + 1`: `g = 2`, `e = 2`, `β = 3`, `r' = 1`; `div(y² − x³) = 6∞₊ − 6∞₋`. -/
def Ce : Curve := sup 4 (q [1, 0, 0, 0, 0, 0, 1])
def se : WSupp := ⟨[], fibreInfOf3 Ce⟩
/-- `y² = (x² + x)² + 1` (`rev f ≠ f`): `div(y − x² − x) = 2∞₊ − 2∞₋`. -/
def Cn : Curve := sup 2 (q [1, 0, 1, 2, 1])
def sn : WSupp := ⟨[], fibreInfOf3 Cn⟩
#guard checkSuppP3 Ce se && checkSuppP3 Cn sn && infArith 4 6 == (2, 2, 3, 1)
-- (T13) `e = 2`, `r' = 1`: `6(∞₊ − ∞₋)` found with `u = y² − x³`; `k(∞₊ − ∞₋)`, `k ∈ {1, 2, 3}`, honest `none`
-- (`precP3` holds); the order is 6 by both routes
#guard [okP Ce se ⟨[], [6, -6]⟩, okP Ce se ⟨[], [-6, 6]⟩] == [some true, some true]
#guard certU (prinOf3 Ce se ⟨[], [6, -6]⟩) == some [[0, 0, 0, -1], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]]
#guard [1, 2, 3].all fun k => precP3 Ce se ⟨[], [k, -k]⟩ && okP Ce se ⟨[], [k, -k]⟩ == none
#guard [7, 13].map (fun p => ordRedK3 (Rq p) Ce (Risch.GC.K.WSupp.toK se) ⟨[], [-1, 1]⟩ 20) == [some 6, some 6]
#guard firstPrin Ce se ⟨[], [-1, 1]⟩ 6 == some 6
-- (T14) non-palindromic `f`: `y − x² − x` found; order 2 by both routes; the stand-in misses it
#guard [okP Cn sn ⟨[], [2, -2]⟩, okP Cn sn ⟨[], [-2, 2]⟩, okP Cn sn ⟨[], [1, -1]⟩, okPold Cn sn ⟨[], [2, -2]⟩] ==
  [some true, some true, none, none]
#guard certU (prinOf3 Cn sn ⟨[], [2, -2]⟩) == some [[0, -1, -1, 0], [1, 0, 0, 0]]
#guard [7, 13].map (fun p => ordRedK3 (Rq p) Cn (Risch.GC.K.WSupp.toK sn) ⟨[], [-1, 1]⟩ 20) == [some 2, some 2]
#guard firstPrin Cn sn ⟨[], [-1, 1]⟩ 4 == some 2

/-! ### `θ_w` with `b ≥ 1` and `ℓ ≠ ±1`, and `θ̄_w` from the lifted support -/
/-- `y⁶ = 4x² + 1`: `g = 2`, `e = 3`, `β = 1`, `r' = 2` (`a = 2`, `b = 1`), `θ = ∓2`; `div(y³ + 2x) = 3∞₁ − 3∞₂`. -/
def Cs : Curve := sup 6 (q [1, 0, 4])
def ss : WSupp := ⟨[], fibreInfOf3 Cs⟩
/-- `θ̄_w` as `rowsInf3` computes it from `liftS3` (constant term). -/
def thetaBar (p : ℕ) [Fact p.Prime] (C : Curve) (s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)) : List (ZMod p) :=
  let (_, e, _, r') := infArith C.n ((superF C).getD 0).natDegree
  (liftS3 (Rq p) s).inf.places.map fun w => (thetaW e r' (oRedP p w.μ) (oRedP p w.cinv) (w.ys.map (oRedP p))).coeff 0
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
-- (T15) `θ_w = ys[r']ᵉ·cinv^{r'}` is the root `B` of `Y² − 4`; `3(∞₁ − ∞₂)` found with `u = y³ + 2x`; order 3 by two routes
#guard checkSuppP3 Cs ss && infArith 6 2 == (2, 3, 1, 2)
#guard ss.inf.places.map (fun w => (thetaW 3 2 w.μ w.cinv w.ys).coeff 0) == [-2, 2]
#guard [okP Cs ss ⟨[], [3, -3]⟩, okP Cs ss ⟨[], [1, -1]⟩] == [some true, none]
#guard [7, 13].map (fun p => ordRedK3 (Rq p) Cs (Risch.GC.K.WSupp.toK ss) ⟨[], [-1, 1]⟩ 20) == [some 3, some 3]
#guard firstPrin Cs ss ⟨[], [-1, 1]⟩ 4 == some 3
-- `2(∞₂ − ∞₁)` also has order 3 (`gcd(2, 3) = 1`): read with `θ̄ = 0` (no `cinv`) the search answers 2
#guard ordRedK3 (Rq 13) Cs (Risch.GC.K.WSupp.toK ss) ⟨[], [-2, 2]⟩ 20 == some 3
-- (T16) `θ̄_w` from the lifted support (`liftS3` keeps `cinv`): `±1` on `y⁴ = x⁶ + 1`, `∓2` on `y⁶ = 4x² + 1`, mod 13
#guard thetaBar 13 Ce (Risch.GC.K.WSupp.toK se) == [1, 12] && thetaBar 13 Cs (Risch.GC.K.WSupp.toK ss) == [11, 2]

/-! ### `checkNF3` (M3-D25d, §11r): the run's check covers the places at infinity -/
def fs : PQ := q [1, 0, 4]
def ssK : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert) := Risch.GC.K.WSupp.toK ss
-- (T17) negative control: on `y⁶ = 4x² + 1` the places at infinity carry `ys[r'] = ∓1/2`, `cinv = 4`: not
-- 2-integral. Milestone 2's `checkNF` (finite fibres only) accepts at `p = 2`; `checkNF3` rejects; both accept at 3, 7
#guard (polysInf3 6 ssK fs).map (fun a => a.coeff 0) == [0, 4, -1/2, 0, 4, 1/2]
#guard [2, 3, 7].map (fun p => (Risch.AlgC.M2.checkNF (Rq p) ssK fs, checkNF3 (Rq p) 6 ssK fs)) ==
  [(true, false), (true, true), (true, true)]
-- (T18) forgery: `y² = x⁴ + 1`'s honest fibre with one place's `cinv` divided by 5 (all else unchanged): the old
-- check accepts at 5, `checkNF3` rejects; the honest fibre passes `checkNF3` at 5
def sForged : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert) :=
  { sK with inf := { sK.inf with places := sK.inf.places.mapIdx fun i w =>
      if i = 0 then { w with cinv := w.cinv * CPolynomial.C (1 / 5 : ℚ) } else w } }
def f₀ : PQ := q [1, 0, 0, 0, 1]
#guard Risch.AlgC.M2.checkNF (Rq 5) sForged f₀ && !checkNF3 (Rq 5) 2 sForged f₀ && checkNF3 (Rq 5) 2 sK f₀

-- (T19) forgery (§11s (b)): `y⁶ = 4x² + 1`'s honest fibre with one place's `ys` cut to length `r' = 2`: `ys[r']` reads
-- the default `0`. The integrality part (the old check) accepts at 7; `checkNF3` (with `lenInf3`) rejects; honest passes
def ssShort : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert) :=
  { ssK with inf := { ssK.inf with places := ssK.inf.places.mapIdx fun i w =>
      if i = 0 then { w with ys := w.ys.take 2 } else w } }
#guard (polysNF3 6 ssShort fs).all (Risch.GC.K.polyIntK (Rq 7)) && !checkNF3 (Rq 7) 6 ssShort fs &&
  !lenInf3 6 ssShort fs && checkNF3 (Rq 7) 6 ssK fs && lenInf3 6 ssK fs

/-! ### `infReadK'` (§11w): the reading bound at infinity is floored at `E·(n − 1)` -/
/-- The honest place witness at a lower precision `N'`: the same series, cut consistently (`ys`, `z0`, `M`). -/
def short (w : PlaceW) (N' : ℕ) : PlaceW :=
  if w.ys.length ≤ N' then w else
  let S := w.ys ++ [w.z0]
  { w with ys := S.take N', z0 := lget S N', M := w.M - (w.ys.length - N') }
def cutS (s : WSupp) (k : ℕ) : WSupp := { s with inf := { s.inf with places := s.inf.places.map fun w => short w k } }
def cut (C : Curve) (k : ℕ) : WSupp := cutS ⟨[], fibreInfOf3 C⟩ k
/-- The unrepaired M3-D27p (`infReadK` without the floor), kept for the guards. -/
def precP3o (C : Curve) (s : WSupp) (mD : Mults) : Bool :=
  let d := ((superF C).getD 0).natDegree
  let aexp := (s.fins.zip mD.fin).map fun fd => clearExp fd.1 fd.2
  let dδ := (piPow (s.fins.map (·.π)) aexp).natDegree
  let K := infReadK C.n d C.infExp dδ (minInf mD.inf)
  precPFin s mD && (s.inf.places.zip mD.inf).all fun wm => decide ((wm.1.e : ℤ) * (K - dδ) + wm.2 < wm.1.ys.length)
/-- The unrepaired M3-D35p. -/
def precPK3o (C : Curve) (s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)) (mD : Mults) : Bool :=
  let d := ((Risch.GC.K.superF C).getD 0).natDegree
  let aexp := (s.fins.zip mD.fin).map fun fd => Risch.AlgC.M2.clearExpK fd.1 fd.2
  let dδ := (piPow (s.fins.map (·.π)) aexp).natDegree
  let Kr := infReadK C.n d C.infExp dδ (minInf mD.inf)
  ((s.fins.zip mD.fin).all fun fd => (fd.1.places.zip fd.2).all fun wd =>
      decide (((Risch.AlgC.M2.clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        Risch.AlgC.M2.clearExpK fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)) &&
  (s.inf.places.zip mD.inf).all fun wm => decide ((wm.1.e : ℤ) * (Kr - dδ) + wm.2 < wm.1.ys.length)
def kS (s : WSupp) : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert) := Risch.GC.K.WSupp.toK s
-- (T20) the counterexamples to the unrepaired checks: `D = 0` (principal) on honest witnesses at precision `N'`,
-- `y² = x⁴ + 1` at `N' = 2`, `y² = x³ + 1` (`g = 1`) at `N' ∈ {2, 3, 4}`: the support checks, the unrepaired
-- `precP3`/`precPK3` hold, and `prinOf3`/`prinOfK3` answer `none` (`ordInf` reads at `e·E·(n − 1)`); the repaired
-- checks fail
#guard [(C₀, 2, (⟨[], [0, 0]⟩ : Mults)), (C3, 2, ⟨[], [0]⟩), (C3, 3, ⟨[], [0]⟩), (C3, 4, ⟨[], [0]⟩)].all fun x =>
  let s := cut x.1 x.2.1
  checkSuppP3 x.1 s && precP3o x.1 s x.2.2 && !precP3 x.1 s x.2.2 && okP x.1 s x.2.2 == none &&
    precPK3o x.1 (kS s) x.2.2 && !precPK3 x.1 (kS s) x.2.2 && !(prinOfK3 x.1 (kS s) x.2.2).isSome
-- (T21) the repaired checks are tight on principal divisors: at every precision 0–11 at infinity, `checkSuppP3 ∧ precP3`
-- holds iff `prinOf3` answers (self-check passed), and likewise `precPK3` and `prinOfK3` (run, not inferred)
#guard [(C₀, (⟨[], [0, 0]⟩ : Mults)), (C₀, ⟨[], [2, -2]⟩), (C₀, ⟨[], [-2, 2]⟩), (C3, ⟨[], [0]⟩), (Cc, ⟨[], [0, 0]⟩),
    (Cc, ⟨[], [-2, 1]⟩), (Cc, ⟨[], [-4, 2]⟩)].all fun x => (List.range 12).all fun k => let s := cut x.1 k
  (checkSuppP3 x.1 s && precP3 x.1 s x.2) == (okP x.1 s x.2 == some true)
#guard [(C₀, (⟨[], [0, 0]⟩ : Mults)), (C₀, ⟨[], [2, -2]⟩), (C3, ⟨[], [0]⟩), (Cc, ⟨[], [-2, 1]⟩)].all fun x =>
  (List.range 12).all fun k => let s := cut x.1 k
  (checkSuppP3 x.1 s && precPK3 x.1 (kS s) x.2) == (prinOfK3 x.1 (kS s) x.2).isSome
-- (T8s) `g = 1`, the fixtures at precisions 0–12 at infinity: `precP ⇒ precP3`, and every principal fixture whose
-- support checks and `precP3` holds is found. `precP3` is strictly weaker than `precP` on `3P₊ − 3P₋` (`sN 8`) at
-- precisions 1–4 (it reads at `e·(K − deg δ) = 0`, `precP` bounds `e·E·(n − 1) = 4`), and is found at 2–4
#guard (List.range 13).all fun k =>
  [(sN 4, (⟨[[-3, -3]], [6]⟩ : Mults)), (sN 3, ⟨[[-3, -3]], [6]⟩), (sN 8, ⟨[[3, -3]], [0]⟩),
    (sN 2, ⟨[[3, 3]], [-6]⟩), (⟨[], fibreInfOf3 C3⟩, ⟨[], [0]⟩)].all fun x => let s := cutS x.1 k
    (!precP C3 s x.2 || precP3 C3 s x.2) && (!(checkSuppP3 C3 s && precP3 C3 s x.2) || okP C3 s x.2 == some true)
#guard [2, 3, 4].all fun k => let s := cutS (sN 8) k
  checkSuppP3 C3 s && !precP C3 s ⟨[[3, -3]], [0]⟩ && precP3 C3 s ⟨[[3, -3]], [0]⟩ && okP C3 s ⟨[[3, -3]], [0]⟩ == some true

end Risch.AlgC.M3.T60S5
