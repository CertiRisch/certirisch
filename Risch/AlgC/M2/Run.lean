import Risch.AlgC.M1.RunM1
import Risch.AlgC.M2.Prime
import Risch.AlgC.M2.NonWeier

/-!
# ADR 0058 part A, S3: part A's run `integrateA` (M2A-D1) and conservativity (M2A-S2)

`integrateA` is `integrateM1` with `resBranch`'s refusal at `basePt J.C = none` replaced by route (a)
(rule 9c: everything computed from the input):
* the abscissa `x₀ = x0A` (the first integer in `zOrder` with `nonWeierA`; it exists by M2-S3);
* the prime `p = primeRunA`: `primeOfA` past M1's bound `max (witBound s) (sepBound s T)` at the least
  fuel that answers (`Nat.find`; it exists by M2-S4);
* then `resBranch`'s tail verbatim: the order `ordRed`, `prinOf` on `N·mD`, the log term and the
  remainder.
Where `basePt` finds a point, `resBranchA` is `resBranch` (so `integrateA_eq`, M2A-S2, by unfolding).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly Risch.AlgC.M1

/-- The route (a) prime search answers at some fuel (M2-S4). -/
lemma primeOfA_exists {C : Curve} (h : superM1 C = true) {T : PQ} (hT : superF C = some T) (x₀ : ℤ)
    (hx : nonWeierA C.n T x₀ = true) (B : ℕ) :
    ∃ fuel, (primeOfA C T (gwOf T) x₀ B fuel).isSome = true := by
  obtain ⟨fuel, p, hp⟩ := (primeOfA_spec C h T hT (gwOf T) (gwOf_bezout h hT) x₀ hx B).1
  exact ⟨fuel, by rw [hp]; rfl⟩

/-- **The run's route (a) prime:** `primeOfA` past `B` at the least fuel that answers. -/
def primeRunA (C : Curve) (T : PQ) (x₀ : ℤ) (B : ℕ)
    (hex : ∃ fuel, (primeOfA C T (gwOf T) x₀ B fuel).isSome = true) : ℕ :=
  (primeOfA C T (gwOf T) x₀ B (Nat.find hex)).get (Nat.find_spec hex)

/-- **The run's route (a) prime is a route (a) prime past `B`** (M2-S4's second half). -/
theorem primeRunA_spec {C : Curve} (h : superM1 C = true) {T : PQ} (hT : superF C = some T) (x₀ : ℤ)
    (hx : nonWeierA C.n T x₀ = true) (B : ℕ)
    (hex : ∃ fuel, (primeOfA C T (gwOf T) x₀ B fuel).isSome = true) :
    B < primeRunA C T x₀ B hex ∧ goodRed5 (primeRunA C T x₀ B hex) C.n T (gwOf T) = true ∧
      pUnit (primeRunA C T x₀ B hex) (T.eval (x₀ : ℚ)) = true ∧
      (∃ y : ZMod (primeRunA C T x₀ B hex),
        y ^ C.n * ((T.eval (x₀ : ℚ)).den : ZMod _) = ((T.eval (x₀ : ℚ)).num : ZMod _)) ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n T.natDegree →
        ∃ L, leftInvP (primeRunA C T x₀ B hex) L (taylorM C.n T x₀ 1 d) d = true :=
  (primeOfA_spec C h T hT (gwOf T) (gwOf_bezout h hT) x₀ hx B).2 _ _ (Option.some_get _).symm

/-- The route (a) abscissa is a route (a) abscissa. -/
lemma nonWeierA_x0A {C : Curve} (h : superM1 C = true) {T : PQ} (hT : superF C = some T) :
    nonWeierA C.n T (x0A C T (exists_nonWeierA C h T hT)) = true :=
  Nat.find_spec (exists_nonWeierA C h T hT)

/-- **Route (a)'s residue branch** (no rational base point): `resBranch`'s tail at the route (a)
prime. -/
def resBranchRA (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult inp :=
  match hT : superF J.C with
  | some T =>
    let x₀ := x0A J.C T (exists_nonWeierA J.C h T hT)
    let rd := resDivOf Risch.AlgC.F2.factorSystemNF J
    let B := max (witBound rd.2.1) (sepBound rd.2.1 T)
    let hex := primeOfA_exists h hT x₀ (nonWeierA_x0A h hT) B
    let p := primeRunA J.C T x₀ B hex
    haveI : Fact p.Prime :=
      ⟨prime_of_goodRed5 (primeRunA_spec h hT x₀ (nonWeierA_x0A h hT) B hex).2.1⟩
    match ordRed p J.C rd.2.1 rd.2.2 (ordFuel p J.C.n T.natDegree) with
    | none => .refused .outOfScope
    | some N =>
      let mN := Mults.smul N rd.2.2
      let s' := supportN Risch.AlgC.F2.factorSystemNF J.C rd.2.1 (precN J.C.n mN)
      match prinOf J.C s' mN with
      | none => .notElementary
      | some pc =>
        match ratCert J with
        | none => .refused .outOfScope
        | some rc =>
          let a : ℚ := 1 / ((rd.1 : ℚ) * N)
          solveRest inp (remIn J (remB2 J s' pc a rc.logs))
            (ratLogs rc ++ [(pC a, bAElt J.C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])
  | none => .refused .outOfScope

/-- The residue branch: `resBranch` where `basePt` finds a point, route (a) otherwise. -/
def resBranchA (inp : AlgInput) (J : AlgInput) (h : superM1 J.C = true) : AlgResult inp :=
  match basePt J.C with
  | some _ => resBranch inp J h
  | none => resBranchRA inp J h

/-- **M2A-D1 (new). Part A's run:** `integrateM1` with `resBranch`'s `basePt J.C = none` refusal
replaced by route (a) (A.2). Its body is S3's, **computable** (R2: `x0A` through `Nat.find`,
`primeOfA`; S3's statement check `#guard`s it on `y² = ±x³ − 1`), signed off with S3 (a provenance
body: it fixes the cited prime and point, rule 9c). -/
def integrateA (inp : AlgInput) : AlgResult inp :=
  if h : superM1 inp.C = true then
    if inp.den = 0 then .refused .zeroDenominator
    else if resRational inp = false then .refused .outOfScope
    else if isMonoZ (resPoly (upper (red inp))) then solveRest inp (red inp) []
    else resBranchA inp (red inp) h
  else .refused .outOfScope

/-- **M2A-S2 (new; conservativity).** Where a rational base point exists, part A's run is
milestone 1's. -/
theorem integrateA_eq (inp : AlgInput) (h : (basePt inp.C).isSome = true) :
    integrateA inp = integrateM1 inp := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 h
  have hA' : basePt (red inp).C = some A := hA
  have hB : ∀ hS : superM1 (red inp).C = true, resBranchA inp (red inp) hS = resBranch inp (red inp) hS := by
    intro hS
    unfold resBranchA
    rw [hA']
  unfold integrateA integrateM1
  split_ifs with hS
  all_goals first | rfl | exact hB hS

end Risch.AlgC.M2
