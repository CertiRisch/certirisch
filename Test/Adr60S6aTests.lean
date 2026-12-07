import Risch

/-!
# ADR 0060 stage S6a: `resDivNFC3`, `resDivNFU3'` with the factorization cache (§11as; the lead, 2026-12-06)

* `resDivNFC3_eq` (the lemma): the cached core is `resDivNFU3'`.
* On corpus inputs with residue fields of degree 2 (`y³ = x³ + 2`, 1.1.3.2:889) and 3 (`y³ = x³ + 1`, 1.3.2:1877),
  the cached and uncached cores give the same `m`, multiplicities and support (`key`: every fibre's `π`, every
  place's `μ`, `α`, `e`, `ys`, and the separators).
* **Negative controls** for the comparison: the same output with `m` changed, with a place dropped, with one `ys`
  entry changed, or with the multiplicities of another factor, has a different `key`.
-/

open Risch CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.AlgC.M3 Risch.NumField

namespace Adr60S6a

def qL (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

-- 1.1.3.2:889 and 1.3.2:1877 (the converter's literals, `Scripts`-free)
def inp889 : AlgInput := ⟨⟨3, [qL [-2, 0, 0, -1], 0, 0]⟩, [qL [0], qL [0], qL [1]], qL [2, 0, 0, 1]⟩
def inp1877 : AlgInput := ⟨⟨3, [qL [-1, 0, 0, 1], 0, 0]⟩, [qL [0], qL [1, 1], qL [0]], qL [1, 0, 1, 0, 1]⟩

lemma factResField3 (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactors3 inp).getD i 0).natDegree)
    (hc : checkIrrZ ((resFactors3 inp).getD i 0) (zcertOf ((resFactors3 inp).getD i 0)) = true) :
    Fact (Irreducible (resField3 inp i).poly) := by
  have hr : resField3 inp i = nfParams ((resFactors3 inp).getD i 0) h2 := by
    unfold resField3; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]; exact fact_irreducible_of_checkIrrZ _ h2 _ hc

variable {K : Type} [Field K] [DecidableEq K]

/-- A polynomial by its coefficient list (degree `+1` entries). -/
def pc (p : Poly K) : List K := (List.range (p.natDegree + 1)).map p.coeff

def fibKey (fw : Risch.GC.K.FibreWK K Unit) : List K × List (List K × List K × ℕ × List (List K)) × List (List (List K)) :=
  (pc fw.π, fw.places.map (fun w => (pc w.μ, pc w.α, w.e, w.ys.map pc)), fw.sep.map (·.map pc))

abbrev Key (K : Type) [Field K] [DecidableEq K] :=
  ℕ × List Mults × List (List K × List (List K × List K × ℕ × List (List K)) × List (List (List K))) ×
    (List K × List (List K × List K × ℕ × List (List K)) × List (List (List K)))

abbrev PlKey (K : Type) := List K × List K × ℕ × List (List K)
abbrev FibKey (K : Type) := List K × List (PlKey K) × List (List (List K))

/-- Equality of keys, component by component (one instance search per component). -/
def fibEq (a b : FibKey K) : Bool :=
  decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2)

def keyEq (a b : Key K) : Bool :=
  decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && a.2.2.1.length == b.2.2.1.length &&
    (a.2.2.1.zip b.2.2.1).all (fun p => fibEq p.1 p.2) && fibEq a.2.2.2 b.2.2.2

def key (r : ℕ × Risch.GC.K.WSuppK K Unit × List Mults) : Key K :=
  (r.1, r.2.2, r.2.1.fins.map fibKey, fibKey r.2.1.inf)

/-- Perturbations of an output (negative controls): `m + 1`; the first place of every finite fibre dropped;
`ys + 1` at infinity; every finite multiplicity `+ 1`. -/
def perturb (k : ℕ) (r : ℕ × Risch.GC.K.WSuppK K Unit × List Mults) : ℕ × Risch.GC.K.WSuppK K Unit × List Mults :=
  match k with
  | 0 => (r.1 + 1, r.2)
  | 1 => (r.1, ⟨r.2.1.fins.map fun fw => ⟨fw.π, fw.places.drop 1, fw.sep⟩, r.2.1.inf⟩, r.2.2)
  | 2 => (r.1, ⟨r.2.1.fins, ⟨r.2.1.inf.π, r.2.1.inf.places.map (fun w => { w with ys := w.ys.map (· + 1) }),
      r.2.1.inf.sep⟩⟩, r.2.2)
  | _ => (r.1, r.2.1, r.2.2.map fun Δ => (⟨Δ.fin.map (·.map (· + 1)), Δ.inf⟩ : Mults))

/-- `cmp J i`: cached and uncached cores agree on the `i`-th factor (a nonlinear, certified-irreducible one). -/
def cmp (J : AlgInput) (i : ℕ) : Bool :=
  if h2 : 2 ≤ ((resFactors3 J).getD i 0).natDegree then
    if hc : checkIrrZ ((resFactors3 J).getD i 0) (zcertOf ((resFactors3 J).getD i 0)) = true then
      have _ := factResField3 J i h2 hc
      keyEq (key (resDivNFC3 F2 J i)) (key (resDivNFU3' F2 J i))
    else false
  else false

/-- `neg k J i`: the perturbed cached output has a different key. -/
def neg (k : ℕ) (J : AlgInput) (i : ℕ) : Bool :=
  if h2 : 2 ≤ ((resFactors3 J).getD i 0).natDegree then
    if hc : checkIrrZ ((resFactors3 J).getD i 0) (zcertOf ((resFactors3 J).getD i 0)) = true then
      have _ := factResField3 J i h2 hc
      !keyEq (key (perturb k (resDivNFC3 F2 J i))) (key (resDivNFC3 F2 J i))
    else false
  else false

def J889 := red (normIn inp889)
def J1877 := red (normIn inp1877)

def firstNL (J : AlgInput) : ℕ :=
  ((List.range (resFactors3 J).length).find? fun i => 2 ≤ ((resFactors3 J).getD i 0).natDegree).getD 0

-- the fixtures reach the R-B path with a nonlinear factor (degrees 2 and 3)
#guard ((resFactors3 J889).map (·.natDegree)).contains 2
#guard ((resFactors3 J1877).map (·.natDegree)).contains 3
#guard ((List.range (resFactors3 J889).length).filter fun i => 2 ≤ ((resFactors3 J889).getD i 0).natDegree).length ≥ 1

-- cached = uncached on every nonlinear factor
#guard (List.range (resFactors3 J889).length).all fun i =>
  !(2 ≤ ((resFactors3 J889).getD i 0).natDegree) || cmp J889 i
#guard (List.range (resFactors3 J1877).length).all fun i =>
  !(2 ≤ ((resFactors3 J1877).getD i 0).natDegree) || cmp J1877 i

-- negative controls: the comparison separates perturbed outputs
#guard neg 0 J889 (firstNL J889)
#guard neg 1 J889 (firstNL J889)
#guard neg 2 J889 (firstNL J889)
#guard neg 3 J889 (firstNL J889)
#guard neg 2 J1877 (firstNL J1877)

example (F : FactorDeliverable) (J : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 J i).poly)] :
    resDivNFC3 F J i = resDivNFU3' F J i := resDivNFC3_eq F J i

end Adr60S6a
