import Risch.GC.C4.ResDiv

/-!
# ADR 0065 C4a: the residue tests and the residue divisor, run on C1's bases and C2's places

* Ramified places with `A(P) ≠ 0` (the lead's request, §15.6): `y² = x`, the cusp `y² = x³`, `y³ = x`; the reading is
  `e·A(P)/V′(α)` and `R_fin(reading/e) = 0` (S1), finite and at infinity.
* The node `y² = x²(x + 1)`: two places over the singular point with readings 2 and 0.
* `resZeroC`/`resRatC` (D4) both ways; `R_∞ = Z + 1` on `y² = x` (the `1/e` factor).
* The same, with the remainder computed by C3's `hermC` from an integrand first (the run's path).
* **`resDivC` (D5)** on the three examples of §15.11, with the **degree-0 check** `Σ_P k_P·deg P = 0` (the residue
  theorem).

Negative controls (rule 9): an irrational residue fails `resRatC`; a nonzero residue fails `resZeroC`; the degree check
rejects each divisor with one entry perturbed.
-/

namespace Adr65C4
open CompPoly Risch.GC Risch.GCInt Risch.GC.C2 Risch.GC.C3 Risch.GC.C4

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def e (n i : ℕ) (d : PQ) (c : PQ := 1) : BElt := ⟨(List.range n).map fun k => if k = i then c else 0, d⟩
def Cyx : Curve := ⟨2, [oz [0, -1], 0]⟩
def Ccusp : Curve := ⟨2, [oz [0, 0, 0, -1], 0]⟩
def Cy3 : Curve := ⟨3, [oz [0, -1], 0, 0]⟩
def Cnode : Curve := ⟨2, [oz [0, 0, -1, -1], 0]⟩
def Cconic : Curve := ⟨2, [oz [-1, 0, -1], 0]⟩
def Ctac : Curve := ⟨4, [oz [0, 0, 0, 0, -1], 0, 1, 0]⟩

/-- `(e, reading at t⁰)` at the finite places over `r.d`'s factors, and `R_fin(reading/e) = 0` at each. -/
def finInfo (C : Curve) (R : BElt) : List (ℕ × Option ℚ × Bool) :=
  match Risch.GC.R2.finite C with
  | some (B, mc) => ((Risch.AlgC.factorQ R.d).map (·.1)).flatMap fun π => (fibreC2 F S C B mc π).places.map fun wk =>
      let w := ofK wk
      let v := readFinC C B R w
      (w.e, v.map (·.coeff 0), match v with
        | some v => evalMod w.μ (resFinC C.n mc R) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) == 0 | none => false)
  | none => []
def infInfo (C : Curve) (R : BElt) : List (ℕ × Option ℚ) :=
  match Risch.GC.R2.finite C, Risch.GC.R2.finite C.atInf with
  | some (B, _), some (Bi, mci) => (fibreC2 F S C.atInf Bi mci pX).places.map fun wk =>
      let w := ofK wk; (w.e, (readInfC C B R w).map (·.coeff 0))
  | _, _ => []
def zeroOf (C : Curve) (R : BElt) : Bool :=
  match Risch.GC.R2.finite C with | some (B, mc) => resZeroC C B mc R | none => false
def ratOf (C : Curve) (R : BElt) : Bool :=
  match Risch.GC.R2.finite C with | some (B, mc) => resRatC C B mc R | none => false

/-- `hermC`'s remainder for the integrand `g` (C3, on C1's basis). -/
def herm (C : Curve) (g : BElt) : BElt :=
  match Risch.GC.R2.finite C with | some (B, _) => (hermC C B g).r | none => g

/-- `resDivC`'s `(m, finite entries, entries at ∞)`. -/
def divOf (C : Curve) (R : BElt) : Option (ℕ × List (List ℤ) × List ℤ) :=
  match Risch.GC.R2.finite C with
  | some (B, mc) => (resDivC C B mc R).map fun (m, _, mD) => (m, mD.fin, mD.inf)
  | none => none

/-- `Σ_P k_P·deg P` for a divisor in `resDivC`'s shape (`deg P = deg μ_w`), with `δ` added to the first entry at
infinity (`δ = 0`: the divisor itself; `δ ≠ 0`: a negative control). -/
def degOf (C : Curve) (R : BElt) (δ : ℤ := 0) : Option ℤ :=
  match Risch.GC.R2.finite C with
  | some (B, mc) => (resDivC C B mc R).map fun (_, s, mD) =>
      ((s.fins.zip mD.fin).map fun fm => ((fm.1.places.zip fm.2).map fun wk =>
        (wk.1.μ.natDegree : ℤ) * wk.2).sum).sum +
      ((s.inf.places.zip (mD.inf.modifyHead (· + δ))).map fun wk => (wk.1.μ.natDegree : ℤ) * wk.2).sum
  | none => none

-- ramified places with A(P) ≠ 0: reading = e·A(P)/V′(α), a root of R_fin times e, finite and at infinity
#guard finInfo Cyx (e 2 0 (oz [0, 1])) == [(2, some 2, true)]
#guard infInfo Cyx (e 2 0 (oz [0, 1])) == [(2, some (-2))]
#guard finInfo Ccusp (e 2 1 (oz [0, 1])) == [(2, some 2, true)]
#guard infInfo Ccusp (e 2 1 (oz [0, 1])) == [(2, some (-2))]
#guard finInfo Cy3 (e 3 0 (oz [0, 1])) == [(3, some 3, true)]
#guard infInfo Cy3 (e 3 0 (oz [0, 1])) == [(3, some (-3))]
-- ADR 0065 amendment F, decision (α′): the fibre at infinity keeps today's precision, so the tacnode's `x⁵·y/x`
-- (`S = 4`) still reads at infinity (at the valuation bound `NC = 3` it read `none`)
#guard (infInfo Ctac (e 4 1 (oz [0, 1]) (oz [0, 0, 0, 0, 0, 1]))).map (·.2) == [some 0, some 0, some 0]
-- the node: two places over the singular point with different A(P)
#guard finInfo Cnode ⟨[1, 1], oz [0, 1]⟩ == [(1, some 2, true), (1, some 0, true)]
-- zero residue at a ramified place (the cusp, (y/x)/x)
#guard finInfo Ccusp (e 2 0 (oz [0, 1])) == [(2, some 0, true)]
#guard zeroOf Ccusp (e 2 0 (oz [0, 1]))
#guard !zeroOf Ccusp (e 2 1 (oz [0, 1]))
-- rational residues vs an irrational one
#guard ratOf Cyx (e 2 0 (oz [0, 1]))
#guard !ratOf Cnode (e 2 1 (oz [-2, 0, 1]))
-- R_∞ at a ramified place at infinity: residue −2, e = 2, so R_∞ = Z + 1
#guard match Risch.GC.R2.finite Cyx with
  | some (B, _) => (resInfC Cyx B (e 2 0 (oz [0, 1]))).map (fun p => (p.natDegree, p.coeff 0)) == some (1, 1)
  | none => false
-- no finite poles, residues ∓1/2 at infinity: (x + y) dx on y² = x² + 1
#guard (infInfo Cconic ⟨[oz [0, 1], 1], 1⟩).map (·.2) == [some (-1/2), some (1/2)] ||
  (infInfo Cconic ⟨[oz [0, 1], 1], 1⟩).map (·.2) == [some (1/2), some (-1/2)]
#guard !zeroOf Cconic ⟨[oz [0, 1], 1], 1⟩
#guard zeroOf Cconic ⟨[1, 0], 1⟩

-- the run's path: hermC first (an integrand with a double pole), then the residue functions on its remainder
#guard (herm Cyx (e 2 0 (oz [0, 0, 1]) (oz [1, 1]))).d.natDegree ≥ 1
#guard (finInfo Cyx (herm Cyx (e 2 0 (oz [0, 0, 1]) (oz [1, 1])))).all fun t => t.2.2
#guard ratOf Cyx (herm Cyx (e 2 0 (oz [0, 0, 1]) (oz [1, 1])))
#guard (finInfo Cnode (herm Cnode ⟨[1, 1], oz [0, 0, 1]⟩)).all fun t => t.2.2
#guard (finInfo Ccusp (herm Ccusp (e 2 1 (oz [0, 0, 1])))).all fun t => t.2.2

-- resDivC (D5) on §15.11's three examples, with the degree-0 check
#guard divOf Cyx (e 2 0 (oz [0, 1])) == some (1, [[2]], [-2])
#guard divOf Cnode ⟨[1, 1], oz [0, 1]⟩ == some (1, [[2, 0]], [-2])
#guard divOf Cconic ⟨[oz [0, 1], 1], 1⟩ == some (2, [], [-1, 1]) || divOf Cconic ⟨[oz [0, 1], 1], 1⟩ == some (2, [], [1, -1])
#guard degOf Cyx (e 2 0 (oz [0, 1])) == some 0
#guard degOf Cnode ⟨[1, 1], oz [0, 1]⟩ == some 0
#guard degOf Cconic ⟨[oz [0, 1], 1], 1⟩ == some 0
-- and on hermC's remainder
#guard degOf Cyx (herm Cyx (e 2 0 (oz [0, 0, 1]) (oz [1, 1]))) == some 0
-- negative controls: the degree check rejects a perturbed entry
#guard degOf Cyx (e 2 0 (oz [0, 1])) 1 != some 0
#guard degOf Cnode ⟨[1, 1], oz [0, 1]⟩ (-1) != some 0
#guard degOf Cconic ⟨[oz [0, 1], 1], 1⟩ 1 != some 0

end Adr65C4
