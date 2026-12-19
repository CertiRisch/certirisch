import Risch.GC.C6a.ResDivSpec
import Risch.GC.R2Decide

/-!
# ADR 0065 C6a-4: probes (checklist items 2–3, rule 9b; signed off with draft `a29b966b…`, probes `86873115…`, §27.11)

The `C6a4Probes` section of the signed-off `Probes.lean`, unchanged, on the built `resDivCK` (`ResDivDefs`) and its
proved specification (`ResDivSpec`):
- (1) `y² = x`, `dx/(x² + 1)`: the residue factors `z`, `z² + 1/4`;
- (2) its divisor over `ℚ(ρ)`, `ρ² = −1/4`, computed by hand to the same values; each coordinate sums to `0`;
- (3) the linear factor has no `Kᵢ` divisor;
- (4) a singular curve (a node with conjugate tangents): two places over `ℚ(i)` with residues `±i`;
- (5) forgery: an extra multiplicity on an unlisted place fails `checkMults`;
- (6) the hypothesis `hR` matters: `d = x²` gives no `Kᵢ`.

Each value guard compares with `some …`, so none passes vacuously.
-/

set_option autoImplicit false

namespace C6a4Probes
open CompPoly Risch Risch.GC Risch.GCInt Risch.GC.C6a Risch.NumField

/-- The divisor's data at factor `i` (with `Kᵢ`'s `Fact` from `checkIrrZ`): `(m, per coordinate (fin, inf) entries,
places per fibre)`, and whether a forged `Mults` (one extra entry on an unlisted place) passes `checkMults`. -/
def mdsOf (C : Curve) (R : BElt) (i : ℕ) : Option (ℕ × List (List (List ℤ) × List ℤ) × List ℕ × Bool) :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc _ _ _ =>
    if h : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree ∧
        checkIrrZ ((resFactorsC C B mc R).getD i 0) (Risch.AlgC.zcertOf ((resFactorsC C B mc R).getD i 0)) = true then
      haveI : Fact (Irreducible (resFieldC C B mc R i).poly) := by
        have hr : resFieldC C B mc R i = nfParams ((resFactorsC C B mc R).getD i 0) h.1 := by
          unfold resFieldC; rw [dite_eq_left_of_eq_true (eq_true h.1)]
        rw [hr]; exact fact_irreducible_of_checkIrrZ _ h.1 _ h.2
      (resDivCK C B mc R i).map fun (m, s, mDs) =>
        (m, mDs.map (fun md => (md.fin, md.inf)), s.fins.map (·.places.length),
          mDs.all fun md => Risch.GC.K.checkMults s ⟨md.fin ++ [[5]], md.inf⟩)
    else none
  | _ => none

def facsOf (C : Curve) (R : BElt) : List (List ℚ) := match Risch.GC.R2.absIrrDecide C with
  | .accept B mc _ _ _ => (resFactorsC C B mc R).map fun p => (List.range (p.natDegree + 1)).map p.coeff
  | _ => []

/-- Every coordinate's entries sum to `0` (degree 0, R-C6c-2's claim, on these examples). -/
def degZero (o : Option (ℕ × List (List (List ℤ) × List ℤ) × List ℕ × Bool)) : Bool :=
  match o with
  | some (_, ks, _, _) => ks.all fun (f, i) => (f.flatten.sum + i.sum) == 0
  | none => false

-- (1) `y² = x`, `dx/(x² + 1)`: residues `∓i/2` at `x = ±i` (and `0` at `∞`): factors `z` and `z² + 1/4`.
def Cy : Curve := ⟨2, [-(CPolynomial.X), 0]⟩
def R1 : BElt := ⟨[1, 0], CPolynomial.X ^ 2 + 1⟩
#guard facsOf Cy R1 == [[0, 1], [1/4, 0, 1]]
-- (2) at `z² + 1/4` (`Kᵢ = ℚ(ρ)`, `ρ² = −1/4`): `m = 1`; coordinate 0 vanishes; coordinate 1 is `−1`, `+1` at the two
-- places over `x² + 1` (split over `Kᵢ` into two fibres of one place), i.e. the residues `∓ρ`; `∞` carries 0.
#guard (mdsOf Cy R1 1).map (fun r => (r.1, r.2.1, r.2.2.1)) ==
  some (1, [([[0], [0]], [0]), ([[-1], [1]], [0])], [1, 1])
#guard degZero (mdsOf Cy R1 1)
-- (3) the linear factor `z` (index 0) has no `Kᵢ` divisor here (C4's `resDivC` covers it).
#guard (mdsOf Cy R1 0).isNone
-- (4) a **singular** curve: the node `y² + x²(1 + x) = 0` (C1's basis `{1, y/x}`), `r = (y/x)/x` (`y/x²·dx`):
-- residues `±i` at the node's two branches (one ℚ-place, residue field ℚ(i)): factors `z`, `z² + 1`; over `ℚ(i)` one
-- fibre over `x` with two places, coordinate 1 is `−1`, `+1`.
def Cn : Curve := ⟨2, [CPolynomial.X ^ 2 + CPolynomial.X ^ 3, 0]⟩
def Rn : BElt := ⟨[0, 1], CPolynomial.X⟩
#guard facsOf Cn Rn == [[0, 1], [1, 0, 1]]
#guard (mdsOf Cn Rn 1).map (fun r => (r.1, r.2.1, r.2.2.1)) == some (1, [([[0, 0]], [0]), ([[-1, 1]], [0])], [2])
#guard degZero (mdsOf Cn Rn 1)
-- (5) forgery (rule 9b): an extra multiplicity on an unlisted place fails `checkMults`.
#guard (mdsOf Cy R1 1).map (·.2.2.2) == some false
#guard (mdsOf Cn Rn 1).map (·.2.2.2) == some false
-- (6) the spec's hypothesis `hR` (`R.d` squarefree) matters: with `d = x²` (not squarefree) the residue polynomial is a
-- power of `z` and no `Kᵢ` appears, although `y/x³·dx` has residues `±i/2` at the node.
#guard facsOf Cn ⟨[0, 1], CPolynomial.X ^ 2⟩ == [[0, 1]]

/-! ## (A78) Retroactive item 8 (ADR 0065 §28.27): a scale `m > 1` forced at infinity, nonzero readings at infinity

On the conic `y² = x² + 1`, `r = (1 + y/2)/(x² + 1)·dx`. By hand: at the two places at infinity (`y ≈ ±x`, `t = 1/x`,
`e = 1`) `dx/(2y) ≈ ∓dt/(2t)`, residues `∓1/2`, and `dx/(x² + 1)` has none; at the ramified places over `x = ±i`
(`y = 0`, `e = 2`, `x ∓ i = t²/(±2i)`) `dx/(x² + 1) = ±dt/(i·t)`, residues `∓i`, and `dx/(2y)` has none. So the
residue factors are `z ± 1/2` and `z² + 1/4` (C4's `resFinC` has the roots `res/e`, §15.3's `e_P` factor). At
`z² + 1/4` (`ρ² = −1/4`, `∓i = ∓2ρ`): coordinate 0 is `∓1/2` at infinity, coordinate 1 is `∓2` at the finite places;
the lcm `m = 2` comes from infinity alone, giving the entries `∓1` and `∓4`. -/

def Cq : Curve := ⟨2, [-(CPolynomial.X ^ 2 + 1), 0]⟩
def Rq : BElt := ⟨[1, 1/2], CPolynomial.X ^ 2 + 1⟩
/-- The readings at the places at infinity, in the support's order. -/
def infReads (C : Curve) (R : BElt) : Option (List (Option (List ℚ))) :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc _ _ _ => (Risch.GC.C4.resSuppC C B mc R).map fun s =>
      s.inf.places.map fun w => (Risch.GC.C4.readInfC C B R (Risch.GC.C4.ofK w)).map fun p =>
        (List.range (p.natDegree + 1)).map p.coeff
  | _ => none
#guard facsOf Cq Rq == [[1/2, 1], [-1/2, 1], [1/4, 0, 1]]
#guard infReads Cq Rq == some [some [-1/2], some [1/2]]
#guard (mdsOf Cq Rq 2).map (fun r => (r.1, r.2.1, r.2.2.1)) ==
  some (2, [([[0], [0]], [-1, 1]), ([[-4], [4]], [0, 0])], [1, 1])
#guard degZero (mdsOf Cq Rq 2)
-- degenerate input (checklist item 2): `R.d = 0` has no residue polynomial (`resInfC = none`), so no factors.
#guard facsOf Cy ⟨[1, 0], 0⟩ == []

end C6a4Probes
