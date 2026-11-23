import Risch.AlgC.M1.FibreDefs
import Risch.AlgC.F2.Deliver

/-!
# ADR 0054's tests for stage M1c (the fibre producer)

`fibreOf F C π` (M1-D8) on the four kinds of fibre, with F2's `factorSystemNF`; amendment B's
permanent negative control (a checked fibre over another `π`); forgeries `checkFibre` rejects.
This file imports only the producer (`FibreDefs`), not its proofs, so the mutation spec
(`notes/decisions/0054-mutants-m1c.json`, the shared harness) can name it.
-/

namespace Risch.AlgC.M1.T54F
open CompPoly Risch.GC Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.F2

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
abbrev C3 : Curve := sup 2 (q [1, 0, 0, 1])

/-! ## M1c: the fibre producer (M1-S5, amendment B)

`fibreOf F C π` on the four kinds of fibre (rational and degree-2 `π`, unramified and totally
ramified), with F2's `factorSystemNF`, each passing `checkFibre` with `Σ e·deg μ/deg π = n`. -/

/-- A fibre's check and its places' `(e, deg μ)`. -/
def fibInfo (C : Curve) (π : PQ) : Bool × List (ℕ × ℕ) :=
  let fw := fibreOf factorSystemNF C π
  (checkFibre C (powB C.n) fw, fw.places.map fun w => (w.e, w.μ.natDegree))

-- y² = x³ + 1: over x − 2 (`T = 9`) two rational places; over x − 1 (`T = 2`) one of degree 2;
-- over x + 1 and x² − x + 1 (`π ∣ T`) one ramified place; over x² + 1 one place of degree 4
#guard fibInfo C3 (q [-2, 1]) == (true, [(1, 1), (1, 1)])
#guard fibInfo C3 (q [-1, 1]) == (true, [(1, 2)])
#guard fibInfo C3 (q [1, 1]) == (true, [(2, 1)])
#guard fibInfo C3 (q [1, -1, 1]) == (true, [(2, 2)])
#guard fibInfo C3 (q [1, 0, 1]) == (true, [(1, 4)])
-- over x² − 4x − 4, `T(α) = (2α + 1)²`: two places of degree 2 over `ℚ(α)`, so the separator
-- is a linear factor's coordinates, top coordinate included (the shared harness's M17)
#guard fibInfo C3 (q [-4, -4, 1]) == (true, [(1, 2), (1, 2)])
-- y³ = x² + 1: over x² + 2 (the places spike's fibre: `Y³ − T(α)` splits as degrees 1 and 2 over
-- `ℚ(α)`, the second through the norm-and-shift primitive element), over x, and ramified over x² + 1
abbrev C32 : Curve := sup 3 (q [1, 0, 1])
#guard fibInfo C32 (q [2, 0, 1]) == (true, [(1, 2), (1, 4)])
#guard fibInfo C32 (q [0, 1]) == (true, [(1, 1), (1, 2)])
#guard fibInfo C32 (q [1, 0, 1]) == (true, [(3, 2)])
-- amendment B's pin on the built producer
#guard (fibreOf factorSystemNF C32 (q [2, 0, 1])).π == q [2, 0, 1]

-- amendment B's permanent negative control: a producer that answers every `π` with the fibre over
-- `x − 2` passes `checkFibre` (which checks a fibre against its own `fw.π`) on `π = x − 3`, so
-- M1-S5 alone holds for it; only `fibreOf_π` excludes it
def fibreBad (C : Curve) (_π : PQ) : FibreW := fibreOf factorSystemNF C (q [-2, 1])
#guard checkFibre C3 (powB C3.n) (fibreBad C3 (q [-3, 1]))
#guard (fibreBad C3 (q [-3, 1])).π != q [-3, 1]
example : ¬ ∀ π : PQ, (fibreBad C3 π).π = π := fun h => by
  have := h (q [-3, 1]); revert this; decide +kernel

-- forgeries `checkFibre` rejects: a place dropped (the count fails), a place repeated (no
-- separator works), the ramified place as unramified (`e := 1`), the degree-2 place over `x − 1`
-- moved over `x − 2`
def fw2 : FibreW := fibreOf factorSystemNF C3 (q [-2, 1])
#guard !checkFibre C3 (powB C3.n) ⟨fw2.π, fw2.places.take 1, []⟩
#guard !checkFibre C3 (powB C3.n) ⟨fw2.π, [fw2.places.head!, fw2.places.head!], fw2.sep⟩
def fwr : FibreW := fibreOf factorSystemNF C3 (q [1, 1])
#guard !checkFibre C3 (powB C3.n) ⟨fwr.π, fwr.places.map fun w => { w with e := 1 }, []⟩
#guard !checkFibre C3 (powB C3.n) ⟨q [-2, 1], (fibreOf factorSystemNF C3 (q [-1, 1])).places, []⟩

end Risch.AlgC.M1.T54F
