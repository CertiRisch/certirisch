import Risch.GC.C2.FibreProd
import Risch.GC.R2Prod
import Risch.K0.CompatPl

/-! ADR 0065 amendment F (C2's transport precision from valuations):

* `vpi π P`, the number of times `π` divides `P`, on known cases (`π ∤ P`, `π² ∣ P`, `P = π³`, `P` constant or `0`,
  `π` of degree 2);
* `fibreC2` at the valuation bound: the tacnode's fibres over `x² ∓ x + 1/2` carry `2·(2 + 0) + 3 = 7` coefficients
  (they carried 31), the triple point's degree-4 fibre `2·(1 + 0) + 3 = 5` (it carried 33), and pass `checkFibreK`;
* decision (α′): over `π = x` the precision keeps the degrees: the tacnode's fibre over `x` keeps 17 and its fibre at
  infinity (over `x` on `C.atInf`) keeps 11;
* the negative control the lead asked for: the tacnode's fibre over `x` produced at `NC = 3` fails `checkFibreK`
  (it needs `NC ≥ 4`: denominator orders 2), and at `NC = 4` passes, so the checker does reject too little precision
  and the producer's `NC` sits above that threshold. -/

namespace Adr65AmendFTests

open CompPoly Risch Risch.GC Risch.GC.K Risch.GC.C2 Risch.AlgC

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def oq (cs : List ℚ) : CPolynomial ℚ := Risch.GC.ofList cs
abbrev S := Risch.GC.K.irrQZ
abbrev F := Risch.AlgC.F2.factorSystemNF

/-! ## `vpi` -/

-- `π = x − 1`
#guard vpi (oz [-1, 1]) (oz [2, -3, 0, 1]) == 2          -- (x − 1)²(x + 2)
#guard vpi (oz [-1, 1]) (oz [2, 1]) == 0                  -- x + 2: π ∤ P
#guard vpi (oz [-1, 1]) (oz [-1, 3, -3, 1]) == 3          -- (x − 1)³ exactly
#guard vpi (oz [-1, 1]) (oz [5]) == 0                     -- a constant
#guard vpi (oz [-1, 1]) 0 == 0                            -- zero
-- `π = x² + 1`: `(x² + 1)²·x`, and `x² + 1` against `x`
#guard vpi (oz [1, 0, 1]) (oz [0, 1, 0, 2, 0, 1]) == 2
#guard vpi (oz [1, 0, 1]) (oz [0, 1]) == 0
-- `vpi ≤ deg`: `(x − 1)²(x + 2)` has degree 3
#guard vpi (oz [-1, 1]) (oz [2, -3, 0, 1]) ≤ (oz [2, -3, 0, 1]).natDegree

/-! ## `fibreC2` at the new precision -/

def Ctac : Curve := ⟨4, [oz [0, 0, 0, 0, -1], 0, 1, 0]⟩
def Ctac1 : Curve := ⟨4, [oz [-1, 4, -6, 4, -1], 0, 1, 0]⟩
def Ctri : Curve := ⟨4, [oz [0, 0, 0, -1, 1], 0, 0, 1]⟩

/-- `checkFibreK` and each place's `(e, #ys)` for `fibreC2` at `π`. -/
def fibInfo (C : Curve) (π : CPolynomial ℚ) : Option (Bool × List (ℕ × ℕ)) :=
  match Risch.GC.R2.finite C with
  | some (B, mc) =>
    let fw := fibreC2 F S C B mc π
    some (checkFibreK S C B fw, fw.places.map fun w => (w.e, w.ys.length))
  | none => none

-- the tacnode over `x² − x + 1/2` and `x² + x + 1/2`: `NC = 2·(2 + 0) + 3 = 7` (it was `2·(12 + 2) + 3 = 31`)
#guard fibInfo Ctac (oq [1/2, -1, 1]) == some (true, [(2, 7)])
#guard fibInfo Ctac (oq [1/2, 1, 1]) == some (true, [(2, 7)])
-- (α′): over `x` the degrees stay: `1·(12 + 2) + 3 = 17`
#guard fibInfo Ctac (oz [0, 1]) == some (true, [(1, 17), (1, 17), (1, 17)])
-- the tacnode moved to `x = 1` (`y⁴ + y² − (x − 1)⁴`): its singular fibre is off `x`, so it takes the valuations,
-- with `v_π(D) > 0`: `v_π(normFyE) = 4`, `v_π(D) = 2`, `NC = 1·(4 + 2) + 3 = 9` (by degrees it would be `1·(12 + 2) + 3 = 17`)
#guard fibInfo Ctac1 (oz [-1, 1]) == some (true, [(1, 9), (1, 9), (1, 9)])
#guard (match Risch.GC.R2.finite Ctac1 with
  | some (B, mc) => some (vpi (oz [-1, 1]) (normFyE Ctac1 B mc), vpi (oz [-1, 1]) (denExcept B Ctac1.n Ctac1.n))
  | none => none) == some (4, 2)
-- the triple point's degree-4 fibre `x⁴ − x³ − 27/256`: `NC = 2·(1 + 0) + 3 = 5` (it was 33)
#guard fibInfo Ctri (oq [-27/256, 0, 0, -1, 1]) == some (true, [(1, 5), (2, 5)])

-- (α′) at infinity: the tacnode's fibre over `x` on `C.atInf` keeps `1·(8 + 0) + 3 = 11`
#guard match Risch.GC.R2.finite Ctac.atInf with
  | some (Bi, mci) => let fw := fibreC2 F S Ctac.atInf Bi mci pX
      checkFibreK S Ctac.atInf Bi fw && fw.places.all (·.ys.length == 11)
  | none => false

/-! ## The negative control below the need (rule 9b) -/

/-- The fibre of `C` over `π`, produced as `fibreC2` does but at precision `NC`, through `checkFibreK`. -/
def fibAt (C : Curve) (π : CPolynomial ℚ) (NC : ℕ) : Bool :=
  match Risch.GC.R2.finite C with
  | some (B, mc) =>
    match thetaAt C.n mc π with
    | some u =>
      let fw := fibreTr C B mc u (Risch.AlgC.M4.P6.fibreP F S (thetaCurve C.n mc u) π (NC + 1)) NC
      checkFibreK S C B fw
    | none => false
  | none => false

/-- The tacnode's fibre over `x` at precision `NC`. -/
def tacAt (NC : ℕ) : Bool := fibAt Ctac (oz [0, 1]) NC

-- negative control (rule 9): too little precision is rejected (`NC = 3`), and the threshold is `4`
#guard !tacAt 3
#guard tacAt 4
-- the same control on the valuation branch (`π = x − 1`, F's `NC = 9`): `NC` 1–3 rejected, 4 accepted
#guard !fibAt Ctac1 (oz [-1, 1]) 3
#guard fibAt Ctac1 (oz [-1, 1]) 4

end Adr65AmendFTests
