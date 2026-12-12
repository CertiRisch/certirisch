import Risch.AlgC.M4.P8.RemBlocksP

/-!
# ADR 0062 P8-D7 `ldTermsP`/`ldTrP`: sanity tests on `x³ + y³ = 7`, with negative controls

`ldTrP C μ c X` is `Σ_{μ(ρ)=0} c(ρ)·X(ρ)′/X(ρ)` on `powB` (P8-S4's `ldTrP_val`). Hand values:
1. `μ = z² + 1`, `c = z`, `u = x − z`: `Σ_{ρ=±i} ρ/(x − ρ) = −2/(x² + 1)` (§2.29.15's check); its D-term (`den = 1`)
   is `0`.
2. `μ = z² + 1`, `c = 1`, `u = y`: `2·y′/y`, and `y′ = −x²/y²` on `x³ + y³ = 7`, so `2y′/y = −2x²/y³ = 2x²/(x³ − 7)`.

3. `μ = z² + 1`, `c = z`, `u = 1/(x − z)`: the A-term (`num = 1`) is `0`; the D-term is `Σ ρ/(x − ρ) = −2/(x² + 1)`,
   with weight `−1`.
4. `μ = z² + 1`, `c = 1`, `u = y²`: `Σ_{ρ=±i} 2y′/y = 4x²/(x³ − 7)`.

Negative controls: `c = 2z` and `u = x + z` fail test 1's identity (values `−4/(x² + 1)`, `2/(x² + 1)`); `c = 2`
fails test 2's; weight `+1` fails test 3's; `u = y` fails test 4's.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P8

namespace Risch.AlgC.M4.P8.RemBTests

def C37 : Curve := ⟨3, [pXK ^ 3 - 7, 0, 0]⟩
#guard classPB C37

/-- The A-term (`k = 0`) or D-term (`k = 1`) of one log entry. -/
def term (μ c : PQ) (u : AElt) (k : ℕ) : Risch.GCInt.BElt := ((ldTermsP C37 μ (c, u)).getD k default).1

/-- A pure `ℚ(x)` value `a/b`: `c₀·b = a·d`, other coordinates `0`, `d ≠ 0`. -/
def isQx (t : Risch.GCInt.BElt) (a b : PQ) : Bool :=
  t.d != 0 && lget t.c 0 * b == a * t.d && lget t.c 1 == 0 && lget t.c 2 == 0

def μi : PQ := pX ^ 2 + 1
def uxz : AElt := ⟨[[-pX, 1]], [1]⟩
def uxz' : AElt := ⟨[[pX, 1]], [1]⟩
def uy : AElt := ⟨[[], [1]], [1]⟩
def uinv : AElt := ⟨[[1]], [-pX, 1]⟩
def uy2 : AElt := ⟨[[], [], [1]], [1]⟩

/-! ### 1. `Σ_{ρ=±i} ρ·(x − ρ)′/(x − ρ) = −2/(x² + 1)` -/

#guard isQx (term μi pX uxz 0) (-2) (pX ^ 2 + 1)
-- the D-term of `den = 1` is `0`
#guard isQx (term μi pX uxz 1) 0 1
-- negative controls
#guard !isQx (term μi (2 * pX) uxz 0) (-2) (pX ^ 2 + 1)
#guard isQx (term μi (2 * pX) uxz 0) (-4) (pX ^ 2 + 1)
#guard !isQx (term μi pX uxz' 0) (-2) (pX ^ 2 + 1)
#guard isQx (term μi pX uxz' 0) 2 (pX ^ 2 + 1)

/-! ### 2. `Σ_{ρ=±i} y′/y = 2x²/(x³ − 7)` -/

#guard isQx (term μi 1 uy 0) (2 * pX ^ 2) (pX ^ 3 - 7)
-- negative control
#guard !isQx (term μi 2 uy 0) (2 * pX ^ 2) (pX ^ 3 - 7)

/-! ### 3. A denominator: the D-term `Σ ρ/(x − ρ) = −2/(x² + 1)`, weight `−1` -/

#guard isQx (term μi pX uinv 0) 0 1
#guard isQx (term μi pX uinv 1) (-2) (pX ^ 2 + 1)
#guard (ldTermsP C37 μi (pX, uinv)).map (·.2) == [1, -1]
-- negative control
#guard (ldTermsP C37 μi (pX, uinv)).map (·.2) != [1, 1]

/-! ### 4. `Σ_{ρ=±i} (y²)′/y² = 4x²/(x³ − 7)` -/

#guard isQx (term μi 1 uy2 0) (4 * pX ^ 2) (pX ^ 3 - 7)
-- negative control
#guard !isQx (term μi 1 uy 0) (4 * pX ^ 2) (pX ^ 3 - 7)

end Risch.AlgC.M4.P8.RemBTests
