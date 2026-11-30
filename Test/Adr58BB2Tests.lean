import Risch.AlgC.M2.RB.PsiOf

/-! # ADR 0058 part B, stage B2: the guards of part B v3's Appendix B on the built definitions

Appendix B's guards that read stage B2's definitions (`resFactors`; the reconstruction maps: `psGen`,
`psiSystem`, `checkPsi`, `linCols`, `psiOf`), verbatim but for the import. `psiOf` is the one amended at
B2 (`solveArr`); its exact-value guards are Appendix B's, unchanged (the same answers as the draft's
`solveQ`). The R-B prime's guards come with B3. -/


namespace Risch.AlgC.M2.T58B
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩
abbrev Tp : PQ := q [1, 0, 0, 1]
abbrev F2 : FactorDeliverable := Risch.AlgC.F2.factorSystemNF

/-! ## M-6: `resFactors` reads the reduced input (X3) and keeps every factor (X4) -/
-- `y/(x² − 2)` on `y² = x³ + 1`: its residues `±y(±√2)/(2√2)` are the roots of `z⁴ − z²/4 − 7/64`
def iY : AlgInput := ⟨sup 2 Tp, [0, 1], q [-2, 0, 1]⟩
#guard resFactors iY == [q [-7/64, 0, -1/4, 0, 1], q [0, 1]]
-- the same integrand unreduced (`x²·y/(x⁴ − 2x²)`): `red` first, so the same factors (X3's mutant reads
-- `upper inp` and gets `z⁴ − z² − 7/4` here)
def iYu : AlgInput := ⟨sup 2 Tp, [0, q [0, 0, 1]], q [0, 0, -2, 0, 1]⟩
#guard resFactors iYu == resFactors iY
-- `y²/(x² − 2)`: `red` moves `y² = x³ + 1` into the rational part, so the upper part is residue-free
-- (`[z]`); read unreduced it would be `[z² − 2z + 7/8, z]` (X3)
def iY2 : AlgInput := ⟨sup 2 Tp, [0, 0, 1], q [-2, 0, 1]⟩
#guard resFactors iY2 == [q [0, 1]]


/-! ## M-1: the reconstruction maps `ψᵢ` (checked; the producer's answers pass) -/
-- Newton's power sums (the spike's first version included `p₀` at `m ≤ d`; these pin it)
#guard psGen (R := ℚ) id #[-1, -1, 0, 1] 3 5 == #[3, 0, 2, 3, 2]
#guard psGen (R := ℚ) id #[-1, -2, 1] 2 4 == #[2, 2, 6, 14]
-- `±√2`: one factor
def RsA : List PQ := [q [-2, 0, 1]]
#guard (psiOf F2 RsA).map (checkPsi F2 RsA) == some true
-- `√2` and `1 + √2` (ℚ-dependent across factors, the review's case): `ψ₁ = (1/2, z/2)`, `ψ₂ = 0`
def RsB : List PQ := [q [-2, 0, 1], q [-1, -2, 1]]
#guard psiOf F2 RsB == some [[pC (1/2), pC (1/2) * pX], [0, 0]]
#guard checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX], [0, 0]]
-- `1, ±√2, 1 ± √2`
def RsC : List PQ := [q [-1, 1], q [-2, 0, 1], q [-1, -2, 1]]
#guard (psiOf F2 RsC).map (checkPsi F2 RsC) == some true
-- review 2's H-1: with a nonlinear factor present, the linear factors' maps must be `0`. The producer
-- gives `ψ₁ = 0`, `ψ₂ = (1/2, z/2)` (RsB's), `ψ₃ = 0`
#guard psiOf F2 RsC == some [[0], [pC (1/2), pC (1/2) * pX], [0, 0]]
#guard checkPsi F2 RsC [[0], [pC (1/2), pC (1/2) * pX], [0, 0]]
-- negative control: v2's hand-checked `ψ` with `ψ₁ = 1` on the linear factor (`π_1(a + b√2) = a`)
-- satisfies the trace equations (`E = id`), but its linear map is nonzero: rejected
#guard !checkPsi F2 RsC [[pC 1], [0, pC (1/2) * pX], [0, 0]]
-- an `S₃` cubic with trace `0`
def RsD : List PQ := [q [-1, -1, 0, 1]]
#guard (psiOf F2 RsD).map (checkPsi F2 RsD) == some true
-- hand-checked: `ψ(z) = 2z/3`; `π_{ρ₂}(ρ₁) = −ρ₂/2` (trace 0), so `E(ρ₁) = 2ρ₁/3 − (ρ₂ + ρ₃)/3 = ρ₁`
#guard psiOf F2 RsD == some [[0, pC (2/3) * pX, 0]]
-- corpus entry 1.1.2.4:1595 (factors `z − 1/3`, `z² + z/3 + 1/9`, `z³ + 1/864`, `z`)
def Rs1595 : List PQ := [q [-1/3, 1], q [1/9, 1/3, 1], q [1/864, 0, 0, 1], q [0, 1]]
#guard (psiOf F2 Rs1595).map (checkPsi F2 Rs1595) == some true
-- review 2's H-1: the zero-linear reconstruction on 1595 (the review's, checked in PARI/GP: `E = id`);
-- the producer finds it (the linear factors' columns, `0` and `14`, set to `0`)
#guard linCols Rs1595 == [0, 14]
#guard psiOf F2 Rs1595 == some [[0], [1 + pC 3 * pX, 0], [0, pC (2/3) * pX, 0], [0]]
#guard checkPsi F2 Rs1595 [[0], [1 + pC 3 * pX, 0], [0, pC (2/3) * pX, 0], [0]]
-- negative control (the review's): `ψ₂(1) = 3z`, its constant dropped
#guard !checkPsi F2 Rs1595 [[0], [pC 3 * pX, 0], [0, pC (2/3) * pX, 0], [0]]
-- degenerate row: every factor linear (`S1`, part A's; R-B is not entered): no zero constraint, and
-- the system is `Σ cᵢ = 1`
def RsL : List PQ := [q [-1, 1], q [0, 1]]
#guard linCols RsL == [0, 1]
#guard (psiOf F2 RsL).map (checkPsi F2 RsL) == some true
#guard !checkPsi F2 RsL [[0], [0]]
-- exact (the only check of `psiBlockQ`'s sign once linear maps are `0` next to nonlinear ones; v3's
-- mutation run, T20): `π_1` and `π_0` are the identity on ℚ, so `E(1) = c₁ + c₂`; the producer takes
-- `c = (1, 0)`, and the hand-checked `(0, 1)` passes too
#guard psiOf F2 RsL == some [[pC 1], [0]]
#guard checkPsi F2 RsL [[0], [pC 1]]
#guard !checkPsi F2 RsL [[pC (-1)], [0]]
-- negative controls (rule 9, 9b): zero maps, the wrong `ψ₁`, a short list, a non-canonical encoding
-- (`1/2 + (z² − 2)`, degree `≥ deg R`), and a reducible `R` (no `cs` passes: `p₂(z² − 1) = 2 ≠ 0`)
#guard !checkPsi F2 RsB [[0, 0], [0, 0]]
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2)], [0, 0]]
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX]]
#guard !checkPsi F2 RsB [[pC (1/2) + (pX ^ 2 - pC 2), pC (1/2) * pX], [0, 0]]
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX, 0], [0, 0]]
-- an extra trailing map (non-canonical length)
#guard !checkPsi F2 RsB [[pC (1/2), pC (1/2) * pX], [0, 0], [0]]
-- adversarial (rule 9b): `1/2 + z²` has the right low coefficients (the equations read only those)
-- but is not reduced: `cval √2` reads `5/2`; the degree check rejects it
#guard !checkPsi F2 RsB [[pC (1/2) + pX ^ 2, pC (1/2) * pX], [0, 0]]
#guard (psiOf F2 [q [-1, 0, 1]]).isNone
#guard !checkPsi F2 [q [-1, 0, 1]] [[pC (1/2), pC (1/2) * pX]]

end Risch.AlgC.M2.T58B
