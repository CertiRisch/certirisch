import Risch.AlgC.M1.FibreQ
import Risch.AlgC.M1.FibreOf
import Risch.AlgC.M3.Scope

/-!
# ADR 0060 stage S2: the fibre at infinity on K1 (M3-D12's body)

**Cyclic-specific (a producer).** On `yⁿ = T` (`d = deg T`, `E = ⌈d/n⌉`) the curve at infinity is
`wⁿ = U(t) = tʳ·V(t)`, `r = nE − d`, `V(0) = ℓ = lc T`. With `g = gcd(n, d) = gcd(n, r)`, `e = n/g`,
`r' = r/g`, the places over `t = 0` are the factors `q` of `Yᵍ − ℓ` over ℚ (ADR 0060 §3.2), each with
index `e`: at the place of `q`, `u = wᵉ/t^{r'}` (the basis element of index `e`) has value `θ`, a root
of `q`. The witness (`infW3`), with `a·r' = b·e + 1` (`a = r'⁻¹ mod e`) when `e ≥ 2`:
* the residue field `ℚ[z]/(μ)`: `μ = q`, `θ = z` (`B = z`) when `deg q ≥ 2`; `μ = z`, `B = root(q)`
  when `q` is linear;
* `t = c·sᵉ` with `c = B^{−a}`, `w = s^{r'}·S(s)` with `Sⁿ = c^r·V(c sᵉ)`, `S(0) = B^{−b}`
  (`e = 1`: `c = 1`, `S(0) = B`);
* uniformizer `b_a = wᵃ/t^b` (`e = 1`: `t`), residue generator `u` (`μ = z`: `0`);
* separators: `q(u)` for each factor.

This file only computes; `checkFibre` (general place data) judges it (M3-S10, `FibreInf3Proof`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1

/-- The arithmetic data at infinity of `yⁿ = T`: `(n, g, e, r, r', a, b, ℓ, U, Σaᵢ, E)`. -/
structure InfData3 where
  n : ℕ
  g : ℕ
  e : ℕ
  r : ℕ
  r' : ℕ
  a : ℕ
  b : ℕ
  ℓ : ℚ
  U : PQ
  sumA : ℕ
  E : ℕ

/-- The data at infinity (`superF C = none`: all zero). -/
def infData3 (C : Curve) : InfData3 :=
  match superF C with
  | some T =>
    let n := C.n
    let r := n * C.infExp - T.natDegree
    let g := Nat.gcd n T.natDegree
    let e := n / g
    let r' := r / g
    let a := invMod r' e
    ⟨n, g, e, r, r', a, (a * r' - 1) / e, T.leadingCoeff, -(C.atInf.low.getD 0 0),
      ((List.range n).map fun i => i * r / n).sum, C.infExp⟩
  | none => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩

/-- The precision (milestone 1's `infN`). -/
def infN3 (D : InfData3) : ℕ := D.n * D.sumA + D.r + 2 + D.n * D.n * D.E

/-- `c = B^{−a}` mod `μ` (`e = 1`: `a = 0`, `c = 1`). -/
def infc3 (D : InfData3) (μ B : PQ) : PQ := invModP μ (B ^ D.a)

/-- `S(0) = B^{−b}` mod `μ` (`e = 1`: `B`). -/
def infs03 (D : InfData3) (μ B : PQ) : PQ := if D.e = 1 then B % μ else invModP μ (B ^ D.b)

/-- `S`'s right-hand side `G_k = [s^{k + e·r}] U(c sᵉ)` mod `μ`, at precision `N` (`infN3` for M3-D12). -/
def infG3 (D : InfData3) (N : ℕ) (μ B : PQ) (k : ℕ) : PQ :=
  lget (taylorT μ D.U 0 (infc3 D μ B) D.e (N + D.e * D.r + 2)) (k + D.e * D.r)

/-- The coefficients of `S` (`N + 1` of them). -/
def infS3 (D : InfData3) (N : ℕ) (μ B : PQ) : List PQ :=
  rootSer μ D.n (infs03 D μ B) (infG3 D N μ B) (N + 1)

/-- **The place witness at infinity** over the residue field `ℚ[z]/(μ)`, `u(0) = B`. -/
def infW3 (D : InfData3) (N : ℕ) (μ B : PQ) (rg : List PQ) : PlaceW :=
  let S := List.replicate D.r' 0 ++ infS3 D N μ B
  { πIrr := default, μ := μ, μIrr := default, α := 0, e := D.e, c := infc3 D μ B,
    cinv := B ^ D.a % μ,
    ys := S.take N, M := (D.n - 1) * D.r' + N, z0 := lget S N,
    dinv := invModP μ (pC (D.n : ℚ) * infs03 D μ B ^ (D.n - 1)),
    unif := if D.e = 1 then [pX] else uvec D.n D.a 1, resgen := rg,
    πZ := some (zcertOf pX), μZ := some (zcertOf μ) }

/-- The place of a monic irreducible factor `q` of `Yᵍ − ℓ`. -/
def infWq3 (D : InfData3) (N : ℕ) (q : PQ) : PlaceW :=
  if q.natDegree ≤ 1 then infW3 D N pX (pC (-q.coeff 0)) []
  else infW3 D N q pX (uvec D.n D.e 1)

/-- The coordinates (in `biInf`) of `q(u)`, `u` the basis element of index `e`. -/
def coordsInf3 (D : InfData3) (q : PQ) : List PQ :=
  (List.range D.n).map fun i => if i % D.e = 0 then pC (q.coeff (i / D.e)) else 0

/-- The factors of `Yᵍ − ℓ` over ℚ. -/
def infFactors3 (D : InfData3) : List PQ := (factorQ (pX ^ D.g - pC D.ℓ)).map (·.1)

/-- **M3-D12. The fibre at infinity on K1:** `gcd(n, d)` places over ℚ̄, one per factor of `Yᵍ − lc T`
over ℚ (ADR 0060 §3.2; spike C1). Cyclic-specific producer, judged by `checkFibre` (M3-S10). -/
def fibreInfOf3 (C : Curve) : FibreW :=
  let D := infData3 C
  ⟨pX, (infFactors3 D).map (infWq3 D (infN3 D)), sepsOf ((infFactors3 D).map (coordsInf3 D))⟩

/-- **M3-D12b (§11ac, signed off 2026-12-05). The fibre at infinity at precision `P`:** M3-D12 with `infN3` replaced
by `max (infN3, P)`. -/
def fibreInfAt3 (C : Curve) (P : ℕ) : FibreW :=
  let D := infData3 C
  ⟨pX, (infFactors3 D).map (infWq3 D (max (infN3 D) P)), sepsOf ((infFactors3 D).map (coordsInf3 D))⟩

/-- **§11ac condition (a):** M3-D12 is M3-D12b at `P = 0`. -/
theorem fibreInfOf3_eq_At (C : Curve) : fibreInfOf3 C = fibreInfAt3 C 0 := by
  simp only [fibreInfOf3, fibreInfAt3, Nat.max_zero]

end Risch.AlgC.M3
