import Risch.Rational.Poly

/-!
# Mumford pairs and Cantor's algorithm (ADR 0023 J1–J3; stage J5a)

The signed-off definitions J1–J3 of ADR 0023 (signed off 2026-11-12, v3 final, Appendix A),
verbatim: Mumford pairs `MP`, validity, Cantor's composition and reduction, addition, scalar
multiples (double-and-add and iterated), and `firstZero`. Computable over any field with decidable
equality (`CPolynomial`). V1 (`cadd_valid`) is proved in `Risch/Jac/CantorValid.lean`.
-/

namespace Risch.Jac

open Risch CompPoly

/-! ## J1–J3: Mumford pairs and Cantor's algorithm (computable, any field with decidable `=`) -/

section Cantor

variable {K : Type} [Field K] [DecidableEq K]

/-- **J1.** A Mumford pair `(u, v)`: the semi-reduced divisor `Σ_{u(a)=0} mult·(a, v(a)) − deg u·∞`
when `u` is monic and `u ∣ P − v²` (not enforced by the type; `MP.Valid`). -/
structure MP (K : Type) [Field K] [DecidableEq K] where
  u : Poly K
  v : Poly K

/-- The zero class `(1, 0)`. -/
def MP.zero : MP K := ⟨1, 0⟩

/-- The negation `(u, −v)` (the image under `ι`). -/
def MP.neg (D : MP K) : MP K := ⟨D.u, -D.v⟩

/-- **J1.** Validity: `u` monic, `deg v < deg u` (or `u = 1, v = 0`), `u ∣ P − v²`. -/
def MP.Valid (P : Poly K) (D : MP K) : Prop :=
  D.u.leadingCoeff = 1 ∧ (D.v = 0 ∨ D.v.natDegree < D.u.natDegree) ∧ (P - D.v * D.v) % D.u = 0

/-- Divide by the leading coefficient. -/
def monicize (p : Poly K) : Poly K := CPolynomial.C (p.leadingCoeff)⁻¹ * p

/-- **J2.** Cantor's composition (the Bézout data are computed by `xgcd` and verified by
`xgcd_toPoly_eq_xgcd`; nothing is supplied). -/
def compose (P : Poly K) (D₁ D₂ : MP K) : MP K :=
  let r₁ := CPolynomial.xgcd D₁.u D₂.u
  let r₂ := CPolynomial.xgcd r₁.1 (D₁.v + D₂.v)
  let d := r₂.1
  let s₁ := r₂.2.1 * r₁.2.1
  let s₂ := r₂.2.1 * r₁.2.2
  let s₃ := r₂.2.2
  let u := monicize ((D₁.u * D₂.u) / (d * d))
  let v := ((s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v + s₃ * (D₁.v * D₂.v + P)) / d) % u
  ⟨u, v⟩

/-- **J2.** One reduction step: `u′ = (P − v²)/u` (monic), `v′ = −v mod u′`. -/
def reduceStep (P : Poly K) (D : MP K) : MP K :=
  let u' := monicize ((P - D.v * D.v) / D.u)
  ⟨u', (-D.v) % u'⟩

/-- **J2.** Reduction to `deg u ≤ g` (fuel bounds the steps; each step lowers `deg u` by `≥ 2`
once `deg u > g`). -/
def reduce (g : ℕ) (P : Poly K) : ℕ → MP K → MP K
  | 0, D => D
  | n + 1, D => if D.u.natDegree ≤ g then D else reduce g P n (reduceStep P D)

/-- **J2.** Cantor addition. -/
def cadd (g : ℕ) (P : Poly K) (D₁ D₂ : MP K) : MP K :=
  reduce g P (D₁.u.natDegree + D₂.u.natDegree + 1) (compose P D₁ D₂)

/-- **J3.** `n·D` by double-and-add (most significant bit first). -/
def cnsmul (g : ℕ) (P : Poly K) (D : MP K) (n : ℕ) : MP K :=
  (Nat.bits n).foldr (fun b acc => let a2 := cadd g P acc acc; if b then cadd g P a2 D else a2)
    MP.zero

/-- **J3.** `n·D` for `n ∈ ℤ`. -/
def czsmul (g : ℕ) (P : Poly K) (D : MP K) (n : ℤ) : MP K :=
  if 0 ≤ n then cnsmul g P D n.toNat else cnsmul g P D.neg (-n).toNat

/-- **J3 (v2, M-5).** `n·D` by `n` successive additions (the representation the enumerations
compare with `(1, 0)`). -/
def citer (g : ℕ) (P : Poly K) (D : MP K) (n : ℕ) : MP K :=
  (fun acc => cadd g P acc D)^[n] MP.zero

/-- **J3 (v2, M-5).** The least `n` with `1 ≤ n ≤ fuel` and `(citer g P D n).u = 1`, found by one
`cadd` per step with early exit (no list of candidates is built). Call with `n = 0`,
`acc = MP.zero`. -/
def firstZero (g : ℕ) (P : Poly K) (D : MP K) : ℕ → ℕ → MP K → Option ℕ
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    let acc' := cadd g P acc D
    if acc'.u == 1 then some (n + 1) else firstZero g P D fuel (n + 1) acc'

end Cantor

end Risch.Jac
