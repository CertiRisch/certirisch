import Risch.G5.PrinComplete
import Risch.JacK.RedPoly
import Risch.JacK.Residue

/-!
# G5c milestone 2 (C2): the definitions of ADR 0038 amendment D (signed off, 2026-11-18)

**Signed-off definitions; the text below is verbatim from the ADR's Appendix A (v2c).** Do not change
them without the lead's sign-off (CLAUDE.md, "Definitions need human sign-off").

* **D-D1** (`PtK`, `onCurveK`, `shiftK`, `brK`, `mulMatK`, `nrmK`, `ofENat`, `ordK`): one recipe for
  orders on `yⁿ = F` over a field `K`. At an affine point `(ξ, η)` with `η ≠ 0`: the `t`-order of
  `Σ bₖ(ξ + t) Yᵏ` on the branch `Y`; at a branch point `(ξ, 0)`: the order at `ξ` of the norm; at `∞`:
  `−deg` of the norm (one place's order only when `gcd(n, deg F) = 1`).
* **D-D2** (`toKK`, `redPoly`, `redPt`): `ℚ[x] → ℚ̄_p[x]`, the reduction of `p`-integral polynomials
  (K6's `redP ∘ toKK`) and of points.
* **D-D3** (`OverPl`, `ptsRed`, `redDiv`, `degK`, `pCont`, `primB`, `redFn`): the `𝕂`-points over a
  place, the reduction of divisors, and `ā`.

The reduced curve `C̄` is `yⁿ = redPoly f` over `k = 𝓀[ℚ̄_p]`: its points are `PtK k` with `onCurveK`,
its orders `ordK`, its divisors `PtK k →₀ ℤ`.
-/

namespace Risch.G5

open Polynomial Valued Risch.GC

section Generic

variable {K : Type*} [Field K]

/-- **D-D1.** A point of `yⁿ = F` over `K`: `some (ξ, η)` affine, `none` the point at infinity. -/
abbrev PtK (K : Type*) := Option (K × K)

/-- **D-D1.** The curve equation (`∞` is on the curve). -/
def onCurveK (n : ℕ) (F : K[X]) : PtK K → Prop
  | some (ξ, η) => η ^ n = F.eval ξ
  | none => True

/-- **D-D1.** `F(ξ + t)` as a power series. -/
noncomputable def shiftK (F : K[X]) (ξ : K) : PowerSeries K :=
  ((F.comp (X + C ξ) : K[X]) : PowerSeries K)

open Classical in
/-- **D-D1.** The branch at `(ξ, η)`: some `Y` with `Yⁿ = F(ξ + t)` and `Y(0) = η` (unique when
`η ≠ 0` and `n ≠ 0` in `K`). -/
noncomputable def brK (n : ℕ) (F : K[X]) (ξ η : K) : PowerSeries K :=
  if h : ∃ Y : PowerSeries K, Y ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff Y = η then h.choose else 0

/-- **D-D1.** Multiplication by `Σ bₖ yᵏ` on the basis `1, y, …, y^{n−1}` (`yⁿ = F`): the entry
`(i, j)` is the coefficient of `yⁱ` in `yʲ·Σ bₖ yᵏ`. -/
noncomputable def mulMatK (n : ℕ) (F : K[X]) (b : Fin n → K[X]) : Matrix (Fin n) (Fin n) K[X] :=
  fun i j => if h : j.1 ≤ i.1 then b ⟨i.1 - j.1, by omega⟩ else F * b ⟨i.1 + n - j.1, by omega⟩

/-- **D-D1.** The norm `K(x)[y]/(yⁿ − F) → K(x)` of `Σ bₖ yᵏ`. -/
noncomputable def nrmK (n : ℕ) (F : K[X]) (b : Fin n → K[X]) : K[X] := (mulMatK n F b).det

/-- `ℕ∞ → WithTop ℤ`. -/
def ofENat (o : ℕ∞) : WithTop ℤ := WithTop.map (fun k : ℕ => (k : ℤ)) o

open Classical in
/-- **D-D1.** The order of `Σ bₖ yᵏ` at a point (`⊤` for the zero element).
At `∞` the value `−deg N` is the order at the single place at infinity **only when
`gcd(n, deg F) = 1`** (one totally ramified place). Otherwise it is the sum of the orders at the
several places at infinity, and no one place's order (`ordK_x_inf_x4`, `ordK_ysubx2_inf_x4` on
`y² = x⁴ + 1`); every statement using `ordK` at `∞` assumes `gcd = 1`. -/
noncomputable def ordK (n : ℕ) (F : K[X]) (b : Fin n → K[X]) : PtK K → WithTop ℤ
  | some (ξ, η) =>
    if η ≠ 0 then ofENat (∑ k : Fin n, shiftK (b k) ξ * brK n F ξ η ^ (k : ℕ)).order
    else ofENat (shiftK (nrmK n F b) ξ).order
  | none => if nrmK n F b = 0 then ⊤ else ((-((nrmK n F b).natDegree : ℤ) : ℤ) : WithTop ℤ)

end Generic

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **D-D2.** `ℚ[x] → 𝕂[x]`. -/
noncomputable def toKK (P : Polynomial ℚ) : 𝕂[X] := P.map (algebraMap ℚ 𝕂)

/-- **D-D2.** The reduction of a polynomial with `p`-integral coefficients: K6's `redP` (`rd`
coefficientwise, `0` off `𝒪[𝕂]`) after `toKK` (v2, review L-2). -/
noncomputable def redPoly (P : Polynomial ℚ) : (𝓀[𝕂])[X] := Risch.JacK.redP (toKK P)

/-- **D-D2.** The reduction of a point of `C` over `𝕂`: an integral `x` gives `(x̄, ȳ)`, otherwise `∞`. -/
noncomputable def redPt : PtK 𝕂 → PtK 𝓀[𝕂]
  | some (ξ, η) => if ‖ξ‖ ≤ 1 then some (Risch.JacK.rd ξ, Risch.JacK.rd η) else none
  | none => none

end Padic

/-! ## D-D3 (v2, review M-1): the points over a place, the reduction of divisors, `ā` -/

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **D-D3.** The `𝕂`-points of `C` over a place `v`. For a finite `v`: the affine points on
`yⁿ = f` at which every element of `R` in `v`'s prime (`Σ bₖ yᵏ` with valuation `< 1`) vanishes.
For an infinite `v`: the point `∞` (one place at infinity when `gcd(n, deg f) = 1`, which every
statement using it assumes). A point transcendental over `ℚ` lies over no place (review H-1). -/
def OverPl (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) : Place C → PtK 𝕂 → Prop
  | .inl v, some (ξ, η) =>
      onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (some (ξ, η)) ∧
      ∀ (z : FF C) (b : Fin C.n → Polynomial ℚ), InR C z b → Place.val C (.inl v) z < 1 →
        (∑ k : Fin C.n, (toKK (p := p) (b k)).eval ξ * η ^ (k : ℕ)) = 0
  | .inl _, none => False
  | .inr _, some _ => False
  | .inr _, none => True

open Classical in
/-- **D-D3.** The reduction of one place: its `𝕂`-points, each sent to its reduction (`0` if the
set were infinite; D-S3's count excludes that). -/
noncomputable def ptsRed (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (v : Place C) :
    PtK 𝓀[𝕂] →₀ ℤ :=
  if h : {P | OverPl (p := p) C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single (redPt P) 1 else 0

/-- **D-D3.** The reduction of a divisor of `C` to a divisor (finitely supported) on `C̄`'s points. -/
noncomputable def redDiv (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D : Divisor C) :
    PtK 𝓀[𝕂] →₀ ℤ :=
  D.sum fun v m => m • ptsRed (p := p) C f v

/-- **D-D3.** The degree of a divisor on the points of a curve over `K`. -/
def degK {K : Type*} (D : PtK K →₀ ℤ) : ℤ := D.sum fun _ m => m

/-- **D-D3.** The `p`-adic content of `Σ bₖ yᵏ`: the least `v_p` of a nonzero coefficient (`0` for
`b = 0`). -/
noncomputable def pCont (p : ℕ) {n : ℕ} (b : Fin n → Polynomial ℚ) : ℤ :=
  ((Finset.univ.sigma fun k => (b k).support).inf fun ki =>
    ((padicValRat p ((b ki.1).coeff ki.2) : ℤ) : WithTop ℤ)).untopD 0

/-- **D-D3.** `b` scaled to be `p`-primitive: `p^{−content}·b`. -/
noncomputable def primB (p : ℕ) {n : ℕ} (b : Fin n → Polynomial ℚ) : Fin n → Polynomial ℚ :=
  fun k => Polynomial.C ((p : ℚ) ^ (-pCont p b)) * b k

/-- **D-D3.** `ā` for `a = z/q` (`z = Σ bₖ yᵏ`, `q ∈ ℚ[x]`): the pair (reduced primitive numerator's
coordinates, reduced primitive denominator). Its divisor on `C̄` is `ordK` of the first minus `ordK` of
the second; D-S3e holds for every presentation, so it is well defined as a divisor. -/
noncomputable def redFn {n : ℕ} (b : Fin n → Polynomial ℚ) (q : Polynomial ℚ) :
    (Fin n → (𝓀[𝕂])[X]) × (𝓀[𝕂])[X] :=
  (fun k => redPoly (p := p) (primB p b k), redPoly (p := p) (primB p (fun _ : Fin 1 => q) 0))

end Reduction

end Risch.G5
