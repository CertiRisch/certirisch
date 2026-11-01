import Risch.Monomial.Hermite
import Risch.Rational.YunComplete

/-!
# Hermite reduction in `k(t)` (ADR 0005, P4; Bronstein Thm 5.3.1, pp.138–139)

Work in progress.
-/

namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- On polynomials, the monomial derivation of `k(t)` is `implicitDeriv`. -/
theorem monomialDerivation_ι (η p : k[X]) : (Δ η) (ι p) = ι ((𝒟 η) p) := by
  rw [monomialDerivation_algebraMap_polynomial]
  simp [Differential.implicitDeriv, smul_eq_mul]

/-- `Δ(B/Vᵐ) = DB/Vᵐ − m·B·DV/Vᵐ⁺¹`. -/
theorem monomialDerivation_div_pow (η B V : k[X]) (hV : V ≠ 0) (m : ℕ) :
    (Δ η) (ι B / ι V ^ m) =
      ι ((𝒟 η) B) / ι V ^ m - (m : RatFunc k) * ι B * ι ((𝒟 η) V) / ι V ^ (m + 1) := by
  have hv : ι V ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hV
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, monomialDerivation_ι, monomialDerivation_ι]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- **One Hermite step** (Bronstein p.138, with `D` for `d/dt`): if
`B·U·DV·(−m) + C·V = A`, then `A/(U·Vᵐ⁺¹) = Δ(B/Vᵐ) + (C − U·DB)/(U·Vᵐ)`. -/
theorem hermite_step_eq (η A B Cc U V : k[X]) (hU : U ≠ 0) (hV : V ≠ 0) (m : ℕ)
    (hB : B * U * (𝒟 η) V * (-(m : k[X])) + Cc * V = A) :
    ι A / (ι U * ι V ^ (m + 1)) =
      (Δ η) (ι B / ι V ^ m) + ι (Cc - U * (𝒟 η) B) / (ι U * ι V ^ m) := by
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have hu : ι U ≠ 0 := (map_ne_zero_iff _ inj).mpr hU
  have hv : ι V ≠ 0 := (map_ne_zero_iff _ inj).mpr hV
  have hA := congrArg ι hB
  simp only [map_add, map_mul, map_neg, map_natCast] at hA
  rw [monomialDerivation_div_pow η B V hV m, map_sub, map_mul, ← hA]
  field_simp
  ring

end Risch

/-! ## The executable reduction -/

namespace Risch.Poly

open CompPoly CPolynomial
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- `D p` on `K[t]` with `Dt = η`: the coefficients' derivatives plus `η · dp/dt`. -/
def polyDM (η p : Poly K) : Poly K :=
  CPolynomial.ofArray (p.val.map (·′)) + derivative p * η

/-- `∏ vᵉ` over a list of pairs `(v, e)`. -/
def denP (ps : List (Poly K × ℕ)) : Poly K := (ps.map fun p => p.1 ^ p.2).prod

/-- Attach exponents `i, i+1, …` to a list. -/
def withExp : ℕ → List (Poly K) → List (Poly K × ℕ)
  | _, [] => []
  | i, q :: l => (q, i) :: withExp (i + 1) l

/-- One Hermite step (Bronstein p.138) for `A/(U·Vᵐ⁺¹)`, `m ≥ 1`: `(B, A')` with
`A/(U·Vᵐ⁺¹) = Δ(B/Vᵐ) + A'/(U·Vᵐ)`. `B` is reduced mod `V`. -/
def hstep (η A U V : Poly K) (m : ℕ) : Poly K × Poly K :=
  let ab := bezout (U * polyDM η V) V
  let c : K := (-(m : K))⁻¹
  let B₀ := C c * (ab.1 * A)
  let q := B₀ / V
  let B := B₀ - q * V
  let Cc := ab.2 * A + C (-(m : K)) * q * U * polyDM η V
  (B, Cc - U * polyDM η B)

/-- `B / Vʲ` as an executable fraction (`0` if `Vʲ = 0`, which does not occur). -/
def fracPow (B V : Poly K) (j : ℕ) : RatFn K :=
  if h : V ^ j = 0 then 0 else ⟨B, V ^ j, h⟩

/-- Reduce `A/(U·Vᵐ⁺¹)` to `Δ g + A'/(U·V)`. -/
def hinner (η U V : Poly K) : ℕ → Poly K → RatFn K × Poly K
  | 0, A => (0, A)
  | m + 1, A =>
    let BA := hstep η A U V (m + 1)
    let r := hinner η U V m BA.2
    (fracPow BA.1 V (m + 1) + r.1, r.2)

/-- Reduce `A/(W·∏ vᵉ)` to `Δ g + A'/(W·∏ v)`, one factor at a time. -/
def hlist (η : Poly K) : Poly K → List (Poly K × ℕ) → Poly K → RatFn K × Poly K
  | _, [], A => (0, A)
  | W, p :: ps, A =>
    let r₁ := hinner η (W * denP ps) p.1 (p.2 - 1) A
    let r₂ := hlist η (W * p.1) ps r₁.2
    (r₁.1 + r₂.1, r₂.2)

/-- The special part `gcd(q, Dq)` of a squarefree `q`. -/
def specialPart (η q : Poly K) : Poly K := gcdMonic q (polyDM η q)

end Risch.Poly

namespace Risch.RatFn

open CompPoly CPolynomial Poly

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- **Executable Hermite reduction in `K(t)`, `Dt = η`** (Bronstein Thm 5.3.1, pp.138–139):
`(g, h, r)` with `f = Δg + h + r`, `h` simple and `r` reduced (`hermiteReduceM_spec`).

The denominator `d` of `f` is factored by Yun (`d = ∏ qᵢ^(i+1)`), each squarefree `qᵢ` is
split into its special part `sᵢ = gcd(qᵢ, Dqᵢ)` and normal part `nᵢ = qᵢ/sᵢ`
(Thm 3.5.1(ii)), `f = A/d` is split by Bézout into `r = A·b₁/∏ sᵢ^(i+1)` and
`A·b₂/∏ nᵢ^(i+1)`, and Hermite steps reduce the latter to `h = a/∏ nᵢ`. -/
def hermiteReduceM (η : Poly K) (f : RatFn K) : RatFn K × RatFn K × RatFn K :=
  let f' := f.normalize
  let ps := withExp 1 (yun f'.den)
  let pS := ps.map fun p => (specialPart η p.1, p.2)
  let pN := ps.map fun p => (p.1 / specialPart η p.1, p.2)
  let ds := denP pS
  let dn := denP pN
  let b := bezout dn ds
  let r : RatFn K := if h : ds = 0 then 0 else ⟨f'.num * b.1, ds, h⟩
  let gh := hlist η 1 pN (f'.num * b.2)
  let hd := (pN.map Prod.fst).prod
  let h : RatFn K := if hh : hd = 0 then 0 else ⟨gh.2, hd, hh⟩
  (gh.1.normalize, h.normalize, r.normalize)

end Risch.RatFn
