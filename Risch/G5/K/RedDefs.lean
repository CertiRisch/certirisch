import Risch.G5.K.Defs
import Risch.G5.RedDefs
import Risch.GC.K.PrinComplete

/-!
# K0-3: ADR 0038 amendment D's reduction definitions over `K` (G5 `RedDefs`, generic)

`main`'s D-D1 (`PtK`, `onCurveK`, `shiftK`, `brK`, `mulMatK`, `nrmK`, `ofENat`, `ordK`) and `degK` are
already generic in the field and are reused (`Risch.G5`). D-D2 and D-D3 read `ℚ → 𝕂` through
`algebraMap ℚ 𝕂` and `padicValRat`; over `K` they read through an embedding `σ₀ : K →+* ℚ_[p]` (a
realization of the degree-1-prime service, `DegOnePrime.Realizes`), into `𝕂` by
`algebraMap ℚ_[p] 𝕂` (amendment D, D-5's kind 1; "`eval₂ σ_p`, never a `K`-algebra instance on
`𝕂`", D-3). `InRK`, `evKσ` and `OverPlσ` are Appendix D.5's texts, verbatim. The rest are
proof-internal (no headline statement mentions them).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Valued Risch.GC Risch.GC.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `σ₀` into `𝕂`. -/
noncomputable def embσ (σ₀ : K →+* ℚ_[p]) : K →+* 𝕂 := (algebraMap ℚ_[p] 𝕂).comp σ₀

/-- **D-D2 over `K`.** `K[x] → 𝕂[x]` through an embedding `σ : K →+* 𝕂` (`main`'s `toKK`:
`map (algebraMap ℚ 𝕂)`); at a service prime `σ = embσ σ₀`. (Step 5: any `σ`, for `exists_reducedK`,
whose embedding comes from `K` algebraic over `ℚ`, not through `ℚ_p`.) -/
noncomputable def toKKσ (σ : K →+* 𝕂) (P : Polynomial K) : 𝕂[X] := P.map σ

/-- **D-D2 over `K`.** The reduction of a polynomial with `p`-integral coefficients (`main`'s
`redPoly`). -/
noncomputable def redPolyσ (σ₀ : K →+* ℚ_[p]) (P : Polynomial K) : (𝓀[𝕂])[X] :=
  Risch.JacK.redP (toKKσ (embσ σ₀) P)

end Padic

/-! ## D-D3 over `K`: the points over a place, the reduction of divisors, `ā` -/

/-- `z = Σ bₖ(x) yᵏ` (G5 `InR`, generic; Appendix D.5). -/
def InRK (C : Curve K) (z : FF C) (b : Fin C.n → Polynomial K) : Prop :=
  z = ∑ k, algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (b k)) *
    yF C ^ (k : ℕ)

/-- G5 `evK` over `K`: the value of `Σ bₖ yᵏ` at `(ξ, η)`, coefficients through `σ` (Appendix D.5). -/
noncomputable def evKσ {T : Type*} [Field T] (σ : K →+* T) {n : ℕ} (b : Fin n → Polynomial K)
    (ξ η : T) : T :=
  ∑ k : Fin n, (b k).eval₂ σ ξ * η ^ (k : ℕ)

/-- G5 `OverPl` (D-D3) over `K`, finite places: the points of `yⁿ = f` over `T` at which every
element of `v`'s prime vanishes, coefficients through `σ` (Appendix D.5). -/
def OverPlσ {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) : Risch.GC.K.Place C → G5.PtK T → Prop
  | .inl v, some (ξ, η) =>
      η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ ∧
      ∀ (z : FF C) (b : Fin C.n → Polynomial K), InRK C z b → Risch.GC.K.Place.val C (.inl v) z < 1 →
        evKσ σ b ξ η = 0
  | .inl _, none => False
  | .inr _, some _ => False
  | .inr _, none => True

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Classical in
/-- **D-D3 over `K`.** The reduction of one place (`main`'s `ptsRed`, with `OverPlσ`). -/
noncomputable def ptsRedσ (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (v : Risch.GC.K.Place C) : G5.PtK 𝓀[𝕂] →₀ ℤ :=
  if h : {P | OverPlσ (embσ σ₀) C f v P}.Finite then
    ∑ P ∈ h.toFinset, Finsupp.single (G5.redPt P) 1 else 0

/-- **D-D3 over `K`.** The reduction of a divisor (`main`'s `redDiv`). -/
noncomputable def redDivσ (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (D : Risch.GC.K.Divisor C) : G5.PtK 𝓀[𝕂] →₀ ℤ :=
  D.sum fun v m => m • ptsRedσ σ₀ C f v

/-- **D-D3 over `K`.** The `p`-adic content of `Σ bₖ yᵏ` through `σ₀` (`main`'s `pCont`, with
`padicValRat p` read as `Padic.valuation ∘ σ₀`, equal on `ℚ` by `Padic.valuation_ratCast`). -/
noncomputable def pContσ (σ₀ : K →+* ℚ_[p]) {n : ℕ} (b : Fin n → Polynomial K) : ℤ :=
  ((Finset.univ.sigma fun k => (b k).support).inf fun ki =>
    (((σ₀ ((b ki.1).coeff ki.2)).valuation : ℤ) : WithTop ℤ)).untopD 0

/-- **D-D3 over `K`.** `b` scaled to be `p`-primitive (`main`'s `primB`). -/
noncomputable def primBσ (σ₀ : K →+* ℚ_[p]) {n : ℕ} (b : Fin n → Polynomial K) :
    Fin n → Polynomial K :=
  fun k => Polynomial.C ((p : K) ^ (-pContσ σ₀ b)) * b k

/-- **D-D3 over `K`.** `ā` for `a = z/q` (`main`'s `redFn`). -/
noncomputable def redFnσ (σ₀ : K →+* ℚ_[p]) {n : ℕ} (b : Fin n → Polynomial K) (q : Polynomial K) :
    (Fin n → (𝓀[𝕂])[X]) × (𝓀[𝕂])[X] :=
  (fun k => redPolyσ σ₀ (primBσ σ₀ b k), redPolyσ σ₀ (primBσ σ₀ (fun _ : Fin 1 => q) 0))

end Reduction

end Risch.G5.K
