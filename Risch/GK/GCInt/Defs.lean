import Risch.GK.Defs

/-!
# ADR 0065 field-generic class C, group 2: ADR 0032's GI1 definitions over a field `K`

The part of `Risch/GCInt/Defs.lean` (ADR 0032 Appendix A, GI-D1, GI-D5) that class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its
completeness proof use, ported to a constant field `K` (ADR 0065 §28.49, route R): the same bodies with `K` for `ℚ`.
The ℚ file is unchanged. The problem data is `Risch.AlgCK.AlgInputK K` (the same three fields as `GInput`).

* GI-D1: `ldx`, `ldy`, `fL`, `lsum`, `DerivW`, `checkDeriv`, `BElt`, `HermW`, `dcoord`, `checkHerm`; `LinW`.
* GI-D5: the realization `GReal` (over `Algebra K L`), `vx`, `vy`, `bL`, `eVal`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GK.GCInt

open Risch.GC Risch.AlgCK

section Checks

variable {K : Type} [Field K] [DecidableEq K]

/-! ## GI-D1: the GI1 checkers -/

/-- `∂/∂x`, coefficientwise, of a polynomial in `y` (a list of `y`-coefficients). -/
def ldx (u : List (Poly K)) : List (Poly K) := u.map CPolynomial.derivative

/-- `∂/∂y` of a polynomial in `y`. -/
def ldy (u : List (Poly K)) : List (Poly K) :=
  (List.range (u.length - 1)).map fun i => pCK ((i + 1 : ℕ) : K) * lget u (i + 1)

/-- `f = yⁿ + Σ lowᵢ yⁱ` as a list. -/
def fL (C : Curve K) : List (Poly K) := C.low ++ [1]

/-- `Σ_{k<n} g k` for lists. -/
def lsum (n : ℕ) (g : ℕ → List (Poly K)) : List (Poly K) :=
  (List.range n).foldl (fun acc k => ladd acc (g k)) []

variable (K) in
/-- **The derivative-matrix witness**: `E · bᵢ′ = Σₖ Mᵢₖ · bₖ`. Curve-level, produced once. -/
structure DerivW where
  E : Poly K
  M : Mat K
deriving Inhabited

/-- **GI-D1. The derivative-matrix check.** With `bᵢ = Nᵢ(y)/dᵢ` and `y′ = −f_x/f_y`,
`f_y dᵢ² bᵢ′ = f_y (∂ₓNᵢ dᵢ − Nᵢ dᵢ′) − dᵢ ∂_yNᵢ f_x`; both sides of `E bᵢ′ = Σ Mᵢₖ bₖ` are
multiplied by `f_y dᵢ² Π_k d_k` and compared mod `f`. -/
def checkDeriv (C : Curve K) (B : OrderBasis K) (w : DerivW K) : Bool :=
  let n := C.n
  let num (j : ℕ) : List (Poly K) := B.num.getD j []
  let dall := denExcept B n n
  let fx := ldx (fL C)
  let fy := ldy (fL C)
  C.Valid && B.num.length == n && B.den.length == n && w.E != 0 &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  (List.range n).all fun i =>
    let N := num i
    let d := lget B.den i
    leqN n
      (yreduce n C.low (lscale (w.E * dall)
        (ladd (lmul fy (ladd (lscale d (ldx N)) (lscale (-(CPolynomial.derivative d)) N)))
          (lscale (-d) (lmul (ldy N) fx)))))
      (yreduce n C.low (lscale (d * d)
        (lmul fy (lsum n fun k => lscale (mget w.M i k * denExcept B n k) (num k)))))

variable (K) in
/-- An element `Σⱼ cⱼ bⱼ / d`, by coordinates over a common denominator. -/
structure BElt where
  c : List (Poly K)
  d : Poly K
deriving Inhabited

variable (K) in
/-- **The Hermite witness**: the rational part `h`, the remainder `r`, and `s·r.d + t·r.d′ = 1`. -/
structure HermW where
  h : BElt K
  r : BElt K
  s : Poly K
  t : Poly K
deriving Inhabited

/-- Coordinate `k` of `h′`, over the denominator `h.d² · E` (with `E bⱼ′ = Σ Mⱼₖ bₖ`):
`E (Hₖ′ h.d − Hₖ h.d′) + h.d Σⱼ Hⱼ Mⱼₖ`. -/
def dcoord (n : ℕ) (w : DerivW K) (h : BElt K) (k : ℕ) : Poly K :=
  w.E * (CPolynomial.derivative (lget h.c k) * h.d - lget h.c k * CPolynomial.derivative h.d) +
    h.d * ((List.range n).map fun j => lget h.c j * mget w.M j k).sum

/-- **GI-D1. The Hermite check**: `g = h′ + r`, coordinate by coordinate (cross-multiplied), and
`r.d` squarefree by a Bézout pair. -/
def checkHerm (C : Curve K) (B : OrderBasis K) (w : DerivW K) (g : BElt K) (hw : HermW K) : Bool :=
  let n := C.n
  let H := hw.h
  let R := hw.r
  checkDeriv C B w && g.d != 0 && H.d != 0 && R.d != 0 &&
  hw.s * R.d + hw.t * CPolynomial.derivative R.d == 1 &&
  (List.range n).all fun k =>
    lget g.c k * (H.d * H.d * w.E * R.d) ==
      g.d * R.d * dcoord n w H k + lget R.c k * (g.d * H.d * H.d * w.E)

variable (K) in
/-- The linear-system witness: a solution `c` (indexed by `LIdx`, in `gIdx` order), or an
inconsistency vector `lam` (indexed by coordinate `k < n` and power `xᵐ`). -/
inductive LinW where
  | sol (c : List K)
  | incons (lam : List (List K))
deriving Inhabited

end Checks

/-! ## GI-D5: meaning -/

section Real

variable {K : Type} [Field K]

/-- **GI-D5. A realization** of the curve in `L` over the constants `Ck`: `x′ = 1`, `f(x, y) = 0`,
the constants are `Ck`, `L = Ck(x, y)`, and `[L : Ck(x)] = n` (ADR 0032 amendment A1). -/
structure GReal (inp : AlgInputK K) (Ck L : Type u) [Field Ck] [Field L] [Differential L] [Algebra K L]
    [Algebra Ck L] [CharZero L] where
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K L) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤
  /-- `[L : Ck(x)] = n` (ADR 0032 amendment A1). -/
  deg : Module.finrank (IntermediateField.adjoin Ck {x}) L = inp.C.n

variable [DecidableEq K] {inp : AlgInputK K} {Ck L : Type u} [Field Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L]

/-- `p(x)` in `L`. -/
noncomputable def GReal.vx (R : GReal inp Ck L) (p : Poly K) : L :=
  (CPolynomial.toPoly p).eval₂ (algebraMap K L) R.x

/-- `Σ uᵢ(x) yⁱ` in `L`. -/
noncomputable def GReal.vy (R : GReal inp Ck L) (u : List (Poly K)) : L :=
  ∑ i ∈ Finset.range u.length, R.vx (lget u i) * R.y ^ i

/-- The basis element `bⱼ = Nⱼ(y)/dⱼ(x)` in `L`. -/
noncomputable def GReal.bL (R : GReal inp Ck L) (B : OrderBasis K) (j : ℕ) : L :=
  R.vy (B.num.getD j []) / R.vx (lget B.den j)

/-- A `BElt`'s value `Σⱼ cⱼ bⱼ / d` in `L`. -/
noncomputable def GReal.eVal (R : GReal inp Ck L) (B : OrderBasis K) (e : BElt K) : L :=
  (∑ j ∈ Finset.range inp.C.n, R.vx (lget e.c j) * R.bL B j) / R.vx e.d

end Real

end Risch.GK.GCInt
