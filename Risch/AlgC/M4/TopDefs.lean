import Risch.GC.K.Place
import Risch.G5.K.RedDefs
import Risch.G5.K.Defs
import Risch.AlgC.M3.Scope
import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M4.L6

/-!
# ADR 0062 §2.17: the definitions of milestone 4's top-level statements (draft for sign-off)

M4-D12 to M4-D31. The ones marked **(top-level)** appear in Theorem PK′'s K-form or in milestone 4's scope `S4`
(§2.17), so they need full sign-off. The ones marked **(bridge)** appear only in the internal bridge statements B1–B4,
which show where the argument passes from `ℂ_p` (Lemma 6′) to what the checker computes over `ℚ_p` and `𝔽_p`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

section Generic

variable {L : Type*} [Field L]

/-- **M4-D12 (top-level).** `F(x, y)` at a point (`F = Σᵢ Fᵢ(x)·yⁱ`, the outer variable is `y`). -/
noncomputable def evalAt (F : L[X][X]) (x y : L) : L := (F.map (evalRingHom x)).eval y

/-- **M4-D13 (top-level).** `∂F/∂x`, coefficientwise in `y` (M4-D10′ for any field). -/
noncomputable def dXL (F : L[X][X]) : L[X][X] := ∑ i ∈ F.support, monomial i (derivative (F.coeff i))

/-- **M4-D14 (top-level).** The top form at `x = 1`: `F_n(1, Y) = Σ_{i ≤ n} [xⁿ⁻ⁱyⁱ]F · Yⁱ`. -/
noncomputable def topF (n : ℕ) (F : L[X][X]) : L[X] :=
  ∑ i ∈ Finset.range (n + 1), monomial i ((F.coeff i).coeff (n - i))

/-- **M4-D14′ (top-level).** The form of degree `n − 1` at `x = 1`: `F_{n−1}(1, Y)`. -/
noncomputable def subTopF (n : ℕ) (F : L[X][X]) : L[X] :=
  ∑ i ∈ Finset.range n, monomial i ((F.coeff i).coeff (n - 1 - i))

/-- **M4-D15 (top-level).** The projective closure of `F = 0` (degree `n`, monic in `y`, so `(0:1:0)` is not on it)
is smooth at its `L`-points (every use has `L` algebraically closed and `deg F = n`; review M3): at every affine point a partial derivative is nonzero, and at every point `(1:β:0)` at infinity
(`F_n(1, β) = 0`) the chart `X = 1` has a nonzero partial (`∂_y = F_n′(1, β)`, `∂_z = F_{n−1}(1, β)`). -/
def SmoothProjP (n : ℕ) (F : L[X][X]) : Prop :=
  (∀ ξ η : L, evalAt F ξ η = 0 → evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) ∧
  ∀ β : L, (topF n F).IsRoot β → (derivative (topF n F)).eval β ≠ 0 ∨ (subTopF n F).eval β ≠ 0

/-- **M4-D16 (top-level).** `a(X(v), Y(v))` over any field (M4-D8 for any field). -/
noncomputable def evalSerL (a : L[X][X]) (Xs Ys : PowerSeries L) : PowerSeries L :=
  (a.map (eval₂RingHom PowerSeries.C Xs)).eval Ys

end Generic

section ClassP

variable {K : Type} [Field K]

/-- **M4-D17 (top-level; H1's shape).** `deg_y F = deg F = n ≥ 3`: `F` is `C.toPoly` (monic of degree `n` in `y`),
and every monomial `xʲyⁱ` of `F` has `i + j ≤ n`. -/
def ClassPShape (C : Curve K) : Prop :=
  3 ≤ C.n ∧ C.low.length = C.n ∧ ∀ i j, (C.toPoly.coeff i).coeff j ≠ 0 → i + j ≤ C.n

/-- **M4-D18 (top-level; H6).** `F(x_A, y) ∈ K[y]`. -/
noncomputable def fibre (C : Curve K) (xA : K) : K[X] := C.toPoly.map (evalRingHom xA)

/-- **M4-D19 (top-level; H9).** The `g` monomials `h = xⁱyʲ`, `i + j ≤ n − 3`, in this order. -/
def holoIdxP (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 2)).flatMap fun i => (List.range (n - 2 - i)).map fun j => (i, j)

open Classical in
/-- **M4-D20 (top-level; H9).** A's branch over `K`: the `Y ∈ K⟦s⟧` with `F(x_A + s, Y) = 0` and `Y(0) = y_A` (unique
when `F_y(A) ≠ 0`, which H10 gives). -/
noncomputable def branchA (C : Curve K) (xA yA : K) : PowerSeries K :=
  if h : ∃ Y : PowerSeries K, evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0 ∧
      PowerSeries.constantCoeff Y = yA then h.choose else 0

/-- **M4-D21 (top-level; H9).** The Taylor coefficient `M_{h,k+1}`: the coefficient of `sᵏ` in
`ω_h/ds = h(x_A + s, Y(s)) / F_y(x_A + s, Y(s))`, `h = xⁱyʲ`. -/
noncomputable def taylorEntry (C : Curve K) (xA yA : K) (i j k : ℕ) : K :=
  PowerSeries.coeff k
    (evalSerL (monomial j (monomial i 1)) (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA) *
      (evalSerL (derivative C.toPoly) (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA))⁻¹)

/-- **M4-D21′ (top-level; H9).** The `g × d` Taylor matrix, as the rows `leftInvPK` reads. -/
noncomputable def taylorP (C : Curve K) (xA yA : K) (d : ℕ) : List (List K) :=
  (holoIdxP C.n).map fun ij => (List.range d).map fun k => taylorEntry C xA yA ij.1 ij.2 k

/-- **M4-D22 (top-level; H1's integrality).** Every coefficient of `F` is `p`-integral at `R`. -/
def BivIntK (R : Risch.GC.K.DegOnePrime K) (F : K[X][X]) : Prop :=
  ∀ i j, R.isInt ((F.coeff i).coeff j) = true

/-- **M4-D23 (top-level; check (i)).** Reduction of a polynomial's coefficients through `R`, into `𝔽_p[T]`. -/
noncomputable def resPoly (R : Risch.GC.K.DegOnePrime K) (u : K[X]) : (ZMod R.p)[X] :=
  ∑ i ∈ u.support, monomial i (R.res (u.coeff i))

/-- **M4-D23′ (top-level; check (i), Lemma 8).** `u` is `p`-integral and `u ≡ (T − ā)ᵈ (mod p)`. -/
def CheckI (R : Risch.GC.K.DegOnePrime K) (u : K[X]) (a : K) (d : ℕ) : Prop :=
  (∀ i, R.isInt (u.coeff i) = true) ∧ resPoly R u = (X - C (R.res a)) ^ d

section Places

variable [DecidableEq K] [CharZero K]

/-- **M4-D24 (top-level).** `x` in `OC C`. -/
noncomputable def xOC (C : Curve K) [Fact (Irreducible C.toPolyK)] : OC C :=
  algebraMap (Polynomial K) (OC C) X

/-- **M4-D24′ (top-level).** `v` is the place of the point `A = (x_A, y_A)`: `x − x_A` and `y − y_A` lie in its prime. -/
def IsPlaceAt (C : Curve K) [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (OC C)) (xA yA : K) : Prop :=
  algebraMap (Polynomial K) (OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧
    yOC C - algebraMap (Polynomial K) (OC C) (Polynomial.C yA) ∈ v.asIdeal

/-- **M4-D25 (top-level; Lemma 8).** The characteristic polynomial over `K` of `c` on the residue field `κ(v)`:
`minpoly^[κ(v) : K(c̄)]`. Its roots over `K̄` are `c`'s values at the `K̄`-points over `v`. -/
noncomputable def charpolyAt (C : Curve K) [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (OC C))
    (c : OC C) : K[X] :=
  minpoly K (Ideal.Quotient.mk v.asIdeal c) ^
    (Module.finrank K (OC C ⧸ v.asIdeal) / (minpoly K (Ideal.Quotient.mk v.asIdeal c)).natDegree)

/-- **M4-D25′ (top-level; Lemma 8).** The coordinate norm of `E`'s finite part: `u_c(T) = Π_v charpoly_v(c)^{E(v)}`,
whose roots over `K̄` are `c(P)` for the `K̄`-points `P` of `E`, with multiplicity. -/
noncomputable def normCoord (C : Curve K) [Fact (Irreducible C.toPolyK)] (E : Divisor C) (c : OC C) : K[X] :=
  ∏ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn, charpolyAt C v c ^ (E (.inl v)).toNat

end Places

/-- **M4-D26 (top-level).** The reduction of `F ∈ K[x][y]` through `σ`, into `𝔽̄_p[x][y]` (D-D2's `redPolyσ`,
coefficientwise in `y`). -/
noncomputable def redBivσ {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (F : K[X][X]) :
    (Valued.ResidueField (PadicAlgCl p))[X][X] :=
  ∑ i ∈ F.support, monomial i (Risch.G5.K.redPolyσ σ (F.coeff i))

end ClassP

/-- **M4-D27 (top-level). Class P**, on the input curve over `ℚ`: H1's shape, H2 (`F_n` squarefree: `F_n(1, Y)`
separable), and the projective closure smooth over `ℚ̄` (§1.1). -/
def ClassP (C : Curve) : Prop :=
  ClassPShape C ∧ (topF C.n C.toPoly).Separable ∧
    SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))

/-- **M4-D27′ (top-level). Milestone 4's scope `S₄`**, cumulative as `S₃ ⊇ S₂` (the lead, 2026-12-08, on the review's
G1): milestone 3's scope or class P (R1: a predicate on the input alone). Its headline is
`completeOn_M4 : CompleteOn2 S4 integrateM4`, for one run that hands K1 inputs to milestone 3's run (§2.17). -/
def S4 (inp : AlgInput) : Prop := Risch.AlgC.M3.S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0)

/-! ### M4-D31: class P, decided (the lead, 2026-12-08, on the review's U1)

`classPB` decides `ClassP` (`classPB_iff`, `Top.lean`), as `kumIn` decides `S₃`'s class:
* H1's shape: read off `C.low`;
* H2: `gcd(F_n(1, Y), F_n′(1, Y)) = 1` over `ℚ`;
* smoothness at infinity: implied by H2 (at a root `β` of a separable `F_n(1, Y)`, `F_n′(1, β) ≠ 0`);
* affine smoothness over `ℚ̄`: in `B = ℚ[x, y]/(F)`, free over `ℚ[x]` with basis `1, y, …, yⁿ⁻¹` (`F` monic in `y`),
  the ideal `(F_x, F_y)` is the `ℚ[x]`-span of the `2n` vectors `yⁱF_x`, `yⁱF_y` reduced mod `F`. It is all of `B`
  iff the gcd of the `n × n` minors of that `2n × n` matrix is `1`; and it is all of `B` iff `F`, `F_x`, `F_y` have no
  common zero over `ℚ̄` (Nullstellensatz). -/

open CompPoly in
/-- `F`'s coefficients in `y` (`yⁿ + Σᵢ lowᵢ yⁱ`). -/
def fList (C : Curve) : List PQ := (List.range C.n).map (lget C.low) ++ [1]

open CompPoly in
/-- `∂F/∂y` and `∂F/∂x`, as coefficient lists in `y`. -/
def fyList (C : Curve) : List PQ :=
  (List.range C.n).map fun i => pC ((i + 1 : ℕ) : ℚ) * lget (fList C) (i + 1)
open CompPoly in
def fxList (C : Curve) : List PQ := (fList C).map CPolynomial.derivative

/-- The `2n` vectors `yⁱF_x`, `yⁱF_y` (`i < n`), reduced mod `F`. -/
def smoothRows (C : Curve) : Mat :=
  (List.range C.n).flatMap fun i =>
    [yreduce C.n C.low (List.replicate i 0 ++ fxList C), yreduce C.n C.low (List.replicate i 0 ++ fyList C)]

open CompPoly in
/-- The monic gcd of the `n × n` minors of `smoothRows` (`0` if all vanish). -/
def minorsGcd (C : Curve) : PQ :=
  ((List.range (2 * C.n)).sublistsLen C.n).foldl
    (fun g S => CPolynomial.gcdMonic g (mdet (S.map fun r => (smoothRows C).getD r []) C.n)) 0

open CompPoly in
/-- `F_n(1, Y)` over `ℚ`, computable. -/
def topB (C : Curve) : PQ :=
  ((List.range (C.n + 1)).map fun i => pC ((lget (fList C) i).coeff (C.n - i)) * pX ^ i).sum

open CompPoly in
/-- **M4-D31 (top-level). Class P, decided.** -/
def classPB (C : Curve) : Bool :=
  3 ≤ C.n && C.low.length == C.n && (List.range C.n).all (fun i => (lget C.low i).natDegree + i ≤ C.n) &&
    CPolynomial.gcdMonic (topB C) (CPolynomial.derivative (topB C)) == 1 && minorsGcd C == 1

/-! ### Bridge definitions (internal; for B1–B4 only) -/

section Bridge

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- **M4-D28 (bridge).** `σ` into `ℂ_p`. -/
noncomputable def embC (σ : K →+* ℚ_[p]) : K →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp σ

/-- **M4-D29 (bridge).** A `p`-adic number in `ℤ_p` (`0` off it). -/
noncomputable def toZp (x : ℚ_[p]) : ℤ_[p] := if h : ‖x‖ ≤ 1 then ⟨x, h⟩ else 0

/-- **M4-D29′ (bridge).** `F ∈ K[x][y]` through `σ`, into `ℤ_p[x][y]` (faithful when `F` is `p`-integral, H1). -/
noncomputable def bivσ (σ : K →+* ℚ_[p]) (F : K[X][X]) : Biv p :=
  ∑ i ∈ F.support, monomial i (∑ j ∈ (F.coeff i).support, monomial j (toZp (σ ((F.coeff i).coeff j))))

/-- **M4-D29″ (bridge).** `Σₖ bₖ(x)·yᵏ` as a bivariate polynomial. -/
noncomputable def bivOfVec {n : ℕ} (b : Fin n → K[X]) : K[X][X] := ∑ k : Fin n, monomial k (b k)

variable [DecidableEq K] [CharZero K]

/-- **M4-D30 (bridge).** The `ℂ_p`-point `(ξ, η)` lies over the finite place `v` (through `σ`): it is on the curve,
and every element of `v`'s prime vanishes there (G5-K's `OverPlσ` for a plane curve). -/
def OverPlC (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (OC C))
    (ξ η : ℂ_[p]) : Prop :=
  evalAt (C.toPoly.map (mapRingHom (embC σ))) ξ η = 0 ∧
    ∀ (z : FF C) (b : Fin C.n → K[X]), Risch.G5.K.InRK C z b → Place.val C (.inl v) z < 1 →
      Risch.G5.K.evKσ (embC σ) b ξ η = 0

end Bridge

end Risch.AlgC.M4
