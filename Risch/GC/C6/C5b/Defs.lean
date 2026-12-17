import Risch.GC.C5.RedCheck
import Risch.GC.C6.AllInt
import Risch.AlgC.M4.TopDefs

/-!
# ADR 0065 C6-7b (C5b over `K`, a copy per D-C6b-1 (a)) — from C5b: the definitions of Theorem CK′ (§18.2; signed off 2026-12-15, D-C5b-1)

Exact texts of the signed-off draft (`~/scratch/adr65/c5b/draft-v1-frozen/Draft.lean`), D1–D7, and the coordinate
predicate `InB` of the internal steps.

* **D1** `discB`: `det(Tr(wᵢw_j))` from C1's table (HC6).
* **D2** `checkPtA`: A's check (HC5). **D3** `IsPlaceA`: `v` is the place `A`.
* **D4** `checkTube` (HC10), **D5** `checkSep` (Lemma C8's separator), with `fibMul`, `fibE`, `thetaA`.
* **D6** `holoIdxC`: the `ω_{i,a}`. **D7** `taylorC` (HC9; spec level), with `atA`, `branchC`.
-/

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.GC.K (DegOnePrime pIntK leftInvPK)
open Risch.AlgC.M4 (CheckI normCoord xOC)

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The trace matrix `T` (C5's `trM`, over `K`). -/
def trM (c : MaxCert K) (n : ℕ) : Mat K :=
  List.map (fun i => List.map (fun j => (List.map (fun k => m3 c i j k *
    lget (List.map (fun k => (List.map (fun j => m3 c k j j) (List.range n)).sum) (List.range n)) k)
      (List.range n)).sum) (List.range n)) (List.range n)

local notation "tp" => CPolynomial.toPoly

/-! ## C5b-D1: the discriminant of the basis (HC6) -/

/-- **C5b-D1** `discB`: `D = det(Tr(wᵢw_j))`, computed from C1's multiplication table (`Tr(w_k) = Σ_l c_{kll}`). -/
def discB (n : ℕ) (mc : MaxCert K) : Poly K := mdet (trM mc n) n

/-! ## C5b-D2: the base point `A` (HC5) -/

/-- **C5b-D2** `checkPtA`: A's check (§10.1, v2 U1): `a₀ = 1` and `aᵢa_j = Σ_k c_{ijk}(x_A)·a_k`, so `wᵢ ↦ aᵢ` is a
ring map `O/(x − x_A) → K`. -/
def checkPtA (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) : Bool :=
  a.length == n && a.getD 0 0 == 1 &&
  (List.range n).all fun i => (List.range n).all fun j =>
    a.getD i 0 * a.getD j 0 == ((List.range n).map fun k => (m3 mc i j k).eval xA * a.getD k 0).sum

/-- **C5b-D3** `IsPlaceA`: `v` is the place `A`: `x − x_A` and every `wᵢ − aᵢ` lie in its prime. -/
def IsPlaceA (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (xA : K) (a : List K) : Prop :=
  algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧
    ∀ (i : Fin C.n) (z : Risch.GC.K.OC C), (z : FF C) = B.elemR C i - algebraMap K (FF C) (a.getD i 0) → z ∈ v.asIdeal

/-! ## C5b-D4, D5: the reduced fibre over `x̄_A` (HC10, the separator of HC7) -/

section Fibre

/-- Multiplication in `Ō/(x − x̄_A) = 𝔽_pⁿ` with the reduced table `c̄_{ijk}(x̄_A)`. -/
def fibMul (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (u v : List (ZMod R.p)) : List (ZMod R.p) :=
  (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    u.getD i 0 * v.getD j 0 * R.res ((m3 mc i j k).eval xA)).sum

/-- The unit vector `w̄ᵢ`. -/
def fibE (R : DegOnePrime K) (n : ℕ) (i : ℕ) : List (ZMod R.p) := (List.range n).map fun k => if k = i then 1 else 0

/-- **C5b-D4** `checkTube` (HC10): `ε̄ ≠ 0`, `ε̄² = ε̄`, `w̄ᵢ·ε̄ = āᵢ·ε̄`: `Ā` has a rank-one tube. -/
def checkTube (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (ε : List (ZMod R.p)) : Bool :=
  ε.length == n && ε.any (· != 0) && fibMul R n mc xA ε ε == ε &&
  (List.range n).all fun i => fibMul R n mc xA (fibE R n i) ε == ε.map (R.res (a.getD i 0) * ·)

/-- `θ(A) = Σ θᵢ(x_A)·aᵢ`. -/
def thetaA (n : ℕ) (xA : K) (θ : List (Poly K)) (a : List K) : K := ((List.range n).map fun i => (lget θ i).eval xA * a.getD i 0).sum

/-- **C5b-D5** `checkSep` (Lemma C8's separator): `θ ∈ O_(p)`, and `(θ̄ − θ̄(Ā))·η̄ = 1 − ε̄` in the reduced fibre, so
`θ̄ − θ̄(Ā)` is a unit on `Π_{j≠0} L̄_j` with inverse `η̄` there. -/
def checkSep (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (ε : List (ZMod R.p)) (θ : List (Poly K)) (η : List (ZMod R.p)) : Bool :=
  θ.length == n && θ.all (fun t => (List.range (t.natDegree + 1)).all fun j => pIntK R (t.coeff j)) &&
  fibMul R n mc xA ((List.range n).map fun i => R.res ((lget θ i).eval xA) - if i = 0 then R.res (thetaA n xA θ a) else 0)
    η == (List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0

end Fibre

/-! ## C5b-D6, D7: the holomorphic differentials and HC9's Taylor matrix (spec level, as M4-D21) -/

/-- **C5b-D6** `holoIdxC`: the pairs `(i, a)`, `1 ≤ i < n`, `0 ≤ a ≤ δᵢ − 2`: `ω_{i,a} = xᵃwᵢ*dx`. -/
def holoIdxC (n : ℕ) (δ : List ℤ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => if i = 0 then [] else (List.range (δ.getD i 0 - 1).toNat).map fun a => (i, a)

/-- `c(x_A + s)` as a power series. -/
noncomputable def atA (xA : K) (c : Polynomial K) : PowerSeries K := c.eval₂ PowerSeries.C (PowerSeries.C xA + PowerSeries.X)

open Classical in
/-- A's branch over `K`: the coordinates `Wᵢ = ι_A(wᵢ) ∈ ℚ⟦s⟧` (`x = x_A + s`): `W₀ = 1`, `Wᵢ(0) = aᵢ`,
`WᵢW_j = Σ_k c_{ijk}(x_A + s)W_k` (unique under HC6 and A's check: Hensel over `ℚ⟦s⟧`; §10.2, U1). -/
noncomputable def branchC (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) : Fin n → PowerSeries K :=
  if h : ∃ W : Fin n → PowerSeries K, (∀ i, PowerSeries.constantCoeff (W i) = a.getD i 0) ∧
      (∀ h0 : 0 < n, W ⟨0, h0⟩ = 1) ∧
      ∀ i j : Fin n, W i * W j = ∑ k : Fin n, atA xA (tp (m3 mc i j k)) * W k then h.choose else 0

/-- **C5b-D7** `taylorC` (HC9): the coefficient of `s^k` in `(x_A + s)ᵃ·ι_A(wᵢ*)`, with
`ι_A(wᵢ*) = Σ_j adj(T)ᵢⱼ(x_A + s)·W_j / D(x_A + s)` (the dual basis is `T⁻¹`'s rows; `T` the trace matrix). -/
noncomputable def taylorC (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) (d : ℕ) : List (List K) :=
  (holoIdxC n δ).map fun ia => (List.range d).map fun k =>
    PowerSeries.coeff k ((PowerSeries.C xA + PowerSeries.X) ^ ia.2 *
      (∑ j : Fin n, if h : ia.1 < n then atA xA ((Risch.GC.K.toMat (trM mc n) n).adjugate ⟨ia.1, h⟩ j) *
        branchC n mc xA a j else 0) * (atA xA (tp (discB n mc)))⁻¹)

/-- `z = Σᵢ bᵢ(x)·wᵢ` in C1's basis (C4b's `coord_bound` form). -/
def InB (C : Curve K) (B : OrderBasis K) (z : FF C) (b : Fin C.n → Polynomial K) : Prop :=
  z = ∑ i : Fin C.n, b i • B.elemR C i

end Risch.GC.C5b.OverK
