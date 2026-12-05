import Risch.AlgC.M3.InfDatum
import Risch.AlgC.M2.RB.Run2Total

/-!
# ADR 0060 stage S4: the K1 reduction model (M3-D28–D32, v4; signed off 2026-12-04)

ADR 0038D's D-D1–D-D3 with `gcd(n, deg F)` points at infinity. The affine part is D-D1–D-D3's. At infinity
the definitions read the infinity datum at a single point, `infDatumK1` (§11b, option (B)): `onCurveK3`,
`ordK3` (`ordInfDatum`), `OverPl3`/`OverPlσ3` (`z0F`/`z0FK` through `zExpK1`) and `redPt3`. Every
infinity-side proof reads M3-S13 (`InfDatum.Spec`) only, through M3-S13K1.
-/

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField

section RedModel

open Polynomial Valued

/-- **M3-D28 (D-D1′).** A point of `yⁿ = F`: `.inl (ξ, η)` affine, `.inr u` at infinity. -/
abbrev PtK3 (K : Type*) := (K × K) ⊕ K

/-- **M3-D28 (v4, §11b (B)).** The curve equation; at infinity: `u` is a root of the infinity datum's `R`
(read at the single plug point `infDatumK1`; on K1 `R = Yᵍ − lc F`). -/
def onCurveK3 {K : Type*} [Field K] (n : ℕ) (F : K[X]) : PtK3 K → Prop
  | .inl (ξ, η) => η ^ n = F.eval ξ
  | .inr u => (infDatumK1 n F).R.IsRoot u

/-- **M3-D28 (D-D1′'s `ordK`; v4, §11b (B)).** Affine points: D-D1's `ordK`. At `.inr u`: the order of
`Σ bₖ(x)·yᵏ` along the infinity datum's branch at `u` (`ordInfDatum`); every infinity-side proof reads it
through M3-S13 (`InfDatum.Spec`), never through `infDatumK1`'s body. Where the branch does not exist (no
`n`-th root of `lc F` in `K`, re-review H-1) the producer's fallback branch is `(X, 0)` and the order is
not the place's: M3-S13K1 asks for an algebraically closed `K`. -/
noncomputable def ordK3 {K : Type*} [Field K] (n : ℕ) (F : K[X]) (b : Fin n → K[X]) : PtK3 K → WithTop ℤ
  | .inl (ξ, η) => ordK n F b (some (ξ, η))
  | .inr u => ordInfDatum (infDatumK1 n F) b u

/-- **M3-D29 (D-E1′'s `PrinK`, `LinEqK` on `PtK3`).** -/
def PrinK3 {K : Type*} [Field K] (n : ℕ) (F : K[X]) (D : PtK3 K →₀ ℤ) (b : Fin n → K[X]) (q : K[X]) : Prop :=
  q ≠ 0 ∧ (∀ P, D P ≠ 0 → onCurveK3 n F P) ∧
    ∀ P, onCurveK3 n F P → ordK3 n F b P = ordK3 n F (cstK n q) P + ((D P : ℤ) : WithTop ℤ)

def LinEqK3 {K : Type*} [Field K] (n : ℕ) (F : K[X]) (D E : PtK3 K →₀ ℤ) : Prop :=
  ∃ (b : Fin n → K[X]) (q : K[X]), PrinK3 n F (D - E) b q

/-- **M3-D29b.** The degree of a divisor on `PtK3`. -/
def degK3 {K : Type*} (D : PtK3 K →₀ ℤ) : ℤ := D.sum fun _ m => m


/-- **M3-D29c (E-D2′'s `LKq` on `PtK3`).** -/
def LKq3 {K : Type*} [Field K] (k : Type*) [Field k] [Algebra k K] (n : ℕ) (F q₀ : k[X])
    (D : PtK3 K →₀ ℤ) : Set (Fin n → k[X]) :=
  {b | ∀ P, onCurveK3 n (F.map (algebraMap k K)) P →
    ordK3 n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) P + ((-D P : ℤ) : WithTop ℤ) ≤
      ordK3 n (F.map (algebraMap k K)) (fun i => (b i).map (algebraMap k K)) P}

/-- **M3-D29d (E-D3′'s `RatK`).** `D` is defined over `k`: invariant under `k`-embeddings at affine
points (as E-D3) **and at the points at infinity** (conjugate `u`s, e.g. `±√lc` on `y² = 2x⁴ + …`,
carry the same multiplicity; E-D3 had one fixed `∞`). -/
def RatK3 {K : Type*} [Field K] (k : Type*) [Field k] [Algebra k K] (D : PtK3 K →₀ ℤ) : Prop :=
  (∀ (ξ η : K) (σ : IntermediateField.adjoin k ({ξ, η} : Set K) →ₐ[k] K),
    D (.inl (σ ⟨ξ, IntermediateField.subset_adjoin k _ (by simp)⟩,
      σ ⟨η, IntermediateField.subset_adjoin k _ (by simp)⟩)) = D (.inl (ξ, η))) ∧
  ∀ (u : K) (σ : IntermediateField.adjoin k ({u} : Set K) →ₐ[k] K),
    D (.inr (σ ⟨u, IntermediateField.subset_adjoin k _ (by simp)⟩)) = D (.inr u)

/-- **M3-D29e (E-D4′'s `frobPt`).** -/
def frobPt3 {K : Type*} [CommRing K] (p : ℕ) [ExpChar K p] : PtK3 K → PtK3 K
  | .inl (ξ, η) => .inl (frobenius K p ξ, frobenius K p η)
  | .inr u => .inr (frobenius K p u)

/-- **M3-D30b (F-D3′'s `ptBar`).** -/
noncomputable def ptBar3 {p : ℕ} [Fact p.Prime] (xA yA : ℚ) : PtK3 𝓀[PadicAlgCl p] :=
  .inl (Risch.JacK.rd (algebraMap ℚ (PadicAlgCl p) xA), Risch.JacK.rd (algebraMap ℚ (PadicAlgCl p) yA))

/-- The infinity coordinate `z = yᵃ/xᵇ` of the infinity datum (v4, §11b (B); on K1 `z₀ = y^{n/g}/x^{d/g}`). -/
noncomputable def z0F (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) : FF C :=
  yF C ^ (zExpK1 C.n f.natDegree).1 / xF C ^ (zExpK1 C.n f.natDegree).2

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **M3-D30 (D-D2′'s `redPt`; v4).** An integral affine point reduces as before; a non-integral one (and a
point at infinity `u`) goes to the point at infinity named by the reduction of `z`'s value (`z = yᵃ/xᵇ`,
the infinity datum's coordinate). -/
noncomputable def redPt3 (n d : ℕ) : PtK3 𝕂 → PtK3 𝓀[𝕂]
  | .inl (ξ, η) => if ‖ξ‖ ≤ 1 then .inl (Risch.JacK.rd ξ, Risch.JacK.rd η)
      else .inr (Risch.JacK.rd (η ^ (zExpK1 n d).1 / ξ ^ (zExpK1 n d).2))
  | .inr u => .inr (Risch.JacK.rd u)

/-- **M3-D31 (D-D3′'s `OverPl`).** Finite places: D-D3's. A place `w` at infinity: the points `.inr u`
with `uᵍ = lc f` at which every polynomial in `z₀` lying in `w`'s maximal ideal vanishes (the roots in
`𝕂` of the residue polynomial of `z₀` at `w`: one per embedding of `w`'s residue field). -/
def OverPl3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) : Place C → PtK3 𝕂 → Prop
  | .inl v, .inl (ξ, η) => OverPl (p := p) C f (.inl v) (some (ξ, η))
  | .inr w, .inr u =>
      onCurveK3 C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (.inr u) ∧
      ∀ P : ℚ[X], Place.val C (.inr w) (Polynomial.aeval (z0F C f) P) < 1 →
        (P.map (algebraMap ℚ 𝕂)).eval u = 0
  | _, _ => False

open Classical in
/-- **M3-D31 (D-D3′'s `ptsRed`, `redDiv`).** -/
noncomputable def ptsRed3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (v : Place C) :
    PtK3 𝓀[𝕂] →₀ ℤ :=
  if h : {P | OverPl3 (p := p) C f v P}.Finite then
    ∑ P ∈ h.toFinset, Finsupp.single (redPt3 C.n f.natDegree P) 1 else 0

noncomputable def redDiv3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D : Divisor C) :
    PtK3 𝓀[𝕂] →₀ ℤ :=
  D.sum fun v m => m • ptsRed3 (p := p) C f v

open Classical in
/-- **M3-D31b (`ptsK`, `liftDiv` on `PtK3`).** The `𝕂`-points over a place, unreduced, and a divisor of
`C` lifted to them (G5's `liftDiv`, `RiemPlace`). -/
noncomputable def ptsK3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (v : Place C) :
    PtK3 𝕂 →₀ ℤ :=
  if h : {P | OverPl3 (p := p) C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0

noncomputable def liftDiv3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D : Divisor C) :
    PtK3 𝕂 →₀ ℤ :=
  D.sum fun v m => m • ptsK3 (p := p) C f v

end RedModel

section RedModelK

open Polynomial Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `z` over `K` (v4). -/
noncomputable def z0FK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) : FF C :=
  yF C ^ (zExpK1 C.n f.natDegree).1 / xF C ^ (zExpK1 C.n f.natDegree).2

/-- **M3-D32 (D-D3′ over `K`: `OverPlσ`, `ptsRedσ`, `redDivσ`).** -/
def OverPlσ3 {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) : Risch.GC.K.Place C → PtK3 T → Prop
  | .inl v, .inl (ξ, η) => Risch.G5.K.OverPlσ σ C f (.inl v) (some (ξ, η))
  | .inr w, .inr u =>
      ((infDatumK1 C.n (CompPoly.CPolynomial.toPoly f)).R.map σ).IsRoot u ∧
      ∀ P : K[X], Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (z0FK C f) P) < 1 → P.eval₂ σ u = 0
  | _, _ => False

open Classical in
noncomputable def ptsRedσ3 (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (v : Risch.GC.K.Place C) : PtK3 𝓀[𝕂] →₀ ℤ :=
  if h : {P | OverPlσ3 (Risch.G5.K.embσ σ₀) C f v P}.Finite then
    ∑ P ∈ h.toFinset, Finsupp.single (redPt3 C.n f.natDegree P) 1 else 0

noncomputable def redDivσ3 (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (D : Risch.GC.K.Divisor C) : PtK3 𝓀[𝕂] →₀ ℤ :=
  D.sum fun v m => m • ptsRedσ3 σ₀ C f v

/-- **M3-D32b (F-D3′'s `ptBarσ`).** -/
noncomputable def ptBarσ3 (σ₀ : K →+* ℚ_[p]) (xA yA : K) : PtK3 𝓀[𝕂] :=
  .inl (Risch.JacK.rd (algebraMap ℚ_[p] 𝕂 (σ₀ xA)), Risch.JacK.rd (algebraMap ℚ_[p] 𝕂 (σ₀ yA)))

end RedModelK

end Risch.AlgC.M3
