import Risch.AlgC.M3.RedModel3
import Risch.AlgC.M4.P6.Model

/-!
# ADR 0062 P6-D11–D13 (signed off 2026-12-10, §2.27.17–18): the reduction of a divisor on P

* **P6-D11 `OverPlσP`.** A `T`-point over a place of `C` through `σ : K →+* T`. At a finite place, the point is on
  `F^σ` and every element of the place's prime vanishes there (M4-D30's body for a general `σ`; G5's `OverPlσ` with
  the plane equation). At a place at infinity, `u` is a root of `F_n(1, ·)^σ` and every `P` with `w(P(y/x)) < 1`
  has `P^σ(u) = 0` (M3-D32's clause with `z = y/x`).
* **P6-D12 `redPtP := redPt3 1 1`** (M3-D30 with `z = y/x`; total on P, §2.27.18).
* **P6-D13 `ptsRedσP`, `redDivσP`** (M3-D32 with these).
-/

namespace Risch.AlgC.M4.P6

open Polynomial Valued Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **P6-D11.** -/
def OverPlσP {T : Type} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)] :
    Risch.GC.K.Place C → PtK3 T → Prop
  | .inl v, .inl (ξ, η) =>
      evalAt (C.toPoly.map (mapRingHom σ)) ξ η = 0 ∧
      ∀ (z : FF C) (b : Fin C.n → Polynomial K), Risch.G5.K.InRK C z b →
        Risch.GC.K.Place.val C (.inl v) z < 1 → Risch.G5.K.evKσ σ b ξ η = 0
  | .inr w, .inr u =>
      (topF C.n (C.toPoly.map (mapRingHom σ))).IsRoot u ∧
      ∀ P : K[X], Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (yF C / xF C) P) < 1 → P.eval₂ σ u = 0
  | _, _ => False

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **P6-D12.** -/
noncomputable abbrev redPtP : PtK3 𝕂 → PtK3 𝓀[𝕂] := redPt3 1 1

open Classical in
/-- **P6-D13.** -/
noncomputable def ptsRedσP (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (v : Risch.GC.K.Place C) : PtK3 𝓀[𝕂] →₀ ℤ :=
  if h : {P | OverPlσP (Risch.G5.K.embσ σ₀) C v P}.Finite then
    ∑ P ∈ h.toFinset, Finsupp.single (redPtP P) 1 else 0

/-- **P6-D13.** -/
noncomputable def redDivσP (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.K.Divisor C) : PtK3 𝓀[𝕂] →₀ ℤ :=
  D.sum fun v m => m • ptsRedσP σ₀ C v

/-- `redPtP` on an integral affine point. -/
lemma redPtP_int (ξ η : 𝕂) (h : ‖ξ‖ ≤ 1) :
    redPtP (.inl (ξ, η)) = .inl (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
  simp [redPtP, redPt3, h]

/-- `redPtP` on a non-integral affine point: the point at infinity `rd (η/ξ)`. -/
lemma redPtP_nonint (ξ η : 𝕂) (h : ¬ ‖ξ‖ ≤ 1) :
    redPtP (.inl (ξ, η)) = .inr (Risch.JacK.rd (η / ξ)) := by
  simp [redPtP, redPt3, h, zExpK1]

/-- `redPtP` at infinity. -/
lemma redPtP_inr (u : 𝕂) : redPtP (.inr u) = .inr (Risch.JacK.rd u) := rfl

lemma redDivσP_zero (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] :
    redDivσP σ₀ C 0 = 0 := by
  simp [redDivσP]

end Risch.AlgC.M4.P6
