import Risch.G5.K.RedOverPl
import Risch.G5.K.RedCoords

/-!
# ADR 0058 part A S2: D-S3d over `K` (G5 `RedOverPl`'s `redDiv_single` and helpers)

`main`'s `yB`, `inR_y`, `inR_sub`, `evK_sub`, `evK_yB`, `redDiv_single` over `K`, with `OverPl` →
`OverPlσ (embσ σ₀)` and `toKK` → `toKKσ` (class σ (kind 1)). `redDiv_singleσ`'s integrality hypothesis is
the reading `‖σ₀ x_A‖ ≤ 1` (at a service prime it follows from `pIntK R x_A` and `R.Realizes σ₀`,
`norm_rat_le_one_of_pIntσ`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly IsDedekindDomain Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Coords

variable (C : Curve K)

/-- The coordinates of `y`. -/
noncomputable def yBK (n : ℕ) : Fin n → K[X] := fun k => if (k : ℕ) = 1 then 1 else 0

lemma inR_yK (hn : 2 ≤ C.n) : InRK C (yF C) (yBK C.n) := by
  unfold InRK
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · simp [yBK]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
    simp [yBK, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inR_subK {z₁ z₂ : FF C} {b₁ b₂ : Fin C.n → K[X]} (h₁ : InRK C z₁ b₁) (h₂ : InRK C z₂ b₂) :
    InRK C (z₁ - z₂) (b₁ - b₂) := by
  unfold InRK at *
  rw [h₁, h₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply, map_sub, sub_mul]

end Coords

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma evK_subσ (σ : K →+* 𝕂) {n : ℕ} (b₁ b₂ : Fin n → K[X]) (ξ η : 𝕂) :
    evKσ σ (b₁ - b₂) ξ η = evKσ σ b₁ ξ η - evKσ σ b₂ ξ η := by
  unfold evKσ
  simp only [Pi.sub_apply, eval₂_sub, sub_mul, Finset.sum_sub_distrib]

lemma evK_yBσ (σ : K →+* 𝕂) {n : ℕ} (hn : 2 ≤ n) (ξ η : 𝕂) : evKσ σ (yBK n) ξ η = η := by
  rw [evKσ, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp [yBK]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
    simp [yBK, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **D-S3d over `K`.** `red(A) = Ā` for a place `A` over a `K`-point with `σ₀`-integral `x`. -/
theorem redDiv_singleσ (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (A : Risch.GC.K.Place C) (xA yA : K)
    (hA : OverPlσ (embσ σ₀) C f A (some (embσ σ₀ xA, embσ σ₀ yA)))
    (hx : ‖σ₀ xA‖ ≤ 1) :
    redDivσ σ₀ C f (Finsupp.single A 1) =
      Finsupp.single (some (Risch.JacK.rd (embσ σ₀ xA), Risch.JacK.rd (embσ σ₀ yA))) 1 := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  rcases A with v | w
  swap
  · exact absurd hA (by simp [OverPlσ])
  set σ := embσ σ₀
  set x₀ := σ xA
  set y₀ := σ yA
  set cy : Fin C.n → K[X] := yBK C.n - G5.polyB C.n (Polynomial.C yA)
  have hcy : InRK C (yF C - algebraMap K[X] (FF C) (Polynomial.C yA)) cy :=
    inR_subK C (inR_yK C hn) (inR_polyBK C _)
  have hevy : ∀ ξ' η' : 𝕂, evKσ σ cy ξ' η' = η' - y₀ := by
    intro ξ' η'
    rw [evK_subσ, evK_yBσ σ hn, evKσ_polyB σ (by omega)]
    simp [toKKσ, y₀]
  have hpts : {P : G5.PtK 𝕂 | OverPlσ σ C f (.inl v) P} = {some (x₀, y₀)} := by
    ext P
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hP
      rcases P with _ | ⟨ξ, η⟩
      · exact absurd hP (by simp [OverPlσ])
      have hv₀ := overPl_inl_eqσ C hf gw hgw σ v x₀ y₀ hA
      have hv := overPl_inl_eqσ C hf gw hgw σ v ξ η hP
      have hxv : algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
        rw [hv₀, mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by omega)]
        simp [toKKσ, x₀]
      rw [hv, mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by omega)] at hxv
      have hξ : ξ = x₀ := by
        have : ξ - x₀ = 0 := by simpa [toKKσ, x₀] using hxv
        exact sub_eq_zero.1 this
      set yv : Risch.GC.K.OC C := ⟨_, mem_OC_of_inRK C hcy⟩
      have hco : coOCK C hf gw hgw yv = cy := inR_uniqueK C hf (coOC_specK C hf gw hgw yv) hcy
      have hyv : yv ∈ v.asIdeal := by
        rw [hv₀, mem_evIdealσ, hco, hevy, sub_self]
      rw [hv, mem_evIdealσ, hco, hevy] at hyv
      rw [hξ, sub_eq_zero.1 hyv]
    · rintro rfl; exact hA
  have hfin : {P : G5.PtK 𝕂 | OverPlσ σ C f (.inl v) P}.Finite := by
    rw [hpts]; exact Set.finite_singleton _
  have hx1 : ‖x₀‖ ≤ 1 := by rw [show x₀ = embσ σ₀ xA from rfl, norm_embσ]; exact hx
  rw [redDivσ, Finsupp.sum_single_index (by rw [zero_smul]), one_smul, ptsRedσ, dif_pos hfin]
  have : hfin.toFinset = {some (x₀, y₀)} := by
    ext P; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]; rw [hpts]; rfl
  rw [this, Finset.sum_singleton, G5.redPt, if_pos hx1]

end Padic

end Risch.G5.K
