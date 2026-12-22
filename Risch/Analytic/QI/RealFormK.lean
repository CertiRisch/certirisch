import Risch.Analytic.Coverage3b
import Risch.Analytic.RealForm

/-!
# ADR 0076 Q1: the real form with coefficients in `K` (QI-D7) and its conjugate invariance (QI-CJ)

Signed off (ADR 0076 §2; texts as in the frozen draft v2, `notes/research/analytic-model/adr68/qi/Draft.lean`):

* **QI-D7** `realFormK`, `RealReadOn`: A6b's real form with log coefficients in `K` read by `κ`, and a continuous
  argument for every log term (never the principal `Arg`).
* **QI-CJ** `realFormK_conj`: conjugating the embedding, the representatives and the arguments leaves the real form
  unchanged. Shared with GC (with `cvalκ_conj`, `Risch/Analytic/QI/Reading.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.S2 Risch.M2I Risch.Analytic Risch.Analytic.AC3 Risch.Analytic.A6b
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {n : ℕ} {T : TowerK K n} {f : LvlK K n}

/-- **QI-D7.** A6b's real form with log coefficients in `K` read by `κ`, and a continuous argument `θU` for every
log argument (design v2 §3: the principal `Arg` is never used):
`Re V + Σᵢ (Re κ(cᵢ)·log‖Uᵢ‖ − Im κ(cᵢ)·θUᵢ) + Σ_rs Σ_α (Re α·log‖S_α‖ − Im α·θS_α)`. -/
def realFormK (κ : K →+* ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ)
    (θU : LvlK K n → ℝ → ℝ) (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (V t).re + (c.logs.map fun cu => (κ cu.1).re * Real.log ‖U cu.2 t‖ - (κ cu.1).im * θU cu.2 t).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ rs, (α.re * Real.log ‖S rs α t‖ - α.im * θS rs α t)).sum

/-- **QI-D7. The real reading's hypotheses on `J`**: a family of realizations of the tower in the germ fields along
`J` (constants read by `κ`) whose top is represented by the real integrand `F`; representatives of `v`, of every log
argument and of every root-sum term, nonzero on `J`; a **continuous** argument of every log argument and of every
root-sum term at a non-real root. -/
def RealReadOn (κ : K →+* ℂ) (top : LvlK K n) (c : TowerIntegralCertK T top) (J : Set ℝ) (F : ℝ → ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K n →+* M (s : ℂ))) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ) (θU : LvlK K n → ℝ → ℝ)
    (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ) : Prop :=
  (∀ s (hs : s ∈ J), (∀ a, φ s hs (T.D a) = (φ s hs a)′) ∧
    ∀ c₀, φ s hs (LvlK.cst n c₀) = algebraMap ℂ (M (s : ℂ)) (κ c₀)) ∧
  RealRep J (fun s hs => φ s hs top) (fun t => (F t : ℂ)) ∧
  RealRep J (fun s hs => φ s hs c.v) V ∧
  (∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2) ∧ (∀ s ∈ J, U cu.2 s ≠ 0) ∧
    ContArg J (U cu.2) (θU cu.2)) ∧
  (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ rs,
    RealRep J (fun s hs => rootArgK (s : ℂ) (φ s hs) rs α) (S rs α) ∧ (∀ s ∈ J, S rs α s ≠ 0) ∧
    (α.im ≠ 0 → ContArg J (S rs α) (θS rs α)))

/-- The roots read by the conjugate embedding are the conjugates of the roots. -/
theorem rootsCK_conj (κ : K →+* ℂ) (rs : RootSumC K (LvlK K n)) :
    rootsCK ((starRingEnd ℂ).comp κ) rs = (rootsCK κ rs).image (starRingEnd ℂ) := by
  classical
  have hmap : ∀ p : Polynomial K, p.map ((starRingEnd ℂ).comp κ) = (p.map κ).map (starRingEnd ℂ) := fun p => by
    rw [Polynomial.map_map]
  have hev : ∀ (p : Polynomial K) (α : ℂ),
      (p.map ((starRingEnd ℂ).comp κ)).eval α = starRingEnd ℂ ((p.map κ).eval (starRingEnd ℂ α)) := by
    intro p α
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, Complex.conj_conj]
  have hne : ∀ p : Polynomial K, p.map ((starRingEnd ℂ).comp κ) = 0 ↔ p.map κ = 0 := fun p => by
    rw [Polynomial.map_eq_zero_iff ((starRingEnd ℂ).comp κ).injective, Polynomial.map_eq_zero_iff κ.injective]
  ext α : 1
  simp only [rootsCK, Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨starRingEnd ℂ α, ⟨(hne _).not.1 h1, ?_⟩, Complex.conj_conj α⟩
    rw [hev] at h2; simpa using h2
  · rintro ⟨β, ⟨h1, h2⟩, rfl⟩
    refine ⟨(hne _).not.2 h1, ?_⟩
    rw [hev, Complex.conj_conj, h2, map_zero]

/-- **QI-CJ (the real form).** Conjugating the embedding, the representatives and the arguments leaves the real form
unchanged: the real reading does not depend on the choice of `i ↦ ±I`. -/
theorem realFormK_conj (κ : K →+* ℂ) (c : TowerIntegralCertK T f)
    (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ) (θU : LvlK K n → ℝ → ℝ) (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ)
    (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ) (t : ℝ) :
    realFormK ((starRingEnd ℂ).comp κ) c (fun t => (starRingEnd ℂ) (V t))
        (fun u t => (starRingEnd ℂ) (U u t)) (fun u t => -θU u t)
        (fun rs α t => (starRingEnd ℂ) (S rs ((starRingEnd ℂ) α) t)) (fun rs α t => -θS rs ((starRingEnd ℂ) α) t) t =
      realFormK κ c V U θU S θS t := by
  classical
  unfold realFormK
  congr 1
  · congr 1
    simp
  · congr 1; apply List.map_congr_left; intro rs _
    rw [rootsCK_conj, Finset.sum_image (fun a _ b _ h => (starRingEnd ℂ).injective h)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Complex.conj_conj, Complex.conj_re, Complex.conj_im, Complex.norm_conj]; ring

end Risch.Analytic.QI
