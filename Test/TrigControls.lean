import Risch

/-! # ADR 0022: statement-level controls (Appendix C of the signed-off draft v5, verbatim;
review H-1; `~/scratch/review-adr22/d/Ctrl.lean`, adapted to v3)

v2's `integral` meaning (`LiouvilleId`, read off the verdict alone) is kept here, as local
copies, to record why it was replaced: it read no certificate (`holdsV2_iff_of_verdict`), holds
for every derivative (`liouvilleIdV2_of_deriv`), and holds for `eC` in every structure
(`eC_identity`). v3/v4's T7 reads the routed answer itself (`holds_routed_true`). -/
namespace Risch.Trig.ReviewCtrl
open Risch Risch.Build Risch.Route Risch.Trig Risch.M2I Risch.G0
open scoped Differential
universe u
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- v2's `LiouvilleId` (a local copy; not in v3). -/
def LiouvilleIdV2 (f : L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (_ : ∀ i, (c i)′ = 0) (u : ι → L) (v : L),
    f = ∑ i, c i * Differential.logDeriv (u i) + v′

/-- v2's `TrigRouted.Holds` (a local copy; not in v3). -/
def HoldsV2 {e : ExprK QI} (σ : QI →+* L) (S : ExpLog L) (X : L) (r : TrigRouted e) : Prop :=
  (r.verdict = some true → LiouvilleIdV2 (e.eval σ S X)) ∧
  (r.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))

/-- v2 read only the verdict: two runs with the same verdict (any certificates, any route) had
the same meaning (the review's `holds_iff_of_verdict`). -/
theorem holdsV2_iff_of_verdict {e : ExprK QI} (σ : QI →+* L) (S : ExpLog L) (X : L)
    (r r' : TrigRouted e) (h : r.verdict = r'.verdict) :
    HoldsV2 σ S X r ↔ HoldsV2 σ S X r' := by
  simp only [HoldsV2, h]

/-- v2's `LiouvilleId` held for every derivative, with no logs (the review's
`liouvilleId_of_deriv`). -/
theorem liouvilleIdV2_of_deriv (v : L) : LiouvilleIdV2 (v′) :=
  ⟨Empty, inferInstance, fun _ => 0, fun i => i.elim, fun _ => 1, v, by simp⟩

/-- The no-radical subclass (`eC = sin 2x·cos x`): with `u′ = i·u` (`i² = −1`, `i′ = 0`),
`e(u) = v(u)′` for `v = −(u³ + u⁻³)/12 − (u + u⁻¹)/4`, so T7's `true` meaning holds for `eC`
in every structure, whatever the run did (Amendment F3's vacuity). -/
theorem eC_identity [CharZero L] (i u : L) (hi : i ^ 2 = -1) (hi' : i′ = 0) (hu : u ≠ 0) (hu' : u′ = i * u) :
    ((u ^ 2 - (u⁻¹) ^ 2) / (2 * i)) * ((u + u⁻¹) / 2) =
      (-(u ^ 3 + (u⁻¹) ^ 3) / 12 - (u + u⁻¹) / 4)′ := by
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have hinv : (u⁻¹)′ = -i * u⁻¹ := by
    have h1 : (u * u⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hu]; exact Derivation.map_one_eq_zero _
    rw [Derivation.leibniz, hu', smul_eq_mul, smul_eq_mul] at h1
    field_simp at h1 ⊢
    linear_combination h1
  have h2 : (2 : L)′ = 0 := by
    have := (Differential.deriv : Derivation ℤ L L).map_natCast 2
    simpa using this
  have h12 : (12 : L)′ = 0 := by
    have := (Differential.deriv : Derivation ℤ L L).map_natCast 12
    simpa using this
  have h4 : (4 : L)′ = 0 := by
    have := (Differential.deriv : Derivation ℤ L L).map_natCast 4
    simpa using this
  have h12i : ((12 : L)⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, h12]; simp
  have h4i : ((4 : L)⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, h4]; simp
  have hu3 : (u ^ 3)′ = 3 * u ^ 2 * (i * u) := by
    rw [Derivation.leibniz_pow, hu', smul_eq_mul]; push_cast; ring
  have hw3 : ((u⁻¹) ^ 3)′ = 3 * (u⁻¹) ^ 2 * (-i * u⁻¹) := by
    rw [Derivation.leibniz_pow, hinv, smul_eq_mul]; push_cast; ring
  have hv : (-(u ^ 3 + (u⁻¹) ^ 3) / 12 - (u + u⁻¹) / 4)′ =
      -(3 * u ^ 2 * (i * u) + 3 * (u⁻¹) ^ 2 * (-i * u⁻¹)) / 12 - (i * u + -i * u⁻¹) / 4 := by
    simp only [div_eq_mul_inv, Derivation.map_sub, Derivation.leibniz, Derivation.map_neg,
      Derivation.map_add, hu3, hw3, hu', hinv, h12i, h4i, smul_eq_mul]
    ring
  rw [hv]
  field_simp
  linear_combination (48 * (u ^ 6 + u ^ 4 - u ^ 2 - 1) : L) * hi
/-- **v3/v4:** a routed answer's `true` half is exactly `trueReads` of the routed answer `r₂` itself,
in the scaled structure: the meaning reads `r₂` (its route, its certificate), not only the verdict.
A definitional unfolding (re-review N-L1): it records the shape; the discriminating controls are
ADR 0017's (its review L-2), and the four-route forgery table for the scaled reading waits for
the formal model (L-1). -/
theorem holds_routed_true {e : ExprK QI} (σ : QI →+* L) (S : ExpLog L) (X : L)
    (p : TrigProblem) (hp : toTrig e = some p) (r₂ : Routed2 p.et) :
    (TrigRouted.routed p hp r₂).Holds C σ S X ↔
      ((r₂.verdict = some true →
        trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q))) r₂) ∧
       (r₂.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))) :=
  Iff.rfl

/-- **The dispatch** (re-check N-2; the reviewer's `d/Route.lean`): the base G0 `integral` case of
`trueReads` is `g0Reads`, not ADR 0014's whole-field `Routed.Holds`. A change to `trueReads`'
match that loses this case fails here. -/
theorem trueReads_base_g0 {et : Expr} (S' : ExpLog L) (t' : L) (p : XYProblem) (h₁ h₂)
    (s : G0Stored) (c hc hs a b) :
    trueReads C S' t' (.base (.g0 p h₁ h₂ s (.answer c hc hs (.integral a b))) : Routed2 et) =
      g0Reads C (p.toG0 s) (.answer c hc hs (.integral a b)) (et.eval S' t') := rfl

end Risch.Trig.ReviewCtrl
#print axioms Risch.Trig.ReviewCtrl.trueReads_base_g0
#print axioms Risch.Trig.ReviewCtrl.eC_identity
#print axioms Risch.Trig.ReviewCtrl.holdsV2_iff_of_verdict
#print axioms Risch.Trig.ReviewCtrl.liouvilleIdV2_of_deriv
#print axioms Risch.Trig.ReviewCtrl.holds_routed_true
