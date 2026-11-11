import Risch.Tor.Trager
import Risch.Tor.Embed

/-!
# ADR 0020, U7–U11: the run `rischTor`

* `checkTor_not_elementary`: a checked certificate excludes an elementary integral of the source
  (any constants), in every realization. An elementary integral gives `w` (U5); U6 makes
  `m·Σ 2nᵢ·ψ(σαᵢ, σβᵢ) = O` over `C`; this is `Point.map σ (m·S)` (U2's corollaries), and
  `Point.map σ` is injective, so `m·S = O`, against U4.
* U7–U11 as ADR 0015's M4–M8.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Tor.AJ Polynomial WeierstrassCurve
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

open Classical in
/-- `ℚ(√d) → C`, `√d` to a square root of `d` in `C`. -/
noncomputable def sigmaQF (d : ℚ) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    QF d →ₐ[ℚ] C :=
  QuadraticAlgebra.lift ⟨Classical.choose (IsAlgClosed.exists_pow_nat_eq (d : C) two_pos), by
    have := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (d : C) two_pos)
    simp only [Rat.smul_def, mul_one, Rat.cast_zero, zero_mul, add_zero]
    rw [← sq]; exact this⟩

open Classical in
/-- **A checked certificate excludes an elementary integral** of the source, any constants. -/
theorem checkTor_not_elementary {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  intro he
  have := checkTor_fact h
  have hc := checkTor_curve h
  have h' := h
  simp only [checkTor, checkTorCurve, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨-, h3⟩, -⟩, hdv⟩, -⟩ := h'
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hnd⟩, hall⟩ := hdv
  let σA := sigmaQF c.d C
  let σ : QF c.d →+* C := σA.toRingHom
  obtain ⟨m, w, hm, hw, hpl, hrest⟩ := trager_step h R σ he
  let pts := c.places.map fun pl => (σ pl.α, σ pl.β, pl.n)
  have hσinj : Function.Injective σ := σ.injective
  have hpts : ∀ q ∈ pts, q.2.1 ^ 2 = Polynomial.eval q.1 (Pk (C := C) inp) ∧ q.2.1 ≠ 0 := by
    intro q hq
    obtain ⟨pl, hpl', rfl⟩ := List.mem_map.mp hq
    obtain ⟨⟨⟨-, hβ0⟩, hβ2⟩, -⟩ := hall pl hpl'
    refine ⟨?_, (map_ne_zero_iff σ hσinj).mpr hβ0⟩
    have e := Tr.sigma_evNum σ inp.P pl.α
    rw [← hβ2, map_pow] at e
    exact e
  have hnd' : (pts.map (·.1)).Nodup := by
    rw [show pts.map (·.1) = (c.places.map (·.α)).map σ by simp [pts, List.map_map]]
    exact hnd.map hσinj
  have hord : ∀ q ∈ pts, ordAt hc R q.1 q.2.1 w = m * q.2.2 ∧
      ordAt hc R q.1 (-q.2.1) w = -(m * q.2.2) := by
    intro q hq
    obtain ⟨pl, hpl', rfl⟩ := List.mem_map.mp hq
    dsimp only
    exact hpl pl hpl'
  have hrest' : ∀ q : Place inp C, IsUsed hc q →
      (∀ r ∈ pts, q.s ≠ algebraMap C (LaurentSeries C) r.1 + Hyp.T) →
        (q.phi hc R w).order = 0 := by
    intro q hq hne
    apply hrest q hq
    intro pl hpl'
    exact hne (σ pl.α, σ pl.β, pl.n) (List.mem_map.mpr ⟨pl, hpl', rfl⟩)
  have hAJ := abel_jacobi hc h3 R pts hpts hnd' hw hord hrest'
  -- transport to `ℚ(√d)`
  obtain ⟨-, hSe⟩ := pointS_valid h
  set M := model inp.P
  set Φ := Affine.Point.map (W' := M.toW) σA
  have hmap : ∀ pl ∈ c.places, Φ (toPoint M (psiPt M pl)) =
      mkPt (M.toW.baseChange C) ((M.c₃ : C) * σ pl.α) ((M.c₃ : C) * σ pl.β) := by
    intro pl hpl'
    have hn := psiPt_valid h pl hpl' _ _ rfl
    have e1 : σA ((M.c₃ : QF c.d) * pl.α) = (M.c₃ : C) * σ pl.α := by
      rw [map_mul]; congr 1; exact Tr.sigma_rat σ _
    have e2 : σA ((M.c₃ : QF c.d) * pl.β) = (M.c₃ : C) * σ pl.β := by
      rw [map_mul]; congr 1; exact Tr.sigma_rat σ _
    have hns := (Affine.baseChange_nonsingular (W := M.toW) (f := σA) hσinj _ _).mpr hn
    rw [e1, e2] at hns
    rw [psiPt, toPoint_some M hn, Affine.Point.map_some]
    unfold mkPt
    rw [dite_eq_left hns]
    simp only [Affine.Point.some.injEq]
    exact ⟨e1, e2⟩
  have hT : Φ (toPoint M (pointS inp c)) =
      (pts.map fun q => (2 * q.2.2) • mkPt (M.toW.baseChange C) ((M.c₃ : C) * q.1)
        ((M.c₃ : C) * q.2.1)).sum := by
    rw [hSe, map_list_sum, List.map_map]
    simp only [pts, List.map_map]
    apply congrArg
    apply List.map_congr_left
    intro pl hpl'
    simp only [Function.comp_apply, map_zsmul, hmap pl hpl']
  have hz : Φ (m • toPoint M (pointS inp c)) = Φ 0 := by
    rw [map_nsmul, hT, map_zero]; exact hAJ
  exact checkTor_infinite_order h m hm (Affine.Point.map_injective (W' := M.toW) σA hz)

end Risch.Tor
