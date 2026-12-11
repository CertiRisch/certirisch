import Risch.JacK.ResAlgClosed

/-!
# ADR 0062 P6-S5 (assembly): the residue field of `ℚ̄_p` is algebraic over `𝔽_p`

`ordFuelP_bound` (through `riemann_P`) works over a field algebraic over `ZMod p`, here `𝓀[𝕂]`. Every residue class
is `rd x` for an integral `x ∈ 𝕂 = ℚ̄_p`. The norm on `𝕂` is the spectral norm, `‖x‖ = spectralValue (minpoly x)`, so
`‖x‖ ≤ 1` makes `x`'s minimal polynomial over `ℚ_p` integral (`spectralValue_le_one_iff`), and `rd x` is a root of
its reduction, a monic polynomial over `ZMod p` (`resK_zpToO`).
-/

open Polynomial Valued

namespace Risch.AlgC.M4.P6

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **`𝓀[ℚ̄_p]` is algebraic over `ZMod p`** (through `zmodK`). -/
theorem isAlgebraic_residue :
    @Algebra.IsAlgebraic (ZMod p) 𝓀[𝕂] _ _ (Risch.JacK.zmodK (p := p)).toAlgebra := by
  letI : Algebra (ZMod p) 𝓀[𝕂] := (Risch.JacK.zmodK (p := p)).toAlgebra
  refine ⟨fun t => ?_⟩
  obtain ⟨y, rfl⟩ := Risch.JacK.resK_surjective (p := p) t
  set x : 𝕂 := (y : 𝕂)
  have hx1 : ‖x‖ ≤ 1 := (Risch.JacK.mem_integer_iff' x).1 y.2
  have hxa : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x).isIntegral
  set m := minpoly ℚ_[p] x
  have hmm : m.Monic := minpoly.monic hxa
  have hco : ∀ n, ‖m.coeff n‖ ≤ 1 := by
    rw [← spectralValue_le_one_iff hmm]
    have : spectralNorm ℚ_[p] 𝕂 x = ‖x‖ := PadicAlgCl.spectralNorm_eq p x
    rw [spectralNorm] at this
    rw [this]; exact hx1
  -- `m` over `ℤ_p`
  have hlift : m ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts m).2 fun n => ⟨(⟨m.coeff n, hco n⟩ : ℤ_[p]), rfl⟩
  obtain ⟨mZ, hmap, -, hmZm⟩ := lifts_and_natDegree_eq_and_monic hlift hmm
  have hmZ : ∀ i, ((mZ.coeff i : ℤ_[p]) : ℚ_[p]) = m.coeff i := fun i => by
    rw [← hmap, coeff_map]; rfl
  set r : (ZMod p)[X] := mZ.map PadicInt.toZMod
  have hr : r ≠ 0 := (hmZm.map _).ne_zero
  refine ⟨r, hr, ?_⟩
  -- `r(rd x) = rd(m(x)) = 0`
  set P : 𝒪[𝕂][X] := mZ.map (Risch.JacK.zpToO (p := p))
  have hP0 : P.eval y = 0 := by
    apply Subtype.ext
    have h1 : ((P.eval y : 𝒪[𝕂]) : 𝕂) = (m.map (algebraMap ℚ_[p] 𝕂)).eval x := by
      rw [show ((P.eval y : 𝒪[𝕂]) : 𝕂) = (P.map (algebraMap 𝒪[𝕂] 𝕂)).eval x from
        (Polynomial.hom_eval₂ P (RingHom.id _) (algebraMap 𝒪[𝕂] 𝕂) y).trans (by rw [eval_map]; rfl)]
      congr 1
      ext i
      rw [coeff_map, coeff_map, coeff_map, ← hmZ]
      rfl
    rw [h1, eval_map, ← aeval_def, minpoly.aeval]
    rfl
  have h2 := congrArg (Risch.JacK.resK (p := p)) hP0
  rw [map_zero, ← Polynomial.eval_map_apply (f := Risch.JacK.resK)] at h2
  rw [aeval_def, eval₂_eq_eval_map]
  convert h2 using 2
  ext i
  rw [coeff_map, coeff_map, coeff_map, coeff_map, Risch.JacK.resK_zpToO]
  rfl

end Risch.AlgC.M4.P6
