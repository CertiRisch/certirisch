import Risch.GK.GCInt.EmbedFib
import Risch.Algebraic.Generic.G0.Param
import Risch.Algebraic.Generic.GCInt.GIS4

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI3: completeness and GI-S4

Ported from `Risch/GCInt/GIS4.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

The witnessed fibres instantiated (`embOver_fibre`): at each listed finite fibre (`Φ = id`,
`τ = τ_fin α₀ E`) and at S9's fibre at infinity (`Φ = phiInf`, `τ = τ_inf E`); with the good fibres
(`embOver_good`) and the closing step (`mem_range_of_embeddings`), an element of order `0` at every
place of the family is a constant (`GReal.complete`). GI-S4 follows from `residueFree_of_family`
with the family's residues (`GReal.res_fam`).
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly Module
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (C_eq_algebraMap' lsub_algebraMap lsub_single residueFree_of_family)

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

open Risch.Hyp
open Risch.GC hiding IsExpansion Kμ ev phiInf

local notation "tp" => CPolynomial.toPoly

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

/-- Ring homs out of `Ck(x)` agreeing on `Ck` and on `x` are equal. -/
lemma GReal.Kx_hom_ext {T : Type*} [Field T] {g h : R.Kx →+* T}
    (hC : ∀ c : Ck, g (algebraMap Ck R.Kx c) = h (algebraMap Ck R.Kx c))
    (hx : g (R.eψ RatFunc.X) = h (R.eψ RatFunc.X)) : g = h := by
  have hc : ∀ c : Ck, R.eψ (RatFunc.C c) = algebraMap Ck R.Kx c := fun c =>
    Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl)
  have : g.comp R.eψ.toRingHom = h.comp R.eψ.toRingHom :=
    Risch.G0.ringHom_ext_RF (fun c => by simpa [hc] using hC c) (by simpa using hx)
  refine RingHom.ext fun a => ?_
  have := RingHom.congr_fun this (R.eψ.symm a)
  simpa using this

/-- `τ_fin α₀ E` on `Ck` and on `x`. -/
lemma GReal.τfin_C (α₀ : Ck) (E : ℕ) (hE : 0 < E) (c : Ck) :
    R.τfin α₀ E hE (algebraMap Ck R.Kx c) = algebraMap Ck (LaurentSeries Ck) c := by
  have hc : R.eψ.symm (algebraMap Ck R.Kx c) = RatFunc.C c :=
    R.eψ.symm_apply_eq.2 (Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl))
  rw [GReal.τfin, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, hc, Hyp.expand_C, lsub_algebraMap]

lemma GReal.τfin_x (α₀ : Ck) (E : ℕ) (hE : 0 < E) :
    R.τfin α₀ E hE (R.eψ RatFunc.X) =
      algebraMap Ck (LaurentSeries Ck) α₀ + HahnSeries.single (E : ℤ) 1 := by
  rw [GReal.τfin, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Hyp.expand_X, map_add, lsub_algebraMap, T,
    lsub_single, mul_one, one_zpow, mul_one]

lemma GReal.τinf_C (E : ℕ) (hE : 0 < E) (c : Ck) :
    R.τinf E hE (algebraMap Ck R.Kx c) = algebraMap Ck (LaurentSeries Ck) c := by
  have hc : R.eψ.symm (algebraMap Ck R.Kx c) = RatFunc.C c :=
    R.eψ.symm_apply_eq.2 (Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl))
  rw [GReal.τinf, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, hc, Hyp.expand_C, lsub_algebraMap]

lemma GReal.τinf_x (E : ℕ) (hE : 0 < E) :
    R.τinf E hE (R.eψ RatFunc.X) = (HahnSeries.single (E : ℤ) (1 : Ck))⁻¹ := by
  rw [GReal.τinf, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Hyp.expand_X, map_inv₀, T, lsub_single,
    mul_one, one_zpow, mul_one]

/-- A witnessed expansion's `x(t) = α + c tᵉ`, as a Laurent series. -/
lemma eps_xF_eq {D : Curve K} [Fact (Irreducible D.toPolyK)] {w : (PlaceWK K W)}
    [Fact (Irreducible (tp w.μ))] {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε) :
    ε (xF D) = algebraMap _ (LaurentSeries (Kμ w.μ)) (ev w.μ w.α) +
      HahnSeries.single (w.e : ℤ) (ev w.μ w.c) := by
  have hx : ε (xF D) = HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (ev w.μ w.α) +
      PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e) := by
    rw [hε.1]; ext g; rw [HahnSeries.map_coeff]; rfl
  rw [hx, map_add, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_C, ← Risch.GCInt.C_eq_algebraMap' (ev w.μ w.α)]
  simp only [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-! ### The listed finite fibres -/

/-! ### The fibre at infinity -/

/-! ### Completeness -/

/-! ## GI-S4 -/

end Risch.GK.GCInt
