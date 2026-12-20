import Risch.GC.C6c4.Defs
import Risch.AlgC.M2.RB.ResDivKSep
import Risch.GC.C6.RedAccept
import Risch.GC.C6.RedChain

/-!
# ADR 0065 C6c-4b L2: the value lemma over `K` (the converse of `resgen_value`)

Signed statement draft v1 (2026-12-18, sha256 `2e7882e2664a5e94…`; ADR 0065 §28.25), texts verbatim.
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Gate

open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord

local notation "tp" => CPolynomial.toPoly

/-! ## L2 the value lemma over `K` (SIZING item 11: the converse of `resgen_value`) -/

section Value

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

namespace ValueB

/-- `sord` is at least `o` when every coefficient below `o ≤ T` vanishes mod `μ`. -/
theorem le_sord {μ : Poly K} {T o : ℕ} {s : List (Poly K)} (hoT : o ≤ T)
    (h : ∀ j < o, nred μ (lget s j) = 0) : o ≤ sord μ T s := by
  by_contra hlt
  rw [Nat.not_le] at hlt
  exact (Risch.GC.K.sord_spec μ T s).2 (by omega) (h _ hlt)

/-- If `a·b = c` and `b`'s coefficients below `o` vanish, so do `c`'s. -/
theorem coeff_mul_zero_below {Kc : Type} [Field Kc] {a b c : PowerSeries Kc} (h : a * b = c) {o : ℕ}
    (hb : ∀ j < o, PowerSeries.coeff j b = 0) : ∀ j < o, PowerSeries.coeff j c = 0 := by
  intro j hj
  rw [← h, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [hb ij.2 (by omega), mul_zero]

end ValueB

/-- **L2-1 `resgen_value_conv`. The converse of `Risch.GC.K.resgen_value`, for any value.** If the element with
coordinates `u` has value `ev μ g` at the place (constant coefficient of `σ(z_u)`), and the denominator's order `o`
is inside the witnessed precision `N`, then the checker's series show it: the numerator vanishes below `o`, and
its coefficient at `o` is `g·d_o` mod `μ`. (`resgen_value` is the other direction at `g = X`.) Proof: the
numerator approximates `σ(z_u)·ρ(D)` to `N` (`elem_approx`), the denominator approximates `ρ(D)` to `T`, and the
coefficients of a product at `j ≤ o` are `Σ σᵢ D_{j-i} = [j = o]·σ₀·D_o`, since `D_k = 0` for `k < o`. -/
theorem resgen_value_conv {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B : OrderBasis K} {mc : MaxCert K} {w : PlaceWK K W} [Fact (Irreducible (tp w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hμm : (tp w.μ).Monic) {T : ℕ} (hT : w.ys.length ≤ T)
    (u : List (Poly K)) (g : Poly K) (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (hval : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u)) = Risch.GC.K.ev w.μ g) :
    sord w.μ T (w.elemSeries C B T u).2 ≤ sord w.μ T (w.elemSeries C B T u).1 ∧
      nred w.μ (lget (w.elemSeries C B T u).1 (sord w.μ T (w.elemSeries C B T u).2) -
        g * lget (w.elemSeries C B T u).2 (sord w.μ T (w.elemSeries C B T u).2)) = 0 := by
  obtain ⟨hn, hd⟩ := Risch.GC.K.elem_approx (B := B) hε hμm T hT u
  have hid := Risch.GC.K.sigma_zOC_mul hε hmax u
  set o := sord w.μ T (w.elemSeries C B T u).2 with ho
  obtain ⟨hd0, hdo⟩ := Risch.GC.K.sord_approx (T := T) hμm hd
  have hdb : ∀ j < o, PowerSeries.coeff j (Risch.GC.K.rhoW w (tp (denExcept B C.n C.n))) = 0 :=
    fun j hj => hd0 j hj (by omega)
  have hn0 := ValueB.coeff_mul_zero_below hid hdb
  refine ⟨ValueB.le_sord (by omega) fun j hj => ?_, ?_⟩
  · rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, hn j (by omega), hn0 j hj]
  · rw [← Risch.GC.K.ev_nred_eq_zero hμm, Risch.GC.K.ev_nred hμm, map_sub, map_mul, hn o h1, hd o (by omega),
      ← Risch.GC.K.constantCoeff_mul_coeff hid hdb, hval, sub_self]

/-- **L2-2 `polyAt_value_series`. The value lemma at a checked place, in the checker's terms** (what item 11
reduces): for every `g ∈ K[z]`, the element `g(resgen)` (coordinates `polyAtCoords n mc g resgen`) has numerator
order `≥ o` and coefficient `≡ g·d_o mod μ` at `o`. From L2-1 with `exists_expansion`, `zOC_polyAtCoords` and
`resgen_value` (value `θ`, so `g(θ) = ev μ g`); `o < N` is the residue-generator conjunct, since `o` does not depend
on the coordinates (`elemSeries_snd`). -/
theorem polyAt_value_series [CharZero K] (S : IrrCertSystem K W) {C : Curve K} [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {x : PlaceWK K W} (hx : checkPlaceK S C B π x = true)
    (g : Poly K) :
    sord x.μ (max (x.M + 1) (x.ys.length + 1))
        (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2 ≤
      sord x.μ (max (x.M + 1) (x.ys.length + 1))
        (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).1 ∧
    nred x.μ
      (lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).1
          (sord x.μ (max (x.M + 1) (x.ys.length + 1))
            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2) -
        g * lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))
            (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2
          (sord x.μ (max (x.M + 1) (x.ys.length + 1))
            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))
              (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2)) = 0 := by
  have pc := Risch.GC.K.placeCheck_of hx
  have : Fact (Irreducible (tp x.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨ε, hε⟩ := Risch.GC.K.exists_expansion S C B π x hx
  have hT : x.ys.length ≤ max (x.M + 1) (x.ys.length + 1) := by omega
  have hr := Risch.GC.K.resgen_value hε hmax hμm hT x.resgen pc.resgen.1.1 pc.resgen.2
  refine resgen_value_conv hε hmax hμm hT _ g ?_ ?_
  · exact pc.resgen.1.1
  · rw [Risch.AlgC.M2.zOC_polyAtCoords hmax, Polynomial.hom_eval₂, Polynomial.hom_eval₂ _ _ PowerSeries.constantCoeff]
    rw [show (PowerSeries.constantCoeff : PowerSeries (Risch.GC.K.Kμ x.μ) →+* _).comp
        ((Risch.GC.K.sigmaW hε).comp (algebraMap K (Risch.GC.K.OC C))) = algebraMap K (Risch.GC.K.Kμ x.μ) from ?_]
    · erw [hr]
      rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
      rfl
    · refine RingHom.ext fun c => ?_
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Risch.GC.K.OC C), Risch.GC.K.sigma_algebraMap]
      simp only [Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← Polynomial.C_eq_algebraMap, Polynomial.aeval_C, PowerSeries.algebraMap_apply,
        PowerSeries.constantCoeff_C]

end Value

end Risch.GC.C6c.Gate
