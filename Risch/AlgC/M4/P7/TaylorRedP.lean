import Risch.AlgC.M4.P7.EqDAP
import Risch.G5.K.RiemTaylor
import Risch.G5.K.RiemRank
import Risch.G5.K.DiscRoots
import Risch.AlgC.M4.Hensel
import Risch.AlgC.M4.BranchA
import Risch.AlgC.M4.P2.Taylor

/-!
# ADR 0062 P7 (A1's bridge): the reduced Taylor matrix on P is the reduced branch's

`taylorEntry_red`: at a degree-one prime `R` (`R.Realizes σ₀`), for `F` integral, `A` integral and `F_y(A)` an
`R`-unit (H10), the reduction of each Taylor entry over `K` is the corresponding coefficient of `ω_h/ds` along the
branch of `C̄` at `Ā` (`fHP` over `𝓀[𝕂]`). The branch is lifted to `ℤ_p⟦s⟧` by Hensel (`F_y(A)` a unit), so its
image in `ℚ_p⟦s⟧` is the branch over `ℚ_p` (uniqueness) and its reduction is the branch over `𝓀` (uniqueness).
`hrank_of_leftInv` then turns H9 (`leftInvPK`) into P7-S2's full-rank hypothesis (`ker_red_of_leftInvPσ`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K Risch.AlgC.M3 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.G5.K Valued

namespace Risch.AlgC.M4.P7

section Lift

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]

local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

/-- The lift of a bivariate with `σ₀`-integral coefficients to `ℤ_p[x][y]`. -/
noncomputable def zLiftB (σ₀ : K →+* ℚ_[p]) (F : K[X][X]) (h : ∀ i, QIntσ σ₀ (F.coeff i)) : ℤ_[p][X][X] :=
  ∑ i ∈ F.support, monomial i (zLiftσ σ₀ (F.coeff i) (h i))

theorem coeff_zLiftB (σ₀ : K →+* ℚ_[p]) (F : K[X][X]) (h : ∀ i, QIntσ σ₀ (F.coeff i)) (i : ℕ) :
    (zLiftB σ₀ F h).coeff i = zLiftσ σ₀ (F.coeff i) (h i) := by
  classical
  rw [zLiftB, finsetSum_coeff, Finset.sum_eq_single i (fun j _ hj => by rw [coeff_monomial, if_neg hj])]
  · rw [coeff_monomial, if_pos rfl]
  · intro hi
    rw [coeff_monomial, if_pos rfl]
    have h0 : F.coeff i = 0 := Polynomial.notMem_support_iff.1 hi
    refine (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])) ?_
    rw [zLiftσ, Risch.G5.map_liftZP, Polynomial.map_zero]
    simp [h0]

theorem zLiftB_map_ι (σ₀ : K →+* ℚ_[p]) (F : K[X][X]) (h : ∀ i, QIntσ σ₀ (F.coeff i)) :
    (zLiftB σ₀ F h).map (mapRingHom ι) = F.map (mapRingHom σ₀) := by
  ext1 i
  rw [coeff_map, coeff_map, coeff_zLiftB, coe_mapRingHom, coe_mapRingHom, zLiftσ, Risch.G5.map_liftZP]

theorem zLiftB_map_red (σ₀ : K →+* ℚ_[p]) (F : K[X][X]) (h : ∀ i, QIntσ σ₀ (F.coeff i)) :
    (zLiftB σ₀ F h).map (mapRingHom rhoZK) = redBivσ σ₀ F := by
  classical
  ext1 i
  rw [coeff_map, coeff_zLiftB, coe_mapRingHom, redBivσ, finsetSum_coeff]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [coeff_monomial, if_neg hj])]
  · rw [coeff_monomial, if_pos rfl, redPoly_zLiftσ σ₀ _ (h i), Polynomial.map_map]; rfl
  · intro hi
    rw [coeff_monomial, if_pos rfl]
    have h0 : F.coeff i = 0 := Polynomial.notMem_support_iff.1 hi
    rw [redPoly_zLiftσ σ₀ _ (h i)]
    have : zLiftσ σ₀ (F.coeff i) (h i) = 0 := by
      refine (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])) ?_
      rw [zLiftσ, Risch.G5.map_liftZP, Polynomial.map_zero]; simp [h0]
    rw [this, Polynomial.map_zero, Polynomial.map_zero]

end Lift

section Shift

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Mapping coefficients commutes with evaluating along `(a + s, Z)`. -/
theorem map_shift_eval (f : A →+* B) (a : A) (P : A[X][X]) (Z : PowerSeries A) :
    PowerSeries.map f ((P.map (eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X))).eval Z) =
      ((P.map (mapRingHom f)).map (eval₂RingHom PowerSeries.C (PowerSeries.C (f a) + PowerSeries.X))).eval
        (PowerSeries.map f Z) := by
  have h : ((PowerSeries.map f).comp ((evalRingHom Z).comp
      (mapRingHom (eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X))))) =
      (evalRingHom (PowerSeries.map f Z)).comp ((mapRingHom (eval₂RingHom PowerSeries.C
        (PowerSeries.C (f a) + PowerSeries.X))).comp (mapRingHom (mapRingHom f))) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp
    · simp
    · simp
  exact RingHom.congr_fun h P

end Shift

section Bridge

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem taylorEntry_eq_fHP (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0) (i j k : ℕ) :
    taylorEntry C xA yA i j k = PowerSeries.coeff k (fHP C.toPoly xA yA (i, j)) := by
  obtain ⟨hB, hB0⟩ := branchA_spec C xA yA hA hfy
  have hb : brY C.toPoly xA yA = branchA C xA yA :=
    brY_unique C.toPoly xA yA hfy _ (by rw [Polynomial.IsRoot, shiftX_eval]; exact hB) hB0
  rw [taylorEntry, fHP, hb, shiftX_eval, shiftX_eval]
  rfl

variable (R : DegOnePrime K) [hp : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p
local notation "ι" => algebraMap ℤ_[R.p] ℚ_[R.p]

include hR

/-- **The reduced Taylor entry** (A1's bridge). -/
theorem taylorEntry_red (C : Curve K) (hint : BivIntK R C.toPoly) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hx : pIntK R xA = true) (hy : pIntK R yA = true)
    (hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA) = true) (i j k : ℕ) :
    Risch.JacK.rd (embσ σ₀ (taylorEntry C xA yA i j k)) =
      PowerSeries.coeff k (fHP (redBivσ σ₀ C.toPoly) (Risch.JacK.rd (embσ σ₀ xA))
        (Risch.JacK.rd (embσ σ₀ yA)) (i, j)) := by
  classical
  set F := C.toPoly with hFdef
  have hq : ∀ i, QIntσ σ₀ (F.coeff i) := fun i => qInt_of_pIntσ R hR _ (fun j => hint i j)
  have hFy1 : ‖σ₀ (evalAt (derivative F) xA yA)‖ = 1 := by
    have := norm_eq_one_of_pUnitσ R hR _ hchart; rwa [norm_embσ] at this
  have hfy : evalAt (derivative F) xA yA ≠ 0 := fun h0 => by
    rw [h0, map_zero, norm_zero] at hFy1; exact zero_ne_one hFy1
  have hx1 : ‖σ₀ xA‖ ≤ 1 := (hR.isInt_iff _).1 hx
  have hy1 : ‖σ₀ yA‖ ≤ 1 := (hR.isInt_iff _).1 hy
  set xZ : ℤ_[R.p] := Risch.G5.toZp _ hx1 with hxZ
  set yZ : ℤ_[R.p] := Risch.G5.toZp _ hy1 with hyZ
  have hιx : ι xZ = σ₀ xA := rfl
  have hιy : ι yZ = σ₀ yA := rfl
  set FZ := zLiftB σ₀ F hq with hFZ
  set Fσ := F.map (mapRingHom σ₀) with hFσ
  set φZ : ℤ_[R.p][X] →+* PowerSeries ℤ_[R.p] :=
    eval₂RingHom PowerSeries.C (PowerSeries.C xZ + PowerSeries.X) with hφZ
  -- evaluation along `(x_A + s, Z)` over `ℤ_p`, and its images over `ℚ_p` and `𝓀`
  have hι : ∀ (P : ℤ_[R.p][X][X]) (Z : PowerSeries ℤ_[R.p]), PowerSeries.map ι ((P.map φZ).eval Z) =
      (shiftX (P.map (mapRingHom ι)) (σ₀ xA)).eval (PowerSeries.map ι Z) := fun P Z => by
    rw [map_shift_eval, shiftX, hιx]
  have hρ : ∀ (P : ℤ_[R.p][X][X]) (Z : PowerSeries ℤ_[R.p]), PowerSeries.map rhoZK ((P.map φZ).eval Z) =
      (shiftX (P.map (mapRingHom rhoZK)) (rhoZK xZ)).eval (PowerSeries.map rhoZK Z) := fun P Z => by
    rw [map_shift_eval, shiftX]
  have hFZι : FZ.map (mapRingHom ι) = Fσ := zLiftB_map_ι σ₀ F hq
  have hFZρ : FZ.map (mapRingHom rhoZK) = redBivσ σ₀ F := zLiftB_map_red σ₀ F hq
  have hξ : rhoZK xZ = Risch.JacK.rd (embσ σ₀ xA) := (rd_algebraMap_of_coeσ σ₀ _ _ rfl).symm
  have hη : rhoZK yZ = Risch.JacK.rd (embσ σ₀ yA) := (rd_algebraMap_of_coeσ σ₀ _ _ rfl).symm
  have hAσ : evalAt Fσ (σ₀ xA) (σ₀ yA) = 0 := by rw [hFσ, evalAt_mapP, hA, map_zero]
  have hfyσ : evalAt (derivative Fσ) (σ₀ xA) (σ₀ yA) ≠ 0 := by
    rw [hFσ, derivative_mapP, evalAt_mapP]; exact (map_ne_zero σ₀).2 hfy
  -- Hensel over `ℤ_p⟦s⟧`
  set G := FZ.map φZ with hG
  have hcc : ∀ (P : ℤ_[R.p][X][X]), ι (PowerSeries.constantCoeff ((P.map φZ).eval (PowerSeries.C yZ))) =
      evalAt (P.map (mapRingHom ι)) (σ₀ xA) (σ₀ yA) := fun P => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, hι,
      PowerSeries.map_C, hιy, PowerSeries.coeff_zero_eq_constantCoeff_apply, shiftX_eval,
      Risch.AlgC.M4.constantCoeff_evalSerL]
    simp
  have h₁ : G.eval (PowerSeries.C yZ) ∈ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[R.p])} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    apply FaithfulSMul.algebraMap_injective ℤ_[R.p] ℚ_[R.p]
    rw [hcc, hFZι, hAσ, map_zero]
  have hdG : derivative G = (derivative FZ).map φZ := by rw [hG, derivative_map]
  have hdFZι : (derivative FZ).map (mapRingHom ι) = derivative Fσ := by rw [← derivative_map, hFZι]
  have h₂ : IsUnit ((derivative G).eval (PowerSeries.C yZ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PadicInt.isUnit_iff, hdG]
    have := hcc (derivative FZ)
    rw [hdFZι, hFσ, derivative_mapP, evalAt_mapP] at this
    rw [show ‖PowerSeries.constantCoeff (((derivative FZ).map φZ).eval (PowerSeries.C yZ))‖ =
      ‖ι (PowerSeries.constantCoeff (((derivative FZ).map φZ).eval (PowerSeries.C yZ)))‖ from rfl, this]
    exact hFy1
  obtain ⟨Z, hZ, hZ0⟩ := exists_root_of_isAdicComplete _ G _ h₁ h₂
  have hZc : PowerSeries.constantCoeff Z = yZ := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hZ0
    exact hZ0
  -- over `ℚ_p`: the branch
  have hZι : PowerSeries.map ι Z = brY Fσ (σ₀ xA) (σ₀ yA) := by
    refine (brY_unique Fσ _ _ hfyσ _ ?_ ?_).symm
    · rw [Polynomial.IsRoot, ← hFZι, ← hι, hZ.eq_zero, map_zero]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hZc, hιy]
  -- the numerator and the unit over `ℤ_p`
  have hmonZ : ∀ {T : Type} [Field T] (f : ℤ_[R.p] →+* T),
      (monomial j (monomial i 1) : ℤ_[R.p][X][X]).map (mapRingHom f) = hmon (i, j) := fun f => by simp [hmon]
  have hmonK : ∀ {T : Type} [Field T] (f : K →+* T),
      (hmon (i, j) : K[X][X]).map (mapRingHom f) = hmon (i, j) := fun f => by simp [hmon]
  set N : PowerSeries ℤ_[R.p] := ((monomial j (monomial i 1) : ℤ_[R.p][X][X]).map φZ).eval Z with hN
  set U : PowerSeries ℤ_[R.p] := ((derivative FZ).map φZ).eval Z with hU
  have hUι : PowerSeries.map ι U = (shiftX (derivative Fσ) (σ₀ xA)).eval (brY Fσ (σ₀ xA) (σ₀ yA)) := by
    rw [hU, hι, hdFZι, hZι]
  have hNι : PowerSeries.map ι N = (shiftX (hmon (i, j)) (σ₀ xA)).eval (brY Fσ (σ₀ xA) (σ₀ yA)) := by
    rw [hN, hι, hmonZ, hZι]
  have hccUι : PowerSeries.constantCoeff (PowerSeries.map ι U) = σ₀ (evalAt (derivative F) xA yA) := by
    rw [hUι, shiftX_eval, Risch.AlgC.M4.constantCoeff_evalSerL, (brY_spec Fσ _ _ hAσ hfyσ).2, hFσ,
      derivative_mapP, ← evalAt_mapP]
    simp
  have hUu : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PadicInt.isUnit_iff]
    have h1 : PowerSeries.constantCoeff (PowerSeries.map ι U) = ι (PowerSeries.constantCoeff U) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have : ι (PowerSeries.constantCoeff U) = σ₀ (evalAt (derivative F) xA yA) := by rw [← h1, hccUι]
    rw [show ‖PowerSeries.constantCoeff U‖ = ‖ι (PowerSeries.constantCoeff U)‖ from rfl, this]
    exact hFy1
  obtain ⟨u, hu⟩ := hUu
  set fZ := N * ((u⁻¹ : (PowerSeries ℤ_[R.p])ˣ) : PowerSeries ℤ_[R.p]) with hfZ
  have huu : U * ((u⁻¹ : (PowerSeries ℤ_[R.p])ˣ) : PowerSeries ℤ_[R.p]) = 1 := by rw [← hu]; exact u.mul_inv
  -- `fZ` over `ℚ_p` is `ω_h/ds` of `F^σ`
  have hfι : PowerSeries.map ι fZ = fHP Fσ (σ₀ xA) (σ₀ yA) (i, j) := by
    rw [hfZ, map_mul, hNι, fHP]
    congr 1
    have hc0 : PowerSeries.constantCoeff (PowerSeries.map ι U) ≠ 0 := by
      rw [hccUι]; exact (map_ne_zero σ₀).2 hfy
    rw [← hUι]
    exact (PowerSeries.eq_inv_iff_mul_eq_one hc0).2 (by rw [mul_comm, ← map_mul, huu, map_one])
  -- `F`'s own `ω_h/ds` mapped by `σ₀`
  have hfσ : PowerSeries.map σ₀ (fHP F xA yA (i, j)) = fHP Fσ (σ₀ xA) (σ₀ yA) (i, j) := by
    rw [fHP, fHP, map_mul, ← shiftX_mapP, hmonK, brY_mapP σ₀ F xA yA hA hfy]
    congr 1
    have hc0 : PowerSeries.constantCoeff ((shiftX (derivative F) xA).eval (brY F xA yA)) ≠ 0 := by
      rw [shiftX_eval, Risch.AlgC.M4.constantCoeff_evalSerL, (brY_spec F xA yA hA hfy).2]; simpa using hfy
    have hc0' : PowerSeries.constantCoeff
        ((shiftX (derivative Fσ) (σ₀ xA)).eval (brY Fσ (σ₀ xA) (σ₀ yA))) ≠ 0 := by
      rw [← hUι, hccUι]; exact (map_ne_zero σ₀).2 hfy
    rw [brY_mapP σ₀ F xA yA hA hfy] at hc0'
    refine (PowerSeries.eq_inv_iff_mul_eq_one hc0').2 ?_
    rw [hFσ, derivative_mapP, shiftX_mapP, ← map_mul, PowerSeries.inv_mul_cancel _ hc0, map_one]
  have hσι : ι (PowerSeries.coeff k fZ) = σ₀ (taylorEntry C xA yA i j k) := by
    rw [taylorEntry_eq_fHP C xA yA hA hfy, ← PowerSeries.coeff_map, hfι, ← hfσ, PowerSeries.coeff_map]
  rw [rd_algebraMap_of_coeσ σ₀ _ _ hσι, ← PowerSeries.coeff_map]
  congr 1
  -- over `𝓀`: the reduced branch
  set Fb := redBivσ σ₀ F with hFb
  have hdFb : derivative Fb = (derivative FZ).map (mapRingHom rhoZK) := by rw [← hFZρ, derivative_map]
  have hUρ : PowerSeries.map rhoZK U = (shiftX (derivative Fb) (rhoZK xZ)).eval (PowerSeries.map rhoZK Z) := by
    rw [hU, hρ, hdFb]
  have hccρ : PowerSeries.constantCoeff (PowerSeries.map rhoZK U) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have : IsUnit (rhoZK (PowerSeries.constantCoeff U)) :=
      (PowerSeries.isUnit_iff_constantCoeff.1 (hu ▸ u.isUnit)).map rhoZK
    exact this.ne_zero
  have hZρ : PowerSeries.map rhoZK Z = brY Fb (rhoZK xZ) (rhoZK yZ) := by
    refine (brY_unique Fb _ _ ?_ _ ?_ ?_).symm
    · rw [hUρ, shiftX_eval, Risch.AlgC.M4.constantCoeff_evalSerL] at hccρ
      have hc : PowerSeries.constantCoeff (PowerSeries.map rhoZK Z) = rhoZK yZ := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hZc]
      simpa [hc] using hccρ
    · rw [Polynomial.IsRoot, ← hFZρ, ← hρ, hZ.eq_zero, map_zero]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hZc]
  rw [← hξ, ← hη, hfZ, map_mul, fHP]
  congr 1
  · rw [hN, hρ, hmonZ, hZρ]
  · rw [← hZρ, ← hUρ]
    exact (PowerSeries.eq_inv_iff_mul_eq_one hccρ).2 (by rw [mul_comm, ← map_mul, huu, map_one])

/-- **H9 gives P7-S2's full rank** on the reduced curve at the reduced point. -/
theorem hrank_of_leftInv (C : Curve K) (hint : BivIntK R C.toPoly) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hx : pIntK R xA = true) (hy : pIntK R yA = true)
    (hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA) = true) (d : ℕ) (L : List (List K))
    (hL : leftInvPK R L (taylorP C xA yA d) d = true) :
    ∀ v : Fin d → 𝓀[𝕂], (∀ ij ∈ holoIdxP C.n, ∑ l : Fin d, PowerSeries.coeff (l : ℕ)
      (fHP (redBivσ σ₀ C.toPoly) (Risch.JacK.rd (embσ σ₀ xA)) (Risch.JacK.rd (embσ σ₀ yA)) ij) * v l = 0) →
      v = 0 := by
  intro v hv
  refine ker_red_of_leftInvPσ R hR L _ d hL v fun j => ?_
  have hj : (j : ℕ) < (holoIdxP C.n).length := by have := j.2; simpa [taylorP] using this
  have hrow : (taylorP C xA yA d)[(j : ℕ)] = (List.range d).map fun k =>
      taylorEntry C xA yA ((holoIdxP C.n)[(j : ℕ)]).1 ((holoIdxP C.n)[(j : ℕ)]).2 k := by
    simp only [taylorP, List.getElem_map]
  rw [← hv _ (List.getElem_mem hj)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.getElem_fin, hrow, Risch.AlgC.M4.P2.sgetK_range d _ l l.2, taylorEntry_red R hR C hint xA yA hA hx hy hchart]

end Bridge

end Risch.AlgC.M4.P7
