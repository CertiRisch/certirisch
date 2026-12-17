import Risch.GC.C6.C5b.BJ2

/-!
# ADR 0065 C5b-2, amendment B, B2.4: `(1 − ε₀)ψ̂ ∈ t^{Nd}·Ô`

In `𝒜_L = O ⊗ ℚ_p⟦t⟧` (C1's table at `x_A + t`): for `g ∈ J`, `κ_L(g)(1 − ε₀)` vanishes at `t = 0` (B2.2), so `t`
divides it; `1 − ε₀` is idempotent, so `κ_L(f)(1 − ε₀)` is divisible by `t^k` for `f ∈ J^k`; with `ψ ∈ J^{Nd}` (B2.3)
and the descent from `ℚ_p⟦t⟧` to `ℤ_p⟦t⟧` (coefficientwise), every coordinate of `(1 − ε₀)ψ̂` is divisible by
`t^{Nd}`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

/-- `t^k` divides every coordinate. -/
def DvT {S : Type*} [CommRing S] {n : ℕ} {𝒯 : Table (PowerSeries S) n} (k : ℕ) (u : TabAlg 𝒯) : Prop :=
  ∀ m, (PowerSeries.X : PowerSeries S) ^ k ∣ TabAlg.coord u m

section Dv

variable {S : Type*} [CommRing S] {n : ℕ} {𝒯 : Table (PowerSeries S) n}

theorem DvT_zero (u : TabAlg 𝒯) : DvT 0 u := fun m => by rw [pow_zero]; exact one_dvd _

theorem DvT_add {k : ℕ} {u v : TabAlg 𝒯} (hu : DvT k u) (hv : DvT k v) : DvT k (u + v) :=
  fun m => by rw [TabAlg.coord_add]; exact dvd_add (hu m) (hv m)

theorem DvT_mul {a b : ℕ} {u v : TabAlg 𝒯} (hu : DvT a u) (hv : DvT b v) : DvT (a + b) (u * v) := by
  intro m
  rw [TabAlg.coord_mul, pow_add]
  exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
    Dvd.dvd.mul_right (mul_dvd_mul (hu i) (hv j)) _

theorem DvT_mul_left {k : ℕ} {u : TabAlg 𝒯} (w : TabAlg 𝒯) (hu : DvT k u) : DvT k (w * u) := by
  have := DvT_mul (DvT_zero w) hu; rwa [zero_add] at this

end Dv

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

/-- C1's table over `ℚ_p⟦t⟧` at `x_A + t`. -/
noncomputable abbrev tabL : Table (PowerSeries ℚ_[R.p]) C.n := (tab1 hA).map (evL σ xA)

/-- `κ_L : O → 𝒜_L`. -/
noncomputable def kappaL : Risch.GC.K.OC C →+* TabAlg (tabL R σ hA xA) := (TabAlg.map (evL σ xA)).comp (coordO hA)

/-- `Ô → 𝒜_L` (`ℤ_p ⊂ ℚ_p`). -/
noncomputable def iotaL : TabAlg (tabZp hA hgood σ hR xA hxA) →+* TabAlg (tabL R σ hA xA) :=
  TabAlg.mapTo (PowerSeries.map zq) _ _
    (fun i j k => by
      show PowerSeries.map zq (shiftZp σ xA (tp (m3 mc i j k))) = evL σ xA (tp (m3 mc i j k))
      exact shiftZp_map σ xA hxA _ fun l => (table_norm R hR hgood i j k l)) rfl

theorem cc_evL (c : Polynomial K) : PowerSeries.constantCoeff (evL σ xA c) = evQ R σ xA c := by
  rw [evL_apply, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
    eval_map, eval₂_hom]
  rfl

/-- Value at `t = 0`: `𝒜_L → F`. -/
noncomputable def cc0 : TabAlg (tabL R σ hA xA) →+* TabAlg (tabQ R σ hA xA) :=
  TabAlg.mapTo PowerSeries.constantCoeff _ _ (fun _ _ _ => cc_evL R σ xA _) rfl

theorem cc0_kappaL (g : Risch.GC.K.OC C) : cc0 R σ hA xA (kappaL R σ hA xA g) = kappaQ R σ hA xA g := by
  refine TabAlg.ext fun m => ?_
  exact cc_evL R σ xA (TabAlg.coord (coordO hA g) m)

theorem cc0_iotaL (u : TabAlg (tabZp hA hgood σ hR xA hxA)) :
    cc0 R σ hA xA (iotaL R σ hR hA hgood xA hxA u) = zetaF R σ hR hA hgood xA hxA u := by
  refine TabAlg.ext fun m => ?_
  show PowerSeries.constantCoeff (PowerSeries.map zq (TabAlg.coord u m)) =
    zq (PowerSeries.constantCoeff (TabAlg.coord u m))
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem DvT_one_of_cc0 (u : TabAlg (tabL R σ hA xA)) (h : cc0 R σ hA xA u = 0) : DvT 1 u := by
  intro m
  rw [pow_one, PowerSeries.X_dvd_iff]
  exact congrArg (fun v => TabAlg.coord v m) h

/-- The descent: `t^k ∣ ι_L(u)` coordinatewise gives `t^k ∣ u` in `ℤ_p⟦t⟧`. -/
theorem DvT_of_iotaL {k : ℕ} (u : TabAlg (tabZp hA hgood σ hR xA hxA)) (h : DvT k (iotaL R σ hR hA hgood xA hxA u)) :
    DvT k u := by
  intro m
  have hm : (PowerSeries.X : PowerSeries ℚ_[R.p]) ^ k ∣ PowerSeries.map zq (TabAlg.coord u m) := h m
  rw [PowerSeries.X_pow_dvd_iff] at hm
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  have := hm j hj
  rw [PowerSeries.coeff_map] at this
  exact PadicInt.ext (by simpa using this)

section Induction

variable (a : List K) (hPA : checkPtAK C.n mc xA a = true) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
  (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a) (hD : (discBK C.n mc).eval xA ≠ 0)
  (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true) (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA))
  (hidem : ε₀ * ε₀ = ε₀)
  (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)

include hR hPA ha hvA hD hT hidem hred in
/-- For `g ∈ J`: `t ∣ κ_L(g)(1 − ε₀)` (B2.2 at `t = 0`). -/
theorem DvT_J (g : Risch.GC.K.OC C) (hg : g ∈ idealJ xA vA) :
    DvT 1 (kappaL R σ hA xA g * (1 - iotaL R σ hR hA hgood xA hxA ε₀)) := by
  refine DvT_one_of_cc0 R σ hA xA _ ?_
  rw [map_mul, map_sub, map_one, cc0_kappaL, cc0_iotaL]
  exact kappaQ_mul_sub_eps R σ hA xA a hPA vA hvA hD _
    (chi_zeta_eps R σ hR hA hgood xA hxA a hPA ha ε hT ε₀ hidem hred) g (mem_idealJ.1 hg)

include hR hPA ha hvA hD hT hidem hred in
/-- For `f ∈ J^k`: `t^k ∣ κ_L(f)(1 − ε₀)`. -/
theorem DvT_Jpow : ∀ k (f : Risch.GC.K.OC C), f ∈ idealJ xA vA ^ k →
    DvT k (kappaL R σ hA xA f * (1 - iotaL R σ hR hA hgood xA hxA ε₀)) := by
  set e := iotaL R σ hR hA hgood xA hxA ε₀
  have he : (1 - e) * (1 - e) = 1 - e := by
    have : e * e = e := by rw [← map_mul, hidem]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, this]; abel
  intro k
  induction k with
  | zero => intro f _; exact DvT_zero _
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have h := DvT_mul (ih x hx) (DvT_J R σ hR hA hgood xA hxA a hPA ha vA hvA hD ε hT ε₀ hidem hred y hy)
      have : kappaL R σ hA xA (x * y) * (1 - e) =
          (kappaL R σ hA xA x * (1 - e)) * (kappaL R σ hA xA y * (1 - e)) := by
        rw [map_mul, mul_mul_mul_comm, he]
      rw [this]; exact h
    · beta_reduce at hx hy ⊢
      rw [RingHom.map_add, add_mul]; exact DvT_add hx hy

include hR hPA ha hvA hD hT hidem hred in
/-- **B2.4**: `t^{Nd}` divides every coordinate of `(1 − ε₀)ψ̂` in `ℤ_p⟦t⟧`. -/
theorem DvT_psi_sub_eps (M : ℕ) (z : Risch.GC.K.OC C) (hz : z ∈ idealJ xA vA ^ M) (b : Fin C.n → Polynomial K)
    (hb : InBK C B (z : FF C) b) (hbint : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1) :
    DvT M (psiHat hA hgood σ hR xA hxA b * (1 - ε₀)) := by
  refine DvT_of_iotaL R σ hR hA hgood xA hxA _ ?_
  have hψ : iotaL R σ hR hA hgood xA hxA (psiHat hA hgood σ hR xA hxA b) = kappaL R σ hA xA z := by
    refine TabAlg.ext fun m => ?_
    show PowerSeries.map zq (shiftZp σ xA (b m)) = evL σ xA (TabAlg.coord (coordO hA z) m)
    rw [coordO_eq hA hb, TabAlg.coord_ofCoord, shiftZp_map σ xA hxA _ (hbint m)]
  rw [map_mul, map_sub, map_one, hψ]
  exact DvT_Jpow R σ hR hA hgood xA hxA a hPA ha vA hvA hD ε hT ε₀ hidem hred M z hz

end Induction

end Risch.GC.C5b.OverK
