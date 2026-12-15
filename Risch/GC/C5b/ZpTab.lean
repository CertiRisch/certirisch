import Risch.GC.C5b.CTab
import Risch.GC.C5b.RedInt
import Risch.GC.C5b.Step4

/-!
# ADR 0065 C5b-2: `Ô = O_(p) ⊗ ℤ_p⟦t⟧` and its reduction (common to §10's route and amendment B)

With `x ↦ x_A + t` and `ℚ → ℚ_p` through `σ`:
* `evL σ xA : ℚ[x] →+* ℚ_p⟦t⟧`, and C1's table over `ℚ_p⟦t⟧`;
* for `p`-integral `c ∈ ℚ[x]` and `x_A`, `shiftZp σ xA c ∈ ℤ_p⟦t⟧` with image `evL σ xA c` in `ℚ_p⟦t⟧`;
* `tabZp`: C1's table over `ℤ_p⟦t⟧` (HC2 from `goodRedC`, `table_den`), a `Table` by injectivity into `ℚ_p⟦t⟧`;
* `tabFp`: its reduction over `𝔽_p⟦t⟧`;
* the bridge to step 4: the reduced coordinates of `ψ̂ = (bᵢ(x_A + t))ᵢ` are `b̄ᵢ(x̄_A + t)` (`resPoly`), so
  `t^M ∣` every reduced coordinate gives `step4_main`'s divisibility hypothesis.
-/

open Polynomial Risch.GC CompPoly

namespace Risch.GC.C5b

local notation "tp" => CPolynomial.toPoly

section General

variable {S S' : Type*} [CommRing S] [CommRing S'] {n : ℕ}

/-- The table identities descend along an injective ring homomorphism. -/
theorem isTab_of_injective (f : S →+* S') (hf : Function.Injective f) (T : Fin n → Fin n → Fin n → S) (z : Fin n)
    (h : IsTab (fun i j k => f (T i j k)) z) : IsTab T z where
  comm i j k := hf (h.comm i j k)
  unit j k := hf (by rw [h.unit]; split_ifs <;> simp)
  assoc i j k m := hf (by simpa only [map_sum, map_mul] using h.assoc i j k m)

end General

variable {p : ℕ} [Fact p.Prime]

/-- `x ↦ x_A + t`, `ℚ → ℚ_p` through `σ`. -/
noncomputable def evL (σ : ℚ →+* ℚ_[p]) (xA : ℚ) : Polynomial ℚ →+* PowerSeries ℚ_[p] :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.compRingHom (X + Polynomial.C (σ xA))).comp (Polynomial.mapRingHom σ))

/-- A `p`-integral polynomial over `ℤ_p` (M4's `toZp` on each coefficient). -/
noncomputable def polyZp (σ : ℚ →+* ℚ_[p]) (c : Polynomial ℚ) : Polynomial ℤ_[p] :=
  ∑ j ∈ c.support, Polynomial.monomial j (Risch.AlgC.M4.toZp (σ (c.coeff j)))

/-- `c(x_A + t)` over `ℤ_p`. -/
noncomputable def shiftZp (σ : ℚ →+* ℚ_[p]) (xA : ℚ) (c : Polynomial ℚ) : PowerSeries ℤ_[p] :=
  ((polyZp σ c).comp (X + Polynomial.C (Risch.AlgC.M4.toZp (σ xA))) : Polynomial ℤ_[p])

/-- `ℤ_p ⊂ ℚ_p`. -/
noncomputable abbrev zq : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

theorem coeff_polyZp (σ : ℚ →+* ℚ_[p]) (c : Polynomial ℚ) (j : ℕ) :
    (polyZp σ c).coeff j = Risch.AlgC.M4.toZp (σ (c.coeff j)) := by
  classical
  rw [polyZp, Risch.AlgC.M4.coeff_sum_monomial]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]
    exact Subtype.ext (by simp [Risch.AlgC.M4.toZp])

theorem polyZp_map (σ : ℚ →+* ℚ_[p]) (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) :
    (polyZp σ c).map zq = c.map σ := by
  ext j
  rw [coeff_map, coeff_polyZp, coeff_map]
  exact Risch.AlgC.M4.toZp_coe _ (hc j)

theorem evL_apply (σ : ℚ →+* ℚ_[p]) (xA : ℚ) (c : Polynomial ℚ) :
    evL σ xA c = (((c.map σ).comp (X + Polynomial.C (σ xA)) : Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) := rfl

theorem shiftZp_map (σ : ℚ →+* ℚ_[p]) (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) (c : Polynomial ℚ)
    (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) : PowerSeries.map zq (shiftZp σ xA c) = evL σ xA c := by
  rw [shiftZp, evL_apply, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, polyZp_map σ c hc]
  congr 2
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  rw [show zq (Risch.AlgC.M4.toZp (σ xA)) = σ xA from Risch.AlgC.M4.toZp_coe _ hxA]

/-- A rational with denominator prime to `p` has `‖σ r‖ ≤ 1` (`σ` is `ℚ`'s embedding). -/
theorem norm_le_of_den (σ : ℚ →+* ℚ_[p]) (r : ℚ) (h : ((r.den : ℕ) : ZMod p) ≠ 0) : ‖σ r‖ ≤ 1 := by
  rw [eq_ratCast]
  exact Padic.norm_rat_le_one fun hd => h ((ZMod.natCast_eq_zero_iff _ _).2 hd)

section Tables

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

/-- C1's table over `ℤ_p⟦t⟧` at `x = x_A + t` (HC2). -/
noncomputable def tabZp (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C5.goodRedC p C B mc Bi mci δ = true) (σ : ℚ →+* ℚ_[p]) (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) :
    Table (PowerSeries ℤ_[p]) C.n where
  T i j k := shiftZp σ xA (tp (m3 mc i j k))
  z := ⟨0, n_pos_of_accept hA⟩
  isTab := by
    refine isTab_of_injective (PowerSeries.map zq) (PowerSeries.map_injective _ fun a b h => PadicInt.ext h) _ _ ?_
    have h : (fun i j k : Fin C.n => PowerSeries.map zq (shiftZp σ xA (tp (m3 mc i j k)))) =
        ((tab1 hA).map (evL σ xA)).T := by
      funext i j k
      exact shiftZp_map σ xA hxA _ fun l => norm_le_of_den σ _ (table_den p hgood i j k l)
    rw [h]
    exact ((tab1 hA).map (evL σ xA)).isTab

/-- Its reduction, over `𝔽_p⟦t⟧`. -/
noncomputable def tabFp (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C5.goodRedC p C B mc Bi mci δ = true) (σ : ℚ →+* ℚ_[p]) (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) :
    Table (PowerSeries (ZMod p)) C.n :=
  (tabZp hA hgood σ xA hxA).map (PowerSeries.map PadicInt.toZMod)

/-- `ψ̂ = (bᵢ(x_A + t))ᵢ` in `Ô`. -/
noncomputable def psiHat (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C5.goodRedC p C B mc Bi mci δ = true) (σ : ℚ →+* ℚ_[p]) (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1)
    (b : Fin C.n → Polynomial ℚ) : TabAlg (tabZp hA hgood σ xA hxA) :=
  TabAlg.ofCoord fun i => shiftZp σ xA (b i)

end Tables

section Reduction

variable (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)
include hR

/-- The reduction of `c(x_A + t)` is `c̄(x̄_A + t)`. -/
theorem red_shiftZp (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) :
    PowerSeries.map PadicInt.toZMod (shiftZp σ xA c) =
      (((Risch.AlgC.M4.resPoly R c).comp (X + Polynomial.C (R.res xA)) : Polynomial (ZMod R.p)) :
        PowerSeries (ZMod R.p)) := by
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  rw [shiftZp, ← Polynomial.polynomial_map_coe, Polynomial.map_comp]
  congr 2
  · ext j
    rw [coeff_map, coeff_polyZp, Risch.AlgC.M4.coeff_resPoly R hres0,
      Risch.AlgC.M4.toZMod_toZp R σ hR _ (hc j)]
  · simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Risch.AlgC.M4.toZMod_toZp R σ hR _ hxA]

/-- **The bridge to step 4**: divisibility of the reduced power series gives `step4_main`'s hypothesis. -/
theorem dvd_resPoly_of_red (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1) (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1)
    (M : ℕ) (h : (PowerSeries.X : PowerSeries (ZMod R.p)) ^ M ∣ PowerSeries.map PadicInt.toZMod (shiftZp σ xA c)) :
    (X : (ZMod R.p)[X]) ^ M ∣ (Risch.AlgC.M4.resPoly R c).comp (X + Polynomial.C (R.res xA)) := by
  rw [red_shiftZp R σ hR xA hxA c hc] at h
  exact (Risch.AlgC.M4.X_pow_dvd_coe _ M).1 h

end Reduction

end Risch.GC.C5b
