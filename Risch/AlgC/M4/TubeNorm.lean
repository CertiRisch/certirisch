import Risch.AlgC.M4.Recentre
import Mathlib.RingTheory.LaurentSeries

/-!
# ADR 0062: Lemma 6′, S6 (the tube norm is nonzero)

If the resultant `N_j(a) = Res_y(R_j, a(x_A + t, y))` vanished, then over the field of Laurent series in `u` (into
which `ℤ_p⟦t⟧` embeds through `jz`) `R_j` and `a(x_A + t, y)` would share a factor, hence so would
`F(x₀ + u, y) = Π R_i` and `a(x₀ + u, y)`. Coprimality does not depend on the field (`isCoprime_map`), so they share
a factor over `ℂ_p(u)`, where `F(x₀ + u, y)` is irreducible (Gauss). So `F(x₀ + u, y) ∣ a(x₀ + u, y)` over `ℂ_p[u]`,
and shifting back, `F ∣ a` over `ℂ_p[x]`.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

theorem jz_injective : Function.Injective (jz (p := p)) :=
  (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective

/-- `ℤ_p⟦t⟧ → ℂ_p⸨u⸩`. -/
noncomputable abbrev toLaurent : PowerSeries ℤ_[p] →+* LaurentSeries ℂ_[p] :=
  (HahnSeries.ofPowerSeries ℤ ℂ_[p]).comp (PowerSeries.map jz)

theorem toLaurent_injective : Function.Injective (toLaurent (p := p)) := by
  have h1 : Function.Injective (PowerSeries.map (jz (p := p))) := PowerSeries.map_injective _ jz_injective
  have h2 : Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ_[p]) := HahnSeries.ofPowerSeries_injective
  exact h2.comp h1

/-- `ℂ_p[u] → ℂ_p⸨u⸩`. -/
noncomputable abbrev polyLaurent : ℂ_[p][X] →+* LaurentSeries ℂ_[p] :=
  (HahnSeries.ofPowerSeries ℤ ℂ_[p]).comp coeToPowerSeries.ringHom

theorem polyLaurent_injective : Function.Injective (polyLaurent (p := p)) :=
  fun _ _ h => Polynomial.coe_injective ℂ_[p] (HahnSeries.ofPowerSeries_injective h)

/-- `ℂ_p(u) → ℂ_p⸨u⸩`, the lift of `polyLaurent` to the fraction field. -/
noncomputable abbrev ratLaurent : RatFunc ℂ_[p] →+* LaurentSeries ℂ_[p] :=
  IsFractionRing.lift (polyLaurent_injective (p := p))

theorem polyLaurent_eq :
    polyLaurent (p := p) = (ratLaurent (p := p)).comp (algebraMap ℂ_[p][X] (RatFunc ℂ_[p])) := by
  exact RingHom.ext fun q => by simp [ratLaurent, IsFractionRing.lift_algebraMap]

/-- The shift `f ↦ f(X + c)` on `ℂ_p[X]`, as a ring equivalence. -/
noncomputable def shiftEquiv (c : ℂ_[p]) : ℂ_[p][X] ≃+* ℂ_[p][X] :=
  RingEquiv.ofRingHom (compRingHom (X + C c)) (compRingHom (X - C c))
    (RingHom.ext fun f => by simp [comp_assoc]) (RingHom.ext fun f => by simp [comp_assoc])

theorem shiftT_map (xA : ℤ_[p]) (b : Biv p) :
    (shiftT xA b).map toLaurent =
      ((b.map (mapRingHom jz)).map (shiftEquiv (jz xA)).toRingHom).map polyLaurent := by
  simp only [shiftT, Polynomial.map_map]
  congr 1
  ext q
  · simp [shiftEquiv]
  · simp [shiftEquiv]

theorem not_dvd_contra (F a : Biv p) (hFm : F.Monic) (xA : ℤ_[p])
    (hirr : Irreducible (F.map (mapRingHom jz)))
    (hnc : ¬ IsCoprime ((shiftT xA F).map toLaurent) ((shiftT xA a).map toLaurent)) :
    F.map (mapRingHom jz) ∣ a.map (mapRingHom jz) := by
  set e := shiftEquiv (p := p) (jz xA)
  set G := (F.map (mapRingHom jz)).map e.toRingHom
  set B := (a.map (mapRingHom jz)).map e.toRingHom
  have hGm : G.Monic := (hFm.map _).map _
  have hGirr : Irreducible G := (MulEquiv.irreducible_iff (mapEquiv e)).2 hirr
  rw [shiftT_map, shiftT_map, polyLaurent_eq, ← Polynomial.map_map, ← Polynomial.map_map, isCoprime_map] at hnc
  have hGK : Irreducible (G.map (algebraMap ℂ_[p][X] (RatFunc ℂ_[p]))) :=
    (hGm.isPrimitive.irreducible_iff_irreducible_map_fraction_map).1 hGirr
  have hdvd : G.map (algebraMap ℂ_[p][X] (RatFunc ℂ_[p])) ∣ B.map (algebraMap ℂ_[p][X] (RatFunc ℂ_[p])) := by
    by_contra hnd
    exact hnc ((hGK.coprime_iff_not_dvd).2 hnd)
  have hGB : G ∣ B := hGm.isPrimitive.dvd_of_fraction_map_dvd_fraction_map hdvd
  have := Polynomial.map_dvd e.symm.toRingHom hGB
  simp only [G, B, Polynomial.map_map] at this
  rwa [← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom, RingHom.id_comp] at this

end Risch.AlgC.M4
