import Risch.Hyp.Field
import Risch.Hyp.Laurent

/-!
# ADR 0011 S2: places and residues

A **place** of `y² = P` (decision 6) is given by a local parameter: a Laurent series `s` (the value
of `x`), transcendental over `C`, and a square root `yp` of `P(s)` (the value of `y`). It gives a
ring hom `φ : L → C((t))` (`liftH`), compatible with the derivations: `(φ z)_t = φ(z′)·s_t`. So
with `res_p z = res (φ z · s_t)`:
- `res_p (v′) = 0` (`res_place_deriv`);
- `res_p (w′/w) = ord φ(w)` (`res_place_logDeriv`).
These are the interface H5 uses; the explicit places are built in `Risch/Hyp/Explicit.lean`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial Laurent LaurentSeries HahnSeries
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : HypInput}

/-! ## Expansions of `C(X)` -/

/-- `s` is transcendental over `C`: no nonzero polynomial vanishes at it. -/
def IsTransc (s : C⸨X⸩) : Prop := ∀ p : C[X], p ≠ 0 → Polynomial.aeval s p ≠ 0

/-- The expansion `C(X) → C((t))`, `X ↦ s`. -/
noncomputable def expand (s : C⸨X⸩) (hs : IsTransc s) : RatFunc C →+* C⸨X⸩ :=
  RatFunc.liftRingHom (Polynomial.aeval s).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact hs p hp

lemma expand_algebraMap (s : C⸨X⸩) (hs : IsTransc s) (p : C[X]) :
    expand s hs (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval s p := by
  rw [expand, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma expand_X (s : C⸨X⸩) (hs : IsTransc s) : expand s hs RatFunc.X = s := by
  rw [← RatFunc.algebraMap_X, expand_algebraMap, aeval_X]

lemma expand_C (s : C⸨X⸩) (hs : IsTransc s) (c : C) :
    expand s hs (RatFunc.C c) = algebraMap C C⸨X⸩ c := by
  rw [← RatFunc.algebraMap_C, expand_algebraMap, aeval_C]

lemma ld_C (c : C) : ld (algebraMap C C⸨X⸩ c) = 0 := by
  have e : algebraMap C C⸨X⸩ c = HahnSeries.ofPowerSeries ℤ C (PowerSeries.C c) := by
    rw [HahnSeries.algebraMap_apply']; rfl
  rw [e, ld, derivative_coe, PowerSeries.derivative_C, map_zero]

/-- The expansion is compatible with the derivations: `(Φ g)_t = Φ(g′)·s_t`. -/
lemma ld_expand (s : C⸨X⸩) (hs : IsTransc s) (g : RatFunc C) :
    ld (expand s hs g) = expand s hs (ratDeriv g) * ld s := by
  rw [ratFunc_deriv_eq (expand s hs) ld ld_add (fun a b => ld_mul a b)
    (fun c => by rw [expand_C, ld_C]), expand_X]

/-! ## Places -/

/-- A place: a transcendental local parameter `s` (the value of `x`) and a square root `yp` of
`P(s)` (the value of `y`). -/
structure Place (inp : HypInput) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] where
  s : C⸨X⸩
  hs : IsTransc s
  yp : C⸨X⸩
  hy : yp ^ 2 = expand s hs (Pc inp)

variable {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
include hc

/-- The expansion of `L` at a place. -/
noncomputable def Place.phi (p : Place inp C) : L →+* C⸨X⸩ :=
  R.liftH hc (expand p.s p.hs) p.yp p.hy

lemma Pc_ne_zero : Pc (C := C) inp ≠ 0 := by
  intro h
  exact Pc_not_sq hc 0 (by rw [h]; ring)

lemma Place.phi_psi (p : Place inp C) (a : RatFunc C) :
    p.phi hc R (R.psi a) = expand p.s p.hs a := R.liftH_psi hc _ _ _ a

lemma Place.phi_y (p : Place inp C) : p.phi hc R R.y = p.yp := R.liftH_y hc _ _ _

/-- `y′ = (P′/(2P))·y` in `C(x)` terms. -/
lemma HypRealization.y_deriv : R.y′ = R.psi (ratDeriv (Pc inp) / (2 * Pc inp)) * R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hP := Pc_ne_zero (C := C) hc
  have hy : R.y ≠ 0 := by
    intro h0
    apply (map_ne_zero R.psi).mpr hP
    rw [← R.y_sq, h0]; ring
  have h2 : (2 : L) * R.y * R.y′ = R.psi (ratDeriv (Pc inp)) := by
    rw [← R.psi_deriv, ← R.y_sq, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  rw [map_div₀, map_mul, map_ofNat, ← h2, ← R.y_sq]
  field_simp

/-- **Compatibility with the derivations**: `(φ z)_t = φ(z′)·s_t`. -/
lemma Place.ld_phi (p : Place inp C) (z : L) :
    ld (p.phi hc R z) = p.phi hc R z′ * ld p.s := by
  have : CharZero C⸨X⸩ := charZero_of_injective_algebraMap (algebraMap C C⸨X⸩).injective
  have hP := Pc_ne_zero (C := C) hc
  have hΦP : expand p.s p.hs (Pc inp) ≠ 0 := (_root_.map_ne_zero _).mpr hP
  have hyp : p.yp ≠ 0 := by
    intro h0; apply hΦP; rw [← p.hy, h0]; ring
  have hlyp : ld p.yp = expand p.s p.hs (ratDeriv (Pc inp) / (2 * Pc inp)) * p.yp * ld p.s := by
    have h := ld_mul p.yp p.yp
    rw [← sq, p.hy, ld_expand] at h
    rw [map_div₀, map_mul, map_ofNat, ← p.hy]
    field_simp
    linear_combination -h
  have hz := R.co_spec hc z
  set a := (R.co hc z).1
  set b := (R.co hc z).2
  have hz' : z′ = R.psi (ratDeriv a) + R.psi (ratDeriv b) * R.y +
      R.psi (b * (ratDeriv (Pc inp) / (2 * Pc inp))) * R.y := by
    rw [hz, Derivation.map_add, Derivation.leibniz, R.psi_deriv, R.psi_deriv, R.y_deriv hc,
      smul_eq_mul, smul_eq_mul, map_mul]
    ring
  rw [hz', hz]
  simp only [map_add, map_mul, Place.phi_psi, Place.phi_y, ld_mul, ld_expand, hlyp]
  ring

/-! ## Residues at a place -/

/-- The residue of `z dx` at a place: `res (φ z · s_t)`. -/
noncomputable def Place.res (p : Place inp C) (z : L) : C := Laurent.res (p.phi hc R z * ld p.s)

/-- `res_p (v′ dx) = 0`. -/
lemma Place.res_deriv (p : Place inp C) (v : L) : p.res hc R v′ = 0 := by
  rw [Place.res, ← Place.ld_phi, Laurent.res_deriv]

/-- `res_p (w′/w dx) = ord φ(w)`. -/
lemma Place.res_logDeriv (p : Place inp C) {w : L} (hw : w ≠ 0) :
    p.res hc R (w′ / w) = ((p.phi hc R w).order : C) := by
  have hφ : p.phi hc R w ≠ 0 := (_root_.map_ne_zero _).mpr hw
  rw [Place.res, map_div₀, div_mul_eq_mul_div, ← Place.ld_phi, Laurent.res_logDeriv hφ]

end Risch.Hyp
