import Risch.Super.Sigma
import Risch.Hyp.Places
import Risch.Hyp.Explicit

/-!
# ADR 0019 S2: places and residues on `yⁿ = T`

A **place** is given by a local parameter: a Laurent series `s` (the value of `x`), transcendental
over `C`, and an `n`-th root `yp` of `T(s)` (the value of `y`). It gives a ring hom
`φ : L → C((t))` (`liftN`), compatible with the derivations: `(φ z)_t = φ(z′)·s_t`. With
`res_p z = res (φ z · s_t)`:
- `res_p (v′) = 0` (`SPlace.res_deriv`);
- `res_p (w′/w) = ord φ(w)` (`SPlace.res_logDeriv`).
Rotating `yp` by an `n`-th root of unity `ω` gives the place `φ ∘ σ_ω` (`SPlace.phi_rot`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial Laurent
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SupInput}

/-- A place of `yⁿ = T`: a transcendental local parameter `s` and an `n`-th root `yp` of `T(s)`. -/
structure SPlace (inp : SupInput) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] where
  s : LaurentSeries C
  hs : IsTransc s
  yp : LaurentSeries C
  hy : yp ^ inp.n = expand s hs (Tc inp)

/-- The place with `yp` rotated by `ω` (`ωⁿ = 1`). -/
noncomputable def SPlace.rot (p : SPlace inp C) (ω : C) (hω : ω ^ inp.n = 1) : SPlace inp C where
  s := p.s
  hs := p.hs
  yp := algebraMap C (LaurentSeries C) ω * p.yp
  hy := by rw [mul_pow, ← map_pow, hω, map_one, one_mul, p.hy]

section Phi

variable {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

/-- The expansion of `L` at a place. -/
noncomputable def SPlace.phi (p : SPlace inp C) : L →+* LaurentSeries C :=
  R.liftN hc (expand p.s p.hs) p.yp p.hy

lemma SPlace.phi_psi (p : SPlace inp C) (a : RatFunc C) :
    p.phi hc R (R.psi a) = expand p.s p.hs a := R.liftN_psi hc _ _ _ a

lemma SPlace.phi_y (p : SPlace inp C) : p.phi hc R R.y = p.yp := R.liftN_y hc _ _ _

lemma SPlace.phi_algebraMap (p : SPlace inp C) (k : C) :
    p.phi hc R (algebraMap C L k) = algebraMap C (LaurentSeries C) k := by
  rw [← R.psi_C, SPlace.phi_psi, Hyp.expand_C]

/-- Two ring homs out of `L` that agree on `C(x)` and on `y` are equal. -/
lemma SupRealization.ringHom_ext {M : Type*} [CommRing M] {f g : L →+* M}
    (hpsi : ∀ a, f (R.psi a) = g (R.psi a)) (hy : f R.y = g R.y) : f = g := by
  ext z
  rw [R.decomp hc z, map_sum, map_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [map_mul, map_mul, map_pow, map_pow, hpsi, hy]

/-- The rotated place is the place composed with `σ_ω`. -/
lemma SPlace.phi_rot (p : SPlace inp C) (ω : C) (hω : ω ^ inp.n = 1) :
    (p.rot ω hω).phi hc R = (p.phi hc R).comp (R.sig hc ω hω) := by
  apply R.ringHom_ext hc
  · intro a
    rw [RingHom.comp_apply, R.sig_psi, SPlace.phi_psi, SPlace.phi_psi]; rfl
  · rw [RingHom.comp_apply, R.sig_y, map_mul, SPlace.phi_y, SPlace.phi_y, SPlace.phi_algebraMap]
    rfl

/-- **Compatibility with the derivations**: `(φ z)_t = φ(z′)·s_t`. -/
lemma SPlace.ld_phi (p : SPlace inp C) (z : L) :
    ld (p.phi hc R z) = p.phi hc R z′ * ld p.s := by
  have : CharZero (LaurentSeries C) :=
    charZero_of_injective_algebraMap (algebraMap C (LaurentSeries C)).injective
  have hn := n_ge hc
  have hΦT : expand p.s p.hs (Tc inp) ≠ 0 := (_root_.map_ne_zero _).mpr (Tc_ne_zero hc)
  have hyp : p.yp ≠ 0 := by
    intro h0; apply hΦT; rw [← p.hy, h0, zero_pow (by omega)]
  have hn' : (inp.n : LaurentSeries C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlyp : ld p.yp =
      expand p.s p.hs (ratDeriv (Tc inp) / ((inp.n : RatFunc C) * Tc inp)) * p.yp * ld p.s := by
    have h := ld_pow p.yp inp.n
    rw [p.hy, ld_expand] at h
    have hyn : p.yp ^ inp.n = p.yp ^ (inp.n - 1) * p.yp := by
      rw [← pow_succ]; congr 1; omega
    have hyp1 : p.yp ^ (inp.n - 1) ≠ 0 := pow_ne_zero _ hyp
    rw [map_div₀, map_mul, map_natCast, ← p.hy, hyn]
    field_simp
    linear_combination -h
  rw [R.decomp hc z]
  simp only [map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [R.deriv_mono hc]
  simp only [map_mul, map_pow, SPlace.phi_psi, SPlace.phi_y, ld_mul, ld_pow, ld_expand, hlyp,
    map_add, map_div₀, map_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ld_one]
  · have e : p.yp ^ k = p.yp ^ (k - 1) * p.yp := by rw [← pow_succ]; congr 1; omega
    rw [e]; ring

/-! ## Residues at a place -/

/-- The residue of `z dx` at a place: `res (φ z · s_t)`. -/
noncomputable def SPlace.res (p : SPlace inp C) (z : L) : C := Laurent.res (p.phi hc R z * ld p.s)

/-- `res_p (v′ dx) = 0`. -/
lemma SPlace.res_deriv (p : SPlace inp C) (v : L) : p.res hc R v′ = 0 := by
  rw [SPlace.res, ← SPlace.ld_phi, Laurent.res_deriv]

/-- `res_p (w′/w dx) = ord φ(w)`. -/
lemma SPlace.res_logDeriv (p : SPlace inp C) {w : L} (hw : w ≠ 0) :
    p.res hc R (w′ / w) = ((p.phi hc R w).order : C) := by
  have hφ : p.phi hc R w ≠ 0 := (_root_.map_ne_zero _).mpr hw
  rw [SPlace.res, map_div₀, div_mul_eq_mul_div, ← SPlace.ld_phi, Laurent.res_logDeriv hφ]

lemma SPlace.res_add (p : SPlace inp C) (z z' : L) :
    p.res hc R (z + z') = p.res hc R z + p.res hc R z' := by
  rw [SPlace.res, SPlace.res, SPlace.res, map_add, add_mul, Laurent.res_add]

lemma SPlace.res_const_mul (p : SPlace inp C) (k : C) (z : L) :
    p.res hc R (algebraMap C L k * z) = k * p.res hc R z := by
  rw [SPlace.res, SPlace.res, map_mul, SPlace.phi_algebraMap, mul_assoc, algebraMap_laurent,
    Laurent.res_smul]

lemma SPlace.res_sum (p : SPlace inp C) {ι : Type*} (s : Finset ι) (z : ι → L) :
    p.res hc R (∑ i ∈ s, z i) = ∑ i ∈ s, p.res hc R (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [SPlace.res, map_zero, zero_mul]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SPlace.res_add, ih]

end Phi

end Risch.Super
