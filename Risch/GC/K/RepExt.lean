import Risch.GC.K.Rep
import Risch.GC.K.Sep

/-!
# ADR 0038 amendment C, C0-S3: witnesses at every precision

A checked place witness `w` (precision `N = |ys|`, Hensel index `M`) extends to `extW w Z k`: `ys`
followed by the first `k` coefficients of the Hensel root `Z` (`f(x(t), Y_N + t^N Z) = 0`), Hensel
index `M + k`, root `Z_k`, the same `dinv`. With `q = Z_{<k} + t^k X`,
`fPS w′ = (fPS w).comp q`; around the root, `Ft(Z + t^k (X − W)) = t^k (Ft′(Z) (X − W) + t^k (…))`,
so the new `t^{M+k}` coefficient is linear with root `W(0) = Z_k` and derivative `Ft′(Z)(0)`, the
old `h′(z0)`. Every other reading (uniformizer, residue generator, separators) is exact below the
old `N`, where both witnesses approximate the same series.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.GC CompPoly Polynomial

section Lift

variable (μ : (Poly K))

/-- A representative in `K[z]` of an element of `K[z]/(μ)` (proof side). -/
noncomputable def liftK (a : Kμ μ) : (Poly K) :=
  CPolynomial.ringEquiv.symm (Classical.choose (AdjoinRoot.mk_surjective (g := CPolynomial.toPoly μ) a))

lemma ev_liftK (a : Kμ μ) : ev μ (liftK μ a) = a := by
  set p := Classical.choose (AdjoinRoot.mk_surjective (g := CPolynomial.toPoly μ) a) with hp
  have e : CPolynomial.toPoly (CPolynomial.ringEquiv.symm p) = p := by
    have := CPolynomial.ringEquiv_apply (R := K) (CPolynomial.ringEquiv.symm p)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  rw [ev_apply, liftK, ← hp, e]
  exact Classical.choose_spec (AdjoinRoot.mk_surjective (g := CPolynomial.toPoly μ) a)

end Lift

/-- The extended witness: `k` more coefficients of `Z`, Hensel index `M + k`, root `Z_k`. -/
noncomputable abbrev extW (w : (PlaceWK K W)) (Z : PowerSeries (Kμ w.μ)) (k : ℕ) : (PlaceWK K W) :=
  { w with
    ys := w.ys ++ (List.range k).map fun i => liftK w.μ (PowerSeries.coeff i Z)
    M := w.M + k
    z0 := liftK w.μ (PowerSeries.coeff k Z) }

section Ext

variable {w : (PlaceWK K W)} (Z : PowerSeries (Kμ w.μ)) (k : ℕ)

lemma extW_ys_length : (extW w Z k).ys.length = w.ys.length + k := by simp

lemma lget_extW_ys (j : ℕ) : ev w.μ (lget (extW w Z k).ys j) =
    if j < w.ys.length then ev w.μ (lget w.ys j)
    else if j < w.ys.length + k then PowerSeries.coeff (j - w.ys.length) Z else 0 := by
  simp only [lget, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega), List.getElem?_map, List.getElem?_range (by omega)]
    simp [ev_liftK]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

/-- `Z`'s first `k` coefficients, as a power series. -/
noncomputable def ztr : PowerSeries (Kμ w.μ) := PowerSeries.mk fun i => if i < k then PowerSeries.coeff i Z else 0

lemma yPS_extW : yPS (extW w Z k) = yPS w + PowerSeries.X ^ w.ys.length * ztr Z k := by
  ext j
  rw [yPS, PowerSeries.coeff_mk]
  show ev w.μ (lget (extW w Z k).ys j) = _
  rw [lget_extW_ys]
  simp only [map_add]
  rw [PowerSeries.coeff_X_pow_mul', yPS, PowerSeries.coeff_mk, ztr]
  by_cases h1 : j < w.ys.length
  · simp [h1, show ¬ w.ys.length ≤ j by omega]
  · have hz : ev w.μ (lget w.ys j) = 0 := by
      rw [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
    simp only [h1, ite_false, hz, zero_add, show w.ys.length ≤ j by omega, ite_true, PowerSeries.coeff_mk]
    by_cases h2 : j < w.ys.length + k
    · simp [h2, show j - w.ys.length < k by omega]
    · simp [h2, show ¬ j - w.ys.length < k by omega]

lemma xPS_extW : xPS (extW w Z k) = xPS w := rfl

/-- `q = Z_{<k} + t^k X`. -/
noncomputable def qExt : (PowerSeries (Kμ w.μ))[X] :=
  Polynomial.C (ztr Z k) + Polynomial.C (PowerSeries.X ^ k) * Polynomial.X

lemma yZ_extW : yZ (extW w Z k) = (yZ w).comp (qExt Z k) := by
  rw [yZ, yZ, yPS_extW, extW_ys_length, add_comp, C_comp, mul_comp, C_comp, X_comp, qExt]
  have e : (C (yPS w + PowerSeries.X ^ w.ys.length * ztr Z k) : (PowerSeries (Kμ w.μ))[X]) =
      C (yPS w) + C PowerSeries.X ^ w.ys.length * C (ztr Z k) := by
    rw [C_add, C_mul, C_pow]
  simp only [C_mul, C_pow, pow_add, e]
  ring

lemma fPS_extW (C : Curve K) : fPS C (extW w Z k) = (fPS C w).comp (qExt Z k) := by
  rw [fPS, fPS, ← Polynomial.coe_compRingHom_apply, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Polynomial.coe_compRingHom_apply, mul_comp, C_comp, pow_comp,
    ← yZ_extW, xPS_extW]

end Ext

section HenselData

variable {C : Curve K} {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))]

/-- The old witness's Hensel data (as in ADR 0029's `exists_hensel_root`): `f = t^M·Ft`, and
`Ft mod t` has the root `z0` with `(Ft mod t)′(z0)·dinv = 1`. -/
lemma hensel_data (hμ : (CPolynomial.toPoly w.μ).Monic) {T : ℕ} (hT : w.M < T)
    (hz : ∀ s ∈ w.G C T, ∀ j < w.M, nred w.μ (lget s j) = 0)
    (hv : nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a i => a + lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ i) 0) = 0)
    (hd : nred w.μ ((List.range ((w.G C T).map fun s => lget s w.M).length).foldl
      (fun a (i : ℕ) => a + pCK (i : K) * lget ((w.G C T).map fun s => lget s w.M) i * w.z0 ^ (i - 1)) 0 *
        w.dinv) = 1) :
    ∃ Ft : (PowerSeries (Kμ w.μ))[X], fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * Ft ∧
      (Ft.map PowerSeries.constantCoeff).eval (ev w.μ w.z0) = 0 ∧
      (Ft.map PowerSeries.constantCoeff).derivative.eval (ev w.μ w.z0) * ev w.μ w.dinv = 1 := by
  set hZ := (w.G C T).map fun s => lget s w.M with hZdef
  obtain ⟨Ft, hFt⟩ : Polynomial.C (PowerSeries.X ^ w.M) ∣ fPS C w :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i =>
      PowerSeries.X_pow_dvd_iff.2 fun j hj => fPS_coeff_low hμ hT hz i j hj
  have hbar : ∀ i, (Ft.map PowerSeries.constantCoeff).coeff i = ev w.μ (lget hZ i) := by
    intro i
    rw [Polynomial.coeff_map, hZdef, lget_map_lget, zapprox_G C w hμ T i w.M hT, hFt,
      Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  have hbar0 : ∀ i, hZ.length ≤ i → (Ft.map PowerSeries.constantCoeff).coeff i = 0 := fun i hi => by
    rw [hbar, lget_eq_zero hi, map_zero]
  refine ⟨Ft, hFt, ?_, ?_⟩
  · rw [eval_eq_sum_of_coeff _ _ hbar0, ← map_zero (ev w.μ), ← hv, ev_nred hμ, foldl_add_range,
      zero_add, map_sum]
    simp only [hbar, map_mul, map_pow]
  · have h1 : ev w.μ (nred w.μ ((List.range hZ.length).foldl (fun a (i : ℕ) =>
        a + pCK (i : K) * lget hZ i * w.z0 ^ (i - 1)) 0 * w.dinv)) = 1 := by rw [hd, map_one]
    rw [ev_nred hμ, map_mul, foldl_add_range, zero_add, map_sum] at h1
    rw [derivative_eval_eq_sum_of_coeff _ _ hbar0]
    simp only [hbar, map_mul, map_pow, ev_pC, map_natCast] at h1 ⊢
    rw [← h1]
    refine congrArg (· * ev w.μ w.dinv) (Finset.sum_congr rfl fun i _ => ?_)
    ring

/-- The old witness's Hensel root, as a root of `Ft`. -/
lemma hensel_root_Ft (Ft : (PowerSeries (Kμ w.μ))[X])
    (h₁ : (Ft.map PowerSeries.constantCoeff).eval (ev w.μ w.z0) = 0)
    (h₂ : (Ft.map PowerSeries.constantCoeff).derivative.eval (ev w.μ w.z0) * ev w.μ w.dinv = 1) :
    ∃ Z : PowerSeries (Kμ w.μ), Ft.eval Z = 0 ∧ PowerSeries.constantCoeff Z = ev w.μ w.z0 := by
  obtain ⟨Z, hZ, hZ0⟩ := PowerSeries.exists_root_hensel Ft (ev w.μ w.z0) h₁
    (fun h0 => by rw [h0, zero_mul] at h₂; exact zero_ne_one h₂)
  exact ⟨Z, hZ.eq_zero, hZ0⟩

end HenselData

section Struct

variable {C : Curve K} {w : (PlaceWK K W)}

/-- `Z`'s tail after `k` coefficients. -/
noncomputable def wtail (Z : PowerSeries (Kμ w.μ)) (k : ℕ) : PowerSeries (Kμ w.μ) :=
  PowerSeries.mk fun i => PowerSeries.coeff (i + k) Z

lemma ztr_add_wtail (Z : PowerSeries (Kμ w.μ)) (k : ℕ) :
    ztr Z k + PowerSeries.X ^ k * wtail Z k = Z := by
  ext j
  rw [map_add, PowerSeries.coeff_X_pow_mul', ztr, wtail, PowerSeries.coeff_mk]
  by_cases h : j < k
  · simp [h, show ¬ k ≤ j by omega]
  · simp [h, show k ≤ j by omega, Nat.sub_add_cancel (show k ≤ j by omega)]

lemma qExt_eq (Z : PowerSeries (Kμ w.μ)) (k : ℕ) :
    qExt Z k = Polynomial.C Z + Polynomial.C (PowerSeries.X ^ k) * (Polynomial.X - Polynomial.C (wtail Z k)) := by
  rw [show (Polynomial.C Z : (PowerSeries (Kμ w.μ))[X]) =
    Polynomial.C (ztr Z k + PowerSeries.X ^ k * wtail Z k) by rw [ztr_add_wtail], qExt]
  simp only [C_add, C_mul]
  ring

/-- **The new Hensel structure:** `fPS w′ = t^{M+k}·(Ft′(Z)·(X − W) + t^k·R)`. -/
lemma fPS_extW_struct (Ft : (PowerSeries (Kμ w.μ))[X])
    (hF : fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * Ft) (Z : PowerSeries (Kμ w.μ))
    (hZ : Ft.eval Z = 0) (k : ℕ) :
    ∃ R : (PowerSeries (Kμ w.μ))[X], fPS C (extW w Z k) =
      Polynomial.C (PowerSeries.X ^ (w.M + k)) * (Polynomial.C (Ft.derivative.eval Z) *
        (Polynomial.X - Polynomial.C (wtail Z k)) + Polynomial.C (PowerSeries.X ^ k) * R) := by
  set y : (PowerSeries (Kμ w.μ))[X] :=
    Polynomial.C (PowerSeries.X ^ k) * (Polynomial.X - Polynomial.C (wtail Z k)) with hy
  obtain ⟨Kc, hK⟩ := Polynomial.binomExpansion (Ft.map Polynomial.C) (Polynomial.C Z) y
  have hcomp : Ft.comp (qExt Z k) = (Ft.map Polynomial.C).eval (Polynomial.C Z + y) := by
    rw [qExt_eq, Polynomial.eval_map, Polynomial.comp]
  have h0 : (Ft.map Polynomial.C).eval (Polynomial.C Z) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hZ, map_zero]
  have h1 : (Ft.map Polynomial.C).derivative.eval (Polynomial.C Z) =
      Polynomial.C (Ft.derivative.eval Z) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  refine ⟨Kc * (Polynomial.X - Polynomial.C (wtail Z k)) ^ 2, ?_⟩
  rw [fPS_extW, hF, mul_comp, C_comp, hcomp, hK, h0, h1, hy, pow_add, C_mul]
  ring

end Struct

section Readings

variable {μ : (Poly K)} (hμ : (CPolynomial.toPoly μ).Monic)

include hμ in
/-- Two computed lists approximating one series read the same `sord`, when it falls inside both
precisions and both truncations. -/
lemma sord_eq_of_approx {La Lb Ta Tb : ℕ} {a b : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (ha : Approx μ La a S) (hb : Approx μ Lb b S) (hTa : sord μ Ta a < Ta) (hLa : sord μ Ta a < La)
    (hLb : sord μ Ta a < Lb) (hTb : sord μ Ta a < Tb) : sord μ Tb b = sord μ Ta a := by
  set o := sord μ Ta a
  obtain ⟨ha0, hao⟩ := sord_approx hμ (T := Ta) ha
  have hSo := hao hTa hLa
  obtain ⟨hb1, hb2⟩ := sord_spec μ Tb b
  rcases lt_trichotomy (sord μ Tb b) o with hlt | heq | hgt
  · exfalso
    have hne := hb2 (by omega)
    apply hne
    rw [← ev_nred_eq_zero hμ, ev_nred hμ, hb _ (by omega)]
    exact ha0 _ hlt (by omega)
  · exact heq
  · exfalso
    have h0 := hb1 o hgt
    apply hSo
    rw [← hb o hLb, ← ev_nred hμ, h0, map_zero]

include hμ in
/-- A lower bound on `sord` transfers between two lists approximating one series. -/
lemma sord_ge_of_approx {La Lb Ta Tb o : ℕ} {a b : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (ha : Approx μ La a S) (hb : Approx μ Lb b S) (hge : o ≤ sord μ Ta a) (hLa : o ≤ La)
    (hLb : o ≤ Lb) (hTb : o ≤ Tb) : o ≤ sord μ Tb b := by
  obtain ⟨ha0, -⟩ := sord_approx hμ (T := Ta) ha
  obtain ⟨-, hb2⟩ := sord_spec μ Tb b
  by_contra hlt'
  have hlt := Nat.lt_of_not_le hlt'
  apply hb2 (by omega)
  rw [← ev_nred_eq_zero hμ, ev_nred hμ, hb _ (by omega)]
  exact ha0 _ (by omega) (by omega)

include hμ in
/-- `nred` of a combination of entries vanishes for one list iff for another approximating the
same series (here: `num_o − θ·den_o`). -/
lemma nred_resgen_of_approx {Ln Ln' Ld Ld' o : ℕ} {n n' d d' : List (Poly K)} {Sn Sd : PowerSeries (Kμ μ)}
    (hn : Approx μ Ln n Sn) (hn' : Approx μ Ln' n' Sn) (hd : Approx μ Ld d Sd) (hd' : Approx μ Ld' d' Sd)
    (h1 : o < Ln) (h2 : o < Ln') (h3 : o < Ld) (h4 : o < Ld')
    (h : nred μ (lget n o - pXK * lget d o) = 0) : nred μ (lget n' o - pXK * lget d' o) = 0 := by
  rw [← ev_nred_eq_zero hμ, ev_nred hμ] at h ⊢
  rw [map_sub, map_mul] at h ⊢
  rw [hn' o h2, hd' o h4, ← hn o h1, ← hd o h3]
  exact h

end Readings

section ElemPair

variable {C : Curve K} {B : OrderBasis K} {w : (PlaceWK K W)} (hμ : (CPolynomial.toPoly w.μ).Monic)
  (Z : PowerSeries (Kμ w.μ)) (k : ℕ)

/-- The full `y`-series `Y_N + t^N Z`. -/
noncomputable def ybig : PowerSeries (Kμ w.μ) := yPS w + PowerSeries.X ^ w.ys.length * Z

lemma coeff_ybig (j : ℕ) : PowerSeries.coeff j (ybig Z) =
    if j < w.ys.length then ev w.μ (lget w.ys j) else PowerSeries.coeff (j - w.ys.length) Z := by
  rw [ybig, map_add, PowerSeries.coeff_X_pow_mul', yPS, PowerSeries.coeff_mk]
  by_cases h : j < w.ys.length
  · simp [h, show ¬ w.ys.length ≤ j by omega]
  · have hz : ev w.μ (lget w.ys j) = 0 := by
      rw [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
    simp [h, show w.ys.length ≤ j by omega, hz]

include hμ in
lemma approx_num_old {T : ℕ} (hT : w.ys.length ≤ T) (u : List (Poly K)) :
    Approx w.μ w.ys.length (w.elemSeries C B T u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xPS w) (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * ybig Z ^ i) :=
  approx_elem_num hμ hT (fun j hj => by simp [coeff_ybig, hj]) u

include hμ in
lemma approx_num_new {T : ℕ} (hT : w.ys.length + k ≤ T) (u : List (Poly K)) :
    Approx w.μ (w.ys.length + k) ((extW w Z k).elemSeries C B T u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xPS w) (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * ybig Z ^ i) := by
  have := approx_elem_num (C := C) (B := B) (w := extW w Z k) hμ (N := w.ys.length + k) (T := T)
    hT (Y := ybig (w := w) Z) (fun j hj => by
      show ev w.μ (lget (extW w Z k).ys j) = _
      rw [lget_extW_ys, coeff_ybig (w := w)]
      by_cases h : j < w.ys.length
      · simp [h]
      · simp [h, show j < w.ys.length + k by omega]) u
  exact this

include hμ in
lemma approx_den_old (T : ℕ) (u : List (Poly K)) :
    Approx w.μ T (w.elemSeries C B T u).2
      (Polynomial.aeval (xPS w) (CPolynomial.toPoly (denExcept B C.n C.n))) :=
  approx_elem_den hμ T u

include hμ in
lemma approx_den_new (T : ℕ) (u : List (Poly K)) :
    Approx w.μ T ((extW w Z k).elemSeries C B T u).2
      (Polynomial.aeval (xPS w) (CPolynomial.toPoly (denExcept B C.n C.n))) :=
  approx_elem_den (w := extW w Z k) hμ T u

end ElemPair

section NewHensel

variable {C : Curve K} {w : (PlaceWK K W)}

/-- From `ev x = 1` (and `deg μ ≥ 1`): the reduced residue is `1`. -/
lemma nred_eq_one {μ : (Poly K)} (hμ : (CPolynomial.toPoly μ).Monic) (hdeg : 0 < (CPolynomial.toPoly μ).natDegree)
    {x : (Poly K)} (h : ev μ x = 1) : nred μ x = 1 := by
  apply CPolynomial.toPoly_injective
  rw [nred, toPoly_mod_monic hμ, Polynomial.mod_def, hμ.leadingCoeff, inv_one, map_one, mul_one,
    CPolynomial.toPoly_one]
  have hd : CPolynomial.toPoly μ ∣ CPolynomial.toPoly x - 1 := by
    rw [← AdjoinRoot.mk_eq_mk]
    rw [ev_apply] at h
    rw [h, map_one]
  rw [Polynomial.modByMonic_eq_of_dvd_sub hμ hd, (Polynomial.modByMonic_eq_self_iff hμ).2]
  rw [Polynomial.degree_one]
  exact Polynomial.natDegree_pos_iff_degree_pos.1 hdeg

/-- **The Hensel conjuncts of `checkPlace` for the extended witness** (`k ≥ 1`): the computed `G`
vanishes below `M + k`, and its `t^{M+k}` coefficient has the root `z0′` with derivative times
`dinv` equal to `1`. -/
lemma extW_hensel (hμ : (CPolynomial.toPoly w.μ).Monic) (hdeg : 0 < (CPolynomial.toPoly w.μ).natDegree)
    (Ft : (PowerSeries (Kμ w.μ))[X]) (hF : fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * Ft)
    (Z : PowerSeries (Kμ w.μ)) (hZ : Ft.eval Z = 0) (hZ0 : PowerSeries.constantCoeff Z = ev w.μ w.z0)
    (hdinv : (Ft.map PowerSeries.constantCoeff).derivative.eval (ev w.μ w.z0) * ev w.μ w.dinv = 1)
    (k : ℕ) (hk : 1 ≤ k) :
    let w' := extW w Z k
    let T' := max (w'.M + 1) (w'.ys.length + 1)
    (∀ s ∈ w'.G C T', ∀ j < w'.M, nred w'.μ (lget s j) = 0) ∧
    nred w'.μ ((List.range ((w'.G C T').map fun s => lget s w'.M).length).foldl
      (fun a i => a + lget ((w'.G C T').map fun s => lget s w'.M) i * w'.z0 ^ i) 0) = 0 ∧
    nred w'.μ ((List.range ((w'.G C T').map fun s => lget s w'.M).length).foldl
      (fun a (i : ℕ) => a + pCK (i : K) * lget ((w'.G C T').map fun s => lget s w'.M) i * w'.z0 ^ (i - 1)) 0 *
        w'.dinv) = 1 := by
  intro w' T'
  obtain ⟨R, hR⟩ := fPS_extW_struct (C := C) Ft hF Z hZ k
  set D := Ft.derivative.eval Z with hDdef
  set P : (PowerSeries (Kμ w.μ))[X] := Polynomial.C D * (Polynomial.X - Polynomial.C (wtail Z k)) +
    Polynomial.C (PowerSeries.X ^ k) * R with hPdef
  have hfw : fPS C w' = Polynomial.C (PowerSeries.X ^ (w.M + k)) * P := hR
  have hMT : w.M + k < T' := by show w.M + k < max (w.M + k + 1) _; omega
  have happ : ZApprox w.μ T' (w'.G C T') (fPS C w') := zapprox_G C w' hμ T'
  -- the computed `t^{M+k}` coefficients are those of `P mod t`
  set hZ' := (w'.G C T').map fun s => lget s w'.M with hZ'def
  have hbar : ∀ i, (P.map PowerSeries.constantCoeff).coeff i = ev w.μ (lget hZ' i) := by
    intro i
    rw [Polynomial.coeff_map, hZ'def, lget_map_lget]
    show _ = ev w.μ (lget (zget (w'.G C T') i) (w.M + k))
    rw [happ i (w.M + k) hMT, hfw, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [le_refl, ite_true, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  have hbar0 : ∀ i, hZ'.length ≤ i → (P.map PowerSeries.constantCoeff).coeff i = 0 := fun i hi => by
    rw [hbar, lget_eq_zero hi, map_zero]
  -- `P mod t = D(0)·(X − Z_k)`
  have hWk : PowerSeries.constantCoeff (wtail Z k) = ev w.μ w'.z0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, wtail, PowerSeries.coeff_mk, zero_add]
    exact (ev_liftK w.μ _).symm
  have hPbar : P.map PowerSeries.constantCoeff = Polynomial.C (PowerSeries.constantCoeff D) *
      (Polynomial.X - Polynomial.C (ev w.μ w'.z0)) := by
    rw [hPdef, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hWk, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by omega), map_zero, zero_mul, add_zero]
  have hD : PowerSeries.constantCoeff D * ev w.μ w.dinv = 1 := by
    rw [← hdinv, hDdef, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, Polynomial.derivative_map, hZ0]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs j hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hz : zget (w'.G C T') i = (w'.G C T')[i] := by
      simp [zget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [← hz]
    rw [← ev_nred_eq_zero hμ, ev_nred hμ]
    show ev w.μ (lget (zget (w'.G C T') i) j) = 0
    rw [happ i j (by show j < T'; exact lt_trans hj (by show w.M + k < T'; exact hMT)), hfw,
      Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [show ¬ (w.M + k ≤ j) by exact Nat.not_le.2 hj, ite_false]
  · rw [← ev_nred_eq_zero hμ, ev_nred hμ]
    show ev w.μ _ = 0
    rw [foldl_add_range, zero_add, map_sum]
    simp only [map_mul, map_pow, ← hbar]
    rw [← eval_eq_sum_of_coeff _ _ hbar0, hPbar]
    simp
  · apply nred_eq_one hμ hdeg
    show ev w.μ _ = 1
    rw [map_mul, foldl_add_range, zero_add, map_sum]
    simp only [map_mul, map_pow, ev_pC, map_natCast, ← hbar]
    have : ∑ i ∈ Finset.range hZ'.length, (i : Kμ w.μ) * (P.map PowerSeries.constantCoeff).coeff i *
        ev w.μ w'.z0 ^ (i - 1) = ∑ i ∈ Finset.range hZ'.length,
          (P.map PowerSeries.constantCoeff).coeff i * i * ev w.μ w'.z0 ^ (i - 1) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← derivative_eval_eq_sum_of_coeff _ _ hbar0, hPbar]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, mul_one, Polynomial.eval_C]
    exact hD

end NewHensel

section PlaceConj

variable {C : Curve K} {B : OrderBasis K} {w : (PlaceWK K W)} (hμ : (CPolynomial.toPoly w.μ).Monic)
  (Z : PowerSeries (Kμ w.μ)) (k : ℕ)

include hμ in
/-- The denominator reading is unchanged when it lies below the old precision. -/
lemma extW_den_sord (u : List (Poly K))
    (h : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 < w.ys.length) :
    sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1))
      ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) u).2 =
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 := by
  have hT : (extW w Z k).M + 1 = w.M + k + 1 := rfl
  have hN := extW_ys_length (w := w) Z k
  exact sord_eq_of_approx hμ (approx_den_old hμ _ u) (approx_den_new hμ Z k _ u) (by omega) (by omega)
    (by omega) (by omega)

include hμ in
/-- **The uniformizer conjunct** for the extended witness. -/
lemma extW_unif
    (h : sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1 < w.ys.length ∧
    sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1) :
    let w' := extW w Z k
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.unif).2 + 1 < w'.ys.length ∧
    sord w'.μ (max (w'.M + 1) (w'.ys.length + 1)) (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.unif).1 =
      sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
        (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.unif).2 + 1 := by
  intro w'
  obtain ⟨h1, h2⟩ := h
  have hd := extW_den_sord (C := C) (B := B) hμ Z k w.unif (by omega)
  have hN := extW_ys_length (w := w) Z k
  have hn : sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1))
      ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) w.unif).1 =
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1 :=
    sord_eq_of_approx hμ (approx_num_old hμ Z (by omega) w.unif) (approx_num_new hμ Z k (by omega) w.unif)
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · show sord w.μ _ _ + 1 < (extW w Z k).ys.length
    rw [hd]; omega
  · show sord w.μ _ _ = sord w.μ _ _ + 1
    rw [hd, hn, h2]

include hμ in
/-- **The residue-generator conjunct** for the extended witness. -/
lemma extW_resgen
    (h : (sord w.μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2 < w.ys.length ∧
      sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).1 ≥
        sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) ∧
    nred w.μ (lget (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).1
        (sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) -
      pXK * lget (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2
        (sord w.μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.resgen).2)) = 0) :
    let w' := extW w Z k
    (sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
      (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.resgen).2 < w'.ys.length ∧
      sord w'.μ (max (w'.M + 1) (w'.ys.length + 1)) (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.resgen).1 ≥
        sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
          (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.resgen).2) ∧
    nred w'.μ (lget (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.resgen).1
        (sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
          (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.resgen).2) -
      pXK * lget (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.resgen).2
        (sord w'.μ (max (w'.M + 1) (w'.ys.length + 1))
          (w'.elemSeries C B (max (w'.M + 1) (w'.ys.length + 1)) w'.resgen).2)) = 0 := by
  intro w'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hd := extW_den_sord (C := C) (B := B) hμ Z k w.resgen h1
  have hN := extW_ys_length (w := w) Z k
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show sord w.μ _ _ < (extW w Z k).ys.length
    rw [hd]; omega
  · show sord w.μ _ _ ≥ sord w.μ _ _
    rw [hd]
    refine sord_ge_of_approx hμ (approx_num_old (T := max (w.M + 1) (w.ys.length + 1)) hμ Z (by omega) w.resgen)
      (approx_num_new (T := max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) hμ Z k
        (by rw [extW_ys_length]; omega) w.resgen) h2 h1.le
      (le_trans h1.le (Nat.le_add_right _ _)) (le_trans h1.le ?_)
    show w.ys.length ≤ max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)
    omega
  · show nred w.μ _ = 0
    rw [hd]
    refine nred_resgen_of_approx hμ (approx_num_old (T := max (w.M + 1) (w.ys.length + 1)) hμ Z (by omega) w.resgen)
      (approx_num_new (T := max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) hμ Z k
        (by rw [extW_ys_length]; omega) w.resgen) (approx_den_old hμ _ w.resgen)
      (approx_den_new hμ Z k _ w.resgen) h1 (lt_of_lt_of_le h1 (Nat.le_add_right _ _))
      (lt_of_lt_of_le h1 (by omega)) (lt_of_lt_of_le h1 ?_) h3
    show w.ys.length ≤ max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)
    omega

end PlaceConj

section Assemble

variable {C : Curve K} {B : OrderBasis K} {π : (Poly K)}

/-- **A checked witness extends:** for `k ≥ 1`, some Hensel root `Z` (the old witness's) makes
`extW w Z k` pass `checkPlace` too. -/
theorem checkPlace_extW {w : (PlaceWK K W)} (h : checkPlaceK S C B π w = true) (k : ℕ) (hk : 1 ≤ k) :
    ∃ Z : PowerSeries (Kμ w.μ), checkPlaceK S C B π (extW w Z k) = true := by
  have pc := placeCheck_of h
  have hirr := S.sound _ _ pc.μIrr
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨hirr⟩
  have hμ := monic_of_lc pc.μlc
  have hdeg := Irreducible.natDegree_pos hirr
  simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hπ, hμI⟩, he⟩, hα⟩, hc⟩, hNM⟩, hG⟩, hu⟩, hr⟩ := h
  obtain ⟨Ft, hF, h₁, h₂⟩ := hensel_data (C := C) hμ (T := max (w.M + 1) (w.ys.length + 1))
    (by omega) hG.1 hG.2.1 hG.2.2
  obtain ⟨Z, hZ, hZ0⟩ := hensel_root_Ft Ft h₁ h₂
  refine ⟨Z, ?_⟩
  simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hπ, hμI⟩, he⟩, hα⟩, hc⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp; omega
  · exact extW_hensel (C := C) hμ hdeg Ft hF Z hZ hZ0 h₂ k hk
  · exact extW_unif (C := C) (B := B) hμ Z k hu
  · exact extW_resgen (C := C) (B := B) hμ Z k hr

end Assemble

section SepReadings

variable {C : Curve K} {B : OrderBasis K} {w : (PlaceWK K W)} (hμ : (CPolynomial.toPoly w.μ).Monic)
  (Z : PowerSeries (Kμ w.μ)) (k : ℕ) (u : List (Poly K))


include hμ in
/-- A separator's reading "in `Pᵢ`" transfers to the extended witness. -/
lemma extW_sepI (h1 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 + 1 < w.ys.length)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 < sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1) :
    sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) u).2 + 1 < (extW w Z k).ys.length ∧
    sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) u).2 < sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) u).1 := by
  have hd := extW_den_sord (C := C) (B := B) hμ Z k u (by omega)
  have hN := extW_ys_length (w := w) Z k
  rw [hd]
  refine ⟨by omega, ?_⟩
  refine sord_ge_of_approx hμ (approx_num_old (T := (max (w.M + 1) (w.ys.length + 1))) hμ Z (by omega) u)
    (approx_num_new (T := (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1))) hμ Z k (by rw [hN]; omega) u) h2 (by omega) (by omega) ?_
  show _ ≤ max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)
  omega

include hμ in
/-- A separator's reading "a unit at `Pⱼ`" transfers to the extended witness. -/
lemma extW_sepJ (h1 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2 < w.ys.length)
    (h2 : sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).1 = sord w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) u).2) :
    sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) u).2 < (extW w Z k).ys.length ∧
    sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) u).1 = sord w.μ (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) ((extW w Z k).elemSeries C B (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)) u).2 := by
  have hd := extW_den_sord (C := C) (B := B) hμ Z k u h1
  have hN := extW_ys_length (w := w) Z k
  rw [hd]
  refine ⟨by omega, ?_⟩
  rw [← h2]
  refine sord_eq_of_approx hμ (approx_num_old (T := (max (w.M + 1) (w.ys.length + 1))) hμ Z (by omega) u)
    (approx_num_new (T := (max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1))) hμ Z k (by rw [hN]; omega) u) (by omega) (by omega) (by omega) ?_
  show _ < max ((extW w Z k).M + 1) ((extW w Z k).ys.length + 1)
  omega

end SepReadings

section Fibre

variable {C : Curve K} {B : OrderBasis K}

open Classical in
variable (S) in
/-- The extension of a witness by `k` coefficients (its own if no Hensel root fits; never, for a
checked witness and `k ≥ 1`). -/
noncomputable def extend (C : Curve K) (B : OrderBasis K) (π : (Poly K)) (w : (PlaceWK K W)) (k : ℕ) : (PlaceWK K W) :=
  if h : ∃ Z : PowerSeries (Kμ w.μ), checkPlaceK S C B π (extW w Z k) = true then
    extW w (Classical.choose h) k else w

lemma extend_spec {π : (Poly K)} {w : (PlaceWK K W)} (h : checkPlaceK S C B π w = true) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Z : PowerSeries (Kμ w.μ), extend S C B π w k = extW w Z k ∧
      checkPlaceK S C B π (extW w Z k) = true := by
  have hex := checkPlace_extW (C := C) (B := B) h k hk
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  rw [extend, dite_eq_left_of_eq_true (eq_true hex)]

lemma extend_ys_length {π : (Poly K)} {w : (PlaceWK K W)} (h : checkPlaceK S C B π w = true) {k : ℕ} (hk : 1 ≤ k) :
    (extend S C B π w k).ys.length = w.ys.length + k := by
  obtain ⟨Z, hZ, -⟩ := extend_spec h hk
  rw [hZ, extW_ys_length]

lemma mem_fibrePairs {r : ℕ} {x : ℕ × ℕ} (h : x ∈ fibrePairs r) : x.1 < x.2 ∧ x.2 < r := by
  simp only [fibrePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at h
  obtain ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩ := h
  exact ⟨hij, hj⟩

/-- **A checked fibre re-witnessed by extension** (old `π`, old `sep`) passes `checkFibre`. -/
theorem checkFibre_extend [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {fw : (FibreWK K W)} (h : checkFibreK S C B fw = true) {k : ℕ} (hk : 1 ≤ k) :
    checkFibreK S C B (repFibre fw (some (fw.places.map fun w => extend S C B fw.π w k))) = true := by
  have hspec := checkFibre_spec h
  obtain ⟨hpl, hsum, hlen, hsep⟩ := hspec
  have hdeg : ∀ w ∈ fw.places, w.μ.natDegree % fw.π.natDegree = 0 := by
    simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact fun w hw => (h.1.1.1 w hw).2
  -- each extension is `extW w Z k` with the same `μ`, `e`
  have hext : ∀ w ∈ fw.places, ∃ Z : PowerSeries (Kμ w.μ), extend S C B fw.π w k = extW w Z k ∧
      checkPlaceK S C B fw.π (extW w Z k) = true := fun w hw => extend_spec (hpl w hw) hk
  have hμe : ∀ w ∈ fw.places, (extend S C B fw.π w k).μ = w.μ ∧ (extend S C B fw.π w k).e = w.e :=
    fun w hw => by obtain ⟨Z, hZ, -⟩ := hext w hw; rw [hZ]; exact ⟨rfl, rfl⟩
  have hlen' : (fw.places.map fun w => extend S C B fw.π w k).length = fw.places.length := by simp
  simp only [checkFibreK, repFibre, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro w' hw'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨Z, hZ, hc⟩ := hext w hw
    refine ⟨by rw [hZ]; exact hc, ?_⟩
    rw [(hμe w hw).1]; exact hdeg w hw
  · rw [List.map_map, ← hsum]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    simp only [Function.comp_apply, (hμe w hw).1, (hμe w hw).2]
  · rw [hlen']; exact hlen
  · intro x hx
    rw [hlen'] at hx
    have hx' := hsep x hx
    obtain ⟨hij, hjr⟩ := mem_fibrePairs (List.of_mem_zip hx).1
    have hir : x.1.1 < fw.places.length := by omega
    have gi : (fw.places.map fun w => extend S C B fw.π w k).getD x.1.1 default =
        extend S C B fw.π (fw.places.getD x.1.1 default) k := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]
    have gj : (fw.places.map fun w => extend S C B fw.π w k).getD x.1.2 default =
        extend S C B fw.π (fw.places.getD x.1.2 default) k := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
    simp only [gi, gj]
    have hmi : fw.places.getD x.1.1 default ∈ fw.places := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]
    have hmj : fw.places.getD x.1.2 default ∈ fw.places := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
    obtain ⟨Zi, hZi, hci⟩ := hext _ hmi
    obtain ⟨Zj, hZj, hcj⟩ := hext _ hmj
    have hμi := monic_of_lc (placeCheck_of (hpl _ hmi)).μlc
    have hμj := monic_of_lc (placeCheck_of (hpl _ hmj)).μlc
    rw [hZi, hZj]
    obtain ⟨⟨⟨hi1, hi2⟩, hj1⟩, hj2⟩ := hx'
    obtain ⟨n1, n2⟩ := extW_sepI (C := C) (B := B) hμi Zi k x.2 hi1 hi2
    obtain ⟨m1, m2⟩ := extW_sepJ (C := C) (B := B) hμj Zj k x.2 hj1 hj2
    simp only [decide_eq_true_eq]
    exact ⟨⟨⟨n1, n2⟩, m1⟩, m2⟩

end Fibre

section ExistsRep

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

variable (S) in
/-- The replacement extending every witness of `s` by `k` coefficients. -/
noncomputable def extRep (C : Curve K) (B Bi : OrderBasis K) (s : (WSuppK K W)) (k : ℕ) : (SRepK K W) :=
  ⟨s.fins.map fun fw => some (fw.places.map fun w => extend S C B fw.π w k),
   some (s.inf.places.map fun w => extend S C.atInf Bi s.inf.π w k)⟩

omit [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] in
lemma repS_extRep_fins (B Bi : OrderBasis K) (s : (WSuppK K W)) (k : ℕ) (i : ℕ) (hi : i < s.fins.length) :
    (repS s (extRep S C B Bi s k)).fins[i]'(by simpa [repS] using hi) =
      repFibre s.fins[i] (some (s.fins[i].places.map fun w => extend S C B s.fins[i].π w k)) := by
  simp [repS, extRep, List.getElem_mapIdx, List.getD_eq_getElem?_getD, hi]

/-- **C0-S3 (witnesses at every precision).** A checked support can be re-witnessed, keeping
`π` and `sep`, with every place witness at least `N₀` long. -/
theorem exists_rep (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) (hs : checkSuppK S C B mc Bi mci s = true) (N₀ : ℕ) :
    ∃ r : (SRepK K W), checkSuppK S C B mc Bi mci (repS s r) = true ∧ precAtLeast (repS s r) N₀ = true := by
  obtain ⟨hB, hBi, hf, hi, hX, -⟩ := checkSupp_spec C hs
  have hπ := repS_map_π s (extRep S C B Bi s (N₀ + 1))
  have hlen : (repS s (extRep S C B Bi s (N₀ + 1))).fins.length = s.fins.length := by simp [repS]
  have hinf : (repS s (extRep S C B Bi s (N₀ + 1))).inf =
      repFibre s.inf (some (s.inf.places.map fun w => extend S C.atInf Bi s.inf.π w (N₀ + 1))) := rfl
  refine ⟨extRep S C B Bi s (N₀ + 1), ?_, ?_⟩
  · have hs' := hs
    simp only [checkSuppK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq] at hs' ⊢
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hd⟩ := hs'
    refine ⟨⟨⟨⟨⟨hB, hBi⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro fw' hfw'
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [repS_extRep_fins B Bi s (N₀ + 1) i hi'']
      exact checkFibre_extend (hf _ (List.getElem_mem _)) (by omega)
    · rw [hinf]
      exact checkFibre_extend hi (by omega)
    · rw [hinf, repFibre_π]; exact hX
    · intro i hi' j hj'
      have := hd i (by simpa [repS] using hi') j (by simpa [repS] using hj')
      rcases this with h | h
      · exact Or.inl h
      · right
        rw [hπ]; exact h
  · simp only [precAtLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun fw' hfw' w' hw' => ?_, fun w' hw' => ?_⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw'
      have hi'' : i < s.fins.length := by omega
      rw [repS_extRep_fins B Bi s (N₀ + 1) i hi''] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (checkFibre_spec (hf _ (List.getElem_mem hi''))).1 w hw
      rw [extend_ys_length hc (by omega)]; omega
    · rw [hinf] at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have hc := (checkFibre_spec hi).1 w hw
      rw [extend_ys_length hc (by omega)]; omega

end ExistsRep

end Risch.GC.K
