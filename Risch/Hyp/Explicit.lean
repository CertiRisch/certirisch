import Risch.Hyp.Places
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Reverse
import Risch.Algebraic.Generic.Hyp.Explicit

/-!
# ADR 0011 S2: the explicit places of `y² = P`

All expansions go through one ring hom `κ : C[X] → C((t))`, `X ↦ t` (`kap`):
- at `x = α + t`, a polynomial `p` expands to `κ(taylor α p)`;
- at `x = t⁻¹`, to `κ(reverse p)·t^{−deg p}`;
- `t ↦ t²` (`sq2`, Mathlib's `embDomainRingHom`) gives the ramified places.
Square roots of power series with a nonzero constant term exist (Hensel: `C⟦X⟧` is
`(X)`-adically complete; `C` algebraically closed), so every needed `yp` is explicit up to sign.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial Laurent HahnSeries

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-! ## Orders -/


/-! ## Square roots of power series -/

/-- A power series with a nonzero constant term has a square root. -/
lemma exists_sqrt_ps (G : PowerSeries C) (hG : PowerSeries.constantCoeff G ≠ 0) :
    ∃ H : PowerSeries C, H ^ 2 = G ∧ PowerSeries.constantCoeff H ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff G) two_pos
  have hr0 : r ≠ 0 := by rintro rfl; apply hG; rw [← hr]; ring
  let f : (PowerSeries C)[X] := X ^ 2 - Polynomial.C G
  have hm : f.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hI : f.eval (PowerSeries.C r) ∈ Ideal.span {(PowerSeries.X : PowerSeries C)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hr]
  have hU : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries C)})
      (f.derivative.eval (PowerSeries.C r))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [f, hr0]
  obtain ⟨H, hH, -⟩ := HenselianRing.is_henselian f hm _ hI hU
  have hH2 : H ^ 2 = G := by
    have := hH.eq_zero
    simp only [f, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  refine ⟨H, hH2, fun h0 => hG ?_⟩
  rw [← hH2, map_pow, h0]; ring

/-- A chosen square root. -/
noncomputable def sqrtPS (G : PowerSeries C) (hG : PowerSeries.constantCoeff G ≠ 0) :
    PowerSeries C := (exists_sqrt_ps G hG).choose

lemma sqrtPS_sq (G : PowerSeries C) (hG : PowerSeries.constantCoeff G ≠ 0) :
    sqrtPS G hG ^ 2 = G := (exists_sqrt_ps G hG).choose_spec.1

lemma sqrtPS_constantCoeff (G : PowerSeries C) (hG : PowerSeries.constantCoeff G ≠ 0) :
    PowerSeries.constantCoeff (sqrtPS G hG) ≠ 0 := (exists_sqrt_ps G hG).choose_spec.2

/-! ## `κ`, the expansions at `α + t` and at `t⁻¹`, and `t ↦ t²` -/


/-- `t ↦ t²` on Laurent series. -/
noncomputable def sq2 : LaurentSeries C →+* LaurentSeries C :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
    (mul_right_injective₀ two_ne_zero) fun a b => by simp only [AddMonoidHom.coe_mulLeft]; omega

lemma sq2_coeff_odd (f : LaurentSeries C) {n : ℤ} (hn : Odd n) : (sq2 f).coeff n = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, hm⟩
  obtain ⟨k, rfl⟩ := hn
  simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, AddMonoidHom.coe_mulLeft] at hm
  omega

lemma sq2_T : sq2 (T : LaurentSeries C) = T ^ 2 := by
  change HahnSeries.embDomain _ (HahnSeries.single 1 1) = _
  rw [HahnSeries.embDomain_single, T, single_pow]
  simp

/-! ## Derivatives of the parameters; expansions through `t ↦ t²` -/

lemma algebraMap_laurent (c : C) : algebraMap C (LaurentSeries C) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]


lemma ld_pow (f : LaurentSeries C) (n : ℕ) : ld (f ^ n) = n * f ^ (n - 1) * ld f := by
  induction n with
  | zero => rw [pow_zero, ld_one]; simp
  | succ n ih =>
    rw [pow_succ, ld_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

lemma ld_T_inv : ld (T⁻¹ : LaurentSeries C) = -(T⁻¹) ^ 2 := by
  rw [ld_inv T_ne_zero, ld_T, inv_pow, div_eq_mul_inv, neg_mul, one_mul]

lemma sq2_algebraMap (c : C) : sq2 (algebraMap C (LaurentSeries C) c) = algebraMap C _ c := by
  rw [algebraMap_laurent]
  exact HahnSeries.embDomainRingHom_C

lemma sq2_injective : Function.Injective (sq2 (C := C)) := (sq2 (C := C)).injective

lemma aeval_sq2 (s : LaurentSeries C) (p : C[X]) :
    Polynomial.aeval (sq2 s) p = sq2 (Polynomial.aeval s p) := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  ext c; simp [sq2_algebraMap]

lemma isTransc_sq2 {s : LaurentSeries C} (hs : IsTransc s) : IsTransc (sq2 s) := fun p hp => by
  rw [aeval_sq2, ne_eq, map_eq_zero_iff _ sq2_injective]
  exact hs p hp

lemma expand_sq2 {s : LaurentSeries C} (hs : IsTransc s) (g : RatFunc C) :
    expand (sq2 s) (isTransc_sq2 hs) g = sq2 (expand s hs g) := by
  have h : expand (sq2 s) (isTransc_sq2 hs) = sq2.comp (expand s hs) :=
    Risch.G0.ringHom_ext_RF (fun c => by simp [expand_C, sq2_algebraMap])
      (by simp [expand_X])
  rw [h, RingHom.comp_apply]

lemma ld_sq2_shift (α : C) :
    ld (sq2 (algebraMap C (LaurentSeries C) α + T)) = 2 * T := by
  rw [map_add, sq2_algebraMap, sq2_T, ld_add, ld_C, zero_add, ld_pow, ld_T]
  norm_num

lemma ld_sq2_inv : ld (sq2 (T⁻¹ : LaurentSeries C)) = -2 * (T⁻¹) ^ 3 := by
  have hT := T_ne_zero (C := C)
  rw [map_inv₀, sq2_T, ld_inv (pow_ne_zero 2 hT), ld_pow, ld_T, inv_pow]
  field_simp
  ring

/-! ## The explicit places -/

/-- `P` over `C`. -/
noncomputable def Pk (inp : HypInput) : C[X] := (numQ inp.P).map (algebraMap ℚ C)

/-- The sign change of a place (the other root `−yp`). -/
def Place.neg {inp : HypInput} (p : Place inp C) : Place inp C :=
  ⟨p.s, p.hs, -p.yp, by rw [neg_sq, p.hy]⟩


section Places

variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
include hc

lemma Pc_eq' : Pc (C := C) inp = algebraMap C[X] (RatFunc C) (Pk inp) := Pc_eq hc

lemma Pk_separable : (Pk (C := C) inp).Separable := (checkCurve_separable hc C).1

lemma Pk_natDegree : 3 ≤ (Pk (C := C) inp).natDegree := (checkCurve_separable hc C).2

lemma Pk_ne_zero : Pk (C := C) inp ≠ 0 := by
  intro h; have := Pk_natDegree (C := C) hc; rw [h, natDegree_zero] at this; omega

/-- **Places over `x = α`, `P(α) ≠ 0`**: `x = α + t`, `y = √P(α + t)`. -/
noncomputable def place1 (α : C) (hα : (Pk (C := C) inp).eval α ≠ 0) : Place inp C :=
  have hG : PowerSeries.constantCoeff ((taylor α (Pk inp) : C[X]) : PowerSeries C) ≠ 0 := by
    rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα
  ⟨algebraMap C _ α + T, isTransc_shift α, HahnSeries.ofPowerSeries ℤ C (sqrtPS _ hG), by
    rw [Pc_eq' hc, expand_algebraMap, aeval_shift, kap_eq, ← map_pow, sqrtPS_sq]⟩

/-- The cofactor at a root: `P = (X − α)·Q`. -/
noncomputable def cofac (inp : HypInput) (α : C) : C[X] := Pk inp /ₘ (X - Polynomial.C α)

lemma cofac_mul {α : C} (hα : (Pk (C := C) inp).eval α = 0) :
    (X - Polynomial.C α) * cofac inp α = Pk inp :=
  (mul_divByMonic_eq_iff_isRoot).mpr hα

lemma cofac_eval_ne {α : C} (hα : (Pk (C := C) inp).eval α = 0) : (cofac inp α).eval α ≠ 0 := by
  intro h0
  have hdvd : (X - Polynomial.C α) * (X - Polynomial.C α) ∣ Pk (C := C) inp := by
    rw [← cofac_mul hc hα]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr h0)
  exact not_isUnit_X_sub_C α ((Pk_separable hc).squarefree _ hdvd)

lemma kap_taylor_Pk_root {α : C} (hα : (Pk (C := C) inp).eval α = 0) :
    kap (taylor α (Pk (C := C) inp)) = T * kap (taylor α (cofac inp α)) := by
  rw [← cofac_mul hc hα, taylor_mul, map_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    kap, aeval_X]

lemma cofac_hG {α : C} (hα : (Pk (C := C) inp).eval α = 0) :
    PowerSeries.constantCoeff ((taylor α (cofac inp α) : C[X]) : PowerSeries C) ≠ 0 := by
  rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact cofac_eval_ne hc hα

/-- **Places over a root `α` of `P`**: `x = α + t²`, `y = t·√Q(α + t²)`. -/
noncomputable def place2 (α : C) (hα : (Pk (C := C) inp).eval α = 0) : Place inp C :=
  have hG := cofac_hG hc hα
  ⟨sq2 (algebraMap C _ α + T), isTransc_sq2 (isTransc_shift α),
    T * sq2 (HahnSeries.ofPowerSeries ℤ C (sqrtPS _ hG)), by
    rw [Pc_eq' hc, expand_sq2 (isTransc_shift α), expand_algebraMap, aeval_shift,
      kap_taylor_Pk_root hc hα, kap_eq,
      mul_pow, ← map_pow, ← map_pow, sqrtPS_sq, map_mul, sq2_T]⟩

lemma revG_constantCoeff :
    PowerSeries.constantCoeff ((reverse (Pk (C := C) inp) : C[X]) : PowerSeries C) ≠ 0 := by
  rw [ofPS_coe_constantCoeff, coeff_zero_reverse, ne_eq, Polynomial.leadingCoeff_eq_zero]
  exact Pk_ne_zero hc

lemma expand_inv_Pc :
    expand T⁻¹ isTransc_inv (Pc (C := C) inp) =
      HahnSeries.ofPowerSeries ℤ C ((reverse (Pk (C := C) inp) : C[X]) : PowerSeries C) *
        (T⁻¹) ^ (Pk (C := C) inp).natDegree := by
  rw [Pc_eq' hc, expand_algebraMap, aeval_inv, kap_eq]

/-- **The place over `∞`, `deg P` odd**: `x = t⁻²`, `y = t^{−d}·√(rev P)(t²)`. -/
noncomputable def place3 : Place inp C :=
  ⟨sq2 T⁻¹, isTransc_sq2 isTransc_inv,
    (T⁻¹) ^ (Pk (C := C) inp).natDegree *
      sq2 (HahnSeries.ofPowerSeries ℤ C (sqrtPS _ (revG_constantCoeff hc))), by
    rw [expand_sq2 isTransc_inv, expand_inv_Pc hc, mul_pow, ← map_pow, ← map_pow, sqrtPS_sq, map_mul, map_pow,
      map_inv₀, sq2_T, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    ring⟩

end Places

/-! ## `c dx/y` has no residue at the places over finite points and at a ramified `∞` -/

lemma res_sq2 (f : LaurentSeries C) : Laurent.res (sq2 f) = 0 :=
  sq2_coeff_odd f ⟨-1, by norm_num⟩

lemma ofPS_div {A H : PowerSeries C} (hH : PowerSeries.constantCoeff H ≠ 0) :
    HahnSeries.ofPowerSeries ℤ C A / HahnSeries.ofPowerSeries ℤ C H =
      HahnSeries.ofPowerSeries ℤ C (A * H⁻¹) := by
  have h1 : HahnSeries.ofPowerSeries ℤ C H * HahnSeries.ofPowerSeries ℤ C H⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel H hH, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma iota_poly {cp : Lvl 0} (hp : isPoly cp = true) :
    iota (C := C) cp = algebraMap C[X] (RatFunc C) ((numQ cp).map (algebraMap ℚ C)) :=
  iota_algebraMap _ (toRF_of_isPoly hp)


section Residues

variable {L : Type u} [Field L] [Differential L] [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
include hc

/-- The source `c/y` at a place, for a polynomial `c`. -/
lemma Place.phi_cy (p : Place inp C) (cp : Lvl 0) :
    p.phi hc R (R.ev cp / R.y) = expand p.s p.hs (iota cp) / p.yp := by
  rw [map_div₀, R.ev_eq, Place.phi_psi, Place.phi_y]

/-- At `x = α + t` (`P(α) ≠ 0`), `c dx/y` has no residue. -/
lemma res_place1 (α : C) (hα : (Pk (C := C) inp).eval α ≠ 0) {cp : Lvl 0} (hp : isPoly cp = true) :
    (place1 hc α hα).res hc R (R.ev cp / R.y) = 0 := by
  rw [Place.res, Place.phi_cy]
  simp only [place1]
  rw [iota_poly hp, expand_algebraMap, aeval_shift, kap_eq, ld_shift, mul_one,
    ofPS_div (sqrtPS_constantCoeff _ _)]
  exact Laurent.res_coe _

/-- At `x = α + t²` (`P(α) = 0`), `c dx/y` has no residue (it is even in `t`). -/
lemma res_place2 (α : C) (hα : (Pk (C := C) inp).eval α = 0) (cp : Lvl 0) :
    (place2 hc α hα).res hc R (R.ev cp / R.y) = 0 := by
  rw [Place.res, Place.phi_cy]
  simp only [place2]
  rw [expand_sq2 (isTransc_shift α), ld_sq2_shift]
  have hT := T_ne_zero (C := C)
  have e : sq2 (expand (algebraMap C (LaurentSeries C) α + T) (isTransc_shift α) (iota cp)) /
      (T * sq2 (HahnSeries.ofPowerSeries ℤ C (sqrtPS _ (cofac_hG hc hα)))) * (2 * T) =
      sq2 (2 * (expand (algebraMap C (LaurentSeries C) α + T) (isTransc_shift α) (iota cp) /
        HahnSeries.ofPowerSeries ℤ C (sqrtPS _ (cofac_hG hc hα)))) := by
    rw [map_mul, map_div₀, map_ofNat]
    field_simp
  rw [e, res_sq2]

/-- At the ramified `∞` (`deg P` odd), `c dx/y` has no residue (it is even in `t`). -/
lemma res_place3 (hodd : Odd (Pk (C := C) inp).natDegree) (cp : Lvl 0) :
    (place3 hc).res hc R (R.ev cp / R.y) = 0 := by
  rw [Place.res, Place.phi_cy]
  simp only [place3]
  rw [expand_sq2 isTransc_inv, ld_sq2_inv]
  have hT := T_ne_zero (C := C)
  obtain ⟨k, hk⟩ : ∃ k, (Pk (C := C) inp).natDegree = 2 * k + 3 := by
    obtain ⟨j, hj⟩ := hodd
    have := Pk_natDegree (C := C) hc
    exact ⟨j - 1, by omega⟩
  set E := expand (C := C) T⁻¹ isTransc_inv (iota cp)
  set H := HahnSeries.ofPowerSeries ℤ C (sqrtPS _ (revG_constantCoeff (C := C) (inp := inp) hc))
  have hH : H ≠ 0 := by
    intro h0
    apply sqrtPS_constantCoeff _ (revG_constantCoeff (C := C) (inp := inp) hc)
    rw [show sqrtPS _ _ = 0 from HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)]
    simp
  have e : sq2 E / ((T⁻¹) ^ (Pk (C := C) inp).natDegree * sq2 H) * (-2 * (T⁻¹) ^ 3) =
      sq2 (-2 * T ^ k * (E / H)) := by
    rw [hk, map_mul, map_mul, map_div₀, map_pow, sq2_T, map_neg, map_ofNat]
    have : sq2 H ≠ 0 := (_root_.map_ne_zero _).mpr hH
    simp only [inv_pow]
    field_simp
    ring
  rw [e, res_sq2]

end Residues

end Risch.Hyp
