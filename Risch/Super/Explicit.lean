import Risch.Super.Places
import Risch.Hyp.Units

/-!
# ADR 0019 S2: the explicit places of `yⁿ = T`

All expansions go through stage 2a's `κ : C[X] → C((t))` and the substitution `t ↦ tⁿ` (`powN`):
- over `x = α`, `T(α) ≠ 0`: `x = α + tⁿ`, `y = H(tⁿ)` with `Hⁿ = T(α + t)` (`placeA`);
- over a root `α` of `T`: `x = α + tⁿ`, `y = t·H(tⁿ)` with `Hⁿ = Q(α + t)`, `T = (X − α)·Q`
  (`placeR`);
- over `∞`: `x = t^{−n}`, `y = t^{−d}·H(tⁿ)` with `Hⁿ = (rev T)(t)` (`placeI`).
These are the scope note's uniform expansions; not all are true places (the interface does not need
it). `n`-th roots of power series with a nonzero constant term exist (Hensel; `C` algebraically
closed of characteristic 0).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial Laurent

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-! ## `n`-th roots of power series -/

/-- A power series with a nonzero constant term has an `n`-th root (`n ≥ 1`). -/
lemma exists_root_ps {n : ℕ} (hn : 0 < n) (G : PowerSeries C)
    (hG : PowerSeries.constantCoeff G ≠ 0) :
    ∃ H : PowerSeries C, H ^ n = G ∧ PowerSeries.constantCoeff H ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff G) hn
  have hr0 : r ≠ 0 := by rintro rfl; apply hG; rw [← hr, zero_pow hn.ne']
  let f : (PowerSeries C)[X] := X ^ n - Polynomial.C G
  have hm : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hI : f.eval (PowerSeries.C r) ∈ Ideal.span {(PowerSeries.X : PowerSeries C)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hr]
  have hU : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries C)})
      (f.derivative.eval (PowerSeries.C r))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [f, derivative_X_pow, hr0, hn.ne']
  obtain ⟨H, hH, -⟩ := HenselianRing.is_henselian f hm _ hI hU
  have hHn : H ^ n = G := by
    have := hH.eq_zero
    simp only [f, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  refine ⟨H, hHn, fun h0 => hG ?_⟩
  rw [← hHn, map_pow, h0, zero_pow hn.ne']

/-- A chosen `n`-th root. -/
noncomputable def rootPS {n : ℕ} (hn : 0 < n) (G : PowerSeries C)
    (hG : PowerSeries.constantCoeff G ≠ 0) : PowerSeries C := (exists_root_ps hn G hG).choose

lemma rootPS_pow {n : ℕ} (hn : 0 < n) (G : PowerSeries C) (hG : PowerSeries.constantCoeff G ≠ 0) :
    rootPS hn G hG ^ n = G := (exists_root_ps hn G hG).choose_spec.1

lemma rootPS_constantCoeff {n : ℕ} (hn : 0 < n) (G : PowerSeries C)
    (hG : PowerSeries.constantCoeff G ≠ 0) : PowerSeries.constantCoeff (rootPS hn G hG) ≠ 0 :=
  (exists_root_ps hn G hG).choose_spec.2

/-! ## `t ↦ tⁿ` -/

/-- The order embedding `m ↦ n·m` of `ℤ`. -/
def mulEmb {n : ℕ} (hn : 0 < n) : ℤ ↪o ℤ :=
  ⟨⟨fun m => (n : ℤ) * m, mul_right_injective₀ (by exact_mod_cast hn.ne')⟩,
    fun {a b} => by
      simp only [Function.Embedding.coeFn_mk]
      exact mul_le_mul_iff_of_pos_left (by exact_mod_cast hn)⟩

/-- `t ↦ tⁿ` on Laurent series. -/
noncomputable def powN {n : ℕ} (hn : 0 < n) : LaurentSeries C →+* LaurentSeries C :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (n : ℤ))
    (mul_right_injective₀ (by exact_mod_cast hn.ne')) fun a b => by
      simp only [AddMonoidHom.coe_mulLeft]
      exact mul_le_mul_iff_of_pos_left (by exact_mod_cast hn)

lemma powN_apply {n : ℕ} (hn : 0 < n) (f : LaurentSeries C) :
    powN hn f = HahnSeries.embDomain (mulEmb hn) f := rfl

lemma powN_coeff_mul {n : ℕ} (hn : 0 < n) (f : LaurentSeries C) (m : ℤ) :
    (powN hn f).coeff (n * m) = f.coeff m := by
  rw [powN_apply]
  exact HahnSeries.embDomain_coeff (f := mulEmb hn)

lemma powN_coeff_not_dvd {n : ℕ} (hn : 0 < n) (f : LaurentSeries C) {e : ℤ} (he : ¬ (n : ℤ) ∣ e) :
    (powN hn f).coeff e = 0 := by
  rw [powN_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, hm⟩
  exact he ⟨m, hm.symm⟩

lemma powN_T {n : ℕ} (hn : 0 < n) : powN hn (T : LaurentSeries C) = T ^ n := by
  change HahnSeries.embDomain _ (HahnSeries.single 1 1) = _
  rw [HahnSeries.embDomain_single, T, HahnSeries.single_pow]
  simp

lemma powN_algebraMap {n : ℕ} (hn : 0 < n) (c : C) :
    powN hn (algebraMap C (LaurentSeries C) c) = algebraMap C _ c := by
  rw [algebraMap_laurent]
  exact HahnSeries.embDomainRingHom_C

lemma aeval_powN {n : ℕ} (hn : 0 < n) (s : LaurentSeries C) (p : C[X]) :
    Polynomial.aeval (powN hn s) p = powN hn (Polynomial.aeval s p) := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  ext c; simp [powN_algebraMap]

lemma isTransc_powN {n : ℕ} (hn : 0 < n) {s : LaurentSeries C} (hs : IsTransc s) :
    IsTransc (powN hn s) := fun p hp => by
  rw [aeval_powN]
  exact (_root_.map_ne_zero (powN hn)).mpr (hs p hp)

lemma expand_powN {n : ℕ} (hn : 0 < n) {s : LaurentSeries C} (hs : IsTransc s) (g : RatFunc C) :
    expand (powN hn s) (isTransc_powN hn hs) g = powN hn (expand s hs g) := by
  have h : expand (powN hn s) (isTransc_powN hn hs) = (powN hn).comp (expand s hs) :=
    Risch.G0.ringHom_ext_RF (fun c => by simp [Hyp.expand_C, powN_algebraMap])
      (by simp [Hyp.expand_X])
  rw [h, RingHom.comp_apply]

lemma order_powN {n : ℕ} (hn : 0 < n) {f : LaurentSeries C} (hf : f ≠ 0) :
    (powN hn f).order = n * f.order := by
  have hf2 : powN hn f ≠ 0 := (_root_.map_ne_zero _).mpr hf
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [powN_coeff_mul]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf
  · apply le_order_of hf2
    intro e he
    by_cases hd : (n : ℤ) ∣ e
    · obtain ⟨m, rfl⟩ := hd
      rw [powN_coeff_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by
        by_contra h; replace h := not_lt.mp h
        have : (n : ℤ) * f.order ≤ n * m := mul_le_mul_of_nonneg_left h (by positivity)
        omega)
    · exact powN_coeff_not_dvd hn f hd

/-! ## The explicit places -/

section Places

variable {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
include hc

lemma n_pos : 0 < inp.n := by have := n_ge hc; omega

/-- **Places over `x = α`, `T(α) ≠ 0`**: `x = α + tⁿ`, `y = H(tⁿ)`, `Hⁿ = T(α + t)`. -/
noncomputable def placeA (α : C) (hα : (Tk (C := C) inp).eval α ≠ 0) : SPlace inp C :=
  have hG : PowerSeries.constantCoeff ((taylor α (Tk inp) : C[X]) : PowerSeries C) ≠ 0 := by
    rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα
  ⟨powN (n_pos hc) (algebraMap C _ α + T), isTransc_powN (n_pos hc) (isTransc_shift α),
    powN (n_pos hc) (HahnSeries.ofPowerSeries ℤ C (rootPS (n_pos hc) _ hG)), by
    rw [Tc_eq hc, expand_powN _ (isTransc_shift α), expand_algebraMap, aeval_shift, kap_eq,
      ← map_pow, ← map_pow, rootPS_pow]⟩

/-- The cofactor at a root: `T = (X − α)·Q`. -/
noncomputable def cofacT (inp : SupInput) (α : C) : C[X] := Tk inp /ₘ (X - Polynomial.C α)

lemma cofacT_mul {α : C} (hα : (Tk (C := C) inp).eval α = 0) :
    (X - Polynomial.C α) * cofacT inp α = Tk inp :=
  (mul_divByMonic_eq_iff_isRoot).mpr hα

lemma cofacT_eval_ne {α : C} (hα : (Tk (C := C) inp).eval α = 0) :
    (cofacT inp α).eval α ≠ 0 := by
  intro h0
  have hdvd : (X - Polynomial.C α) * (X - Polynomial.C α) ∣ Tk (C := C) inp := by
    rw [← cofacT_mul hc hα]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr h0)
  exact not_isUnit_X_sub_C α ((Tk_separable hc).squarefree _ hdvd)

lemma kap_taylor_Tk_root {α : C} (hα : (Tk (C := C) inp).eval α = 0) :
    kap (taylor α (Tk (C := C) inp)) = T * kap (taylor α (cofacT inp α)) := by
  rw [← cofacT_mul hc hα, taylor_mul, map_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    kap, aeval_X]

lemma cofacT_hG {α : C} (hα : (Tk (C := C) inp).eval α = 0) :
    PowerSeries.constantCoeff ((taylor α (cofacT inp α) : C[X]) : PowerSeries C) ≠ 0 := by
  rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact cofacT_eval_ne hc hα

/-- **Places over a root `α` of `T`**: `x = α + tⁿ`, `y = t·H(tⁿ)`, `Hⁿ = Q(α + t)`. -/
noncomputable def placeR (α : C) (hα : (Tk (C := C) inp).eval α = 0) : SPlace inp C :=
  have hG := cofacT_hG hc hα
  ⟨powN (n_pos hc) (algebraMap C _ α + T), isTransc_powN (n_pos hc) (isTransc_shift α),
    T * powN (n_pos hc) (HahnSeries.ofPowerSeries ℤ C (rootPS (n_pos hc) _ hG)), by
    rw [Tc_eq hc, expand_powN _ (isTransc_shift α), expand_algebraMap, aeval_shift,
      kap_taylor_Tk_root hc hα, kap_eq,
      mul_pow, ← map_pow, ← map_pow, rootPS_pow, map_mul, powN_T]⟩

lemma revT_constantCoeff :
    PowerSeries.constantCoeff ((reverse (Tk (C := C) inp) : C[X]) : PowerSeries C) ≠ 0 := by
  rw [ofPS_coe_constantCoeff, coeff_zero_reverse, ne_eq, Polynomial.leadingCoeff_eq_zero]
  exact Tk_ne_zero hc

lemma expand_inv_Tc :
    expand T⁻¹ isTransc_inv (Tc (C := C) inp) =
      HahnSeries.ofPowerSeries ℤ C ((reverse (Tk (C := C) inp) : C[X]) : PowerSeries C) *
        (T⁻¹) ^ (Tk (C := C) inp).natDegree := by
  rw [Tc_eq hc, expand_algebraMap, aeval_inv, kap_eq]

/-- **Places over `∞`**: `x = t^{−n}`, `y = t^{−d}·H(tⁿ)`, `Hⁿ = (rev T)(t)`. -/
noncomputable def placeI : SPlace inp C :=
  ⟨powN (n_pos hc) T⁻¹, isTransc_powN (n_pos hc) isTransc_inv,
    (T⁻¹) ^ (Tk (C := C) inp).natDegree *
      powN (n_pos hc) (HahnSeries.ofPowerSeries ℤ C (rootPS (n_pos hc) _ (revT_constantCoeff hc))), by
    rw [expand_powN _ isTransc_inv, expand_inv_Tc hc, mul_pow, ← map_pow, ← map_pow, rootPS_pow, map_mul, map_pow,
      map_inv₀, powN_T, inv_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    ring⟩

end Places

/-! ## No poles -/

/-- `f` has no pole: no negative coefficients. -/
def NoPole (f : LaurentSeries C) : Prop := ∀ m : ℤ, m < 0 → f.coeff m = 0

lemma noPole_iff (f : LaurentSeries C) : NoPole f ↔ (f ≠ 0 → 0 ≤ f.order) := by
  constructor
  · intro h hf; exact order_nonneg_of h
  · intro h m hm
    by_cases hf : f = 0
    · rw [hf]; rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm (h hf))

lemma NoPole.res {f : LaurentSeries C} (h : NoPole f) : Laurent.res f = 0 := h (-1) (by norm_num)

lemma NoPole.mul {f g : LaurentSeries C} (hf : NoPole f) (hg : NoPole g) : NoPole (f * g) := by
  rw [noPole_iff] at hf hg ⊢
  intro h
  have hf0 : f ≠ 0 := left_ne_zero_of_mul h
  have hg0 : g ≠ 0 := right_ne_zero_of_mul h
  rw [HahnSeries.order_mul hf0 hg0]; have := hf hf0; have := hg hg0; omega

lemma NoPole.add {f g : LaurentSeries C} (hf : NoPole f) (hg : NoPole g) : NoPole (f + g) :=
  fun m hm => by rw [HahnSeries.coeff_add, hf m hm, hg m hm, add_zero]

lemma NoPole.neg {f : LaurentSeries C} (hf : NoPole f) : NoPole (-f) :=
  fun m hm => by rw [HahnSeries.coeff_neg, hf m hm, neg_zero]

lemma NoPole.pow {f : LaurentSeries C} (hf : NoPole f) (k : ℕ) : NoPole (f ^ k) := by
  induction k with
  | zero => intro m hm; rw [pow_zero, HahnSeries.coeff_one, if_neg (by omega)]
  | succ k ih => rw [pow_succ]; exact ih.mul hf

lemma noPole_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries C) (h : ∀ i ∈ s, NoPole (f i)) :
    NoPole (∑ i ∈ s, f i) := fun m hm => by
  rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi m hm

lemma noPole_ofPS (F : PowerSeries C) : NoPole (HahnSeries.ofPowerSeries ℤ C F) :=
  fun m hm => by rw [PowerSeries.coeff_coe, if_pos hm]

lemma noPole_algebraMap (a : C) : NoPole (algebraMap C (LaurentSeries C) a) := by
  rw [HahnSeries.algebraMap_apply']; exact noPole_ofPS _

lemma noPole_natCast (m : ℕ) : NoPole ((m : ℕ) : LaurentSeries C) := by
  rw [← map_natCast (algebraMap C (LaurentSeries C))]; exact noPole_algebraMap _

lemma noPole_T_pow (k : ℕ) : NoPole ((T : LaurentSeries C) ^ k) := by
  rw [T_pow_eq]; intro m hm; rw [HahnSeries.coeff_single, if_neg (by omega)]

lemma NoPole.powN {n : ℕ} (hn : 0 < n) {f : LaurentSeries C} (hf : NoPole f) :
    NoPole (powN hn f) := fun e he => by
  by_cases hd : (n : ℤ) ∣ e
  · obtain ⟨m, rfl⟩ := hd
    rw [powN_coeff_mul]
    exact hf m (by
      by_contra h; replace h := not_lt.mp h
      have : (0 : ℤ) ≤ n * m := mul_nonneg (by positivity) h
      omega)
  · exact powN_coeff_not_dvd hn f hd

lemma noPole_ofPS_inv {F : PowerSeries C} (hF : PowerSeries.constantCoeff F ≠ 0) :
    NoPole (HahnSeries.ofPowerSeries ℤ C F)⁻¹ := by
  have h1 : HahnSeries.ofPowerSeries ℤ C F * HahnSeries.ofPowerSeries ℤ C F⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel F hF, map_one]
  rw [inv_eq_of_mul_eq_one_right h1]; exact noPole_ofPS _

/-! ## `(c/T)·y^k dx` has no residue at the finite places, and at `∞` when `n ∤ k·deg T` -/

lemma ld_powN_shift {n : ℕ} (hn : 0 < n) (α : C) :
    ld (powN hn (algebraMap C (LaurentSeries C) α + T)) = (n : LaurentSeries C) * T ^ (n - 1) := by
  rw [map_add, powN_algebraMap, powN_T, ld_add, ld_C, zero_add, ld_pow, ld_T, mul_one]

lemma ld_powN_inv {n : ℕ} (hn : 0 < n) :
    ld (powN hn (T⁻¹ : LaurentSeries C)) = -(n : LaurentSeries C) * (T⁻¹) ^ (n + 1) := by
  have hT := Hyp.T_ne_zero (C := C)
  rw [map_inv₀, powN_T, ld_inv (pow_ne_zero n hT), ld_pow, ld_T, inv_pow]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

section Residues

variable {L : Type u} [Field L] [Differential L] [Algebra C L]
variable {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

/-- The integrand `(c/T)·y^k` at a place, for a polynomial `c`. -/
lemma SPlace.phi_cTy (p : SPlace inp C) (cp : Lvl 0) (k : ℕ) :
    p.phi hc R (R.ev cp / R.ev inp.T * R.y ^ k) =
      expand p.s p.hs (iota cp) / expand p.s p.hs (Tc inp) * p.yp ^ k := by
  rw [map_mul, map_div₀, map_pow, R.ev_eq, R.ev_eq, SPlace.phi_psi, SPlace.phi_psi, SPlace.phi_y]
  rfl

/-- At `x = α + tⁿ` (`T(α) ≠ 0`), `(c/T)·y^k dx` has no residue. -/
lemma res_placeA (α : C) (hα : (Tk (C := C) inp).eval α ≠ 0) {cp : Lvl 0} (hp : isPoly cp = true)
    (k : ℕ) : (placeA hc α hα).res hc R (R.ev cp / R.ev inp.T * R.y ^ k) = 0 := by
  rw [SPlace.res, SPlace.phi_cTy]
  apply NoPole.res
  simp only [placeA]
  rw [expand_powN (n_pos hc) (isTransc_shift α), expand_powN (n_pos hc) (isTransc_shift α),
    ← map_div₀, ld_powN_shift (n_pos hc) α, iota_poly hp, Tc_eq hc, expand_shift_poly, expand_shift_poly, kap_eq, kap_eq]
  have hG : PowerSeries.constantCoeff ((taylor α (Tk inp) : C[X]) : PowerSeries C) ≠ 0 := by
    rw [ofPS_coe_constantCoeff, taylor_coeff_zero]; exact hα
  refine (((NoPole.powN (n_pos hc) ?_).mul ((noPole_ofPS _).powN (n_pos hc) |>.pow k)).mul ?_)
  · rw [div_eq_mul_inv]; exact (noPole_ofPS _).mul (noPole_ofPS_inv hG)
  · exact (noPole_natCast _).mul (noPole_T_pow _)

/-- At `x = α + tⁿ` over a root `α` of `T`, `(c/T)·y^k dx` has no residue for `k ≥ 1`. -/
lemma res_placeR (α : C) (hα : (Tk (C := C) inp).eval α = 0) {cp : Lvl 0} (hp : isPoly cp = true)
    {k : ℕ} (hk : 1 ≤ k) : (placeR hc α hα).res hc R (R.ev cp / R.ev inp.T * R.y ^ k) = 0 := by
  rw [SPlace.res, SPlace.phi_cTy]
  apply NoPole.res
  simp only [placeR]
  have hn := n_pos hc
  rw [expand_powN hn (isTransc_shift α), expand_powN hn (isTransc_shift α),
    ld_powN_shift hn α, iota_poly hp, Tc_eq hc, expand_shift_poly, expand_shift_poly,
    kap_taylor_Tk_root hc hα, kap_eq, kap_eq, map_mul, powN_T]
  set A := powN hn (HahnSeries.ofPowerSeries ℤ C ((taylor α ((numQ cp).map (algebraMap ℚ C)) :
    C[X]) : PowerSeries C))
  set B := powN hn (HahnSeries.ofPowerSeries ℤ C ((taylor α (cofacT inp α) : C[X]) : PowerSeries C))
  set Y := powN hn (HahnSeries.ofPowerSeries ℤ C (rootPS hn _ (cofacT_hG hc hα)))
  have hT : (T : LaurentSeries C) ≠ 0 := Hyp.T_ne_zero
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', inp.n = n' + 1 := ⟨inp.n - 1, by omega⟩
  have e : A / (T ^ inp.n * B) * (T * Y) ^ (k' + 1) * ((inp.n : LaurentSeries C) * T ^ (inp.n - 1)) =
      A * B⁻¹ * Y ^ (k' + 1) * (inp.n : LaurentSeries C) * T ^ k' := by
    rw [hn', Nat.add_sub_cancel]
    by_cases hB : B = 0
    · simp [hB]
    field_simp
    ring
  rw [e]
  have hBinv : NoPole B⁻¹ := by
    simp only [B]
    rw [← map_inv₀]
    exact (noPole_ofPS_inv (cofacT_hG hc hα)).powN hn
  exact (((((noPole_ofPS _).powN hn).mul hBinv).mul (((noPole_ofPS _).powN hn).pow _)).mul
    (noPole_natCast _)).mul (noPole_T_pow _)

/-- At `x = t^{−n}`, `(c/T)·y^k dx` has no residue when `n ∤ k·deg T` (the exponents of the
expansion lie in `−k·deg T − 1 + nℤ`). -/
lemma res_placeI {cp : Lvl 0} {k : ℕ} (hinf : (k * pdeg inp.T) % inp.n ≠ 0) :
    (placeI (C := C) hc).res hc R (R.ev cp / R.ev inp.T * R.y ^ k) = 0 := by
  rw [SPlace.res, SPlace.phi_cTy]
  simp only [placeI]
  have hn := n_pos hc
  rw [expand_powN hn isTransc_inv, expand_powN hn isTransc_inv, ld_powN_inv hn]
  set d := (Tk (C := C) inp).natDegree
  set Y := powN hn (HahnSeries.ofPowerSeries ℤ C (rootPS hn _ (revT_constantCoeff (C := C) hc)))
  set G := expand T⁻¹ isTransc_inv (iota (C := C) cp) / expand T⁻¹ isTransc_inv (Tc inp) *
    HahnSeries.ofPowerSeries ℤ C (rootPS hn _ (revT_constantCoeff (C := C) hc)) ^ k *
    (-(inp.n : LaurentSeries C))
  have e : powN hn (expand T⁻¹ isTransc_inv (iota cp)) / powN hn (expand T⁻¹ isTransc_inv (Tc inp)) *
      ((T⁻¹) ^ d * Y) ^ k * (-(inp.n : LaurentSeries C) * (T⁻¹) ^ (inp.n + 1)) =
      powN hn G * HahnSeries.single (-((d * k + inp.n + 1 : ℕ) : ℤ)) 1 := by
    rw [← T_inv_pow_eq]
    simp only [G, Y, map_mul, map_div₀, map_pow, map_neg, map_natCast]
    ring
  rw [e, Laurent.res, HahnSeries.coeff_mul_single, mul_one]
  apply powN_coeff_not_dvd
  have hd : d = pdeg inp.T := by
    simp only [d, Tk]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ C).injective, ← pdeg_eq]
  rintro ⟨m, hm⟩
  apply hinf
  have : ((k * pdeg inp.T : ℕ) : ℤ) = inp.n * (m - 1) := by
    rw [← hd]; push_cast at hm ⊢; linarith
  have h2 : (inp.n : ℤ) ∣ ((k * pdeg inp.T : ℕ) : ℤ) := ⟨m - 1, this⟩
  exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h2)

end Residues

end Risch.Super
