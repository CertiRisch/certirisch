import Risch.NumField.ServiceProofs
import Mathlib.NumberTheory.Padics.Hensel

/-!
# ADR 0058 part A, S1: `nfAt` is realized (ADR 0057 Appendix D.1, K0-R10)

* `nf_hensel_root`: at a service prime, Hensel's lemma lifts `simpleRootMod`'s simple root to a root
  `ρ ∈ ℤ_p` of `P`; `nfSigma`: the embedding `θ ↦ ρ`, `σ(a) = Σ coordᵢ(a)·ρⁱ`;
* `henselRoot_eq` (D-R9): `henselRoot`'s `k + 1` Newton steps in `ZMod p^(k+1)` give `ρ mod p^(k+1)`:
  each step doubles the agreement with the root (`newton_step`, through `binomExpansion`);
* **K0-R10** `nfAt_realizes`: with `k = nfK a`, `x = p^k·σ(a) ∈ ℤ_p` reads mod `p^(k+1)` as `nfScaled`
  (`toZModPow_rat`, `norm_pow_mul_le_one`: `vpNat` is the exact valuation); `σ(a) ∈ ℤ_p` iff
  `p^k ∣ nfScaled`, and then its residue is `nfScaled / p^k` mod `p`: `nfAt`'s `isInt` and `res`
  are exact.
-/
namespace Risch.GC.K

open Polynomial Risch.NumField CompPoly.Extension

section R10

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

omit [Fact (Irreducible P.poly)] in
theorem den_poly_coeff {p : ℕ} [hpf : Fact p.Prime] (hden : ∀ i : Fin P.d, ¬ p ∣ (P.lower.get i).den) (i : ℕ) :
    ¬ p ∣ (P.poly.coeff i).den := by
  rw [coeff_poly]
  split_ifs with h
  · simp only [Rat.den_one, Nat.dvd_one]; exact hpf.out.one_lt.ne'
  · by_cases hi : i < P.d
    · rw [show P.lowerCoeffNat i = P.lower.get ⟨i, hi⟩ by simp [ExtensionParams.lowerCoeffNat, hi]; rfl]
      exact hden _
    · rw [ExtensionParams.lowerCoeffNat_of_ge P (by omega)]; simp; exact hpf.out.one_lt.ne'

omit [Fact (Irreducible P.poly)] in
theorem red_poly_eq {p : ℕ} [Fact p.Prime] (hdP : ∀ i, ¬ p ∣ (P.poly.coeff i).den) :
    (liftZp P.poly hdP).map PadicInt.toZMod = lpoly (nfCoeffsMod P p) := by
  ext i; rw [coeff_lpoly, getD_nfCoeffsMod, coeff_red]

omit [Fact (Irreducible P.poly)] in
/-- What `isDegOnePrime` gives: `p` prime, the `p`-integral coefficients, a simple root mod `p`. -/
theorem isDegOnePrime_spec {n p : ℕ} (hp : isDegOnePrime P n p = true) :
    p.Prime ∧ (∀ i : Fin P.d, ¬ p ∣ (P.lower.get i).den) ∧
      ∃ r₀ < p, simpleRootMod P p = some r₀ ∧ evalMod p (nfCoeffsMod P p) r₀ = 0 ∧
        evalMod p (derivMod p (nfCoeffsMod P p)) r₀ ≠ 0 := by
  simp only [isDegOnePrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at hp
  obtain ⟨⟨⟨hpr, -⟩, hden⟩, hroot⟩ := hp
  refine ⟨hpr, fun i => by rw [Nat.dvd_iff_mod_eq_zero]; exact hden i (List.mem_finRange i), ?_⟩
  obtain ⟨r₀, hr⟩ := Option.isSome_iff_exists.1 hroot
  have hmem := List.mem_of_find?_eq_some hr
  have hpred := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hpred
  exact ⟨r₀, List.mem_range.1 hmem, hr, hpred⟩

/-- **The Hensel root** at a service prime: `ρ ∈ ℤ_p`, a root of `P`, lifting `simpleRootMod`'s root. -/
theorem nf_hensel_root {n p : ℕ} [hpf : Fact p.Prime] (hp : isDegOnePrime P n p = true) :
    ∃ ρ : ℤ_[p], (P.poly.map (algebraMap ℚ ℚ_[p])).eval (ρ : ℚ_[p]) = 0 ∧
      PadicInt.toZMod ρ = (((simpleRootMod P p).getD 0 : ℕ) : ZMod p) := by
  obtain ⟨-, hden, r₀, hr₀, hsr, hz, hd⟩ := isDegOnePrime_spec P hp
  have hdP := den_poly_coeff P hden
  set Lp := liftZp P.poly hdP
  have hred := red_poly_eq P hdP
  set a₀ : ℤ_[p] := (r₀ : ℤ_[p])
  have ha₀ : PadicInt.toZMod a₀ = (r₀ : ZMod p) := by simp [a₀]
  have hF : PadicInt.toZMod (aeval a₀ Lp) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id,
      ← eval₂_at_apply, ← eval_map, ha₀, hred, ← evalMod_eq]; exact hz
  have hF' : PadicInt.toZMod (aeval a₀ (derivative Lp)) ≠ 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id,
      ← eval₂_at_apply, ← eval_map, ha₀, ← Polynomial.derivative_map, hred, ← lpoly_derivMod,
      ← evalMod_eq]; exact hd
  have hn1 : ‖aeval a₀ (derivative Lp)‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hF' ?_)
    obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 h
    rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hlt : ‖aeval a₀ Lp‖ < ‖aeval a₀ (derivative Lp)‖ ^ 2 := by
    rw [hn1, one_pow]
    by_contra hge
    push Not at hge
    have h1 : ‖aeval a₀ Lp‖ = 1 := le_antisymm (PadicInt.norm_le_one _) hge
    have : IsUnit (aeval a₀ Lp) := PadicInt.isUnit_iff.2 h1
    exact (this.map PadicInt.toZMod).ne_zero hF
  obtain ⟨ρ, hρ, hρa, -, -⟩ := hensels_lemma hlt
  refine ⟨ρ, ?_, ?_⟩
  · have hρ' : Lp.eval ρ = 0 := by simpa [aeval_def] using hρ
    rw [← map_liftZp P.poly hdP, show (ρ : ℚ_[p]) = PadicInt.Coe.ringHom ρ from rfl, eval_map,
      eval₂_at_apply, hρ', map_zero]
  · rw [hsr, Option.getD_some, ← ha₀]
    have : ‖ρ - a₀‖ < 1 := by rwa [hn1] at hρa
    obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 this
    have := congrArg PadicInt.toZMod hy
    have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by simp
    rw [map_sub, map_mul, hp0, zero_mul, sub_eq_zero] at this
    exact this

/-- The embedding `θ ↦ ρ`. -/
noncomputable def nfSigma {p : ℕ} [Fact p.Prime] (ρ : ℚ_[p])
    (hρ : (P.poly.map (algebraMap ℚ ℚ_[p])).eval ρ = 0) : NF P →+* ℚ_[p] :=
  (AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) ρ (by rwa [eval₂_eq_eval_map])).comp
    (NF.equivAdjoinRoot P).toRingHom

theorem nfSigma_apply {p : ℕ} [Fact p.Prime] (ρ : ℚ_[p])
    (hρ : (P.poly.map (algebraMap ℚ ℚ_[p])).eval ρ = 0) (a : NF P) :
    nfSigma P ρ hρ a = ∑ i : Fin P.d, ((a.coord i : ℚ) : ℚ_[p]) * ρ ^ (i : ℕ) := by
  have ha : a = NF.ofCoord a.coord := (CompPoly.Extension.Ext.ofFn_coeff _).symm
  conv_lhs => rw [ha]
  simp only [nfSigma, RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    Function.comp_apply, equivAdjoinRoot_ofCoord, AdjoinRoot.lift_mk, eval₂_finset_sum,
    eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

end R10

section Arith

variable {p : ℕ} [hpf : Fact p.Prime]

/-- `ratModM` is `toZModPow` on `p`-integral rationals. -/
theorem toZModPow_rat (m : ℕ) (q : ℚ) (h : ‖(q : ℚ_[p])‖ ≤ 1) :
    PadicInt.toZModPow m (⟨(q : ℚ_[p]), h⟩ : ℤ_[p]) = ratModM (p ^ m) q := by
  have hd : ¬ p ∣ q.den := (norm_rat_le_one_iff q).mp h
  set z : ℤ_[p] := ⟨(q : ℚ_[p]), h⟩
  have hz : z * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    have : ((z * (q.den : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = ((q.num : ℤ_[p]) : ℚ_[p]) := by
      rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast]
      show (q : ℚ_[p]) * ((q.den : ℕ) : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p])
      exact_mod_cast Rat.mul_den_eq_num q
    exact Subtype.ext this
  have hcop : q.den.Coprime (p ^ m) := Nat.Coprime.pow_right _ ((Nat.coprime_comm.1
    ((Nat.Prime.coprime_iff_not_dvd hpf.out).2 hd)))
  have h1 := congrArg (PadicInt.toZModPow m) hz
  rw [map_mul, map_natCast, map_intCast] at h1
  rw [ratModM, ← h1, mul_assoc, ZMod.coe_mul_inv_eq_one _ hcop, mul_one]

omit hpf in
/-- `vpNat` divides out `p`: `p ^ vpNat ∣ n`. -/
theorem pow_vpNat_dvd (f n : ℕ) : p ^ vpNat p f n ∣ n := by
  induction f generalizing n with
  | zero => simp [vpNat]
  | succ f ih =>
    simp only [vpNat]
    split_ifs with h
    · obtain ⟨-, -, hm⟩ := h
      rw [pow_add, pow_one]
      have := Nat.mul_dvd_mul_left p (ih (n / p))
      rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)] at this
    · simp

/-- With enough fuel, `vpNat` is exact: `p ^ (vpNat + 1) ∤ n`. -/
theorem not_pow_succ_vpNat_dvd (f n : ℕ) (hn : n ≠ 0) (hf : n ≤ f) :
    ¬ p ^ (vpNat p f n + 1) ∣ n := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    have hp1 := hpf.out.one_lt
    simp only [vpNat]
    split_ifs with h
    · obtain ⟨-, -, hm⟩ := h
      have hpn : p ∣ n := Nat.dvd_of_mod_eq_zero hm
      have hq : n / p ≠ 0 := by
        intro h0; rw [Nat.div_eq_zero_iff_lt (by omega)] at h0
        exact hn (Nat.eq_zero_of_dvd_of_lt hpn h0)
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1
      intro hd
      apply ih (n / p) hq (by omega)
      rw [show 1 + vpNat p f (n / p) + 1 = (vpNat p f (n / p) + 1) + 1 by ring, pow_succ'] at hd
      exact (Nat.dvd_div_iff_mul_dvd hpn).2 hd
    · rw [zero_add, pow_one]
      intro hd; exact h ⟨hp1, hn, Nat.mod_eq_zero_of_dvd hd⟩

/-- A rational times `p ^ k`, for `k` at least `v_p` of its denominator, is `p`-integral. -/
theorem norm_pow_mul_le_one (c : ℚ) (k : ℕ) (hk : vpNat p c.den c.den ≤ k) :
    ‖(((p : ℚ) ^ k * c : ℚ) : ℚ_[p])‖ ≤ 1 := by
  set v := vpNat p c.den c.den
  obtain ⟨m, hm⟩ := pow_vpNat_dvd (p := p) c.den c.den
  have hm1 : ¬ p ∣ m := fun h => not_pow_succ_vpNat_dvd (p := p) c.den c.den c.den_ne_zero le_rfl
    (by rw [pow_succ]; exact (Nat.mul_dvd_mul_left _ h).trans hm.symm.dvd)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hden : (c.den : ℚ) = (p : ℚ) ^ v * m := by exact_mod_cast hm
  have hk' : (p : ℚ) ^ k = (p : ℚ) ^ (k - v) * (p : ℚ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hx : (p : ℚ) ^ k * c * m = (((p : ℤ) ^ (k - v) * c.num : ℤ) : ℚ) := by
    calc (p : ℚ) ^ k * c * m = (p : ℚ) ^ (k - v) * (c * ((p : ℚ) ^ v * m)) := by rw [hk']; ring
      _ = (p : ℚ) ^ (k - v) * (c * c.den) := by rw [hden]
      _ = (((p : ℤ) ^ (k - v) * c.num : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  have he : (p : ℚ) ^ k * c = (((p : ℤ) ^ (k - v) * c.num : ℤ) : ℚ) / ((m : ℕ) : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast hm0)]; exact hx
  rw [he]
  apply Padic.norm_rat_le_one
  intro hd
  have h1 : (((((p : ℤ) ^ (k - v) * c.num : ℤ) : ℚ) / ((m : ℕ) : ℚ)).den : ℤ) ∣ (m : ℤ) := by
    have := Rat.den_dvd ((p : ℤ) ^ (k - v) * c.num) (m : ℤ)
    rwa [Rat.divInt_eq_div, Int.cast_natCast] at this
  exact hm1 (Int.natCast_dvd_natCast.1 ((Int.natCast_dvd_natCast.2 hd).trans h1))

end Arith

section Newton

variable {p : ℕ} [hpf : Fact p.Prime] (k : ℕ)

/-- `w` is divisible by `p ^ e` in `ZMod (p ^ (k + 1))`. -/
def Dv (e : ℕ) (w : ZMod (p ^ (k + 1))) : Prop := ∃ z, w = (p : ZMod (p ^ (k + 1))) ^ e * z

theorem Dv_mono {e e' : ℕ} (h : e' ≤ e) {w : ZMod (p ^ (k + 1))} (hw : Dv k e w) : Dv k e' w := by
  obtain ⟨z, rfl⟩ := hw
  exact ⟨(p : ZMod (p ^ (k + 1))) ^ (e - e') * z, by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]⟩

theorem Dv_top {w : ZMod (p ^ (k + 1))} (hw : Dv k (k + 1) w) : w = 0 := by
  obtain ⟨z, rfl⟩ := hw
  rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- The reduction `ZMod (p ^ (k + 1)) → ZMod p`. -/
abbrev toP : ZMod (p ^ (k + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)

theorem toP_eq_val (w : ZMod (p ^ (k + 1))) : toP k w = (w.val : ZMod p) := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val w]
  rw [map_natCast]

theorem Dv_one_of_toP {w : ZMod (p ^ (k + 1))} (h : toP k w = 0) : Dv k 1 w := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  rw [toP_eq_val, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [pow_one, ← ZMod.natCast_zmod_val w, hc]; push_cast; ring⟩

theorem toP_of_Dv_one {w : ZMod (p ^ (k + 1))} (h : Dv k 1 w) : toP k w = 0 := by
  obtain ⟨z, rfl⟩ := h
  rw [pow_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem isUnit_of_toP {w : ZMod (p ^ (k + 1))} (h : toP k w ≠ 0) : IsUnit w := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  rw [toP_eq_val, ne_eq, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val w, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hpf.out).2 h).symm

open Polynomial in
/-- **One Newton step** doubles the `p`-adic agreement with a root whose derivative is a unit. -/
theorem newton_step (F : (ZMod (p ^ (k + 1)))[X]) (x y : ZMod (p ^ (k + 1))) (e : ℕ) (he : 1 ≤ e)
    (hy : F.eval y = 0) (hu : toP k ((derivative F).eval y) ≠ 0) (hxy : Dv k e (x - y)) :
    Dv k (2 * e) (x - F.eval x * ((derivative F).eval x)⁻¹ - y) := by
  obtain ⟨z, hz⟩ := hxy
  set h := x - y with hh
  have hx : x = y + h := by rw [hh]; ring
  obtain ⟨K, hK⟩ := binomExpansion F y h
  obtain ⟨K', hK'⟩ := binomExpansion (derivative F) y h
  have hh1 : toP k h = 0 := toP_of_Dv_one k (Dv_mono k he ⟨z, hz⟩)
  have hux : toP k ((derivative F).eval x) ≠ 0 := by
    rw [hx, hK', map_add, map_add, map_mul, map_mul, map_pow, hh1]; simpa using hu
  have hunit := ZMod.mul_inv_of_unit _ (isUnit_of_toP k hux)
  set u := (derivative F).eval x
  refine ⟨z ^ 2 * ((derivative (derivative F)).eval y + K' * h - K) * u⁻¹, ?_⟩
  have hFx : F.eval x = (derivative F).eval y * h + K * h ^ 2 := by rw [hx, hK, hy, zero_add]
  have hux' : u = (derivative F).eval y + (derivative (derivative F)).eval y * h + K' * h ^ 2 := by
    show (derivative F).eval x = _
    rw [hx, hK']
  have key : x - F.eval x * u⁻¹ - y = h ^ 2 * ((derivative (derivative F)).eval y + K' * h - K) * u⁻¹ := by
    have : h = h * u * u⁻¹ := by rw [mul_assoc, hunit, mul_one]
    rw [hFx]
    calc x - ((derivative F).eval y * h + K * h ^ 2) * u⁻¹ - y
        = h - ((derivative F).eval y * h + K * h ^ 2) * u⁻¹ := by rw [hh]; ring
      _ = h * u * u⁻¹ - ((derivative F).eval y * h + K * h ^ 2) * u⁻¹ := by rw [← this]
      _ = (h * u - ((derivative F).eval y * h + K * h ^ 2)) * u⁻¹ := by ring
      _ = h ^ 2 * ((derivative (derivative F)).eval y + K' * h - K) * u⁻¹ := by rw [hux']; ring
  rw [key, hz]; ring

open Polynomial in
/-- `j` Newton steps from `x₀ ≡ y (mod p)`: agreement to `p ^ (2 ^ j)`. -/
theorem newton_iter (F : (ZMod (p ^ (k + 1)))[X]) (y x₀ : ZMod (p ^ (k + 1)))
    (hy : F.eval y = 0) (hu : toP k ((derivative F).eval y) ≠ 0) (hx₀ : Dv k 1 (x₀ - y)) (j : ℕ) :
    Dv k (2 ^ j) ((List.range j).foldl (fun x _ => x - F.eval x * ((derivative F).eval x)⁻¹) x₀ - y) := by
  induction j with
  | zero => simpa using hx₀
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ, mul_comm]
    exact newton_step k F _ y _ (Nat.one_le_two_pow) hy hu ih

end Newton

section Agree

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

omit [Fact (Irreducible P.poly)] in
theorem getD_nfCoeffsModM (M : ℕ) (i : ℕ) :
    (nfCoeffsModM P M).getD i 0 = ratModM M (P.poly.coeff i) := by
  rw [coeff_poly, nfCoeffsModM, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i P.d with hi | rfl | hi
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi.ne, ExtensionParams.lowerCoeffNat, hi]; rfl
  · rw [List.getElem?_append_right (by simp)]
    simp [ratModM]
  · rw [List.getElem?_append_right (by simp; omega)]
    have : [(1 : ZMod M)][i - (List.map (fun i => ratModM M (P.lower.get i)) (List.finRange P.d)).length]? = none := by
      simp; omega
    rw [this, if_neg hi.ne', ExtensionParams.lowerCoeffNat_of_ge P hi.le]
    simp [ratModM]

theorem coe_liftZp_coeff {p : ℕ} [Fact p.Prime] (Q : ℚ[X]) (h : ∀ i, ¬ p ∣ (Q.coeff i).den) (i : ℕ) :
    (((liftZp Q h).coeff i : ℤ_[p]) : ℚ_[p]) = ((Q.coeff i : ℚ) : ℚ_[p]) :=
  (coeff_toSubring (Q.map (algebraMap ℚ ℚ_[p])) (PadicInt.subring p) (coeffs_sub_Zp Q h)).trans
    (by rw [coeff_map]; rfl)

omit [Fact (Irreducible P.poly)] in
theorem lpoly_nfCoeffsModM {p : ℕ} [Fact p.Prime] (k : ℕ) (hdP : ∀ i, ¬ p ∣ (P.poly.coeff i).den) :
    lpoly (nfCoeffsModM P (p ^ (k + 1))) = (liftZp P.poly hdP).map (PadicInt.toZModPow (k + 1)) := by
  ext i
  rw [coeff_lpoly, getD_nfCoeffsModM, coeff_map,
    ← toZModPow_rat (k + 1) (P.poly.coeff i) (Padic.norm_rat_le_one (hdP i))]
  congr 1; exact Subtype.ext (coe_liftZp_coeff P.poly hdP i).symm

theorem toP_toZModPow {p : ℕ} [hpf : Fact p.Prime] (k : ℕ) (x : ℤ_[p]) :
    toP k (PadicInt.toZModPow (k + 1) x) = PadicInt.toZMod x := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  set v := (PadicInt.toZModPow (k + 1) x).val
  have hker : x - (v : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (k + 1) : ℤ_[p] →+* _) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow] at hker
  have hmax : x - (v : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod]
    refine (Ideal.span_singleton_le_iff_mem _).2 ?_ hker
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ (by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
      simp [PadicInt.norm_p, hpf.out.one_lt.ne'])
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at hmax
  rw [hmax, toP_eq_val]

/-- **`henselRoot` is the Hensel root mod `p ^ (k + 1)`** (D-R9): `k + 1` Newton steps from the simple
root mod `p` reach `ρ` mod `p ^ (k + 1)` (each step doubles the agreement, `2 ^ (k + 1) ≥ k + 1`). -/
theorem henselRoot_eq {n p : ℕ} [hpf : Fact p.Prime] (hp : isDegOnePrime P n p = true) (ρ : ℤ_[p])
    (hρ : (P.poly.map (algebraMap ℚ ℚ_[p])).eval (ρ : ℚ_[p]) = 0)
    (hρr : PadicInt.toZMod ρ = (((simpleRootMod P p).getD 0 : ℕ) : ZMod p)) (k : ℕ) :
    henselRoot P p k ((simpleRootMod P p).getD 0) = PadicInt.toZModPow (k + 1) ρ := by
  obtain ⟨-, hden, r₀, -, hsr, -, hd⟩ := isDegOnePrime_spec P hp
  have hdP := den_poly_coeff P hden
  set Lp := liftZp P.poly hdP
  set F := lpoly (nfCoeffsModM P (p ^ (k + 1)))
  have hF : F = Lp.map (PadicInt.toZModPow (k + 1)) := lpoly_nfCoeffsModM P k hdP
  set y := PadicInt.toZModPow (k + 1) ρ
  have hLρ : Lp.eval ρ = 0 := by
    have h1 : PadicInt.Coe.ringHom (Lp.eval ρ) = 0 := by
      rw [← eval₂_at_apply, ← eval_map, map_liftZp]; exact hρ
    exact (map_eq_zero_iff _ Subtype.val_injective).1 h1
  have hy : F.eval y = 0 := by
    rw [hF, eval_map, show y = PadicInt.toZModPow (k + 1) ρ from rfl, eval₂_at_apply, hLρ, map_zero]
  have hu : toP k ((derivative F).eval y) ≠ 0 := by
    rw [hF, Polynomial.derivative_map, eval_map, show y = PadicInt.toZModPow (k + 1) ρ from rfl,
      eval₂_at_apply, toP_toZModPow, ← eval₂_at_apply, ← eval_map, ← Polynomial.derivative_map,
      red_poly_eq P hdP, hρr, hsr, Option.getD_some, ← lpoly_derivMod, ← evalMod_eq]
    exact hd
  have hx₀ : Dv k 1 ((r₀ : ZMod (p ^ (k + 1))) - y) := Dv_one_of_toP k (by
    rw [map_sub, map_natCast, show y = PadicInt.toZModPow (k + 1) ρ from rfl, toP_toZModPow, hρr,
      hsr, Option.getD_some, sub_self])
  have hit := newton_iter k F y _ hy hu hx₀ (k + 1)
  have hfold : henselRoot P p k ((simpleRootMod P p).getD 0) =
      (List.range (k + 1)).foldl (fun x _ => x - F.eval x * ((derivative F).eval x)⁻¹)
        (r₀ : ZMod (p ^ (k + 1))) := by
    rw [hsr, Option.getD_some]
    simp only [henselRoot, evalMod_eq, lpoly_derivMod, F]
  rw [hfold]
  exact sub_eq_zero.1 (Dv_top k (Dv_mono k Nat.lt_two_pow_self.le hit))

end Agree

section Reading

theorem le_foldl_max {α : Type*} (f : α → ℕ) (l : List α) (m₀ : ℕ) :
    m₀ ≤ l.foldl (fun m i => max m (f i)) m₀ ∧ ∀ i ∈ l, f i ≤ l.foldl (fun m i => max m (f i)) m₀ := by
  induction l generalizing m₀ with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max m₀ (f a))
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

omit [Fact (Irreducible P.poly)] in
theorem vpNat_le_nfK (p : ℕ) (a : NF P) (i : Fin P.d) :
    vpNat p (a.coord i).den (a.coord i).den ≤ nfK P p a :=
  (le_foldl_max (fun i => vpNat p (a.coord i).den (a.coord i).den) (List.finRange P.d) 0).2 i
    (List.mem_finRange i)

theorem natCast_dvd_of_mem_span {p : ℕ} [Fact p.Prime] (N k : ℕ)
    (h : (N : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k}) : p ^ k ∣ N := by
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at h
  have := (PadicInt.norm_int_le_pow_iff_dvd (k := (N : ℤ)) (n := k)).1 (by exact_mod_cast h)
  exact_mod_cast this

/-- `nfSigma` (`θ ↦ ρ`, the Hensel root) realizes `nfAt` at a service prime. -/
theorem nfSigma_realizes {n p : ℕ} (hp : isDegOnePrime P n p = true) [hpr : Fact p.Prime] (ρ : ℤ_[p])
    (hρ : (P.poly.map (algebraMap ℚ ℚ_[p])).eval (ρ : ℚ_[p]) = 0)
    (hρr : PadicInt.toZMod ρ = (((simpleRootMod P p).getD 0 : ℕ) : ZMod p)) :
    letI : Fact (nfAt P p).p.Prime := hpr
    (nfAt P p).Realizes (nfSigma P (ρ : ℚ_[p]) hρ) := by
  set σ := nfSigma P (ρ : ℚ_[p]) hρ
  -- the scaled element `x = p^k σ(a)` and its reading mod `p^(k+1)`
  have hx : ∀ a : NF P, ∃ x : ℤ_[p], (x : ℚ_[p]) = (p : ℚ_[p]) ^ nfK P p a * σ a ∧
      PadicInt.toZModPow (nfK P p a + 1) x = nfScaled P p ((simpleRootMod P p).getD 0) a := by
    intro a
    set k := nfK P p a
    let w : Fin P.d → ℤ_[p] := fun i =>
      ⟨((((p : ℚ) ^ k * a.coord i : ℚ)) : ℚ_[p]), norm_pow_mul_le_one (a.coord i) k (vpNat_le_nfK P p a i)⟩
    refine ⟨∑ i, w i * ρ ^ (i : ℕ), ?_, ?_⟩
    · rw [nfSigma_apply, Finset.mul_sum]
      push_cast [PadicInt.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, PadicInt.coe_mul, PadicInt.coe_pow]
      push_cast; ring
    · rw [nfScaled, map_sum, ← List.ofFn_eq_map, List.sum_ofFn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, ← henselRoot_eq P hp ρ hρ hρr k, toZModPow_rat]
  have setup : ∀ a : NF P, ∃ x : ℤ_[p], (x : ℚ_[p]) = (p : ℚ_[p]) ^ nfK P p a * σ a ∧
      x - ((nfScaled P p ((simpleRootMod P p).getD 0) a).val : ℤ_[p]) ∈
        Ideal.span {(p : ℤ_[p]) ^ (nfK P p a + 1)} := by
    intro a
    obtain ⟨x, hxσ, hxN⟩ := hx a
    have : NeZero (p ^ (nfK P p a + 1)) := ⟨pow_ne_zero _ hpr.out.ne_zero⟩
    refine ⟨x, hxσ, ?_⟩
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      hxN, sub_self]
  -- `σ(a) ∈ ℤ_p` gives `x = p^k u` and `p^k ∣ N`
  have fwd : ∀ a : NF P, ∀ h : ‖σ a‖ ≤ 1,
      p ^ nfK P p a ∣ (nfScaled P p ((simpleRootMod P p).getD 0) a).val ∧
      PadicInt.toZMod (⟨σ a, h⟩ : ℤ_[p]) =
        (((nfScaled P p ((simpleRootMod P p).getD 0) a).val / p ^ nfK P p a : ℕ) : ZMod p) := by
    intro a h
    obtain ⟨x, hxσ, hxN⟩ := setup a
    set k := nfK P p a
    set N := (nfScaled P p ((simpleRootMod P p).getD 0) a).val
    set u : ℤ_[p] := ⟨σ a, h⟩
    have hxu : x = (p : ℤ_[p]) ^ k * u := Subtype.ext (by
      rw [hxσ, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast])
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hxN
    have hNx : (N : ℤ_[p]) = x - t * (p : ℤ_[p]) ^ (k + 1) := by rw [ht]; ring
    have hdvd : p ^ k ∣ N := by
      apply natCast_dvd_of_mem_span N k
      rw [Ideal.mem_span_singleton']
      refine ⟨u - t * p, ?_⟩
      rw [hNx, hxu]; ring
    refine ⟨hdvd, ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    have hp0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpr.out.ne_zero)
    have huq : u = (q : ℤ_[p]) + t * p := by
      apply mul_left_cancel₀ hp0
      have : (p : ℤ_[p]) ^ k * u - (p : ℤ_[p]) ^ k * (q : ℤ_[p]) = t * (p : ℤ_[p]) ^ (k + 1) := by
        rw [← hxu, ht, hq]; push_cast; ring
      linear_combination this
    rw [hq, Nat.mul_div_cancel_left _ (pow_pos hpr.out.pos _), huq, map_add, map_mul, map_natCast,
      map_natCast, ZMod.natCast_self, mul_zero, add_zero]
  haveI : Fact (nfAt P p).p.Prime := hpr
  refine ⟨fun a => ?_, fun a h => (fwd a h).2⟩
  show ((nfScaled P p ((simpleRootMod P p).getD 0) a).val % p ^ nfK P p a == 0) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro hN
    obtain ⟨x, hxσ, hxN⟩ := setup a
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hN
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hxN
    have hx' : x = (p : ℤ_[p]) ^ nfK P p a * ((q : ℤ_[p]) + t * p) := by
      rw [show x = (x - _) + _ from (sub_add_cancel _ _).symm, ← ht, hq]; push_cast; ring
    have hp0 : (p : ℚ_[p]) ^ nfK P p a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpr.out.ne_zero)
    have : σ a = (((q : ℤ_[p]) + t * p : ℤ_[p]) : ℚ_[p]) := by
      apply mul_left_cancel₀ hp0
      rw [← hxσ, hx', PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    exact (congrArg norm this).trans_le (PadicInt.norm_le_one _)
  · intro h
    exact Nat.mod_eq_zero_of_dvd (fwd a h).1

/-- **K0-R10 (v2, review H-1).** At a service prime, `nfAt` is realized: `σ_p(θ) = ρ` (Hensel's lift
of the simple root) satisfies A.1's `isInt_iff` and `res_eq` **as signed off**. -/
theorem nfAt_realizes (n p : ℕ) (hp : isDegOnePrime P n p = true) [hpr : Fact p.Prime] :
    letI : Fact (nfAt P p).p.Prime := hpr
    ∃ σ : NF P →+* ℚ_[(nfAt P p).p], (nfAt P p).Realizes σ := by
  obtain ⟨ρ, hρ, hρr⟩ := nf_hensel_root P hp
  exact ⟨_, nfSigma_realizes P hp ρ hρ hρr⟩

end Reading

end Risch.GC.K
