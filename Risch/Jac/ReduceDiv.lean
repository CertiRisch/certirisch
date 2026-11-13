import Risch.Jac.Defs
import Risch.Jac.CantorValid
import Risch.Jac.Kinds

/-!
# The divisor identity of one reduction step (ADR 0023 V2, `reduceStep_div`; stage J5a)

`div((y + v)/u) = div(reduceStep D) − div(D)` at every used place of `y² = P` (`deg P` odd), with
`div` read by `mpDiv` through `σ : ℚ(√d) → C`. The place-level identities are the spike's prototype
(`Risch/Jac/Places.lean`); this file supplies the kinds (`Risch/Jac/Kinds.lean`), `ptcG` at each
kind, the factorization `P − v² = c·u·u′` from `reduceStep`, and the match with `mpDiv`.
-/

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Tor.AJ CompPoly Polynomial HahnSeries
open Kinds Places

local notation "tp" => CompPoly.CPolynomial.toPoly

section Ptc

variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {inp : HypInput}

lemma ptcG_ord {q : Place inp C} {α : C} {G : PowerSeries C} (h : KOrd inp q α G) :
    ptcG q = some (α, PowerSeries.constantCoeff G) := by
  have k1 : Kind1 q.s q.yp α := ⟨h.1, G, h.2.1, h.2.2.1⟩
  have hnn := order_nonneg_of_nn (kind1_nn k1).1
  rw [ptcG, ite_eq_left (not_lt.1 hnn), kind1_s0 k1, h.2.1, ofPS_coeff_zero]

lemma ptcG_wei {q : Place inp C} {α : C} {G : PowerSeries C} (h : KWei inp q α G) :
    ptcG q = some (α, 0) := by
  have k2 : Kind2 q.s q.yp α := ⟨h.2.1, G, h.2.2.1⟩
  have hnn := order_nonneg_of_nn (kind2_nn k2).1
  rw [ptcG, ite_eq_left (not_lt.1 hnn), kind2_s0 k2, kind2_y0 k2]

lemma ptcG_inf {q : Place inp C} {G : PowerSeries C} (h : KInf inp q G) : ptcG q = none := by
  rw [ptcG, ite_eq_right]
  rw [h.1, sq2_T_inv, HahnSeries.order_single one_ne_zero]; norm_num

end Ptc

section Bridge

/-- `P` over `ℚ(√d)` is `numQ P`. -/
lemma tp_polyQF {d : ℚ} [Fact (¬ IsSquare d)] (P : Lvl 0) :
    tp (polyQF d P) = (numQ P).map (algebraMap ℚ (QF d)) := by
    rw [polyQF, ← CPolynomial.toPolyRingHom_apply, map_list_sum, List.map_map]
    conv_rhs => rw [(numQ P).as_sum_range' (pdeg P + 1) (by rw [← pdeg_eq]; omega)]
    rw [Polynomial.map_sum, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Function.comp_apply, map_mul, map_pow, CPolynomial.toPolyRingHom_apply,
        CPolynomial.C_toPoly, CPolynomial.X_toPoly, pcoeff_eq,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, eq_ratCast]

/-- `P` over `ℚ(√d)`, through `σ`, is the library's `Pk` over `C`. -/
lemma tp_polyQF_map {d : ℚ} [Fact (¬ IsSquare d)] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
    (σ : QF d →+* C) (inp : HypInput) : (tp (polyQF d inp.P)).map σ = Pk (C := C) inp := by
  rw [tp_polyQF, Polynomial.map_map, Pk]
  congr 1
  exact Subsingleton.elim _ _

lemma natDegree_tp_polyQF {d : ℚ} [Fact (¬ IsSquare d)] (P : Lvl 0) :
    (tp (polyQF d P)).natDegree = pdeg P := by
  rw [tp_polyQF, natDegree_map_eq_of_injective (algebraMap ℚ (QF d)).injective, pdeg_eq]

/-- **One reduction step's factorization**: `P − v² = c·u·u′` (`c ≠ 0`) and `u′ ∣ v′ + v`. -/
lemma reduceStep_fac {K : Type} [Field K] [DecidableEq K] {g : ℕ} {P : Poly K}
    (hP : (tp P).natDegree = 2 * g + 1) {D : MP K} (h : D.Valid P) :
    ∃ c : K, c ≠ 0 ∧ tp P - tp D.v ^ 2 = Polynomial.C c * tp D.u * tp (reduceStep P D).u ∧
      tp (reduceStep P D).u ∣ tp (reduceStep P D).v + tp D.v := by
  rw [valid_iff] at h
  obtain ⟨hm, -, hdv⟩ := h
  have hu0 : tp D.u ≠ 0 := hm.ne_zero
  have hPv : tp P - tp D.v ^ 2 ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree (sub_eq_zero.1 h0)
    rw [Polynomial.natDegree_pow, hP] at this; omega
  set q := (tp P - tp D.v ^ 2) / tp D.u with hq
  have hfac : tp P - tp D.v ^ 2 = tp D.u * q := (EuclideanDomain.mul_div_cancel' hu0 hdv).symm
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hfac; exact hPv hfac
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
  have hU : tp (reduceStep P D).u = Polynomial.C q.leadingCoeff⁻¹ * q := by
    show tp (monicize ((P - D.v * D.v) / D.u)) = _
    rw [tp_monicize, tp_div, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, ← sq]
  have hUm : (Polynomial.C q.leadingCoeff⁻¹ * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  refine ⟨q.leadingCoeff, hlc, ?_, ?_⟩
  · rw [hU, hfac, show tp D.u * q = tp D.u * (Polynomial.C (q.leadingCoeff * q.leadingCoeff⁻¹) * q) by
      rw [mul_inv_cancel₀ hlc, Polynomial.C_1, one_mul], Polynomial.C_mul]; ring
  · have hv' : tp (reduceStep P D).v = (-tp D.v) % tp (reduceStep P D).u := by
      show tp ((-D.v) % monicize ((P - D.v * D.v) / D.u)) = _
      rw [tp_mod_monic _ _ (by rw [show monicize ((P - D.v * D.v) / D.u) = (reduceStep P D).u from rfl, hU]; exact hUm),
        CPolynomial.toPoly_neg]; rfl
    rw [hv']
    refine ⟨-((-tp D.v) / tp (reduceStep P D).u), ?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]; ring

end Bridge

section Match

open Classical

variable {C : Type} [Field C]

lemma ite_mult_eq (u v : C[X]) (a b : C) :
    (if u.eval a = 0 ∧ v.eval a = b then (rootMultiplicity a u : ℤ) else 0) =
      (if v.eval a = b then (rootMultiplicity a u : ℤ) else 0) := by
  by_cases hu : u.eval a = 0
  · simp [hu]
  · simp [hu, rootMultiplicity_eq_zero hu]

lemma ite_mult_eq' {u' v' v : C[X]} (h : u' ∣ v' + v) (a b : C) :
    (if u'.eval a = 0 ∧ v'.eval a = b then (rootMultiplicity a u' : ℤ) else 0) =
      (if -v.eval a = b then (rootMultiplicity a u' : ℤ) else 0) := by
  by_cases hu : u'.eval a = 0
  · have h0 : (v' + v).eval a = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h hu
    rw [Polynomial.eval_add] at h0
    have : v'.eval a = -v.eval a := eq_neg_of_add_eq_zero_left h0
    simp [hu, this]
  · simp [hu, rootMultiplicity_eq_zero hu]

lemma wei_mult {u v P : C[X]} {a : C} (hP : P.eval a = 0) (h : u ∣ P - v ^ 2) :
    (if u.eval a = 0 ∧ v.eval a = 0 then (rootMultiplicity a u : ℤ) else 0) =
      rootMultiplicity a u := by
  by_cases hu : u.eval a = 0
  · have h0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h hu
    rw [Polynomial.eval_sub, Polynomial.eval_pow, hP, zero_sub, neg_eq_zero] at h0
    simp [hu, pow_eq_zero_iff (two_ne_zero) |>.1 h0]
  · simp [hu, rootMultiplicity_eq_zero hu]

end Match

section V2

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

lemma red_fn_ne_zero {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {v u : C[X]} (hu : u ≠ 0) : red_fn R v u ≠ 0 := by
  have hpsi : Function.Injective R.psi := R.psi.injective
  have halg : Function.Injective (algebraMap C[X] (RatFunc C)) := IsFractionRing.injective _ _
  refine div_ne_zero ?_ ?_
  · intro h0
    have hy : R.y = R.psi (-(algebraMap C[X] (RatFunc C) v)) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0
    have := R.rad
    rw [hy, ← map_pow, HypRealization.ev_eq] at this
    exact Pc_not_sq hc _ (hpsi this)
  · rw [ne_eq, ← map_zero R.psi]
    intro h0
    exact hu (halg (hpsi h0 |>.trans (map_zero _).symm))

/-- **V2, with its function** `(y + v)/u`. -/
theorem reduceStep_div_fn {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D : MP (QF d)) (hD : D.Valid (polyQF d inp.P))
    (hdeg : genus inp.P < D.u.natDegree) :
    HasDivG hc R (red_fn R ((tp D.v).map σ) ((tp D.u).map σ))
      (mpDiv σ (reduceStep (polyQF d inp.P) D) - mpDiv σ D) := by
  set PQ := polyQF d inp.P with hPQ
  have hdegP : (tp PQ).natDegree = 2 * genus inp.P + 1 := by
    rw [natDegree_tp_polyQF]; obtain ⟨k, hk⟩ := hodd; simp only [genus, hk]; omega
  obtain ⟨c₀, hc₀, hfac, hdvd⟩ := reduceStep_fac hdegP hD
  obtain ⟨hD', -⟩ := reduceStep_valid hdegP hD (by rwa [CPolynomial.natDegree_toPoly] at hdeg)
  rw [valid_iff] at hD hD'
  have hPk := tp_polyQF_map σ inp
  have hc₀C : σ c₀ ≠ 0 := (map_ne_zero σ).2 hc₀
  have hinj : Function.Injective σ := σ.injective
  have huC : (tp D.u).map σ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hD.1.ne_zero
  have hu'C : (tp (reduceStep PQ D).u).map σ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hD'.1.ne_zero
  have hfacC : Pk (C := C) inp - ((tp D.v).map σ) ^ 2 =
      Polynomial.C (σ c₀) * (tp D.u).map σ * (tp (reduceStep PQ D).u).map σ := by
    rw [← hPk]; have := congrArg (Polynomial.map σ) hfac
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul] using this
  have hdvdC : (tp (reduceStep PQ D).u).map σ ∣ (tp (reduceStep PQ D).v).map σ + (tp D.v).map σ := by
    simpa [Polynomial.map_add] using Polynomial.map_dvd σ hdvd
  have hdvdD : (tp D.u).map σ ∣ Pk (C := C) inp - ((tp D.v).map σ) ^ 2 := by
    rw [← hPk]; simpa [Polynomial.map_sub, Polynomial.map_pow] using Polynomial.map_dvd σ hD.2.2
  have hdvdD' : (tp (reduceStep PQ D).u).map σ ∣
      Pk (C := C) inp - ((tp (reduceStep PQ D).v).map σ) ^ 2 := by
    rw [← hPk]; simpa [Polynomial.map_sub, Polynomial.map_pow] using Polynomial.map_dvd σ hD'.2.2
  refine ⟨red_fn_ne_zero hc R huC, fun q hq => ?_⟩
  rcases used_kinds hc hodd hq with ⟨α, G, hk⟩ | ⟨α, G, hk⟩ | ⟨G, hk⟩
  · rw [ptcG_ord hk, Pi.sub_apply,
      ord_place_ordinary hc R hc₀C huC hu'C hfacC q hk.1 hk.2.1 hk.2.2.2 hk.2.2.1]
    simp only [mpDiv]
    rw [ite_mult_eq' hdvdC, ite_mult_eq]
  · rw [ptcG_wei hk, Pi.sub_apply,
      ord_place_weierstrass hc R hc₀C huC hu'C hfacC q hk.1 hk.2.1 hk.2.2.1 hk.2.2.2]
    simp only [mpDiv]
    rw [wei_mult hk.1 hdvdD', wei_mult hk.1 hdvdD]
  · have hoddk : Odd (Pk (C := C) inp).natDegree := by rw [Pk_natDegree_eq]; exact hodd
    rw [ptcG_inf hk, Pi.sub_apply,
      ord_place_infinity hc R hc₀C huC hu'C hfacC hoddk q hk.1 hk.2.1 hk.2.2]
    simp only [mpDiv]
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      ← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]
    ring

/-- **V2 (the reduction step's divisor identity; J5a, prototyped against the library).**
`div((y + v)/u) = div(u′, v′) − div(u, v) + (deg u − deg u′)·∞`. -/
theorem reduceStep_div {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D : MP (QF d)) (hD : D.Valid (polyQF d inp.P))
    (hdeg : genus inp.P < D.u.natDegree) :
    ∃ h : L, HasDivG hc R h (mpDiv σ (reduceStep (polyQF d inp.P) D) - mpDiv σ D) :=
  ⟨_, reduceStep_div_fn hc hodd R σ D hD hdeg⟩

end V2

end Risch.Jac
