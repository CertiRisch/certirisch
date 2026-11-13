import Risch.Jac.Disc.NewtonMulti
import Risch.Jac.Disc.ResidueMulti

/-!
# Tiny Abel, part 11: the several-disc kernel theorem (J1–J4 composed)

`B = ∑ᵢ Qᵢ` (`d ≤ g` base points, the disc centres `xᵢ`, the `x̄ᵢ` distinct, `ȳᵢ ≠ 0`), `E = ∑ᵢ Pᵢ`
with `tᵢ(Pᵢ) = τᵢ ∈ pℤ_p`, not all `τᵢ = 0` (`E ≡ B`, `E ≠ B`). If `M (E - B) = div φ₀` with
`φ₀ = (A + B y) / ∏ (x - xᵢ)^M`, its divisor facts give, in disc `i`: `A + B Yᵢ = (t - τᵢ)^M uᵢ`
(zeros), `A - B Yᵢ = t^M uᵢ′` (in `ιUᵢ`), and `deg(A² - B² f) ≤ 2dM` (regular at `∞`).

**Theorem (`kernel_multi`).** No such `φ₀`: modulo the divisor facts and the branches, `E - B` has
infinite order. Proof: `spec_lift_multi` (J2) gives the specialization in every disc;
`residue_multi` (J2) the residue theorem; `tiny_abel` (J3) gives `∑ᵢ M (F_{ji}(τᵢ) - F_{ji}(0)) = 0`
for `ω_j = x^j dx / y`, `j < d` (power sums, J1); `newton_multi` (J4) contradicts it.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/KernelMulti.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PS" => PowerSeries ℚ_[p]
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The pole polynomial at every centre: `t^M`, written `(t - 0)^M`. -/
noncomputable abbrev D0 (M : ℕ) : ℤ_[p][X] := (X - C 0) ^ M

/-- The other discs' poles, seen from disc `i`. -/
noncomputable def Wo {d : ℕ} (x : Fin d → ℤ_[p]) (M : ℕ) (i : Fin d) : ℤ_[p][X] :=
  (∏ k ∈ Finset.univ.erase i, Dx (x k) (D0 (p := p) M)).comp (X + C (x i))

lemma prod_comp_eq {d : ℕ} (x : Fin d → ℤ_[p]) (M : ℕ) (i : Fin d) :
    (∏ k, Dx (x k) (D0 (p := p) M)).comp (X + C (x i)) = D0 M * Wo x M i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comp, Dx_comp, Wo]

lemma dist_D0 (M : ℕ) : Dist (D0 (p := p) M) :=
  (dist_X_sub_C (p := p) (a := 0) (zero_mem _)).pow M

lemma natDegree_D0 (M : ℕ) : (D0 (p := p) M).natDegree = M := by
  rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]

lemma natDegree_prod_Dx {d : ℕ} (x : Fin d → ℤ_[p]) (M : ℕ) :
    (∏ k, Dx (x k) (D0 (p := p) M)).natDegree = d * M := by
  rw [natDegree_prod_of_monic _ _ (fun k _ => Dx_monic (dist_D0 M).1)]
  simp [Dx]

/-- **The several-disc kernel theorem.** -/
theorem kernel_multi (hp2 : p ≠ 2) {g d M : ℕ} (hdg : d ≤ g) (hM : 1 ≤ M)
    {f A B : ℤ_[p][X]} (hf : f.natDegree = 2 * g + 1) (hfo : Odd (f.map red).natDegree)
    (x : Fin d → ℤ_[p]) (hx : Function.Injective fun i => red (x i))
    (τ : Fin d → ℤ_[p]) (hτ : ∀ i, τ i ∈ Ip p) (hτ0 : τ ≠ 0)
    (Y Yinv Woinv u v u' : Fin d → PowerSeries ℤ_[p])
    (hY : ∀ i, Y i ^ 2 = ((f.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]))
    (hYi : ∀ i, Y i * Yinv i = 1) (hYu : ∀ i, red (PowerSeries.constantCoeff (Y i)) ≠ 0)
    (hWo : ∀ i, ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Woinv i = 1)
    (hZu : ∀ i, ((A.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
      ((B.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i =
        (((X - C (τ i)) ^ M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * u i)
    (huv : ∀ i, u i * v i = 1)
    (hιD : ∀ i, ((A.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
      ((B.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i =
        ((D0 M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * u' i)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (d * M)) : False := by
  classical
  obtain ⟨i₁, hi₁⟩ : ∃ i, τ i ≠ 0 := by
    by_contra h; push Not at h; exact hτ0 (funext h)
  -- 1. the specialization lemma, several discs
  have hS : SpecHypMulti (Finset.univ : Finset (Fin d)) x f A B Y (fun _ => M) :=
    { p_odd := hp2
      f_odd := hfo
      x_inj := fun i _ k _ h => hx h
      Y_unit := fun i _ => hYu i
      hU := fun i _ => ⟨(X - C (τ i)) ^ M, u i, (dist_X_sub_C (hτ i)).pow M,
        by rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one], hZu i⟩
      hι := fun i _ => ⟨D0 M, u' i, dist_D0 M, natDegree_D0 M, hιD i⟩
      hinf := by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hinf }
  obtain ⟨⟨B₁, hB₁⟩, c, A₁, hA₁⟩ := spec_lift_multi hS
  set Pr : ℤ_[p][X] := ∏ k, Dx (x k) (D0 (p := p) M)
  have hPr : ∏ k ∈ (Finset.univ : Finset (Fin d)), (X - C (x k)) ^ M = Pr := by
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [Dx, D0, pow_comp, sub_comp, X_comp, C_comp, map_zero, sub_zero]
  rw [hPr] at hA₁
  -- 2. `c` is a unit
  have hcu : IsUnit c := by
    by_contra hnu
    have hc0 : red c = 0 := (toZMod_eq_zero_iff _).2 (by
      show _ ∈ Ideal.span {(p : ℤ_[p])}
      rw [← PadicInt.maximalIdeal_eq_span_p]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu)
    have hp0 : (C (p : ℤ_[p])).map red = 0 := by rw [map_C, map_natCast, ZMod.natCast_self, C_0]
    have hA0 : A.map red = 0 := by
      rw [hA₁, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, hc0, C_0, hp0,
        zero_mul, zero_mul, add_zero]
    have hB0 : B.map red = 0 := by rw [hB₁, Polynomial.map_mul, hp0, zero_mul]
    have hred := congrArg (PowerSeries.map red) (hZu i₁)
    rw [map_add, map_mul, map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe, map_comp, map_comp, hA0, hB0,
      ((dist_X_sub_C (hτ i₁)).pow M).map_red] at hred
    simp only [zero_comp, Polynomial.coe_zero, zero_mul, add_zero, Polynomial.coe_pow,
      Polynomial.coe_X] at hred
    have hX : (PowerSeries.X : PowerSeries (ZMod p)) ^ ((X - C (τ i₁)) ^ M).natDegree ≠ 0 :=
      pow_ne_zero _ PowerSeries.X_ne_zero
    have hu0 := (mul_eq_zero.1 hred.symm).resolve_left hX
    have := congrArg (PowerSeries.map red) (huv i₁)
    rw [map_mul, hu0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨ci, hci⟩ := hcu.exists_right_inv
  have hcn : ‖(c : ℚ_[p])‖ = 1 := by rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.1 hcu
  have hc0 : (c : ℚ_[p]) ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; exact zero_ne_one hcn
  have hcinv : ‖(c : ℚ_[p])⁻¹‖ = 1 := by rw [norm_inv, hcn, inv_one]
  have hcq : ((ci : ℤ_[p]) : ℚ_[p]) = (c : ℚ_[p])⁻¹ := by
    have hm : (c : ℚ_[p]) * (ci : ℚ_[p]) = 1 := by rw [← PadicInt.coe_mul, hci, PadicInt.coe_one]
    exact (inv_eq_of_mul_eq_one_right hm).symm
  -- the shifted global identity in disc `i`
  have hloc : ∀ i, ((A.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
      ((B.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i =
      PowerSeries.C c * ((D0 M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
        PowerSeries.C (p : ℤ_[p]) * (((A₁.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
          ((B₁.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) := by
    intro i
    rw [hA₁, hB₁]
    simp only [add_comp, mul_comp, C_comp]
    rw [show Pr.comp (X + C (x i)) = D0 M * Wo x M i from prod_comp_eq x M i]
    simp only [ Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C]
    ring
  -- 3. per differential `j < d`: tiny Abel
  have hsum : ∀ j : Fin d, ∑ i, (ev (integ (toQ ((((X ^ (j : ℕ) : ℤ_[p][X]).comp (X + C (x i)) :
      ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv i))) (τ i : ℚ_[p]) - ev (integ (toQ ((((X ^ (j : ℕ) :
      ℤ_[p][X]).comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv i))) 0) = 0 := by
    intro j
    set ω : Fin d → PS := fun i => toQ ((((X ^ (j : ℕ) : ℤ_[p][X]).comp (X + C (x i)) :
      ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv i)
    set Bp : Fin d → PS := fun i => (c : ℚ_[p])⁻¹ •
      toQ ((((A₁.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
        ((B₁.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) * Woinv i)
    let δ : Fin d → Disc p := fun i =>
      ⟨ω i, integ (ω i), (X - C (τ i)) ^ M, D0 M, (c : ℚ_[p])⁻¹ • toQ (u i * Woinv i),
        (c : ℚ_[p]) • toQ (v i * ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p])), Bp i⟩
    have hδ : ∀ i ∈ (Finset.univ : Finset (Fin d)), (δ i).Hyp := by
      intro i _
      refine ⟨integral_toQ _, derivative_integ _, (dist_X_sub_C (hτ i)).pow M, dist_D0 M,
        (integral_toQ _).smul hcinv.le, (integral_toQ _).smul hcn.le, ?_,
        (integral_toQ _).smul hcinv.le, ?_⟩
      · show (c : ℚ_[p])⁻¹ • toQ (u i * Woinv i) * ((c : ℚ_[p]) • toQ (v i * _)) = 1
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, one_smul, ← map_mul]
        rw [show u i * Woinv i * (v i * ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p])) =
          (u i * v i) * (((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Woinv i) by ring,
          huv i, hWo i, one_mul, map_one]
      · -- `uu Z = c⁻¹ (A + B Y) Woinv = D + p Bp`
        show (c : ℚ_[p])⁻¹ • toQ (u i * Woinv i) * ps ((X - C (τ i)) ^ M) =
          ps (D0 M) + (p : ℚ_[p]) • Bp i
        have hQ := congrArg (fun G => toQ (G * Woinv i)) ((hZu i).symm.trans (hloc i))
        simp only [map_mul, map_add, toQ_coe, PowerSeries.map_C] at hQ
        have hW := congrArg toQ (hWo i)
        rw [map_mul, toQ_coe, map_one] at hW
        simp only [Bp, PowerSeries.smul_eq_C_mul, map_mul, map_add, toQ_coe]
        rw [show PadicInt.Coe.ringHom c = (c : ℚ_[p]) from rfl,
          show PadicInt.Coe.ringHom (p : ℤ_[p]) = (p : ℚ_[p]) by simp] at hQ
        have hcc : PowerSeries.C (c : ℚ_[p])⁻¹ * PowerSeries.C (c : ℚ_[p]) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
        linear_combination PowerSeries.C (c : ℚ_[p])⁻¹ * hQ +
          (ps (D0 M) * PowerSeries.C (c : ℚ_[p])⁻¹ * PowerSeries.C (c : ℚ_[p])) * hW +
          ps (D0 M) * hcc
    have hres : ∀ k : ℕ, 1 ≤ k →
        ∑ i ∈ (Finset.univ : Finset (Fin d)), res ((δ i).D ^ k) ((δ i).ω * (δ i).B ^ k) = 0 := by
      intro k hk
      set a : ℤ_[p][X] := C ci * A - Pr
      set b : ℤ_[p][X] := C ci * B
      have hab : Bnd g (∑ i ∈ (Finset.univ : Finset (Fin d)), (D0 (p := p) M).natDegree : ℕ) a b := by
        have hE : (∑ i ∈ (Finset.univ : Finset (Fin d)), (D0 (p := p) M).natDegree) = d * M := by
          simp
        rw [hE]
        have := deg_bounds (e := d * M) hf hinf
        exact ⟨(this.1.C_mul ci).sub (dle_of_natDegree_le (natDegree_prod_Dx x M).le),
          this.2.C_mul ci⟩
      have hι : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          ((a.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
            ((b.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i =
          ((D0 M : ℤ_[p][X]) : PowerSeries ℤ_[p]) *
            (PowerSeries.C ci * u' i - ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p])) := by
        intro i _
        have := hιD i
        have hpcQ := congrArg (fun P : ℤ_[p][X] => (P : PowerSeries ℤ_[p])) (prod_comp_eq x M i)
        simp only [a, b, sub_comp, mul_comp, C_comp, Polynomial.coe_sub,
          Polynomial.coe_mul, Polynomial.coe_C] at this hpcQ ⊢
        linear_combination PowerSeries.C ci * this - hpcQ
      have hR := residue_multi (s := Finset.univ) (fun i _ k _ h => hx h)
        (dle_of_natDegree_le (n := 2 * g + 1) hf.le |>.mono (by push_cast; rfl))
        (dle_of_natDegree_le (n := (j : ℕ)) (natDegree_X_pow_le _) |>.mono (by
          have := j.isLt; omega))
        (fun i _ => dist_D0 M) hab (fun i _ => hY i) (fun i _ => hYi i) (fun i _ => hWo i) hι
        k hk
      -- `toQ ((aᵢ + bᵢYᵢ) Woinvᵢ) = p • Bpᵢ`
      have hpB : ∀ i, toQ ((((a.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
          ((b.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) * Woinv i) =
          (p : ℚ_[p]) • Bp i := by
        intro i
        have hl := hloc i
        have hW := hWo i
        have hab' : (((a.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
            ((b.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) * Woinv i =
            PowerSeries.C (ci * p) * ((((A₁.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
              ((B₁.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i) * Woinv i) := by
          have hpcQ := congrArg (fun P : ℤ_[p][X] => (P : PowerSeries ℤ_[p])) (prod_comp_eq x M i)
          simp only [a, b, sub_comp, mul_comp, C_comp, Polynomial.coe_sub,
            Polynomial.coe_mul, Polynomial.coe_C] at hl hpcQ ⊢
          have hcc : PowerSeries.C ci * PowerSeries.C c = 1 := by
            rw [← map_mul, mul_comm, hci, map_one]
          rw [map_mul]
          linear_combination (PowerSeries.C ci * Woinv i) * hl - Woinv i * hpcQ +
            (((D0 M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p]) *
              Woinv i) * hcc
        rw [hab', map_mul, PowerSeries.map_C, map_mul, PadicInt.Coe.ringHom_apply,
          PadicInt.Coe.ringHom_apply, hcq, PadicInt.coe_natCast]
        simp only [Bp, PowerSeries.smul_eq_C_mul, map_mul]
        ring
      simp only [hpB, _root_.smul_pow, mul_smul_comm, res_smul, ← Finset.mul_sum] at hR
      have hp0 : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
      exact (mul_eq_zero.1 hR).resolve_left hp0
    have hT := tiny_abel Finset.univ δ hδ hres
    have hG : ∀ i, Growth (integ (ω i)) := fun i =>
      growth_of_derivative (integral_toQ _) (derivative_integ _)
    simp only [Disc.lam, δ] at hT
    rw [Finset.sum_congr rfl (fun i _ => by rw [res_pow_deriv (hτ i) (hG i) hM,
      res_pow_deriv (zero_mem _) (hG i) hM, PadicInt.coe_zero, ← mul_sub])] at hT
    rw [← Finset.mul_sum] at hT
    have hM0 : (M : ℚ_[p]) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    exact (mul_eq_zero.1 hT).resolve_left hM0
  -- 4. linear Newton, several discs
  have hη : ∀ i, ‖PowerSeries.constantCoeff (toQ (Yinv i))‖ = 1 := by
    intro i
    have hY0 : ‖PowerSeries.constantCoeff (Y i)‖ = 1 := by
      rw [← PadicInt.isUnit_iff]
      by_contra hnu
      exact hYu i ((toZMod_eq_zero_iff _).2 (by
        show _ ∈ Ideal.span {(p : ℤ_[p])}
        rw [← PadicInt.maximalIdeal_eq_span_p]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu))
    have hc := congrArg PowerSeries.constantCoeff (hYi i)
    rw [map_mul, map_one] at hc
    have hn := congrArg norm hc
    rw [norm_mul, hY0, one_mul, norm_one] at hn
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PadicInt.norm_coe _).trans hn
  obtain ⟨j, hj⟩ := newton_multi hp2 x hx (fun i => PowerSeries.constantCoeff (toQ (Yinv i))) hη
    (fun j i => integ (toQ ((((X ^ (j : ℕ) : ℤ_[p][X]).comp (X + C (x i)) : ℤ_[p][X]) :
      PowerSeries ℤ_[p]) * Yinv i)))
    (fun j i => toQ ((((X ^ (j : ℕ) : ℤ_[p][X]).comp (X + C (x i)) : ℤ_[p][X]) :
      PowerSeries ℤ_[p]) * Yinv i))
    (fun j i => integral_toQ _) (fun j i => derivative_integ _)
    (fun j i => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul]
      congr 1
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, eval_add, eval_X,
        eval_C, zero_add, map_pow]
      rfl)
    (fun i => (τ i : ℚ_[p]))
    (fun i => by
      rw [PadicInt.norm_coe]
      have := (PadicInt.norm_le_pow_iff_mem_span_pow (τ i) 1).2 (by simpa using hτ i)
      simpa using this)
    (fun h => hi₁ (by
      have := congrFun h i₁
      have h2 := PadicInt.norm_coe (τ i₁)
      rw [this, Pi.zero_apply, norm_zero] at h2
      exact norm_eq_zero.1 h2.symm))
  exact hj (hsum j)

end Risch.Jac.Padic
