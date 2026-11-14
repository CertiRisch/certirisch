import Risch.JacK.SpecGlobal
import Risch.JacK.ResidueAll
import Risch.JacK.DistRoots
import Risch.Jac.Disc.Branch
import Risch.Jac.Disc.KernelMulti

/-!
# ADR 0027 K5 (Step 2): Lemma S, lifted to `ℤ_p`, and the per-disc specialization

`spec_lift`: from the per-centre divisibility mod `p` and the degree bound (`spec_from_dvd`),
`A = a·Den + p·A₁`, `B = p·B₁` with `a` a unit (`Den̄ = ∏ (x − z̄ᵢ)^{eᵢ}`). Each disc's tiny-Abel
datum then satisfies `u·Z = D + p·B′` (the library's `kernel_multi` pattern).
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Mathlib's distinguished polynomials (at the maximal ideal) are the library's `Dist`. -/
lemma dist_of_isDistinguishedAt {W : ℤ_[p][X]}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) : Dist W := by
  refine ⟨hW.monic, ?_⟩
  rw [Ideal.mem_map_C_iff]
  intro n
  rw [Ip, ← PadicInt.maximalIdeal_eq_span_p, coeff_sub, coeff_X_pow]
  rcases lt_trichotomy n W.natDegree with h | h | h
  · rw [if_neg (by omega), sub_zero]; exact hW.mem h
  · rw [if_pos h, h, hW.monic.coeff_natDegree, sub_self]; exact Ideal.zero_mem _
  · rw [if_neg (by omega), sub_zero, coeff_eq_zero_of_natDegree_lt h]; exact Ideal.zero_mem _

/-- **Lemma S, lifted.** -/
theorem spec_lift {ι : Type*} (s : Finset ι) (z : ι → ℤ_[p]) (hz : Set.InjOn (fun i => red (z i)) s)
    (e : ι → ℕ) {A B f Den : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hDen : Den.map red = ∏ i ∈ s, (X - C (red (z i))) ^ e i)
    (hdv : ∀ i ∈ s, (X - C (red (z i))) ^ e i ∣ A.map red ∧ (X - C (red (z i))) ^ e i ∣ B.map red)
    (hinf : ((A.map red) ^ 2 - (B.map red) ^ 2 * f.map red).natDegree ≤ 2 * ∑ i ∈ s, e i)
    (hprim : A.map red ≠ 0 ∨ B.map red ≠ 0) :
    ∃ (a : ℤ_[p]) (A₁ B₁ : ℤ_[p][X]), IsUnit a ∧ A = C a * Den + C (p : ℤ_[p]) * A₁ ∧
      B = C (p : ℤ_[p]) * B₁ := by
  obtain ⟨hB0, c, hc⟩ := spec_from_dvd s (fun i => red (z i)) hz e hf hdv hinf
  have hc0 : c ≠ 0 := by
    rintro rfl
    rcases hprim with h | h
    · exact h (by rw [hc, C_0, zero_mul])
    · exact h hB0
  set a : ℤ_[p] := ((c.val : ℕ) : ℤ_[p])
  have ha : red a = c := by simp only [a, map_natCast, ZMod.natCast_zmod_val]
  have hau : IsUnit a := isUnit_of_red_ne_zero (by rw [ha]; exact hc0)
  obtain ⟨A₁, hA₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := A - C a * Den) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, ha, hc, hDen, sub_self])
  obtain ⟨B₁, hB₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := B) hB0
  exact ⟨a, A₁, B₁, hau, by rw [← hA₁]; ring, hB₁⟩

end Risch.JacK

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The tiny-Abel datum of a disc**, from the disc's numerator `G = Z·h` (`Z` distinguished, `h` a
unit) and its specialization `G = a·D·Wp + p·G₁` (`D` distinguished, `Wp` a unit, `a` a unit). -/
noncomputable def discOf (ω : PowerSeries ℤ_[p]) (Z D : ℤ_[p][X]) (a : ℤ_[p])
    (h hinv Wp Wi G₁ : PowerSeries ℤ_[p]) : Disc p :=
  ⟨toQ ω, integ (toQ ω), Z, D, (a : ℚ_[p])⁻¹ • toQ (h * Wi), (a : ℚ_[p]) • toQ (hinv * Wp),
    (a : ℚ_[p])⁻¹ • toQ (G₁ * Wi)⟩

theorem discOf_hyp {ω : PowerSeries ℤ_[p]} {Z D : ℤ_[p][X]} {a : ℤ_[p]}
    {G h hinv Wp Wi G₁ : PowerSeries ℤ_[p]} (hZ : Dist Z) (hD : Dist D) (ha : IsUnit a)
    (hh : h * hinv = 1) (hW : Wp * Wi = 1) (hG : G = (Z : PowerSeries ℤ_[p]) * h)
    (hspec : G = PowerSeries.C a * (D : PowerSeries ℤ_[p]) * Wp + PowerSeries.C (p : ℤ_[p]) * G₁) :
    (discOf ω Z D a h hinv Wp Wi G₁).Hyp := by
  have han : ‖(a : ℚ_[p])‖ = 1 := by rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.1 ha
  have ha0 : (a : ℚ_[p]) ≠ 0 := by intro h0; rw [h0, norm_zero] at han; exact zero_ne_one han
  have hainv : ‖(a : ℚ_[p])⁻¹‖ = 1 := by rw [norm_inv, han, inv_one]
  refine ⟨integral_toQ _, derivative_integ _, hZ, hD, (integral_toQ _).smul hainv.le,
    (integral_toQ _).smul han.le, ?_, (integral_toQ _).smul hainv.le, ?_⟩
  · show (a : ℚ_[p])⁻¹ • toQ (h * Wi) * ((a : ℚ_[p]) • toQ (hinv * Wp)) = 1
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ha0, one_smul, ← map_mul,
      show h * Wi * (hinv * Wp) = (h * hinv) * (Wp * Wi) by ring, hh, hW, one_mul, map_one]
  · show (a : ℚ_[p])⁻¹ • toQ (h * Wi) * ps Z = ps D + (p : ℚ_[p]) • ((a : ℚ_[p])⁻¹ • toQ (G₁ * Wi))
    have hQ := congrArg (fun H => toQ (H * Wi)) (hG.symm.trans hspec)
    simp only [map_mul, map_add, toQ_coe, PowerSeries.map_C] at hQ
    have hWq := congrArg toQ hW
    rw [map_mul, map_one] at hWq
    simp only [PowerSeries.smul_eq_C_mul, map_mul]
    rw [show PadicInt.Coe.ringHom a = (a : ℚ_[p]) from rfl,
      show PadicInt.Coe.ringHom (p : ℤ_[p]) = (p : ℚ_[p]) by simp] at hQ
    have hcc : PowerSeries.C (a : ℚ_[p])⁻¹ * PowerSeries.C (a : ℚ_[p]) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    linear_combination PowerSeries.C (a : ℚ_[p])⁻¹ * hQ +
      (ps D * PowerSeries.C (a : ℚ_[p])⁻¹ * PowerSeries.C (a : ℚ_[p])) * hWq + ps D * hcc

end Risch.JacK

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A distinguished polynomial dividing `p·g` divides `g`** (in `ℤ_p⟦t⟧`). -/
theorem dvd_of_dvd_p_mul {Z : ℤ_[p][X]} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {g : PowerSeries ℤ_[p]} (h : (Z : PowerSeries ℤ_[p]) ∣ PowerSeries.C (p : ℤ_[p]) * g) :
    (Z : PowerSeries ℤ_[p]) ∣ g := by
  set G : PowerSeries ℤ_[p] := (Z : PowerSeries ℤ_[p])
  have hmap : G.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])) =
      (PowerSeries.X) ^ Z.natDegree := by
    rw [show G = (Z : PowerSeries ℤ_[p]) from rfl, ← Polynomial.polynomial_map_coe,
      hZ.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
  have hg : G.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
    intro h0
    have h1 : G.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])) = 0 := h0
    rw [hmap] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  have hord : (G.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]))).order.toNat =
      Z.natDegree := by
    rw [hmap, PowerSeries.order_X_pow]; rfl
  obtain ⟨q, r, hdeg, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (f := g) hg
  obtain ⟨s, hs⟩ := h
  -- `G (s − p q) = p r`
  have heq : G * (s - PowerSeries.C (p : ℤ_[p]) * q) = ((C (p : ℤ_[p]) * r : ℤ_[p][X]) : PowerSeries ℤ_[p]) := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, mul_sub, ← hs, hqr]; ring
  have hdeg' : (C (p : ℤ_[p]) * r).degree <
      (G.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]))).order.toNat := by
    calc (C (p : ℤ_[p]) * r).degree = r.degree := degree_C_mul (by exact_mod_cast hp.out.ne_zero)
      _ < _ := hdeg
  have hW : PowerSeries.IsWeierstrassDivisorAt G (IsLocalRing.maximalIdeal ℤ_[p]) :=
    PowerSeries.IsWeierstrassDivisor.of_map_ne_zero hg
  obtain ⟨-, hr0⟩ := hW.eq_zero_of_mul_eq hdeg' heq
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hr : r = 0 := by
    rcases mul_eq_zero.1 hr0 with h1 | h1
    · exact absurd (C_eq_zero.1 h1) hp0
    · exact h1
  rw [hqr, hr, Polynomial.coe_zero, add_zero]
  exact dvd_mul_right _ _


/-- **The datum of a rational pair disc** (centre `c ∈ ℤ_p`, branch `Y`, `φ″ = (A + By)/Den`,
`Den = V(x − c)^N · Wo`): zeros `W^N` (the `+` branch, `A + BY = W^N h`), poles `V^N`, and Lemma S
lifted (`A = a·Den + p A₁`, `B = p B₁`) gives the specialization. -/
theorem pair_disc_hyp {A B A₁ B₁ Den Wo W V H : ℤ_[p][X]} {c a : ℤ_[p]} (N : ℕ)
    {Y Yinv h hinv Wi : PowerSeries ℤ_[p]} (hW : Dist W) (hV : Dist V) (ha : IsUnit a)
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hDen : Den = Dx c (V ^ N) * Wo)
    (hWi : ((Wo.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Wi = 1)
    (hh : h * hinv = 1)
    (hG : ((A.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
      ((B.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h) :
    (discOf (((H.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv) (W ^ N) (V ^ N) a h hinv
      ((Wo.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) Wi
      (((A₁.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
        ((B₁.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y)).Hyp := by
  refine discOf_hyp (hW.pow N) (hV.pow N) ha hh hWi hG ?_
  rw [hA, hB, hDen]
  simp only [add_comp, mul_comp, C_comp, Dx_comp, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_C]
  ring

end Risch.JacK

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]
variable {p : ℕ} [hp : Fact p.Prime]

lemma isDistinguishedAt_pow {V : ℤ_[p][X]}
    (hV : V.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (N : ℕ) :
    (V ^ N).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  induction N with
  | zero =>
    rw [pow_zero]
    exact ⟨⟨fun h => by simp [natDegree_one] at h⟩, monic_one⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hV

/-- **The residue term of a rational pair disc**: `a^{-j}` times the `x`-line residue of the
partial-fraction numerator `rr` at `Dx c (V^N)^j`. The `ι` side (`A − BY = V^N h′`) gives the
regularity `pair_local_res` needs, through Lemma S (`dvd_of_dvd_p_mul`). -/
theorem pair_disc_res {f A B A₁ B₁ Den Wo V H rr S : ℤ_[p][X]} {c a : ℤ_[p]} (N : ℕ)
    {Y Yinv h' Wi : PowerSeries ℤ_[p]} (hV : V.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hY : Y ^ 2 = ((f.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p])) (hYi : Y * Yinv = 1)
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hDen : Den = Dx c (V ^ N) * Wo)
    (hWi : ((Wo.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Wi = 1)
    (hGm : ((A.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
      ((B.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y =
        ((V ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h')
    (j : ℕ) (hS : C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 - rr * Wo ^ j = Dx c (V ^ N) ^ j * S) :
    res ((V ^ N) ^ j) (toQ (((H.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Yinv) *
      ((a : ℚ_[p])⁻¹ • toQ ((((A₁.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
        ((B₁.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y) * Wi)) ^ j) =
      (a : ℚ_[p])⁻¹ ^ j * ((resP (Dx c (V ^ N) ^ j) rr : ℤ_[p]) : ℚ_[p]) := by
  have hVN := isDistinguishedAt_pow hV N
  -- the `ι` side is regular: `V^N ∣ A₁ − B₁ Y`
  have hι : ((V ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∣
      ((A₁.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
        ((B₁.comp (X + C c) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y := by
    refine dvd_of_dvd_p_mul hVN ⟨h' - PowerSeries.C a * ((Wo.comp (X + C c) : ℤ_[p][X]) :
      PowerSeries ℤ_[p]), ?_⟩
    rw [hA, hB, hDen] at hGm
    simp only [add_comp, mul_comp, C_comp, Dx_comp, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C] at hGm
    linear_combination hGm
  obtain ⟨v, hv⟩ := hι
  rw [_root_.smul_pow, mul_smul_comm, res_smul,
    pair_local_res (dist_of_isDistinguishedAt hVN) hY hYi hWi hv j hS]

end Risch.JacK
