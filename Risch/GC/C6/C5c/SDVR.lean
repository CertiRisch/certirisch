import Risch.GC.C6.Prime
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# ADR 0065 C6-7c (c-1): the `R`-integral subring `S = σ⁻¹(ℤ_p)` of `K` is a DVR (§24.1; replaces `ZqPID`)

For a degree-one prime `R` of a number field `K` realized by `σ : K →+* ℚ_p`, `S` is C6-7a's
`(RedData.ofPrime R hR).S` and `σS` its reduction `S → ZMod p`. This file proves what C5c used of `Zq`:
* `S` is a discrete valuation ring with uniformizer `p` (`isDiscreteValuationRing_ZS`), hence a PID;
* `K` is its fraction field (`isFractionRing_ZS`);
* `σS` is onto, with kernel `p·S` (`σS_eq_zero_iff`, `exists_eq_p_mul`);
* every ring map out of `S` into a ring of characteristic `p` factors through `σS` (`ringHom_ZS_eq`), the `K`-form of
  C5c's `ringHom_Zq_eq`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC Risch.GC.C6

variable {K : Type} [Field K] [CharZero K] {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}

/-- `S`: the `σ`-integral elements of `K`. -/
noncomputable abbrev ZS (hR : R.Realizes σ) : Subring K := (RedData.ofPrime R hR).S

/-- The reduction `S → ZMod p`. -/
noncomputable abbrev σS (hR : R.Realizes σ) : ZS hR →+* ZMod R.p := (RedData.ofPrime R hR).φ

variable (hR : R.Realizes σ)

lemma mem_ZS {x : K} : x ∈ ZS hR ↔ ‖σ x‖ ≤ 1 := by
  change x ∈ (PadicInt.subring R.p).comap σ ↔ _
  rw [Subring.mem_comap, PadicInt.mem_subring_iff]

lemma isInt_iff_ZS (x : K) : R.isInt x = true ↔ x ∈ ZS hR := (RedData.ofPrime R hR).isIn_iff x

lemma σS_apply (x : ZS hR) : σS hR x = PadicInt.toZMod ⟨σ x, (mem_ZS hR).1 x.2⟩ := rfl

lemma res_eq_σS (x : ZS hR) : R.res x = σS hR x := (RedData.ofPrime R hR).ρ_eq x x.2

include hR in
lemma res_zero : R.res 0 = 0 := by
  rw [res_eq_σS hR ⟨0, (ZS hR).zero_mem⟩, show (⟨0, (ZS hR).zero_mem⟩ : ZS hR) = 0 from rfl, map_zero]

include hR in
lemma res_one : R.res 1 = 1 := by
  rw [res_eq_σS hR ⟨1, (ZS hR).one_mem⟩, show (⟨1, (ZS hR).one_mem⟩ : ZS hR) = 1 from rfl, map_one]

lemma one_lt_p : (1 : ℝ) < R.p := by exact_mod_cast (Fact.out : R.p.Prime).one_lt

lemma norm_σ_p : ‖σ (R.p : K)‖ = (R.p : ℝ)⁻¹ := by rw [map_natCast, Padic.norm_p]

/-- `p` as an element of `S`. -/
def pS : ZS hR := ⟨R.p, (mem_ZS hR).2 (by rw [norm_σ_p]; exact inv_le_one_of_one_le₀ (one_lt_p).le)⟩

lemma norm_le_inv_p_of_lt_one {y : ℚ_[R.p]} (h : ‖y‖ < 1) : ‖y‖ ≤ (R.p : ℝ)⁻¹ := by
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one y (-1)).2 (by simpa using h)
  simpa [zpow_neg, zpow_one] using this

lemma isUnit_iff_norm (x : ZS hR) : IsUnit x ↔ ‖σ x‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖σ (u : K)‖ * ‖σ ((u⁻¹ : (ZS hR)ˣ) : K)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, map_one, norm_one]
    have ha := (mem_ZS hR).1 (u : ZS hR).2
    have hb := (mem_ZS hR).1 ((u⁻¹ : (ZS hR)ˣ) : ZS hR).2
    by_contra hne
    have hlt : ‖σ (u : K)‖ < 1 := lt_of_le_of_ne ha hne
    have h0 := norm_nonneg (σ ((u⁻¹ : (ZS hR)ˣ) : K))
    have h0' := norm_nonneg (σ (u : K))
    nlinarith
  · intro h
    have hx0 : (x : K) ≠ 0 := by rintro h0; rw [h0, map_zero, norm_zero] at h; exact zero_ne_one h
    have hinv : (x : K)⁻¹ ∈ ZS hR := (mem_ZS hR).2 (by rw [map_inv₀, norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

lemma pS_not_isUnit : ¬ IsUnit (pS hR) := by
  rw [isUnit_iff_norm]
  change ‖σ (R.p : K)‖ ≠ 1
  rw [norm_σ_p]; exact (inv_lt_one_of_one_lt₀ one_lt_p).ne

lemma irreducible_pS : Irreducible (pS hR) := by
  refine ⟨pS_not_isUnit hR, fun a b hab => ?_⟩
  by_contra hne
  simp only [not_or] at hne
  have ha := (mem_ZS hR).1 a.2
  have hb := (mem_ZS hR).1 b.2
  have ha' : ‖σ a‖ < 1 := lt_of_le_of_ne ha (fun h => hne.1 ((isUnit_iff_norm hR a).2 h))
  have hb' : ‖σ b‖ < 1 := lt_of_le_of_ne hb (fun h => hne.2 ((isUnit_iff_norm hR b).2 h))
  have hpab : ‖σ (R.p : K)‖ = ‖σ a‖ * ‖σ b‖ := by
    rw [← norm_mul, ← map_mul, ← Subring.coe_mul, ← hab]; rfl
  rw [norm_σ_p] at hpab
  have h1 := norm_le_inv_p_of_lt_one ha'
  have h2 := norm_le_inv_p_of_lt_one hb'
  have hp := one_lt_p (R := R)
  have hpi : (0 : ℝ) < (R.p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have : ‖σ a‖ * ‖σ b‖ ≤ (R.p : ℝ)⁻¹ * (R.p : ℝ)⁻¹ :=
    mul_le_mul h1 h2 (norm_nonneg _) hpi.le
  have hlt : (R.p : ℝ)⁻¹ * (R.p : ℝ)⁻¹ < (R.p : ℝ)⁻¹ := mul_lt_of_lt_one_left hpi (inv_lt_one_of_one_lt₀ hp)
  linarith

lemma norm_σ_pow_p (n : ℕ) : ‖σ ((R.p : K) ^ n)‖ = (R.p : ℝ) ^ (-(n : ℤ)) := by
  rw [map_pow, norm_pow, norm_σ_p, zpow_neg, zpow_natCast, inv_pow]

lemma exists_associated (x : ZS hR) (hx : x ≠ 0) : ∃ n : ℕ, Associated (pS hR ^ n) x := by
  have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy0 : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  set v := (σ x).valuation
  have hnv : ‖σ x‖ = (R.p : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hy0
  have hv : 0 ≤ v := by
    have h := (mem_ZS hR).1 x.2
    rw [hnv] at h
    have : -v ≤ 0 := (zpow_le_one_iff_right₀ one_lt_p).1 h
    linarith
  refine ⟨v.toNat, ?_⟩
  have hpn0 : ((R.p : K) ^ v.toNat) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : R.p.Prime).ne_zero)
  have hu : ‖σ ((x : K) / (R.p : K) ^ v.toNat)‖ = 1 := by
    rw [map_div₀, norm_div, hnv, norm_σ_pow_p, Int.toNat_of_nonneg hv, ← zpow_sub₀ (by linarith [one_lt_p (R := R)])]
    simp
  have humem : (x : K) / (R.p : K) ^ v.toNat ∈ ZS hR := (mem_ZS hR).2 hu.le
  refine ⟨((isUnit_iff_norm hR ⟨_, humem⟩).2 hu).unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, Subring.coe_mul, Subring.coe_pow, pS]
  field_simp

instance isDiscreteValuationRing_ZS : IsDiscreteValuationRing (ZS hR) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨pS hR, irreducible_pS hR, fun {x} hx => exists_associated hR x hx⟩

instance isPrincipalIdealRing_ZS : IsPrincipalIdealRing (ZS hR) := inferInstance

instance isFractionRing_ZS : IsFractionRing (ZS hR) K := by
  refine IsFractionRing.of_field (ZS hR) K fun z => ?_
  by_cases hz : z = 0
  · exact ⟨0, 1, by simp [hz]⟩
  have hy0 : σ z ≠ 0 := (map_ne_zero σ).2 hz
  set v := (σ z).valuation
  set N := (-v).toNat
  have hpN0 : ((R.p : K) ^ N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : R.p.Prime).ne_zero)
  have hmem : z * (R.p : K) ^ N ∈ ZS hR := by
    rw [mem_ZS, map_mul, norm_mul, Padic.norm_eq_zpow_neg_valuation hy0, norm_σ_pow_p,
      ← zpow_add₀ (by linarith [one_lt_p (R := R)])]
    refine zpow_le_one_of_nonpos₀ (one_lt_p).le ?_
    have : -v ≤ (N : ℤ) := Int.self_le_toNat _
    linarith
  refine ⟨⟨_, hmem⟩, pS hR ^ N, ?_⟩
  change z = z * (R.p : K) ^ N / (((R.p : K)) ^ N)
  rw [mul_div_cancel_right₀ _ hpN0]

lemma σS_eq_zero_iff (x : ZS hR) : σS hR x = 0 ↔ ‖σ x‖ < 1 := by
  have key : ∀ y : ℤ_[R.p], PadicInt.toZMod y = 0 ↔ ‖y‖ < 1 := fun y => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  exact key ⟨σ x, (mem_ZS hR).1 x.2⟩

lemma exists_eq_p_mul (x : ZS hR) (h : σS hR x = 0) : ∃ y : ZS hR, x = pS hR * y := by
  have hlt := (σS_eq_zero_iff hR x).1 h
  have hle := norm_le_inv_p_of_lt_one hlt
  have hp0 : (R.p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : R.p.Prime).ne_zero
  have hmem : (x : K) / R.p ∈ ZS hR := by
    rw [mem_ZS, map_div₀, norm_div, norm_σ_p, div_inv_eq_mul]
    have hp := one_lt_p (R := R)
    calc ‖σ x‖ * R.p ≤ (R.p : ℝ)⁻¹ * R.p := mul_le_mul_of_nonneg_right hle (by linarith)
      _ = 1 := inv_mul_cancel₀ (by linarith)
  exact ⟨⟨_, hmem⟩, Subtype.ext (by change (x : K) = R.p * ((x : K) / R.p); field_simp)⟩

lemma σS_surjective : Function.Surjective (σS hR) := fun a => by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  exact ⟨n, map_intCast _ n⟩

/-- **Every ring map out of `S` into a ring of characteristic `p` factors through `σS`** (C5c's `ringHom_Zq_eq`). -/
lemma ringHom_ZS_eq {L : Type*} [CommRing L] [CharP L R.p] (f : ZS hR →+* L) (g : ZMod R.p →+* L) :
    f = g.comp (σS hR) := by
  ext x
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (σS hR x)
  obtain ⟨y, hy⟩ := exists_eq_p_mul hR (x - n) (by rw [map_sub, map_intCast, hn, sub_self])
  have hfp : f (pS hR) = 0 := by
    have : pS hR = (R.p : ZS hR) := Subtype.ext rfl
    rw [this, map_natCast, CharP.cast_eq_zero]
  have hx : x = n + pS hR * y := by rw [← hy]; ring
  rw [RingHom.comp_apply, ← hn, map_intCast, hx, map_add, map_mul, hfp, zero_mul, add_zero, map_intCast]

end Risch.GC.C5c.OverK
