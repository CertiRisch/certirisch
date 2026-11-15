import Risch.JacK.Pattern

/-!
# ADR 0027 K1b: `𝒪₂ = ℤ_p[√a]` inside `𝕂`, a complete local ring

For a nonsquare unit `a` (`QP2`: `a` and `s ∈ 𝕂` with `s² = a`): `‖u + v s‖ = max(‖u‖, ‖v‖)`
(`norm_elt`, from `‖u² − a v²‖ = max(‖u‖,‖v‖)²`, `norm_sq_sub`), so `𝒪₂ = {u + v s}` (`QP2.R`) is a
local ring with units the elements of norm 1, maximal ideal `(p)`, and `p`-adically complete
(coordinatewise from `ℤ_p`). Hence Mathlib's Weierstrass preparation applies over `𝒪₂`
(`exists_factorization`): the conjugate-pair discs' zero polynomials (K1b, review L-4's model).
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- For a nonsquare unit `a`: `‖u² − a v²‖ = max(‖u‖, ‖v‖)²` (`ℚ_p(√a)` is unramified). -/
lemma norm_sq_sub {a : ℤ_[p]} (ha : IsUnit a) (hns : ¬ IsSquare (red a)) (u v : ℤ_[p]) :
    ‖u ^ 2 - a * v ^ 2‖ = max ‖u‖ ‖v‖ ^ 2 := by
  have han : ‖a‖ = 1 := PadicInt.isUnit_iff.1 ha
  have hu2 : ‖u ^ 2‖ = ‖u‖ ^ 2 := norm_pow u 2
  have hv2 : ‖a * v ^ 2‖ = ‖v‖ ^ 2 := by rw [norm_mul, han, one_mul, norm_pow]
  rcases ne_or_eq ‖u‖ ‖v‖ with hne | heq
  · have hne2 : ‖u ^ 2‖ ≠ ‖-(a * v ^ 2)‖ := by
      rw [norm_neg, hu2, hv2]
      intro h
      exact hne ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h)
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne2, norm_neg, hu2, hv2]
    rcases le_total ‖u‖ ‖v‖ with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [← heq, max_self]
    rcases eq_or_ne v 0 with hv0 | hv0
    · have : u = 0 := norm_eq_zero.1 (heq.trans (by rw [hv0, norm_zero]))
      simp [this, hv0]
    have hu0 : u ≠ 0 := fun h => hv0 (norm_eq_zero.1 (heq ▸ (by rw [h, norm_zero])))
    have hval : u.valuation = v.valuation := by
      have h1 := PadicInt.norm_eq_zpow_neg_valuation hu0
      have h2 := PadicInt.norm_eq_zpow_neg_valuation hv0
      rw [heq, h2] at h1
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
      have := zpow_right_injective₀ (by positivity) hp1.ne' h1
      omega
    set k := v.valuation
    have hu := PadicInt.unitCoeff_spec hu0
    have hv := PadicInt.unitCoeff_spec hv0
    rw [hval] at hu
    set e₁ := (PadicInt.unitCoeff hu0 : ℤ_[p])
    set e₂ := (PadicInt.unitCoeff hv0 : ℤ_[p])
    have he : ‖e₁ ^ 2 - a * e₂ ^ 2‖ = 1 := by
      by_contra hlt
      have hlt' : ‖e₁ ^ 2 - a * e₂ ^ 2‖ < 1 :=
        lt_of_le_of_ne (PadicInt.norm_le_one _) hlt
      have hz : red (e₁ ^ 2 - a * e₂ ^ 2) = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
          PadicInt.mem_nonunits]
        exact hlt'
      have hu2 : IsUnit (red e₂) := (PadicInt.unitCoeff hv0).isUnit.map red
      apply hns
      refine ⟨red e₁ * (red e₂)⁻¹, ?_⟩
      rw [map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at hz
      have h2 : (red e₂) * (red e₂)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
      linear_combination (-(red e₂)⁻¹ ^ 2) * hz + (-(red a) * (1 + red e₂ * (red e₂)⁻¹)) * h2
    rw [hu, hv, show (e₁ * (p : ℤ_[p]) ^ k) ^ 2 - a * (e₂ * (p : ℤ_[p]) ^ k) ^ 2 =
      (e₁ ^ 2 - a * e₂ ^ 2) * ((p : ℤ_[p]) ^ k) ^ 2 by ring, norm_mul, he, one_mul, norm_pow,
      norm_mul, PadicInt.norm_units, one_mul]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma norm_ψ (u : ℤ_[p]) : ‖ψ u‖ = ‖u‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂, norm_algebraMap']; rfl

/-- The data of `ℚ_p(√a)`: a nonsquare unit `a` and a square root `s` of it in `𝕂`. -/
structure QP2 (p : ℕ) [Fact p.Prime] where
  a : ℤ_[p]
  s : PadicAlgCl p
  hs : s ^ 2 = algebraMap ℤ_[p] (PadicAlgCl p) a
  ha : IsUnit a
  hns : ¬ IsSquare (PadicInt.toZMod a)

namespace QP2

variable (Q : QP2 p)

lemma norm_s : ‖Q.s‖ = 1 := by
  have h := congrArg norm Q.hs
  rw [norm_pow, norm_ψ, PadicInt.isUnit_iff.1 Q.ha] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- **`‖u + v√a‖ = max(‖u‖, ‖v‖)`.** -/
lemma norm_elt (u v : ℤ_[p]) : ‖ψ u + ψ v * Q.s‖ = max ‖u‖ ‖v‖ := by
  have hle : ∀ v' : ℤ_[p], ‖ψ u + ψ v' * Q.s‖ ≤ max ‖u‖ ‖v'‖ := fun v' =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_mul, Q.norm_s, mul_one, norm_ψ, norm_ψ])
  refine le_antisymm (hle v) ?_
  set m := max ‖u‖ ‖v‖
  have hprod : (ψ u + ψ v * Q.s) * (ψ u + ψ (-v) * Q.s) = ψ (u ^ 2 - Q.a * v ^ 2) := by
    rw [map_sub, map_mul, map_pow, map_pow, ← Q.hs, map_neg]; ring
  have h1 := congrArg norm hprod
  rw [norm_mul, norm_ψ, norm_sq_sub Q.ha Q.hns] at h1
  have h2 : ‖ψ u + ψ (-v) * Q.s‖ ≤ m := by simpa [m, norm_neg] using hle (-v)
  rcases (norm_nonneg u).lt_or_eq.elim (fun h => Or.inl h) (fun h => Or.inr h) with _ | _ <;>
  · by_contra hlt
    push Not at hlt
    have hm0 : 0 < m := lt_of_le_of_lt (norm_nonneg _) hlt
    have : ‖ψ u + ψ v * Q.s‖ * ‖ψ u + ψ (-v) * Q.s‖ < m * m :=
      calc _ ≤ ‖ψ u + ψ v * Q.s‖ * m := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ < m * m := mul_lt_mul_of_pos_right hlt hm0
    rw [h1] at this; nlinarith

/-- `𝒪₂ = ℤ_p[√a] ⊂ 𝕂`. -/
def R : Subring 𝕂 where
  carrier := {x | ∃ u v : ℤ_[p], x = ψ u + ψ v * Q.s}
  mul_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    refine ⟨u * u' + Q.a * v * v', u * v' + v * u', ?_⟩
    simp only [map_add, map_mul, ← Q.hs]; ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, v, rfl⟩ ⟨u', v', rfl⟩
    exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨u, v, rfl⟩
    exact ⟨-u, -v, by simp only [map_neg]; ring⟩

lemma norm_le_one (x : Q.R) : ‖(x : 𝕂)‖ ≤ 1 := by
  obtain ⟨u, v, hx⟩ := x.2
  rw [hx, norm_elt]; exact max_le (PadicInt.norm_le_one u) (PadicInt.norm_le_one v)

lemma isUnit_iff (x : Q.R) : IsUnit x ↔ ‖(x : 𝕂)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h := congrArg (fun y : Q.R => ‖(y : 𝕂)‖) w.mul_inv
    simp only [Subring.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h
    have h1 := Q.norm_le_one w
    have h2 := Q.norm_le_one ↑w⁻¹
    nlinarith [norm_nonneg ((w : Q.R) : 𝕂), norm_nonneg ((↑w⁻¹ : Q.R) : 𝕂)]
  · intro h1
    obtain ⟨u, v, hx⟩ := x.2
    have hN : IsUnit (u ^ 2 - Q.a * v ^ 2) := by
      rw [PadicInt.isUnit_iff, norm_sq_sub Q.ha Q.hns, ← Q.norm_elt, ← hx, h1, one_pow]
    obtain ⟨w, hw⟩ := hN
    set wi : ℤ_[p] := ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    have hmem : ψ (u * wi) + ψ (-v * wi) * Q.s ∈ Q.R := ⟨u * wi, -v * wi, rfl⟩
    refine IsUnit.of_mul_eq_one (⟨_, hmem⟩ : Q.R) ?_
    apply Subtype.ext
    show (x : 𝕂) * (ψ (u * wi) + ψ (-v * wi) * Q.s) = 1
    have h1 : ψ ((w : ℤ_[p]) * wi) = 1 := by rw [Units.mul_inv, map_one]
    rw [hw] at h1
    rw [hx, ← h1]
    simp only [map_mul, map_neg, map_sub, map_pow, ← Q.hs]; ring

lemma mem_nonunits_iff' (x : Q.R) : x ∈ nonunits Q.R ↔ ‖(x : 𝕂)‖ < 1 := by
  rw [_root_.mem_nonunits_iff, Q.isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne (Q.norm_le_one x) h, fun h => h.ne⟩

instance : IsLocalRing Q.R :=
  IsLocalRing.of_nonunits_add fun x y hx hy => by
    rw [Q.mem_nonunits_iff'] at hx hy ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)

end QP2

namespace QP2

variable (Q : QP2 p)

lemma coord_unique {u v u' v' : ℤ_[p]} (h : ψ u + ψ v * Q.s = ψ u' + ψ v' * Q.s) :
    u = u' ∧ v = v' := by
  have h0 : ‖ψ (u - u') + ψ (v - v') * Q.s‖ = 0 := by
    rw [map_sub, map_sub, show ψ u - ψ u' + (ψ v - ψ v') * Q.s =
      (ψ u + ψ v * Q.s) - (ψ u' + ψ v' * Q.s) by ring, h, sub_self, norm_zero]
  rw [Q.norm_elt] at h0
  have h1 : ‖u - u'‖ = 0 := le_antisymm (h0 ▸ le_max_left _ _) (norm_nonneg _)
  have h2 : ‖v - v'‖ = 0 := le_antisymm (h0 ▸ le_max_right _ _) (norm_nonneg _)
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 h1), sub_eq_zero.1 (norm_eq_zero.1 h2)⟩

/-- `x ∈ (p^n) ⇔ p^n` divides both coordinates. -/
lemma mem_span_pow_iff {x : Q.R} {u v : ℤ_[p]} (hx : (x : 𝕂) = ψ u + ψ v * Q.s) (n : ℕ) :
    x ∈ Ideal.span {((p : Q.R)) ^ n} ↔ (p : ℤ_[p]) ^ n ∣ u ∧ (p : ℤ_[p]) ^ n ∣ v := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨u', v', hy'⟩ := y.2
    have h := congrArg (fun z : Q.R => (z : 𝕂)) hy
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, hy', hx] at h
    have h' : ψ (u' * (p : ℤ_[p]) ^ n) + ψ (v' * (p : ℤ_[p]) ^ n) * Q.s = ψ u + ψ v * Q.s := by
      rw [← h]; simp only [map_mul, map_pow, map_natCast]; ring
    obtain ⟨h1, h2⟩ := Q.coord_unique h'
    exact ⟨⟨u', by rw [← h1, mul_comm]⟩, ⟨v', by rw [← h2, mul_comm]⟩⟩
  · rintro ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩
    refine ⟨⟨ψ u' + ψ v' * Q.s, u', v', rfl⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, hx, map_mul, map_pow,
      map_natCast]
    ring

lemma maximalIdeal_eq : IsLocalRing.maximalIdeal Q.R = Ideal.span {(p : Q.R)} := by
  ext x
  obtain ⟨u, v, hx⟩ := x.2
  rw [IsLocalRing.mem_maximalIdeal, Q.mem_nonunits_iff', ← pow_one (p : Q.R),
    Q.mem_span_pow_iff hx 1, pow_one, hx, Q.norm_elt, max_lt_iff, PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_lt_one_iff_dvd]

lemma smul_top_eq (n : ℕ) :
    (IsLocalRing.maximalIdeal Q.R ^ n • ⊤ : Submodule Q.R Q.R) = Ideal.span {(p : Q.R) ^ n} := by
  rw [smul_eq_mul, Ideal.mul_top, Q.maximalIdeal_eq, Ideal.span_singleton_pow]

lemma smodEq_iff {x y : Q.R} {u v u' v' : ℤ_[p]} (hx : (x : 𝕂) = ψ u + ψ v * Q.s)
    (hy : (y : 𝕂) = ψ u' + ψ v' * Q.s) (n : ℕ) :
    x ≡ y [SMOD (IsLocalRing.maximalIdeal Q.R ^ n • ⊤ : Submodule Q.R Q.R)] ↔
      u ≡ u' [SMOD (IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p])] ∧
      v ≡ v' [SMOD (IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p])] := by
  have hxy : ((x - y : Q.R) : 𝕂) = ψ (u - u') + ψ (v - v') * Q.s := by
    rw [show ((x - y : Q.R) : 𝕂) = (x : 𝕂) - (y : 𝕂) from rfl, hx, hy, map_sub, map_sub]; ring
  rw [SModEq.sub_mem, SModEq.sub_mem, SModEq.sub_mem, Q.smul_top_eq, Q.mem_span_pow_iff hxy n,
    smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton]

/-- The coordinates. -/
noncomputable def cu (x : Q.R) : ℤ_[p] := Classical.choose x.2
noncomputable def cv (x : Q.R) : ℤ_[p] := Classical.choose (Classical.choose_spec x.2)
lemma coord_spec (x : Q.R) : (x : 𝕂) = ψ (Q.cu x) + ψ (Q.cv x) * Q.s :=
  Classical.choose_spec (Classical.choose_spec x.2)

instance : IsAdicComplete (IsLocalRing.maximalIdeal Q.R) Q.R where
  haus' x h := by
    have h' : ∀ n, (p : ℤ_[p]) ^ n ∣ Q.cu x ∧ (p : ℤ_[p]) ^ n ∣ Q.cv x := fun n => by
      have := h n
      rw [SModEq.zero, Q.smul_top_eq, Q.mem_span_pow_iff (Q.coord_spec x)] at this
      exact this
    have hu : Q.cu x = 0 := IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[p]) _ fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (h' n).1
    have hv : Q.cv x = 0 := IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[p]) _ fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (h' n).2
    apply Subtype.ext
    rw [Q.coord_spec x, hu, hv, map_zero, zero_mul, add_zero]; rfl
  prec' f hf := by
    have hf' := fun {m n : ℕ} (hmn : m ≤ n) =>
      (Q.smodEq_iff (Q.coord_spec (f m)) (Q.coord_spec (f n)) m).1 (hf hmn)
    obtain ⟨Lu, hLu⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p])
      (fun n => Q.cu (f n)) fun hmn => (hf' hmn).1
    obtain ⟨Lv, hLv⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p])
      (fun n => Q.cv (f n)) fun hmn => (hf' hmn).2
    refine ⟨⟨ψ Lu + ψ Lv * Q.s, Lu, Lv, rfl⟩, fun n => ?_⟩
    exact (Q.smodEq_iff (Q.coord_spec (f n)) rfl n).2 ⟨hLu n, hLv n⟩

end QP2

/-- Weierstrass preparation over `𝒪₂`. -/
theorem QP2.exists_factorization (Q : QP2 p) {g : PowerSeries Q.R}
    (hg : g.map (IsLocalRing.residue Q.R) ≠ 0) :
    ∃ (f : Polynomial Q.R) (h : PowerSeries Q.R), g.IsWeierstrassFactorization f h :=
  PowerSeries.exists_isWeierstrassFactorization hg

end Risch.JacK.O2
