import Risch.JacK.UnramDisc
import Risch.JacK.EvAt

/-!
# ADR 0027 K6 (F7): evaluation at algebraic points and roots, over an integral subring of `ℚ̄_p`

`IntSub S`: a local subring `S ⊆ 𝕂 = ℚ̄_p` of integral elements whose maximal ideal is the norm
`< 1` part. Every `𝒪_r = ℤ_p[θ]` (`Unram.Gen.R`) is one (`Gen.intSub`). Over such `S` (complete):
`evAtS` evaluates `S⟦t⟧` at a root `β` of a distinguished polynomial (Weierstrass division, as
`EvAt.lean` over `ℤ_p`), with integral values reducing like the constant coefficient
(`evAtS_integral`); and the roots of a Weierstrass polynomial of a polynomial are its roots in the
open unit disc (`roots_dist_part_gen`). These are `EvAt.lean`'s and `DistRoots.lean`'s `ℤ_p` lemmas
made generic, so that F7's per-disc counts hold at every unramified centre.
-/

open Polynomial

namespace Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- A local subring of integral elements whose maximal ideal is the norm `< 1` part. -/
def IntSub (S : Subring 𝕂) [IsLocalRing S] : Prop :=
  (∀ x : S, ‖(x : 𝕂)‖ ≤ 1) ∧ ∀ x : S, x ∈ IsLocalRing.maximalIdeal S ↔ ‖(x : 𝕂)‖ < 1

lemma IntSub.norm_le {S : Subring 𝕂} [IsLocalRing S] (h : IntSub S) (x : S) : ‖(x : 𝕂)‖ ≤ 1 :=
  h.1 x

lemma IntSub.mem_max {S : Subring 𝕂} [IsLocalRing S] (h : IntSub S) (x : S) :
    x ∈ IsLocalRing.maximalIdeal S ↔ ‖(x : 𝕂)‖ < 1 := h.2 x

lemma Gen.intSub {r : ℕ} (G : Gen p r) : IntSub G.R :=
  ⟨G.norm_le_one, fun x => by rw [IsLocalRing.mem_maximalIdeal, G.mem_nonunits_iff']⟩

section Ev

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

omit [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
lemma IntSub.isUnit_iff (hS : IntSub S) (x : S) : IsUnit x ↔ ‖(x : 𝕂)‖ = 1 := by
  rw [← not_iff_not, ← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hS.mem_max]
  exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne (hS.norm_le x) h⟩

/-- **Evaluation at an algebraic point** `β` with `m(β) = 0`, `m` distinguished over `S`. -/
noncomputable def evAtS (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) (β : 𝕂)
    (hβ : aeval β m = 0) : PowerSeries S →ₐ[S] 𝕂 :=
  (Ideal.Quotient.liftₐ (Ideal.span {m}) (aeval β) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hβ, mul_zero])).comp
    (hm.algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ S _))

lemma evAtS_coe (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) (β : 𝕂)
    (hβ : aeval β m = 0) (r : S[X]) : evAtS m hm β hβ (r : PowerSeries S) = aeval β r := by
  have : hm.algEquivQuotient.symm (Ideal.Quotient.mk _ (r : PowerSeries S)) =
      Ideal.Quotient.mk _ r := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [evAtS, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [this, Ideal.Quotient.lift_mk]

variable {m : S[X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) {β : PadicAlgCl p}
  (hβ : aeval β m = 0)
include hm hβ

lemma evAtS_eq_of_eq {G q : PowerSeries S} {r : S[X]}
    (h : G = (m : PowerSeries S) * q + r) : evAtS m hm β hβ G = aeval β r := by
  rw [h, map_add, map_mul, evAtS_coe, evAtS_coe, hβ, zero_mul, zero_add]

lemma evAtS_eq_zero_of_dvd {G : PowerSeries S} (h : (m : PowerSeries S) ∣ G) :
    evAtS m hm β hβ G = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [map_mul, evAtS_coe, hβ, zero_mul]

/-- **Values are integral, and reduce like the constant coefficient** (`‖β‖ < 1`). -/
lemma evAtS_integral (hS : IntSub S) (hβ1 : ‖β‖ < 1) (hdeg : 1 ≤ m.natDegree) (G : PowerSeries S) :
    ‖evAtS m hm β hβ G‖ ≤ 1 ∧
      rd (evAtS m hm β hβ G) = rd ((PowerSeries.constantCoeff G : S) : 𝕂) := by
  have hg : (m : PowerSeries S).map (IsLocalRing.residue S) ≠ 0 := by
    intro h0
    have h1 : (m : PowerSeries S).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)) = 0 := h0
    rw [← Polynomial.polynomial_map_coe, hm.map_eq_X_pow, Polynomial.coe_pow,
      Polynomial.coe_X] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  obtain ⟨q, r, -, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (f := G) hg
  rw [evAtS_eq_of_eq hm hβ hqr]
  have hzp : ∀ z : S, ‖((z : S) : 𝕂)‖ ≤ 1 := hS.norm_le
  have hev : aeval β r = ((r.coeff 0 : S) : 𝕂) +
      β * ∑ i ∈ Finset.range r.natDegree, ((r.coeff (i + 1) : S) : 𝕂) * β ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, Algebra.smul_def, mul_one, pow_succ]
    rw [add_comm]; congr 1
    have hcoe : ∀ x : S, algebraMap S (PadicAlgCl p) x = (x : PadicAlgCl p) := fun _ => rfl
    simp only [hcoe]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum : ‖∑ i ∈ Finset.range r.natDegree, ((r.coeff (i + 1) : S) : 𝕂) * β ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (hzp _) (pow_le_one₀ (norm_nonneg _) hβ1.le) (by positivity)
        zero_le_one).trans (by rw [one_mul])
  have hβs : ‖β * ∑ i ∈ Finset.range r.natDegree, ((r.coeff (i + 1) : S) : 𝕂) * β ^ i‖ < 1 := by
    rw [norm_mul]
    calc ‖β‖ * _ ≤ ‖β‖ * 1 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hβ1
  rw [hev]
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hzp _) hβs.le), ?_⟩
  rw [rd_add (hzp _) hβs.le, (rd_eq_zero_iff hβs.le).2 hβs, add_zero]
  have h0 := congrArg PowerSeries.constantCoeff hqr
  have hc : PowerSeries.constantCoeff (m : PowerSeries S) = m.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hcr : PowerSeries.constantCoeff (r : PowerSeries S) = r.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  rw [map_add, map_mul, hc, hcr] at h0
  have hm0 : ‖(((m.coeff 0 * PowerSeries.constantCoeff q : S)) : 𝕂)‖ < 1 := by
    rw [Subring.coe_mul, norm_mul]
    have h1 := (hS.mem_max _).1 (hm.mem (by omega : 0 < m.natDegree))
    calc _ ≤ ‖((m.coeff 0 : S) : 𝕂)‖ * 1 := mul_le_mul_of_nonneg_left (hzp _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1
  rw [h0, Subring.coe_add, rd_add hm0.le (hzp _), (rd_eq_zero_iff hm0.le).2 hm0, zero_add]

end Ev

section Roots

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S]

/-- **A unit constant coefficient keeps the roots out of the open unit disc.** -/
theorem one_le_norm_of_root_unit_gen (hS : IntSub S) {h : S[X]} (h0 : IsUnit (h.coeff 0))
    {β : PadicAlgCl p} (hβ : (h.map S.subtype).eval β = 0) : 1 ≤ ‖β‖ := by
  by_contra hlt
  push Not at hlt
  have hu : ‖((h.coeff 0 : S) : 𝕂)‖ = 1 := (hS.isUnit_iff _).1 h0
  set n := h.natDegree
  have hev : (h.map S.subtype).eval β = ((h.coeff 0 : S) : 𝕂) +
      ∑ i ∈ Finset.range n, ((h.coeff (i + 1) : S) : 𝕂) * β ^ (i + 1) := by
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]; rfl
  have hsmall : ‖∑ i ∈ Finset.range n, ((h.coeff (i + 1) : S) : 𝕂) * β ^ (i + 1)‖ <
      ‖((h.coeff 0 : S) : 𝕂)‖ := by
    rw [hu]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖β‖) (norm_nonneg _) fun i _ => ?_) hlt
    rw [norm_mul, norm_pow]
    calc ‖((h.coeff (i + 1) : S) : 𝕂)‖ * ‖β‖ ^ (i + 1) ≤ 1 * ‖β‖ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (hS.norm_le _) (by positivity)
      _ ≤ ‖β‖ := by
          rw [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlt.le)
  have heq : ‖(h.map S.subtype).eval β‖ = ‖((h.coeff 0 : S) : 𝕂)‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero, hu] at heq
  exact zero_ne_one heq

variable [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

/-- A polynomial `Z·h` (`Z` distinguished, `h` a power series) has `h` a polynomial. -/
theorem eq_mul_poly_of_dist_gen {P Z : S[X]} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    {h : PowerSeries S} (hPh : (P : PowerSeries S) = (Z : PowerSeries S) * h) :
    ∃ q : S[X], (q : PowerSeries S) = h ∧ P = Z * q := by
  set g : PowerSeries S := (Z : PowerSeries S)
  have hmap : g.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)) =
      (PowerSeries.X) ^ Z.natDegree := by
    rw [show g = (Z : PowerSeries S) from rfl, ← Polynomial.polynomial_map_coe,
      hZ.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
  have hg : g.map (IsLocalRing.residue S) ≠ 0 := by
    intro h0
    have h1 : g.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)) = 0 := h0
    rw [hmap] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  have hord : (g.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal S))).order.toNat =
      Z.natDegree := by
    rw [hmap, PowerSeries.order_X_pow]; rfl
  have H1 : (P : PowerSeries S).IsWeierstrassDivision g h 0 :=
    ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, by rw [hPh, Polynomial.coe_zero, add_zero]⟩
  have H2 : (P : PowerSeries S).IsWeierstrassDivision g (P /ₘ Z : S[X]) (P %ₘ Z) := by
    refine ⟨?_, ?_⟩
    · rw [hord]
      calc (P %ₘ Z).degree < Z.degree := degree_modByMonic_lt _ hZ.monic
        _ = Z.natDegree := degree_eq_natDegree hZ.monic.ne_zero
    · conv_lhs => rw [← modByMonic_add_div P Z]
      rw [Polynomial.coe_add, Polynomial.coe_mul]; ring
  obtain ⟨h1, h2⟩ := H1.elim hg H2
  refine ⟨P /ₘ Z, h1.symm, ?_⟩
  have := modByMonic_add_div P Z
  rw [← h2, zero_add] at this
  exact this.symm

/-- **The Weierstrass polynomial's roots are the roots in the open unit disc.** -/
theorem roots_dist_part_gen (hS : IntSub S) {P Z : S[X]}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) {h : PowerSeries S}
    (hh : IsUnit h) (hPh : (P : PowerSeries S) = (Z : PowerSeries S) * h) :
    (Z.map S.subtype).roots = (P.map S.subtype).roots.filter fun β => ‖β‖ < 1 := by
  obtain ⟨q, hq, hPq⟩ := eq_mul_poly_of_dist_gen hZ hPh
  have hq0 : IsUnit (q.coeff 0) := by
    rw [← Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff, hq]
    exact hh.map _
  have hqne : q.map S.subtype ≠ 0 := by
    intro h0
    have : (q.map S.subtype).coeff 0 = 0 := by rw [h0, coeff_zero]
    rw [coeff_map] at this
    have hu := hq0.map S.subtype
    rw [this] at hu; exact not_isUnit_zero hu
  have hZne : Z.map S.subtype ≠ 0 := (hZ.monic.map _).ne_zero
  rw [hPq, Polynomial.map_mul, roots_mul (mul_ne_zero hZne hqne), Multiset.filter_add,
    Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2, add_zero]
  · intro β hβ hlt
    exact absurd (one_le_norm_of_root_unit_gen hS hq0 ((mem_roots hqne).1 hβ)) (not_le.2 hlt)
  · intro β hβ
    exact norm_lt_one_of_root_dist_gen (fun x hx => (hS.mem_max x).1 hx) hZ ((mem_roots hZne).1 hβ)

end Roots

end Risch.JacK.Unram
