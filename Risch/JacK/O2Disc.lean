import Risch.JacK.O2Pair
import Risch.JacK.Cp.DiscOf

/-!
# ADR 0027 K1b: from `𝒪₂` into `ℂ_p`

`κ₂ : 𝒪₂ → 𝒪 = OC p` (through `𝕂 → ℂ_p`, isometric); a polynomial distinguished over `𝒪₂` maps to
a `Cp.Dist` one (`𝒪₂`'s maximal ideal is `(p)`, `QP2.maximalIdeal_eq`). Also the `𝒪₂` copy of
`dvd_of_dvd_p_mul` (a distinguished polynomial dividing `p·g` divides `g`).
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] (Q : QP2 p)

local notation "𝕂" => PadicAlgCl p

open Risch.JacK.Cp (OC OCp ι)

/-- `𝒪₂ → 𝒪`. -/
noncomputable def QP2.κ₂ : Q.R →+* OCp p :=
  ((algebraMap 𝕂 ℂ_[p]).comp Q.R.subtype).codRestrict (OC p) fun x => by
    show ‖algebraMap 𝕂 ℂ_[p] (x : 𝕂)‖ ≤ 1
    rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]; exact Q.norm_le_one x

lemma QP2.ι_κ₂ (x : Q.R) : ι (Q.κ₂ x) = algebraMap 𝕂 ℂ_[p] (x : 𝕂) := rfl

lemma QP2.dist_map {Z : Polynomial Q.R} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) :
    Cp.Dist (Z.map Q.κ₂) := by
  refine ⟨hZ.monic.map _, ?_⟩
  rw [Ideal.mem_map_C_iff]
  intro n
  rw [hZ.monic.natDegree_map, show Z.map Q.κ₂ - X ^ Z.natDegree = (Z - X ^ Z.natDegree).map Q.κ₂ by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X], coeff_map, coeff_sub, coeff_X_pow]
  rcases lt_trichotomy n Z.natDegree with h | h | h
  · rw [if_neg h.ne, sub_zero]
    have hm := hZ.mem h
    rw [Q.maximalIdeal_eq] at hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
    rw [← hc, map_mul, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [if_pos h, h, hZ.monic.coeff_natDegree, sub_self, map_zero]; exact Ideal.zero_mem _
  · rw [if_neg h.ne', sub_zero, coeff_eq_zero_of_natDegree_lt h, map_zero]; exact Ideal.zero_mem _

variable {Q}

/-- **A distinguished polynomial over `𝒪₂` dividing `p·g` divides `g`.** -/
theorem dvd_of_dvd_p_mul {Z : Polynomial Q.R} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    {g : PowerSeries Q.R} (h : (Z : PowerSeries Q.R) ∣ PowerSeries.C (p : Q.R) * g) :
    (Z : PowerSeries Q.R) ∣ g := by
  set G : PowerSeries Q.R := (Z : PowerSeries Q.R)
  have hmap : G.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Q.R)) =
      (PowerSeries.X) ^ Z.natDegree := by
    rw [show G = (Z : PowerSeries Q.R) from rfl, ← Polynomial.polynomial_map_coe,
      hZ.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
  have hg : G.map (IsLocalRing.residue Q.R) ≠ 0 := by
    intro h0
    have h1 : G.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Q.R)) = 0 := h0
    rw [hmap] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  obtain ⟨q, r, hdeg, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (f := g) hg
  obtain ⟨s, hs⟩ := h
  have hp0 : (p : Q.R) ≠ 0 := by
    intro h0
    have := congrArg (fun y : Q.R => (y : 𝕂)) h0
    simp only [Subring.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at this
    exact hp.out.ne_zero this
  have heq : G * (s - PowerSeries.C (p : Q.R) * q) =
      ((C (p : Q.R) * r : Polynomial Q.R) : PowerSeries Q.R) := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, mul_sub, ← hs, hqr]; ring
  have hdeg' : (C (p : Q.R) * r).degree <
      (G.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Q.R))).order.toNat := by
    calc (C (p : Q.R) * r).degree = r.degree := degree_C_mul hp0
      _ < _ := hdeg
  have hW : PowerSeries.IsWeierstrassDivisorAt G (IsLocalRing.maximalIdeal Q.R) :=
    PowerSeries.IsWeierstrassDivisor.of_map_ne_zero hg
  obtain ⟨-, hr0⟩ := hW.eq_zero_of_mul_eq hdeg' heq
  have hr : r = 0 := by
    rcases mul_eq_zero.1 hr0 with h1 | h1
    · exact absurd (C_eq_zero.1 h1) hp0
    · exact h1
  rw [hqr, hr, Polynomial.coe_zero, add_zero]
  exact dvd_mul_right _ _

open Risch.Jac.Padic (sh sh_add sh_mul sh_C)

/-- **The specialization at a conjugate-pair disc.** With `A + BY = Z h` in the disc, the pole
factor `sh c Den = Z·Z′·Wo` and Lemma S lifted (`A = a·Den + p A₁`, `B = p B₁`): `Z ∣ A₁ + B₁Y`, and
`h = a·Z′·Wo + p·G₁′` with `A₁ + B₁Y = Z G₁′`. -/
theorem conj_spec {A B A₁ B₁ Den Wo Z Z' : Polynomial Q.R} {c a : Q.R} {Y h : PowerSeries Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hA : A = C a * Den + C (p : Q.R) * A₁) (hB : B = C (p : Q.R) * B₁)
    (hDen : sh c Den = ((Z * Z' : Polynomial Q.R) : PowerSeries Q.R) * sh c Wo)
    (hG : sh c A + sh c B * Y = (Z : PowerSeries Q.R) * h) :
    ∃ G₁' : PowerSeries Q.R, sh c A₁ + sh c B₁ * Y = (Z : PowerSeries Q.R) * G₁' ∧
      h = PowerSeries.C a * (Z' : PowerSeries Q.R) * sh c Wo + PowerSeries.C (p : Q.R) * G₁' := by
  have hexp : sh c A + sh c B * Y = PowerSeries.C a * sh c Den +
      PowerSeries.C (p : Q.R) * (sh c A₁ + sh c B₁ * Y) := by
    rw [hA, hB, sh_add, sh_mul, sh_mul, sh_C, sh_C, sh_mul, sh_C]; ring
  have hdvd : (Z : PowerSeries Q.R) ∣ PowerSeries.C (p : Q.R) * (sh c A₁ + sh c B₁ * Y) :=
    ⟨h - PowerSeries.C a * (Z' : PowerSeries Q.R) * sh c Wo, by
      rw [mul_sub, ← hG, hexp, hDen, Polynomial.coe_mul]; ring⟩
  obtain ⟨G₁', hG₁'⟩ := dvd_of_dvd_p_mul hZ hdvd
  refine ⟨G₁', hG₁', ?_⟩
  have hZ0 : (Z : PowerSeries Q.R) ≠ 0 := by
    intro h0
    have : Z = 0 := by exact_mod_cast h0
    exact hZ.monic.ne_zero this
  apply mul_left_cancel₀ hZ0
  rw [← hG, hexp, hDen, Polynomial.coe_mul, hG₁']; ring

/-- **The datum of the `+` disc of a conjugate pair** (over `𝒪 ⊂ ℂ_p`): no zeros, poles `Z′`
(the other branch's zero polynomial), from `conj_spec`. -/
theorem conj_disc_hyp {A B A₁ B₁ Den Wo Z Z' : Polynomial Q.R} {c a : Q.R}
    {ω Y h hinv Wi : PowerSeries Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hZ' : Z'.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (ha : IsUnit a)
    (hA : A = C a * Den + C (p : Q.R) * A₁) (hB : B = C (p : Q.R) * B₁)
    (hDen : sh c Den = ((Z * Z' : Polynomial Q.R) : PowerSeries Q.R) * sh c Wo)
    (hWi : sh c Wo * Wi = 1) (hh : h * hinv = 1)
    (hG : sh c A + sh c B * Y = (Z : PowerSeries Q.R) * h) :
    ∃ G₁' : PowerSeries Q.R, sh c A₁ + sh c B₁ * Y = (Z : PowerSeries Q.R) * G₁' ∧
      (Cp.discOf (PowerSeries.map Q.κ₂ ω) 1 (Z'.map Q.κ₂) (Q.κ₂ a) (PowerSeries.map Q.κ₂ h)
        (PowerSeries.map Q.κ₂ hinv) (PowerSeries.map Q.κ₂ (sh c Wo)) (PowerSeries.map Q.κ₂ Wi)
        (PowerSeries.map Q.κ₂ G₁')).Hyp := by
  obtain ⟨G₁', hG₁', hspec⟩ := conj_spec hZ hA hB hDen hG
  refine ⟨G₁', hG₁', Cp.discOf_hyp Cp.dist_one (Q.dist_map hZ') (ha.map _) ?_ ?_
    (G := PowerSeries.map Q.κ₂ h) (by rw [Polynomial.coe_one, one_mul]) ?_⟩
  · rw [← map_mul, hh, map_one]
  · rw [← map_mul, hWi, map_one]
  · rw [hspec, map_add, map_mul, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_C,
      map_natCast, Polynomial.polynomial_map_coe]
end Risch.JacK.O2
