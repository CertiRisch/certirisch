import Risch.G5.Sheets
import Risch.JacK.EvAt

/-!
# ADR 0038 P3c, part 1: evaluating `ℤ_p⟦s⟧` modulo a power of a root

`evQ m a`: for a distinguished `m ∈ ℤ_p[s]` and a root `a` of `m` in any `ℤ_p`-algebra `A`, the ring
hom `ℤ_p⟦s⟧ → ℤ_p⟦s⟧⧸(m) ≃ ℤ_p[s]⧸(m) → A` (ADR 0027's `evAt` with a general target). It agrees with
polynomial evaluation (`evQ_coe`). Used with `A = 𝕂⟦t⟧⧸(tᵏ)` and `a = β + c·t`, it reads the
Taylor expansion of a disc series at an algebraic point `β` to order `k`.

`X_sub_C_pow_dvd_iff`: `(X − β)ᵏ ∣ r` iff `r(β + c·t)` vanishes to order `k` (`c ≠ 0`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Evaluation of `ℤ_p⟦s⟧` at a root `a` of a distinguished `m`**, in any `ℤ_p`-algebra. -/
noncomputable def evQ (m : ℤ_[p][X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {A : Type*} [CommRing A] [Algebra ℤ_[p] A] (a : A) (ha : aeval a m = 0) :
    PowerSeries ℤ_[p] →ₐ[ℤ_[p]] A :=
  (Ideal.Quotient.liftₐ (Ideal.span {m}) (aeval a) (fun x hx => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, ha, mul_zero])).comp
    (hm.algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℤ_[p] _))

lemma evQ_coe (m : ℤ_[p][X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {A : Type*} [CommRing A] [Algebra ℤ_[p] A] (a : A) (ha : aeval a m = 0) (r : ℤ_[p][X]) :
    evQ m hm a ha (r : PowerSeries ℤ_[p]) = aeval a r := by
  have : hm.algEquivQuotient.symm (Ideal.Quotient.mk _ (r : PowerSeries ℤ_[p])) =
      Ideal.Quotient.mk _ r := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [evQ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [this, Ideal.Quotient.lift_mk]

/-- Weierstrass division by a distinguished polynomial over `ℤ_p`. -/
lemma exists_div_dist (m : ℤ_[p][X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (G : PowerSeries ℤ_[p]) :
    ∃ (q : PowerSeries ℤ_[p]) (r : ℤ_[p][X]), r.degree < m.natDegree ∧
      G = (m : PowerSeries ℤ_[p]) * q + r := by
  have hg : (m : PowerSeries ℤ_[p]).map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
    intro h0
    have h1 : (m : PowerSeries ℤ_[p]).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])) = 0 :=
      h0
    rw [← Polynomial.polynomial_map_coe, hm.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  obtain ⟨q, r, hdeg, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (f := G) hg
  refine ⟨q, r, ?_, hqr⟩
  have hord : ((m : PowerSeries ℤ_[p]).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]))).order.toNat
      = m.natDegree := by
    rw [← Polynomial.polynomial_map_coe, hm.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.order_X_pow]
    rfl
  have := hdeg
  rw [hord] at this
  exact this

/-- **Taylor criterion:** `(X − β)ᵏ ∣ r` iff `r(β + c·X)` has no coefficient below `k` (`c ≠ 0`). -/
lemma X_sub_C_pow_dvd_iff {K : Type*} [Field K] (β c : K) (hc : c ≠ 0) (r : K[X]) (k : ℕ) :
    (X - Polynomial.C β) ^ k ∣ r ↔ ∀ i < k, (r.comp (Polynomial.C β + Polynomial.C c * X)).coeff i = 0 := by
  have h1 : (X - Polynomial.C β) ^ k ∣ r ↔ X ^ k ∣ taylor β r := by
    rw [show taylor β r = taylorEquiv β r from rfl]
    constructor
    · intro h
      have := map_dvd (taylorEquiv β) h
      simpa [taylorEquiv, taylor_X, map_pow, map_sub] using this
    · intro h
      have := map_dvd (taylorEquiv β).symm h
      have hX : (taylorEquiv β).symm X = X - Polynomial.C β := by
        rw [AlgEquiv.symm_apply_eq]; simp [taylorEquiv, taylor_X]
      rwa [map_pow, hX, AlgEquiv.symm_apply_apply] at this
  rw [h1, Polynomial.X_pow_dvd_iff]
  have h2 : r.comp (Polynomial.C β + Polynomial.C c * X) = (taylor β r).comp (Polynomial.C c * X) := by
    rw [taylor_apply, comp_assoc]; congr 1; simp [add_comm]
  rw [h2]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [show (taylor β r).comp (Polynomial.C c * X) = (taylor β r).comp (Polynomial.C c * X) from rfl]
  have h3 : ((taylor β r).comp (Polynomial.C c * X)).coeff i = c ^ i * (taylor β r).coeff i := by
    rw [comp_C_mul_X_coeff]
    ring
  rw [h3]
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hc)⟩

end Risch.G5
