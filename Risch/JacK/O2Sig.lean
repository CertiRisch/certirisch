import Risch.JacK.O2Root

/-!
# ADR 0027 K1b: the conjugation of `𝒪₂`

`QP2.sig`: `u + v s ↦ u − v s`, a ring endomorphism (involutive, isometric). It preserves
distinguished polynomials, so by uniqueness of Weierstrass factorizations the zero polynomial of
`σ(G)` is `σ(Z)` (`eq_map_sig`): at a conjugate pair, the `ι` side's zeros are the conjugates.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

namespace QP2

variable (Q : QP2 p)

lemma conj_mem (x : Q.R) : ψ (Q.cu x) - ψ (Q.cv x) * Q.s ∈ Q.R :=
  ⟨Q.cu x, -Q.cv x, by rw [map_neg]; ring⟩

lemma conj_eq {x : Q.R} {u v : ℤ_[p]} (hx : (x : 𝕂) = ψ u + ψ v * Q.s) :
    ψ (Q.cu x) - ψ (Q.cv x) * Q.s = ψ u - ψ v * Q.s := by
  obtain ⟨h1, h2⟩ := Q.coord_unique ((Q.coord_spec x).symm.trans hx)
  rw [h1, h2]

/-- The conjugation `u + v s ↦ u − v s` of `𝒪₂`. -/
noncomputable def sig : Q.R →+* Q.R where
  toFun x := ⟨_, Q.conj_mem x⟩
  map_one' := by
    apply Subtype.ext
    show ψ (Q.cu 1) - ψ (Q.cv 1) * Q.s = (1 : 𝕂)
    rw [Q.conj_eq (u := 1) (v := 0) (by simp)]; simp
  map_mul' x y := by
    apply Subtype.ext
    show ψ (Q.cu (x * y)) - ψ (Q.cv (x * y)) * Q.s =
      (ψ (Q.cu x) - ψ (Q.cv x) * Q.s) * (ψ (Q.cu y) - ψ (Q.cv y) * Q.s)
    have hxy : ((x * y : Q.R) : 𝕂) = ψ (Q.cu x * Q.cu y + Q.a * Q.cv x * Q.cv y) +
        ψ (Q.cu x * Q.cv y + Q.cv x * Q.cu y) * Q.s := by
      rw [Subring.coe_mul, Q.coord_spec x, Q.coord_spec y]
      simp only [map_add, map_mul, ← Q.hs]; ring
    rw [Q.conj_eq hxy]
    simp only [map_add, map_mul, ← Q.hs]; ring
  map_zero' := by
    apply Subtype.ext
    show ψ (Q.cu 0) - ψ (Q.cv 0) * Q.s = (0 : 𝕂)
    rw [Q.conj_eq (u := 0) (v := 0) (by simp)]; simp
  map_add' x y := by
    apply Subtype.ext
    show ψ (Q.cu (x + y)) - ψ (Q.cv (x + y)) * Q.s =
      (ψ (Q.cu x) - ψ (Q.cv x) * Q.s) + (ψ (Q.cu y) - ψ (Q.cv y) * Q.s)
    have hxy : ((x + y : Q.R) : 𝕂) = ψ (Q.cu x + Q.cu y) + ψ (Q.cv x + Q.cv y) * Q.s := by
      rw [Subring.coe_add, Q.coord_spec x, Q.coord_spec y]
      simp only [map_add]; ring
    rw [Q.conj_eq hxy]
    simp only [map_add]; ring

lemma sig_apply {x : Q.R} {u v : ℤ_[p]} (hx : (x : 𝕂) = ψ u + ψ v * Q.s) :
    ((Q.sig x : Q.R) : 𝕂) = ψ u - ψ v * Q.s := Q.conj_eq hx

/-- `σ` is an involution. -/
lemma sig_sig (x : Q.R) : Q.sig (Q.sig x) = x := by
  apply Subtype.ext
  have h1 := Q.sig_apply (Q.coord_spec x)
  have h2 := Q.sig_apply (x := Q.sig x) (u := Q.cu x) (v := -Q.cv x) (by rw [h1, map_neg]; ring)
  rw [h2, map_neg, Q.coord_spec x]; ring

lemma norm_sig (x : Q.R) : ‖((Q.sig x : Q.R) : 𝕂)‖ = ‖(x : 𝕂)‖ := by
  rw [Q.sig_apply (Q.coord_spec x), Q.coord_spec x, sub_eq_add_neg, ← neg_mul, ← map_neg,
    Q.norm_elt, Q.norm_elt, norm_neg]

lemma sig_mem_max {x : Q.R} (hx : x ∈ IsLocalRing.maximalIdeal Q.R) :
    Q.sig x ∈ IsLocalRing.maximalIdeal Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, Q.mem_nonunits_iff'] at hx ⊢
  rwa [Q.norm_sig]

lemma isDistinguishedAt_map_sig {Z : Polynomial Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) :
    (Z.map Q.sig).IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) := by
  refine ⟨⟨fun {n} hn => ?_⟩, hZ.monic.map _⟩
  rw [hZ.monic.natDegree_map] at hn
  rw [coeff_map]; exact Q.sig_mem_max (hZ.mem hn)

/-- **The conjugate zero polynomial**: if `G = Z h` and `σ(G) = Z′ h′` are Weierstrass factorizations
over `𝒪₂`, then `Z′ = σ(Z)`. -/
theorem eq_map_sig {G G' h h' : PowerSeries Q.R} {Z Z' : Polynomial Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hZ' : Z'.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (hh : IsUnit h) (hh' : IsUnit h')
    (hG : G = (Z : PowerSeries Q.R) * h) (hG' : G' = (Z' : PowerSeries Q.R) * h')
    (hσ : G' = PowerSeries.map Q.sig G) : Z' = Z.map Q.sig := by
  have H1 : G'.IsWeierstrassFactorization Z' h' := ⟨hZ', hh', hG'⟩
  have H2 : G'.IsWeierstrassFactorization (Z.map Q.sig) (PowerSeries.map Q.sig h) :=
    ⟨Q.isDistinguishedAt_map_sig hZ, hh.map _, by
      rw [hσ, hG, map_mul, Polynomial.polynomial_map_coe]⟩
  exact (H1.elim H2).1

end QP2

end Risch.JacK.O2
