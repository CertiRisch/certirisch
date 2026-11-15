import Risch.JacK.O2Spec
import Risch.JacK.Pkg

/-!
# ADR 0027 K5 (T8): the conjugate pair package

At a centre `c` with `f(c + t) = a·Y₀²` (`a` a nonsquare unit; `Y = s·Y₀` over `𝒪₂`): the numerator
`A + BY` is nonzero mod the maximal ideal (`map_residue_Gc_ne_zero`), its Weierstrass polynomial is
`W^N` over `𝒪₂` (`conj_pair_roots`, `exists_root_poly2`), and the `ι` side's is `σ(W)^N`
(`eq_map_sig`): `conj_pkg`.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "ψ₂" => algebraMap Q.R (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

open Risch.Jac.Padic (sh sh_add sh_mul)

lemma ψ₂_e₂ (z : ℤ_[p]) : ψ₂ (Q.e₂ z) = ψ z := rfl

lemma map_e₂_map (A : ℤ_[p][X]) : (A.map Q.e₂).map ψ₂ = A.map ψ := by
  rw [Polynomial.map_map]; rfl

lemma sh_map_e₂ (c : ℤ_[p]) (A : ℤ_[p][X]) :
    sh (Q.e₂ c) (A.map Q.e₂) = PowerSeries.map Q.e₂ (sh c A) := by
  rw [sh, sh, ← Polynomial.polynomial_map_coe, map_comp, Polynomial.map_add, map_X, map_C]

/-- `s` as an element of `𝒪₂`. -/
def QP2.sR (Q : QP2 p) : Q.R := ⟨Q.s, 0, 1, by simp⟩

/-- **A conjugate-pair numerator is nonzero mod the maximal ideal** (primitive `A, B`). -/
lemma map_residue_Gc_ne_zero {A B : ℤ_[p][X]} (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {c : ℤ_[p]}
    {Y₀ : PowerSeries ℤ_[p]} (hY0 : IsUnit (PowerSeries.constantCoeff Y₀)) (ε : ℤ_[p]) (hε : IsUnit ε) :
    PowerSeries.map (IsLocalRing.residue Q.R)
      (PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀ * PowerSeries.C ε) *
        PowerSeries.C Q.sR) ≠ 0 := by
  intro h0
  have hcoef : ∀ n, red (PowerSeries.coeff n (sh c A)) = 0 ∧
      red (PowerSeries.coeff n (sh c B * Y₀ * PowerSeries.C ε)) = 0 := by
    intro n
    have hm := congrArg (PowerSeries.coeff n) h0
    rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff] at hm
    refine red_coeff_eq_zero_of_dvd ?_ hm
    simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    rfl
  have hA : PowerSeries.map red (sh c A) = 0 := by ext n; rw [PowerSeries.coeff_map, (hcoef n).1]; rfl
  have hB' : PowerSeries.map red (sh c B * Y₀ * PowerSeries.C ε) = 0 := by
    ext n; rw [PowerSeries.coeff_map, (hcoef n).2]; rfl
  have hu : IsUnit (PowerSeries.map red (Y₀ * PowerSeries.C ε)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_C]
    exact (hY0.mul hε).map red
  rw [mul_assoc, map_mul] at hB'
  have hB : PowerSeries.map red (sh c B) = 0 := by
    rcases mul_eq_zero.1 hB' with h | h
    · exact h
    · exact absurd h hu.ne_zero
  have toP : ∀ P : ℤ_[p][X], PowerSeries.map red (sh c P) = 0 → P.map red = 0 := fun P h => by
    rw [map_red_sh] at h
    have h' : (P.map red).comp (X + C (red c)) = 0 := by exact_mod_cast h
    have := congrArg (fun P => P.comp (X - C (red c))) h'
    simpa [comp_assoc] using this
  rcases hAB with h | h
  · exact h (toP A hA)
  · exact h (toP B hB)

lemma sig_e₂ (z : ℤ_[p]) : Q.sig (Q.e₂ z) = Q.e₂ z := by
  apply Subtype.ext
  rw [Q.sig_apply (u := z) (v := 0) (by simp; rfl)]; simp; rfl

lemma sig_sR : Q.sig Q.sR = -Q.sR := by
  apply Subtype.ext
  rw [Q.sig_apply (u := 0) (v := 1) (by simp; rfl)]; simp; rfl

lemma sR_sq : Q.sR ^ 2 = Q.e₂ Q.a := by
  apply Subtype.ext; show Q.s ^ 2 = ψ Q.a; exact Q.hs

lemma isUnit_sR : IsUnit Q.sR := by
  rw [Q.isUnit_iff]; exact Q.norm_s

/-- **The conjugate pair package** (centre `c`, `f(c + t) = a·Y₀²`, `Y = s·Y₀`): the zero polynomial
`W^N` of `A + BY` over `𝒪₂`, the `ι` side's `σ(W)^N`, and `W`'s roots. -/
theorem conj_pkg (hp2 : p ≠ 2) {f A B : ℤ_[p][X]}
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {c : ℤ_[p]} {Y₀ : PowerSeries ℤ_[p]}
    (hY : sh c f = PowerSeries.C Q.a * Y₀ ^ 2) (hY0 : IsUnit (PowerSeries.constantCoeff Y₀))
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) :
    ∃ (W : Polynomial Q.R) (h h' : PowerSeries Q.R),
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) ∧ IsUnit h ∧ IsUnit h' ∧
      PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        ((W ^ N : Polynomial Q.R) : PowerSeries Q.R) * h ∧
      PowerSeries.map Q.e₂ (sh c A) - PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        (((W.map Q.sig) ^ N : Polynomial Q.R) : PowerSeries Q.R) * h' ∧
      (W.map ψ₂).roots = (U.roots.filter fun α => ‖α - ψ c‖ < 1 ∧
        ‖V.eval α - ψ₂ (Q.e₂ (PowerSeries.constantCoeff Y₀) * Q.sR)‖ < 1).map (fun α => α - ψ c) ∧
      ((W.map Q.sig).map ψ₂).roots = (U.roots.filter fun α => ‖α - ψ c‖ < 1 ∧
        ‖V.eval α + ψ₂ (Q.e₂ (PowerSeries.constantCoeff Y₀) * Q.sR)‖ < 1).map (fun α => α - ψ c) := by
  set Y : PowerSeries Q.R := PowerSeries.map Q.e₂ Y₀ * PowerSeries.C Q.sR with hYdef
  have hY' : Y ^ 2 = sh (Q.e₂ c) (f.map Q.e₂) := by
    rw [sh_map_e₂, hY, hYdef, mul_pow, ← map_pow, ← map_pow, sR_sq, map_mul, PowerSeries.map_C]
    ring
  have hY0' : IsUnit (PowerSeries.constantCoeff Y) := by
    rw [hYdef, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (hY0.map _).mul isUnit_sR
  have eG : ∀ ε : ℤ_[p], PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀ * PowerSeries.C ε) *
      PowerSeries.C Q.sR = sh (Q.e₂ c) (A.map Q.e₂) + PowerSeries.C (Q.e₂ ε) * sh (Q.e₂ c) (B.map Q.e₂) * Y := by
    intro ε
    rw [sh_map_e₂, sh_map_e₂, hYdef, map_mul, map_mul, PowerSeries.map_C]; ring
  have g1 := map_residue_Gc_ne_zero (Q := Q) (c := c) hAB hY0 1 isUnit_one
  have g2 := map_residue_Gc_ne_zero (Q := Q) (c := c) hAB hY0 (-1) isUnit_one.neg
  rw [eG] at g1 g2
  simp only [map_one, map_neg, map_one, one_mul, neg_mul, ← sub_eq_add_neg, map_neg] at g1 g2
  obtain ⟨Z, h, H⟩ := Q.exists_factorization g1
  obtain ⟨Z', h', H'⟩ := Q.exists_factorization g2
  have hF1' : ((A.map Q.e₂) ^ 2 - (B.map Q.e₂) ^ 2 * f.map Q.e₂).map ψ₂ = C κ * U ^ N := by
    rw [← hF1]; simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, map_e₂_map]
  simp only [← map_e₂_map (Q := Q)] at hF2 hF3 hF4
  have r1 := conj_pair_roots hp2 hY' hY0' hU hκ hF1' hF2 hF3 hF4 H.isDistinguishedAt
    H'.isDistinguishedAt H.isUnit H'.isUnit H.eq_mul H'.eq_mul
  obtain ⟨W, hW, hZW, hWr⟩ := exists_root_poly2 H.isDistinguishedAt hN r1
  have hσ : sh (Q.e₂ c) (A.map Q.e₂) - sh (Q.e₂ c) (B.map Q.e₂) * Y =
      PowerSeries.map Q.sig (sh (Q.e₂ c) (A.map Q.e₂) + sh (Q.e₂ c) (B.map Q.e₂) * Y) := by
    have hm : ∀ P : ℤ_[p][X], PowerSeries.map Q.sig (sh (Q.e₂ c) (P.map Q.e₂)) = sh (Q.e₂ c) (P.map Q.e₂) := by
      intro P; ext n
      rw [PowerSeries.coeff_map, sh_map_e₂, PowerSeries.coeff_map, sig_e₂]
    rw [map_add, map_mul, hm, hm, hYdef, map_mul, PowerSeries.map_C, sig_sR]
    have : PowerSeries.map Q.sig (PowerSeries.map Q.e₂ Y₀) = PowerSeries.map Q.e₂ Y₀ := by
      ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, sig_e₂]
    rw [this, map_neg]; ring
  have hZ' := Q.eq_map_sig H.isDistinguishedAt H'.isDistinguishedAt H.isUnit H'.isUnit H.eq_mul H'.eq_mul hσ
  have hYn : (-Y) ^ 2 = sh (Q.e₂ c) (f.map Q.e₂) := by rw [neg_sq, hY']
  have hY0n : IsUnit (PowerSeries.constantCoeff (-Y)) := by rw [map_neg]; exact hY0'.neg
  have r2 := conj_pair_roots hp2 hYn hY0n hU hκ hF1' hF2 hF3 hF4 H'.isDistinguishedAt
    H.isDistinguishedAt H'.isUnit H.isUnit (by rw [mul_neg, ← sub_eq_add_neg]; exact H'.eq_mul)
    (by rw [mul_neg, sub_neg_eq_add]; exact H.eq_mul)
  rw [hZ', hZW, Polynomial.map_pow, Polynomial.map_pow, roots_pow] at r2
  have r2' : ((W.map Q.sig).map ψ₂).roots = (U.roots.filter fun α => ‖α - ψ₂ (Q.e₂ c)‖ < 1 ∧
      ‖V.eval α - ψ₂ (PowerSeries.constantCoeff (-Y))‖ < 1).map (fun α => α - ψ₂ (Q.e₂ c)) := by
    classical
    refine Multiset.ext.2 fun a => ?_
    have := congrArg (Multiset.count a) r2
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  refine ⟨W, h, h', hW, H.isUnit, H'.isUnit, ?_, ?_, ?_, ?_⟩
  · have e : PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        sh (Q.e₂ c) (A.map Q.e₂) + sh (Q.e₂ c) (B.map Q.e₂) * Y := by
      rw [sh_map_e₂, sh_map_e₂, hYdef, map_mul]; ring
    rw [e, H.eq_mul, hZW]
  · have e : PowerSeries.map Q.e₂ (sh c A) - PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C Q.sR =
        sh (Q.e₂ c) (A.map Q.e₂) - sh (Q.e₂ c) (B.map Q.e₂) * Y := by
      rw [sh_map_e₂, sh_map_e₂, hYdef, map_mul]; ring
    rw [e, H'.eq_mul, hZ', hZW, Polynomial.map_pow]
  · rw [hWr]
    congr 1
    · refine Multiset.filter_congr fun α _ => ?_
      rw [show ψ₂ (Q.e₂ c) = ψ c from rfl, hYdef, map_mul, PowerSeries.constantCoeff_C,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [r2']
    congr 1
    · refine Multiset.filter_congr fun α _ => ?_
      rw [show ψ₂ (Q.e₂ c) = ψ c from rfl, map_neg, map_neg, sub_neg_eq_add, hYdef, map_mul,
        PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]

end Risch.JacK.O2
