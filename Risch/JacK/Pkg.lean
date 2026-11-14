import Risch.JacK.SpecInputs
import Risch.JacK.PairDisc
import Risch.Jac.Disc.Spec

/-!
# ADR 0027 K5 (T8): the per-disc packages

From the global divisor facts (F1–F4), a primitive `(A, B)` and `f̄` of odd degree: the disc numerator
is nonzero mod `p` (`map_red_G_ne_zero`, by parity), so it has a Weierstrass factorization
(`exists_wfact`); with `pair_roots` and `exists_root_poly`, `pair_pkg` gives a rational pair disc's
`W^N` (`+` branch) and `V^N` (`−` branch) with their roots.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic (sh sh_add sh_sub sh_mul)

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma residue_eq_zero_iff (z : ℤ_[p]) : IsLocalRing.residue ℤ_[p] z = 0 ↔ red z = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ← PadicInt.ker_toZMod, RingHom.mem_ker]

lemma map_residue_ne_zero {G : PowerSeries ℤ_[p]} (h : PowerSeries.map red G ≠ 0) :
    PowerSeries.map (IsLocalRing.residue ℤ_[p]) G ≠ 0 := by
  intro h0; apply h; ext n
  have := congrArg (PowerSeries.coeff n) h0
  rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff] at this
  rw [PowerSeries.coeff_map, this, map_zero]

/-- **The disc numerator is nonzero mod `p`** (primitive `A, B`, `fb` of odd degree). -/
lemma map_red_G_ne_zero {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {c : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (ε : ℤ_[p]) (hε : ε ^ 2 = 1) :
    PowerSeries.map red (sh c A + PowerSeries.C ε * sh c B * Y) ≠ 0 := by
  intro h0
  set Ab := A.map red; set Bb := B.map red; set fb := f.map red
  have hsq := congrArg (fun F => F * (PowerSeries.map red (sh c A - PowerSeries.C ε * sh c B * Y))) h0
  simp only [zero_mul] at hsq
  have e : (sh c A + PowerSeries.C ε * sh c B * Y) * (sh c A - PowerSeries.C ε * sh c B * Y) =
      sh c (A ^ 2 - B ^ 2 * f) := by
    rw [sh_sub, sh_mul, pow_two, pow_two, sh_mul, sh_mul, ← hY]
    have : PowerSeries.C ε ^ 2 = 1 := by rw [← map_pow, hε, map_one]
    linear_combination (-(sh c B * sh c B * Y ^ 2)) * this
  rw [← map_mul, e, map_red_sh] at hsq
  have hpoly : ((A ^ 2 - B ^ 2 * f).map red).comp (X + C (red c)) = 0 := by
    exact_mod_cast hsq
  have hz : (A ^ 2 - B ^ 2 * f).map red = 0 := by
    have := congrArg (fun P => P.comp (X - C (red c))) hpoly
    simpa [comp_assoc] using this
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul] at hz
  have hB : Bb = 0 := Risch.Jac.Padic.parity hf (by
    show (Ab ^ 2 - Bb ^ 2 * fb).natDegree = 0
    rw [hz, natDegree_zero])
  have hA : Ab = 0 := by
    have hz' : Ab ^ 2 - Bb ^ 2 * fb = 0 := hz
    rw [hB] at hz'; simpa using hz'
  rcases hAB with h | h
  · exact h hA
  · exact h hB

lemma exists_wfact {G : PowerSeries ℤ_[p]} (hG : PowerSeries.map red G ≠ 0) :
    ∃ (Z : ℤ_[p][X]) (h : PowerSeries ℤ_[p]),
      Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit h ∧ G = (Z : PowerSeries ℤ_[p]) * h := by
  obtain ⟨Z, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization (map_residue_ne_zero hG)
  exact ⟨Z, h, H.isDistinguishedAt, H.isUnit, H.eq_mul⟩

/-- **The rational pair package**: the zero polynomials `W^N` (`+` branch) and `V^N` (`−` branch) of
`A ± BY` in the disc of `c`, with their roots. -/
theorem pair_pkg (hp2 : p ≠ 2) {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {c : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) :
    ∃ (W V' : ℤ_[p][X]) (h h' : PowerSeries ℤ_[p]),
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      V'.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit h ∧ IsUnit h' ∧
      sh c A + sh c B * Y = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h ∧
      sh c A - sh c B * Y = ((V' ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h' ∧
      (W.map ψ).roots = (U.roots.filter fun α =>
        ‖α - ψ c‖ < 1 ∧ ‖V.eval α - ψ (PowerSeries.constantCoeff Y)‖ < 1).map (fun α => α - ψ c) ∧
      (V'.map ψ).roots = (U.roots.filter fun α =>
        ‖α - ψ c‖ < 1 ∧ ‖V.eval α + ψ (PowerSeries.constantCoeff Y)‖ < 1).map (fun α => α - ψ c) := by
  have g1 := map_red_G_ne_zero hf hAB hY 1 (one_pow 2)
  have g2 := map_red_G_ne_zero hf hAB hY (-1) (by norm_num)
  rw [map_one, one_mul] at g1
  rw [map_neg, map_one, neg_one_mul, neg_mul, ← sub_eq_add_neg] at g2
  obtain ⟨Z, h, hZ, hh, hG⟩ := exists_wfact g1
  obtain ⟨Z', h', hZ', hh', hG'⟩ := exists_wfact g2
  have r1 := pair_roots hp2 hY hY0 hU hκ hF1 hF2 hF3 hF4 hZ hZ' hh hh' hG hG'
  have hYn : (-Y) ^ 2 = sh c f := by rw [neg_sq, hY]
  have hY0n : IsUnit (PowerSeries.constantCoeff (-Y)) := by rw [map_neg]; exact hY0.neg
  have r2 := pair_roots hp2 hYn hY0n hU hκ hF1 hF2 hF3 hF4 hZ' hZ hh' hh
    (by rw [mul_neg, ← sub_eq_add_neg]; exact hG') (by rw [mul_neg, sub_neg_eq_add]; exact hG)
  simp only [map_neg, sub_neg_eq_add] at r2
  obtain ⟨W, hW, hZW, hWr⟩ := exists_root_poly hZ hN r1
  obtain ⟨V', hV', hZV, hVr⟩ := exists_root_poly hZ' hN r2
  exact ⟨W, V', h, h', hW, hV', hh, hh', by rw [← hZW]; exact hG, by rw [← hZV]; exact hG', hWr, hVr⟩

/-- **Doubling `N`**: `(A + By)² = (A² + B²f) + 2AB·y` keeps the divisor facts with `2N`. -/
theorem double_facts {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} {κ : 𝕂} {N : ℕ}
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) :
    let A' := A ^ 2 + B ^ 2 * f
    let B' := 2 * A * B
    (A'.map red ≠ 0 ∨ B'.map red ≠ 0) ∧
    (A' ^ 2 - B' ^ 2 * f).map ψ = C (κ ^ 2) * U ^ (2 * N) ∧
    (∀ α ∈ U.roots, (A'.map ψ).eval α + (B'.map ψ).eval α * V.eval α = 0) ∧
    (∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A'.map ψ).eval α = 0 ∧ (B'.map ψ).eval α = 0)) := by
  intro A' B'
  have hid : A' ^ 2 - B' ^ 2 * f = (A ^ 2 - B ^ 2 * f) ^ 2 := by simp only [A', B']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the reduced norm is a square of a nonzero polynomial
    by_contra h
    push Not at h
    have hn : (A ^ 2 - B ^ 2 * f).map red ≠ 0 := by
      intro hz
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul] at hz
      have hB : B.map red = 0 := Risch.Jac.Padic.parity hf (by rw [hz, natDegree_zero])
      have hA : A.map red = 0 := by rw [hB] at hz; simpa using hz
      rcases hAB with h' | h'
      · exact h' hA
      · exact h' hB
    apply hn
    have := congrArg (Polynomial.map red) hid
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, h.1, h.2] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      Polynomial.map_pow] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this.symm
  · rw [hid, Polynomial.map_pow, hF1, mul_pow, ← C_pow, ← pow_mul, mul_comm N 2]
  · intro α hα
    simp only [A', B', Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add, eval_mul,
      eval_pow, Polynomial.map_ofNat, eval_ofNat]
    rw [← hF4 α hα]
    have := hF2 α hα
    linear_combination ((A.map ψ).eval α + (B.map ψ).eval α * V.eval α) * this
  · intro α hα hV ⟨h1, h2⟩
    simp only [A', B', Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add, eval_mul,
      eval_pow, Polynomial.map_ofNat, eval_ofNat] at h1 h2
    rw [← hF4 α hα] at h1
    have h0 := hF2 α hα
    set a := (A.map ψ).eval α
    set b := (B.map ψ).eval α
    set v := V.eval α
    -- `(a − b v)² = a² + b²v² − 2abv = 0`, with `a + bv = 0`: `a = bv`, `−2bv = 0`... so `b v = 0`
    have hm : (a - b * v) ^ 2 = 0 := by linear_combination h1 - v * h2
    have hm' : a - b * v = 0 := pow_eq_zero_iff two_ne_zero |>.1 hm
    have hbv : b * v = 0 := by linear_combination (h0 - hm') / 2
    have hb : b = 0 := (mul_eq_zero.1 hbv).resolve_right hV
    exact hF3 α hα hV ⟨by rw [hb, zero_mul, add_zero] at h0; exact h0, hb⟩

end Risch.JacK
