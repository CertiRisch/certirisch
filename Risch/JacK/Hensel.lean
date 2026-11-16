import Risch.JacK.Pkg
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# ADR 0027 K5 (T8): the centre data by Hensel

`hensel_simple` (a simple root mod `p` lifts, with a unit derivative) and `exists_sqrt_unit` (a unit
with square residue is a square, `p` odd): at a centre `ζ ∈ F_p` these give the Weierstrass point
`r` (`f̄(ζ) = 0`, simple since `f̄` is squarefree) or the branch value `y₀` (`f̄(ζ)` a nonzero square).
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma norm_lt_one_iff_red {z : ℤ_[p]} : ‖z‖ < 1 ↔ red z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma isUnit_iff_red {z : ℤ_[p]} : IsUnit z ↔ red z ≠ 0 := by
  rw [PadicInt.isUnit_iff, Ne, ← norm_lt_one_iff_red]
  exact ⟨fun h => by rw [h]; exact lt_irrefl _, fun h => le_antisymm (PadicInt.norm_le_one z) (not_lt.1 h)⟩

lemma red_eq_of_norm_lt {z a : ℤ_[p]} (h : ‖z - a‖ < 1) : red z = red a := by
  rw [← sub_eq_zero, ← map_sub]; exact norm_lt_one_iff_red.1 h

/-- **Hensel at a simple root mod `p`.** -/
lemma hensel_simple {F : ℤ_[p][X]} {a : ℤ_[p]} (hF : red (F.eval a) = 0)
    (hF' : red (F.derivative.eval a) ≠ 0) :
    ∃ z : ℤ_[p], F.eval z = 0 ∧ red z = red a ∧ IsUnit (F.derivative.eval z) := by
  have hd : ‖F.derivative.eval a‖ = 1 := PadicInt.isUnit_iff.1 (isUnit_iff_red.2 hF')
  have hn : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    simp only [coe_aeval_eq_eval]; rw [hd, one_pow]; exact norm_lt_one_iff_red.2 hF
  obtain ⟨z, hz, hza, hdz, -⟩ := hensels_lemma hn
  simp only [coe_aeval_eq_eval] at hz hza hdz
  refine ⟨z, hz, red_eq_of_norm_lt (hza.trans_eq hd), ?_⟩
  rw [PadicInt.isUnit_iff, hdz, hd]

/-- **Square roots of units with square residue** (`p` odd). -/
lemma exists_sqrt_unit (hp2 : p ≠ 2) {w : ℤ_[p]} (hw : IsUnit w) {b : ZMod p} (hb : b ^ 2 = red w) :
    ∃ y : ℤ_[p], y ^ 2 = w ∧ IsUnit y ∧ red y = b := by
  set a : ℤ_[p] := ((b.val : ℕ) : ℤ_[p])
  have ha : red a = b := by simp [a]
  have hb0 : b ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at hb; exact (isUnit_iff_red.1 hw) hb.symm
  obtain ⟨y, hy, hya, -⟩ := hensel_simple (F := X ^ 2 - C w) (a := a)
    (by simp [ha, hb]) (by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow,
        eval_X, map_mul, map_natCast, map_pow, ha]
      norm_num
      exact ⟨two_ne_zero_zmod hp2, hb0⟩)
  refine ⟨y, by simpa [sub_eq_zero] using hy, isUnit_iff_red.2 (by rw [hya, ha]; exact hb0), by rw [hya, ha]⟩

/-- **Coprime mod `p` lifts** (monic polynomials over `ℤ_p`), through the resultant. -/
lemma isCoprime_of_red {f g : ℤ_[p][X]} (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (f.map red) (g.map red)) : IsCoprime f g := by
  rw [← isUnit_resultant_iff_isCoprime hf]
  have hfr : (f.map red).Monic := hf.map red
  have h2 := (isUnit_resultant_iff_isCoprime hfr).2 h
  have e : (f.map red).resultant (g.map red) = red (f.resultant g) := by
    have := resultant_map_map (f := f) (g := g) (m := f.natDegree) (n := g.natDegree) red
    rw [← this, hf.natDegree_map, hg.natDegree_map]
  rw [e] at h2
  exact isUnit_iff_red.2 h2.ne_zero

end Risch.JacK
