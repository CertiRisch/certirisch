import Risch.AlgC.M3.PrimeRBS3
import Risch.AlgC.M3.Prime3

/-!
# ADR 0060 S6a: the rational path's prime tests and their existence (BodyV2, signed off 2026-12-06)

* M3-D42 `checkQ3` (the direct check over ℚ: `checkNF3` at `Rp p`), M3-D42b `primeOKQB3`/`primeOKQA3`.
* `gwOf_bezout3`: `gwOf f`'s Bézout identity on K1 (as M1's `gwOf_bezout`, from `kumSqf`'s `sqfreeQ`).
* `checkQ3_of_boundQ3`: past `boundQ3` (the coefficients of `polysNF3`), `checkQ3` holds when `lenInf3` does.
* `exists_primeOKB3` (M1-S23ᵇ on K1: Dirichlet's `p ≡ 1 mod n` and `cofinite_goodB_g`), then
  `exists_primeQB3`, `exists_primeQA3`: the one-pass searches of `primeQ3` answer.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

/-- **M3-D42 (BodyV2).** The direct check over ℚ at `p` (the R-B path's `checkNF3`, at `K = ℚ`): every polynomial
`ordRedK3` reads, at the finite places and at infinity, is `p`-integral, and the places at infinity carry `ys[r']`. -/
def checkQ3 (n : ℕ) (s : WSupp) (f : PQ) (p : ℕ) : Bool :=
  checkNF3 (Risch.K0.G5C.Rp p) n (Risch.GC.K.WSupp.toK s) f

/-- **M3-D42b (BodyV2).** The rational path's prime tests: `primeOKB3`/`primeOKA3` with `checkQ3`. -/
def primeOKQB3 (n : ℕ) (s : WSupp) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  primeOKB3 n f gw x₀ y₀ p && checkQ3 n s f p

def primeOKQA3 (n : ℕ) (s : WSupp) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  primeOKA3 n f gw x₀ p && checkQ3 n s f p

/-- `gwOf f` is a Bézout pair for `f, f′` on K1. -/
theorem gwOf_bezout3 {C : Curve} (h : kumSqf C = true) {f : PQ} (hf : superF C = some f) :
    (gwOf f).s * f + (gwOf f).t * CPolynomial.derivative f = 1 := by
  have hsq : sqfreeQ f = true := by
    unfold kumSqf at h; simp only [hf, Bool.and_eq_true] at h; exact h.1
  have hb := CPolynomial.normXgcd_bezout f (CPolynomial.derivative f) 0
  simp only [CPolynomial.Bezout] at hb
  unfold sqfreeQ at hsq; rw [beq_iff_eq] at hsq
  exact hb.symm.trans hsq

/-- The bound past which `checkQ3`'s integrality holds: `ratBound` of `polysNF3`'s coefficients. -/
def boundQ3 (n : ℕ) (s : WSupp) (f : PQ) : ℕ :=
  ratBound ((polysNF3 n (Risch.GC.K.WSupp.toK s) f).flatMap fun a =>
    (List.range (a.natDegree + 1)).map fun k => a.coeff k)

theorem checkQ3_of_boundQ3 (n : ℕ) (s : WSupp) (f : PQ) (p : ℕ) (hp : boundQ3 n s f < p)
    (hlen : lenInf3 n (Risch.GC.K.WSupp.toK s) f = true) : checkQ3 n s f p = true := by
  unfold checkQ3 checkNF3
  rw [hlen, Bool.and_true, List.all_eq_true]
  intro a ha
  unfold Risch.GC.K.polyIntK
  rw [List.all_eq_true]
  intro k hk
  show pInt p (a.coeff k) = true
  refine pInt_of_lt p _ (lt_of_le_of_lt (le_ratBound ?_) hp)
  exact List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨k, hk, rfl⟩⟩

/-- **M1-S23ᵇ on K1.** `primeOKB3` primes exist past every bound. -/
theorem exists_primeOKB3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ)
    (hA : basePt3 C = some (x₀, y₀)) (B : ℕ) :
    ∃ p, B < p ∧ primeOKB3 C.n f gw x₀ y₀ p = true := by
  classical
  obtain ⟨hon, hy0, hW⟩ := basePt3_sound C f hf x₀ y₀ hA
  obtain ⟨hn2, hg1, hd⟩ := kumSqf_shape h hf
  have hlen := holoIdx_length C.n f.natDegree hn2 (by omega)
  have hdet := tayMat_det_of_nonWeier53 C f hf h x₀ y₀ hW
  have hTI := taylorInv3_eq_invL C.n f x₀ y₀ hdet
  obtain ⟨N₀, hN₀⟩ := cofinite_goodB_g C f hf _ hlen hg1 (by omega) x₀ y₀ hy0 gw hgw hdet
  obtain ⟨p, hpr, hpB, hmodE⟩ := Nat.exists_prime_gt_modEq_one (k := C.n) (max B N₀) (by omega)
  have hmod : p % C.n = 1 := by
    have := hmodE; unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (show 1 < C.n by omega)] at this
  obtain ⟨hp5, hx, hy, hL⟩ := hN₀ p (by omega) hpr hmod
  refine ⟨p, by omega, ?_⟩
  unfold primeOKB3
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hp5, hx⟩, hy⟩, fun d' hd' => ?_⟩
  rw [hTI, take_invL _ _ _ _ _ _ (by omega)]
  exact hL (d' + 1) (by omega) (by omega)

/-- The rational path's prime with a base point exists past every bound (`primeQ3`'s search answers). -/
theorem exists_primeQB3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (s : WSupp)
    (x₀ y₀ : ℚ) (hA : basePt3 C = some (x₀, y₀)) (hlen : lenInf3 C.n (Risch.GC.K.WSupp.toK s) f = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKQB3 C.n s f (gwOf f) x₀ y₀ p = true := by
  obtain ⟨p, hBp, hp⟩ := exists_primeOKB3 C h f hf (gwOf f) (gwOf_bezout3 h hf) x₀ y₀ hA (max B (boundQ3 C.n s f))
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hBp, ?_⟩
  unfold primeOKQB3
  rw [hp, Bool.true_and]
  exact checkQ3_of_boundQ3 C.n s f p (lt_of_le_of_lt (le_max_right _ _) hBp) hlen

/-- The rational path's prime without a base point exists past every bound. -/
theorem exists_primeQA3 (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (s : WSupp)
    (x₀ : ℤ) (hx : nonWeierA3 C.n f x₀ = true) (hlen : lenInf3 C.n (Risch.GC.K.WSupp.toK s) f = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKQA3 C.n s f (gwOf f) x₀ p = true := by
  obtain ⟨p, hBp, hp⟩ := exists_goodRed5_a3 C h f hf (gwOf f) (gwOf_bezout3 h hf) x₀ hx (max B (boundQ3 C.n s f))
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hBp, ?_⟩
  unfold primeOKQA3
  rw [hp, Bool.true_and]
  exact checkQ3_of_boundQ3 C.n s f p (lt_of_le_of_lt (le_max_right _ _) hBp) hlen

end Risch.AlgC.M3
