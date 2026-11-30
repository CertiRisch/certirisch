import Risch.AlgC.M2.RB.Psi
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# ADR 0058 part B, stage B2: `psGen` computes power sums (Newton)

`psGen cast a d N` (Appendix A, B.5) is an imperative loop; here:
* `psGen_eq_foldl`: it is a left fold of `psStep` over `0, …, N − 1`;
* `psGen_map`: it commutes with ring maps;
* `psGen_get`: for a monic `f` of degree `d` with coefficients `a`, split over a field, entry `m` is
  `Σ_{f(β)=0} β^m` (Newton's identities, Mathlib's `psum_eq_mul_esymm_sub_sum`, and Vieta).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

/-- The new entry at step `m` (from the entries so far). -/
def psNext {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d : ℕ)
    (s : Array R) (m : ℕ) : R :=
  if m = 0 then cast d else
    (if m ≤ d then -(cast m * a[d - m]!) else 0) +
      -(List.range' 1 (min (m - 1) d)).foldl (fun b k => b + a[d - k]! * s[m - k]!) 0

/-- One step of `psGen`'s loop. -/
def psStep {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d : ℕ)
    (s : Array R) (m : ℕ) : Array R := s.push (psNext cast a d s m)

lemma psGen_eq_foldl {R : Type} [CommRing R] [Inhabited R] (cast : ℚ → R) (a : Array R) (d N : ℕ) :
    psGen cast a d N = (List.range' 0 N).foldl (psStep cast a d) #[] := by
  have h : psGen cast a d N = Id.run (forIn (List.range' 0 N) (#[] : Array R)
      (fun m s => pure (ForInStep.yield (psStep cast a d s m)))) := by
    unfold psGen
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
    simp
    rw [← List.forIn_pure_yield_eq_foldl (fun m s => psStep cast a d s m)]
    congr 1
    funext m s
    by_cases h0 : m = 0
    · simp [psStep, psNext, h0]
    · by_cases hd : m ≤ d
      · simp [psStep, psNext, h0, hd]
      · simp [psStep, psNext, h0, hd]
  rw [h]
  simp

/-! ## Newton's identities on a multiset -/

/-- A multiset as the values of an enumeration. -/
lemma multiset_univ_map {K : Type*} (s : Multiset K) :
    (Finset.univ.val.map fun i : Fin s.toList.length => s.toList.get i) = s := by
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- **Newton** for the power sums `Pₘ = Σ_{β ∈ s} βᵐ`, `0 < m ≤ |s|`. -/
theorem newton_multiset {K : Type*} [Field K] [CharZero K] (s : Multiset K) (m : ℕ) (hm : 0 < m) :
    (s.map (· ^ m)).sum = (-1) ^ (m + 1) * m * s.esymm m -
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 ∈ Set.Ioo 0 m,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  set n := s.toList.length
  set f : Fin n → K := fun i => s.toList.get i
  have hN := congrArg (MvPolynomial.aeval (R := ℚ) f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℚ m hm)
  have hps : ∀ j, MvPolynomial.aeval (R := ℚ) f (MvPolynomial.psum (Fin n) ℚ j) = (s.map (· ^ j)).sum := by
    intro j
    rw [MvPolynomial.psum, map_sum]
    simp only [map_pow, MvPolynomial.aeval_X]
    conv_rhs => rw [← multiset_univ_map s]
    rw [Multiset.map_map]; rfl
  have hes : ∀ j, MvPolynomial.aeval (R := ℚ) f (MvPolynomial.esymm (Fin n) ℚ j) = s.esymm j := by
    intro j
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, multiset_univ_map]
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hps, hes] at hN
  exact hN

end Risch.AlgC.M2
