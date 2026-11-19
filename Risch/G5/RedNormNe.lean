import Risch.G5.RedNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# G5c milestone 2 (C2a): the norm of a nonzero element is nonzero

Over a field `K`, if `F` has a simple root `a` (`X − a ∣ F`, `(X − a)² ∤ F`) and `n ≥ 1`, then
`Yⁿ − F` is Eisenstein at `(X − a)` in `K[X][Y]`, hence prime (`K[X][Y]` is a UFD). A kernel vector
`c` of the multiplication matrix of `b` gives `(Yⁿ − F) ∣ B·C` with `B = Σ bₖ Yᵏ`, `C = Σ cⱼ Yʲ`
(`row_mulMatG` in `AdjoinRoot`), and both have `Y`-degree `< n`; so `nrmK n F b ≠ 0` when `b ≠ 0`
(`nrmK_ne_zero`).
-/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

/-- `Σ vᵢ Yⁱ` over `Fin n`. -/
noncomputable def sumCX {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

lemma sumCX_coeff {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (k : Fin n) :
    (sumCX v).coeff k = v k := by
  rw [sumCX, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k (fun i _ hik => if_neg (fun h => hik (Fin.ext h.symm)))
    (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]

lemma sumCX_natDegree {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (sumCX v).natDegree ≤ n - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)

lemma sumCX_ne_zero {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (hv : v ≠ 0) : sumCX v ≠ 0 := by
  intro h0
  apply hv; funext k
  rw [← sumCX_coeff v k, h0, coeff_zero]; rfl

/-- **`Yⁿ − F` is prime in `K[X][Y]`** when `F` has a simple root (`n ≥ 1`). -/
lemma prime_X_pow_sub_C (n : ℕ) (hn : 1 ≤ n) (F : K[X]) (a : K) (ha : X - C a ∣ F)
    (ha2 : ¬ (X - C a) ^ 2 ∣ F) : Prime ((X : (K[X])[X]) ^ n - C F) := by
  set P : Ideal K[X] := Ideal.span {X - C a}
  have hPp : P.IsPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2 (prime_X_sub_C a)
  have hmon : ((X : (K[X])[X]) ^ n - C F).Monic := monic_X_pow_sub_C F (by omega)
  have hdeg : ((X : (K[X])[X]) ^ n - C F).natDegree = n := natDegree_X_pow_sub_C
  have hE : ((X : (K[X])[X]) ^ n - C F).IsEisensteinAt P := by
    refine ⟨?_, fun {i} hi => ?_, ?_⟩
    · rw [hmon.leadingCoeff]
      intro h1
      exact hPp.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · rw [hdeg] at hi
      rw [coeff_sub, coeff_X_pow, coeff_C, if_neg (by omega)]
      split_ifs with h0
      · rw [zero_sub, Ideal.neg_mem_iff]; exact Ideal.mem_span_singleton.2 ha
      · rw [sub_zero]; exact P.zero_mem
    · rw [coeff_sub, coeff_X_pow, coeff_C, if_neg (by omega), if_pos rfl, zero_sub,
        Ideal.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ha2
  have hirr := hE.irreducible hPp hmon.isPrimitive (by rw [hdeg]; omega)
  exact hirr.prime

/-- **The norm of a nonzero element is nonzero** when `Yⁿ − F` is prime in `K[X][Y]`. -/
theorem nrmK_ne_zero_of_prime (n : ℕ) (F : K[X]) (hGp : Prime ((X : (K[X])[X]) ^ n - C F))
    (b : Fin n → K[X]) (hb : b ≠ 0) : nrmK n F b ≠ 0 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (_root_.funext fun i : Fin 0 => Fin.elim0 i) hb
    · exact h
  intro h0
  rw [nrmK] at h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set G : (K[X])[X] := X ^ n - C F
  have key : G ∣ sumCX b * sumCX c := by
    rw [← AdjoinRoot.mk_eq_zero]
    set φ := AdjoinRoot.of G
    set y := AdjoinRoot.root G
    have hy : y ^ n = φ F := by
      have h := (AdjoinRoot.mk_self (f := G))
      rw [show (AdjoinRoot.mk G) G = y ^ n - φ F by
        simp only [G, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, y, φ]] at h
      exact sub_eq_zero.1 h
    have hmk : ∀ v : Fin n → K[X], AdjoinRoot.mk G (sumCX v) = ∑ i : Fin n, φ (v i) * y ^ (i : ℕ) :=
      fun v => by simp only [sumCX, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, φ, y]
    have hent : ∀ i j, mulMatG n (φ F) (fun k => φ (b k)) i j = φ (mulMatK n F b i j) := fun i j => by
      rw [← map_mulMatG, mulMatK_eq]; rfl
    rw [map_mul, hmk, hmk]
    have : ∀ j : Fin n, φ (c j) * y ^ (j : ℕ) * ∑ k : Fin n, φ (b k) * y ^ (k : ℕ) =
        ∑ i : Fin n, y ^ (i : ℕ) * φ (mulMatK n F b i j * c j) := fun j => by
      rw [mul_assoc, ← row_mulMatG n (φ F) y hy (fun k => φ (b k)) j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hent, map_mul]; ring
    rw [show (∑ k : Fin n, φ (b k) * y ^ (k : ℕ)) * ∑ j : Fin n, φ (c j) * y ^ (j : ℕ) =
      ∑ j : Fin n, φ (c j) * y ^ (j : ℕ) * ∑ k : Fin n, φ (b k) * y ^ (k : ℕ) by
        rw [mul_comm, Finset.sum_mul]]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, ← map_sum]
    have hci : ∑ j, mulMatK n F b i j * c j = 0 := by
      have := congrFun hc i
      rwa [Matrix.mulVec, dotProduct] at this
    rw [hci, map_zero, mul_zero]
  have hGdeg : G.natDegree = n := natDegree_X_pow_sub_C
  rcases hGp.dvd_or_dvd key with h | h
  · have := natDegree_le_of_dvd h (sumCX_ne_zero b hb)
    have := sumCX_natDegree b
    omega
  · have := natDegree_le_of_dvd h (sumCX_ne_zero c hc0)
    have := sumCX_natDegree c
    omega

/-- **The norm of a nonzero element is nonzero** (`F` with a simple root, `n ≥ 1`). -/
theorem nrmK_ne_zero (n : ℕ) (hn : 1 ≤ n) (F : K[X]) (a : K) (ha : X - C a ∣ F)
    (ha2 : ¬ (X - C a) ^ 2 ∣ F) (b : Fin n → K[X]) (hb : b ≠ 0) : nrmK n F b ≠ 0 :=
  nrmK_ne_zero_of_prime n F (prime_X_pow_sub_C n hn F a ha ha2) b hb

end Field

end Risch.G5
