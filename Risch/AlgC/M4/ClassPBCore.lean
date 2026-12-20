import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.List.Sublists
import Risch.Lint.DroppedHyp

/-!
# ADR 0062 `classPB_iff`, the one-variable core

Over a field `L`, `f` monic of degree `n`, `a`, `b ∈ L[y]`. The rows `(yⁱa mod f)`, `(yⁱb mod f)` (`i < n`), as
coefficient vectors of length `n`:
* (A) a common root `η` of `f`, `a`, `b` gives `(ηʲ)_j`, a nonzero vector orthogonal to every row;
* (B) if `L` is algebraically closed and `f`, `a`, `b` have no common root, only `0` is orthogonal to every row.

(B): the functional `λ(P) = Σ_{t<n} [yᵗ](P mod f)·w_t` vanishes on `P·a`, `P·b`, `P·f` for every `P`, and
`1 = u f + v a + s b`, so `w_j = λ(yʲ) = 0`.
-/

open Polynomial

namespace Risch.AlgC.M4.PB

variable {L : Type} [Field L]

/-- `λ_w(P) = Σ_{t<n} [yᵗ](P mod f)·w_t`. -/
noncomputable def lam (f : L[X]) (n : ℕ) (w : ℕ → L) : L[X] →ₗ[L] L :=
  (∑ t ∈ Finset.range n, w t • lcoeff L t).comp (modByMonicHom f)

theorem lam_apply (f : L[X]) (n : ℕ) (w : ℕ → L) (P : L[X]) :
    lam f n w P = ∑ t ∈ Finset.range n, (P %ₘ f).coeff t * w t := by
  simp [lam, mul_comm]

theorem lam_congr (f : L[X]) (hf : f.Monic) (n : ℕ) (w : ℕ → L) {P Q : L[X]} (h : f ∣ P - Q) :
    lam f n w P = lam f n w Q := by
  rw [lam_apply, lam_apply, modByMonic_eq_of_dvd_sub hf h]

theorem lam_mul_f (f : L[X]) (hf : f.Monic) (n : ℕ) (w : ℕ → L) (P : L[X]) : lam f n w (P * f) = 0 := by
  rw [lam_congr f hf n w (Q := 0) (by rw [sub_zero]; exact dvd_mul_left _ _), map_zero]

theorem natDegree_mod_lt (f : L[X]) (hf : f.Monic) (n : ℕ) (hn : f.natDegree = n) (hn1 : 1 ≤ n) (P : L[X]) :
    (P %ₘ f).natDegree < n := by
  have hf1 : f ≠ 1 := fun h => by rw [h, natDegree_one] at hn; omega
  rcases eq_or_ne (P %ₘ f) 0 with h0 | h0
  · rw [h0, natDegree_zero]; omega
  · exact (natDegree_modByMonic_lt P hf hf1).trans_eq hn

/-- `λ` vanishes on `P·a` once it vanishes on `yⁱ·a`, `i < n`. -/
theorem lam_mul (f : L[X]) (hf : f.Monic) (n : ℕ) (hn : f.natDegree = n) (hn1 : 1 ≤ n) (w : ℕ → L) (a : L[X])
    (ha : ∀ i < n, lam f n w (X ^ i * a) = 0) (P : L[X]) : lam f n w (P * a) = 0 := by
  have h1 : lam f n w (P * a) = lam f n w ((P %ₘ f) * a) := by
    refine lam_congr f hf n w ⟨(P /ₘ f) * a, ?_⟩
    linear_combination (-a) * (modByMonic_add_div P f)
  rw [h1, as_sum_range' _ n (natDegree_mod_lt f hf n hn hn1 P), Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, LinearMap.map_smul,
    ha i (Finset.mem_range.1 hi), smul_zero]

theorem lam_X_pow (f : L[X]) (hf : f.Monic) (n : ℕ) (hn : f.natDegree = n) (w : ℕ → L) (j : ℕ) (hj : j < n) :
    lam f n w (X ^ j) = w j := by
  have hlt : (X ^ j : L[X]).degree < f.degree := by
    rw [degree_X_pow, degree_eq_natDegree hf.ne_zero, hn]; exact_mod_cast hj
  rw [lam_apply, (modByMonic_eq_self_iff hf).2 hlt, Finset.sum_eq_single j]
  · simp
  · intro t _ ht; simp [coeff_X_pow, ht]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- Two polynomials with no common root over an algebraically closed field are coprime. -/
theorem isCoprime_of_no_common_root [IsAlgClosed L] (p q : L[X]) (h : ∀ x, ¬ (p.IsRoot x ∧ q.IsRoot x)) :
    IsCoprime p q := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set g := EuclideanDomain.gcd p q
  by_contra hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [EuclideanDomain.gcd_eq_zero_iff] at h0
    exact h 0 ⟨by rw [h0.1]; simp, by rw [h0.2]; simp⟩
  have hdeg : g.degree ≠ 0 := fun h0 => hg (isUnit_iff_degree_eq_zero.2 h0)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g hdeg
  exact h x ⟨hx.dvd (EuclideanDomain.gcd_dvd_left p q : g ∣ p), hx.dvd (EuclideanDomain.gcd_dvd_right p q : g ∣ q)⟩

/-- **(B).** -/
theorem orth_zero [IsAlgClosed L] (f a b : L[X]) (hf : f.Monic) (n : ℕ) (hn : f.natDegree = n) (hn1 : 1 ≤ n)
    (hnr : ∀ η, ¬ (f.IsRoot η ∧ a.IsRoot η ∧ b.IsRoot η)) (w : ℕ → L)
    (ha : ∀ i < n, ∑ t ∈ Finset.range n, ((X ^ i * a) %ₘ f).coeff t * w t = 0)
    (hb : ∀ i < n, ∑ t ∈ Finset.range n, ((X ^ i * b) %ₘ f).coeff t * w t = 0) :
    ∀ j < n, w j = 0 := by
  classical
  have hcop : IsCoprime f (EuclideanDomain.gcd a b) := by
    refine isCoprime_of_no_common_root _ _ fun x ⟨h1, h2⟩ => hnr x ⟨h1,
      h2.dvd (EuclideanDomain.gcd_dvd_left a b : EuclideanDomain.gcd a b ∣ a),
      h2.dvd (EuclideanDomain.gcd_dvd_right a b : EuclideanDomain.gcd a b ∣ b)⟩
  obtain ⟨u, v, huv⟩ := hcop
  have hg := EuclideanDomain.gcd_eq_gcd_ab a b
  intro j hj
  rw [← lam_X_pow f hf n hn w j hj]
  have hsum : (X ^ j : L[X]) = (X ^ j * u) * f + (X ^ j * v * EuclideanDomain.gcdA a b) * a +
      (X ^ j * v * EuclideanDomain.gcdB a b) * b := by
    linear_combination (-(X ^ j : L[X])) * huv + (X ^ j * v) * hg
  rw [hsum, map_add, map_add, lam_mul_f f hf, lam_mul f hf n hn hn1 w a (fun i hi => by rw [lam_apply]; exact ha i hi),
    lam_mul f hf n hn hn1 w b (fun i hi => by rw [lam_apply]; exact hb i hi), add_zero, add_zero]

/-- **(A).** -/
theorem orth_of_root (f c : L[X]) (hf : f.Monic) (n : ℕ) (hn : f.natDegree = n) (hn1 : 1 ≤ n) (η : L)
    (hfη : f.IsRoot η) (hcη : c.IsRoot η) (i : ℕ) :
    ∑ t ∈ Finset.range n, ((X ^ i * c) %ₘ f).coeff t * η ^ t = 0 := by
  have h := eval_eq_sum_range' (natDegree_mod_lt f hf n hn hn1 (X ^ i * c)) η
  rw [← h]
  have e := modByMonic_add_div (X ^ i * c) f
  have := congrArg (eval η) e
  rw [eval_add, eval_mul, hfη.eq_zero, zero_mul, add_zero, eval_mul, hcη.eq_zero, mul_zero] at this
  exact this

/-- **(C).** A matrix whose `mulVec` has trivial kernel has an `n × n` row-submatrix, rows in increasing order,
with nonzero determinant. -/
theorem exists_minor_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) L) (hinj : ∀ v, M.mulVec v = 0 → v = 0) :
    ∃ o : Fin n ↪o Fin m, (M.submatrix o id).det ≠ 0 := by
  classical
  have hinj' : Function.Injective M.mulVecLin := by
    intro u v h
    have : M.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 h
    exact sub_eq_zero.1 (hinj _ this)
  have hrank : Module.finrank L (Submodule.span L (Set.range M.row)) = n := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj',
      Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' L M.row
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by rw [← finrank_span_eq_card hli, hsp, hrank]
  set T : Finset (Fin m) := Finset.univ.map ⟨a, ha⟩
  have hT : T.card = n := by rw [Finset.card_map, Finset.card_univ, hcard]
  set o := T.orderEmbOfFin hT
  have hmem : ∀ i, ∃ k, a k = o i := fun i => by
    have := T.orderEmbOfFin_mem hT i
    rw [Finset.mem_map] at this
    obtain ⟨k, -, hk⟩ := this
    exact ⟨k, hk⟩
  choose g hg using hmem
  have hgi : Function.Injective g := fun i j h => o.injective (by rw [← hg i, ← hg j, h])
  refine ⟨o, fun h0 => ?_⟩
  have hrow : (M.submatrix o id).row = (M.row ∘ a) ∘ g := by
    funext i
    show (fun j => M (o i) j) = fun j => M (a (g i)) j
    rw [hg i]
  have hli' : LinearIndependent L (M.submatrix o id).row := by rw [hrow]; exact hli.comp g hgi
  rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli'
  exact hli'.ne_zero h0

/-- The sorted index list of `o` is a sublist of `range m`. -/
theorem ofFn_mem_sublistsLen {m n : ℕ} (o : Fin n ↪o Fin m) :
    List.ofFn (fun i => (o i : ℕ)) ∈ (List.range m).sublistsLen n := by
  rw [List.mem_sublistsLen, List.length_ofFn]
  refine ⟨List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) ?_ ?_ ?_, rfl⟩
  · refine List.Nodup.subperm ?_ fun x hx => ?_
    · rw [List.nodup_ofFn]; exact fun i j h => o.injective (Fin.ext h)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (o i).2
  · rw [List.pairwise_ofFn]; exact fun i j hij => o.monotone hij.le
  · exact (List.pairwise_lt_range).imp le_of_lt

end Risch.AlgC.M4.PB
