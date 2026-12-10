import Risch.AlgC.M4.P5.Inf

/-!
# ADR 0062 P5-S1: every antiderivative lies in the monomial span

- `kP inp` (`K = max(0, B + 1 − D)` from `hermP`'s `r`) and `monP n K` (P5-D1: `(i, j)`, `j < n`, `i + j ≤ K`).
- `antideriv_P` (P5-S1): on a residue-free class P input, `w′ = r ⇒ w = a + Σ_{(i,j) ∈ monP} c(i,j)·xⁱyʲ`.
-/

open Polynomial

namespace Risch.AlgC.M4.P5

open Risch.GC Risch.GCInt Risch.Hyp Risch.Hyp.Laurent Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3
  Risch.AlgC.M4.P4
open scoped Differential

/-- `K = max(0, B + 1 − D)`, read from `hermP`'s `r` as in `rhoP`. -/
def kP (inp : AlgInput) : ℕ :=
  bndG inp.C.n (hermP inp.C (gP inp)).r.c + 1 - (hermP inp.C (gP inp)).r.d.natDegree

/-- **P5-D1.** The monomials `(i, j)` with `j < n` and `i + j ≤ K`. -/
def monP (n K : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun j => (List.range (K + 1 - j)).map fun i => (i, j)

theorem sum_monP {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) (n K : ℕ) :
    ((monP n K).map f).sum = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (K + 1 - j), f (i, j) := by
  induction n with
  | zero => simp [monP]
  | succ n ih =>
    rw [monP, List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ← monP, ih,
      Finset.sum_range_succ, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    rw [← Risch.GC.list_sum_range]
    rfl

theorem mem_monP {n K : ℕ} {ij : ℕ × ℕ} : ij ∈ monP n K ↔ ij.2 < n ∧ ij.1 + ij.2 ≤ K := by
  obtain ⟨i, j⟩ := ij
  simp only [monP, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', i', hi', rfl, rfl⟩; exact ⟨hj', by omega⟩
  · rintro ⟨hj, hij⟩; exact ⟨j, hj, i, by omega, rfl, rfl⟩

section S1

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- **P5-S1 (`antideriv_P`, signed off 2026-12-10).** On a residue-free class P input, every `w` with `w′ = r` is a
constant plus a `Ck`-combination of the monomials `xⁱyʲ`, `(i, j) ∈ monP n K`. -/
theorem antideriv_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0)
    (hrf : ResidueFree inp) (w : L) (hw : w′ = rL inp R) :
    ∃ (a : Ck) (c : ℕ × ℕ → Ck), w = algebraMap Ck L a +
      ((monP inp.C.n (kP inp)).map fun ij => algebraMap Ck L (c ij) * R.x ^ ij.1 * R.y ^ ij.2).sum := by
  classical
  have hfin : ∀ p : DPlace Ck L, (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop → NN (p.φ w) := fun p hx =>
    nn_of_deriv p w (by rw [hw]; exact nn_fin_r R hC hd (fun p => hrf Ck L R p) p hx)
  obtain ⟨b, hb⟩ := coord_poly_P R hC w hfin
  have hinf : ∀ q : DPlace Ck L, q.φ R.x = T⁻¹ →
      NN ((T : LaurentSeries Ck) ^ (kP inp : ℤ) * q.φ (∑ k, aeval R.x (b k) * R.y ^ (k : ℕ))) := fun q hq => by
    rw [← hb]; exact nn_anti_inf R hC hd w hw q hq
  have hco := deg_bound_P R hC b (kP inp) hinf
  set K := kP inp
  refine ⟨0, fun ij => if h : ij.2 < inp.C.n then (b ⟨ij.2, h⟩).coeff ij.1 else 0, ?_⟩
  rw [map_zero, zero_add, sum_monP, hb, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨k, hk⟩ := k
  simp only [hk, dite_true]
  rw [← Finset.sum_mul]
  congr 1
  by_cases hkK : k ≤ K
  · rw [aeval_eq_sum_range' (n := K + 1 - k)]
    · exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
    · have : (b ⟨k, hk⟩).natDegree ≤ K - k :=
        natDegree_le_iff_coeff_eq_zero.2 fun i hi => hco ⟨k, hk⟩ i (by
          have : K - k < i := by exact_mod_cast hi
          show K < i + k; omega)
      omega
  · have h0 : b ⟨k, hk⟩ = 0 := Polynomial.ext fun i => by
      rw [hco ⟨k, hk⟩ i (by show K < i + k; omega), coeff_zero]
    rw [h0, map_zero, show K + 1 - k = 0 by omega, Finset.sum_range_zero]

end S1

end Risch.AlgC.M4.P5
