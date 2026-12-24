import Risch.AlgC.M4.P3.H3Q
import Risch.GK.M4.P3.HermP

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0062 P3, H3 over `K`: system (11)'s matrix is invertible modulo `V`

Ported from `Risch/AlgC/M4/P3/H3Q.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

* `smoothCp_of_cert`: a Nullstellensatz certificate `a·F + b·F_x + c·F_y = 1` makes `F` smooth over `ℂ_p`.
* `dvd_of_trager_Q`: H3 over `K`, at a prime past every denominator involved (`dvd_of_trager`).
* **H3** `det_coprime`: `det(−kUV′·I + T·Mᵀ)` is coprime to `V` (Trager p. 48: "the determinant of the coefficient
  matrix must be relatively prime to `V`"), so system (11) is solvable by Cramer's rule.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P3

open Risch.AlgC.M4.P3 hiding trMat trMat_mulVec


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial Risch.GC.K Risch.GC.K IsDedekindDomain Risch.G5.K
open Risch.GC

section Cert

variable {Kc : Type} [Field Kc] [DecidableEq Kc] [CharZero Kc] {p : ℕ} [Fact p.Prime] (σ : Kc →+* ℚ_[p])

end Cert

section Q

end Q

section Det

open Matrix

/-- System (11)'s coefficient matrix `N = −kUV′·I + T·Mᵀ` (Trager (11), with `Mⱼᵢ`). -/
noncomputable def trMat {n : ℕ} (U V T : K[X]) (M : Fin n → Fin n → K[X]) (k : ℕ) : Matrix (Fin n) (Fin n) K[X] :=
  fun j i => (if i = j then -((k : K[X]) * U * derivative V) else 0) + T * M i j

lemma trMat_mulVec {n : ℕ} (U V T : K[X]) (M : Fin n → Fin n → K[X]) (k : ℕ) (B : Fin n → K[X]) (j : Fin n) :
    (trMat U V T M k *ᵥ B) j = -((k : K[X]) * U * derivative V) * B j + T * ∑ i, B i * M i j := by
  rw [Matrix.mulVec, dotProduct]
  simp only [trMat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Det

end Risch.GK.M4.P3
