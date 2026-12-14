import Risch.GC.C3.Defs
import Risch.GC.C3.Trager
import Risch.AlgC.M4.P3.HermProof
import Risch.AlgC.M1.P2

/-!
# ADR 0065 C3-S1, C3-S2: the derivative matrix on C1's basis

* `yval_wnum` (A1): `yval(P_j) = R·d_j²·b_j′` (`F_y·Q = R`, the derivative of `N/d`);
* `cramer_sum` (A2): `Σₖ det(Nmᵀ with column k := P)·N_k(y) = det Nm·P(y)`;
* the gcd reduction and the lcm fold (A3);
* **`derivC_matId`**: `E·bᵢ′ = Σₖ Mᵢₖ bₖ`; **C3-S1 `checkDeriv_derivC`**; **C3-S2 `squarefree_derivC_E`** (Lemma [1]).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C3

open Polynomial Risch.GC CompPoly Risch.GCInt Risch.AlgC.M4.P3
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3d (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- **A1.** `yval(P_j) = R·d_j²·b_j′`. -/
lemma yval_wnum (hv : C.low.length = C.n) (hn : 2 ≤ C.n) (j : ℕ) (hd : tp (lget B.den j) ≠ 0) :
    yval C (wnum C B j) = ιA (tp (resP C)) * ιA (tp (lget B.den j)) ^ 2 * (bE C B j)′ := by
  set N := B.num.getD j []
  set d := tp (lget B.den j)
  have hd0 : ιA d ≠ 0 := fun h => hd ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  have hQ := fy_mul_qP (C := C) hv (by omega)
  have hy := yprime (C := C) hv
  have h2 : bE C B j * ιA d = yval C N := by
    rw [bE, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
  have h1 : (bE C B j)′ * ιA d + bE C B j * ιA (Polynomial.derivative d) =
      yval C (ldx N) + yval C (ldy N) * (yF C)′ := by
    rw [← deriv_ιA, ← deriv_yval, ← h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  simp only [wnum]
  rw [yval_yreduce C hv]
  simp only [yval_lscale, yval_ladd, yval_lmul, yval_yreduce C hv, CPolynomial.toPoly_neg,
    CPolynomial.derivative_toPoly, map_neg]
  linear_combination (-(ιA (tp (resP C)) * ιA d)) * h1 + (ιA (tp (resP C)) * ιA (Polynomial.derivative d)) * h2 +
    (-(ιA d * yval C (ldy N) * yval C (qP C))) * hy + (ιA d * yval C (ldy N) * (yF C)′) * hQ

lemma mget_nmT {n l k : ℕ} (hl : l < n) (hk : k < n) : mget (nmT B n) l k = lget (B.num.getD k []) l := by
  simp [nmT, mget, List.getD_eq_getElem?_getD, List.getElem?_range hl, List.getElem?_range hk]

/-- **A2 (Cramer).** `Σₖ det(Nmᵀ with column k := P)·N_k(y) = det Nm·P(y)`. -/
lemma cramer_sum (hlen : ∀ k < C.n, (B.num.getD k []).length ≤ C.n) (P : List PQ) (hP : P.length ≤ C.n) :
    ∑ k ∈ Finset.range C.n, ιA (tp (mdet (colReplV (nmT B C.n) C.n k P) C.n)) * yval C (B.num.getD k []) =
      ιA (tp (mdet (nmT B C.n) C.n)) * yval C P := by
  classical
  set n := C.n
  set A := toMat (nmT B n) n
  set b : Fin n → ℚ[X] := fun l => tp (lget P l)
  have hcr := Matrix.mulVec_cramer A b
  have hck : ∀ k : Fin n, tp (mdet (colReplV (nmT B n) n k P) n) = A.cramer b k := by
    intro k
    rw [Matrix.cramer_apply, toPoly_mdet, toMat_colReplV]
  have hA : ∀ l k : Fin n, A l k = tp (lget (B.num.getD k []) l) := fun l k => by
    simp only [A, toMat, Matrix.of_apply, mget_nmT l.2 k.2]
  have hyv : ∀ u : List PQ, u.length ≤ n → yval C u = ∑ l : Fin n, ιA (tp (lget u l)) * yF C ^ (l : ℕ) :=
    fun u hu => by rw [yval_eq_sum C u n hu, Fin.sum_univ_eq_sum_range (fun l => ιA (tp (lget u l)) * yF C ^ l)]
  rw [← Fin.sum_univ_eq_sum_range (fun k => ιA (tp (mdet (colReplV (nmT B n) n k P) n)) *
    yval C (B.num.getD k [])), hyv P hP, Finset.mul_sum]
  have hk : ∀ k : Fin n, ιA (tp (mdet (colReplV (nmT B n) n k P) n)) * yval C (B.num.getD k []) =
      ∑ l : Fin n, ιA (A l k * A.cramer b k) * yF C ^ (l : ℕ) := by
    intro k
    rw [hyv _ (hlen k k.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hck, hA, map_mul]; ring
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := congrFun hcr l
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hl
  rw [← Finset.sum_mul, ← map_sum, hl, map_mul, toPoly_mdet]
  ring

end Risch.GC.C3
