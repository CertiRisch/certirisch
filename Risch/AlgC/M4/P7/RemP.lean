import Risch.GCInt.Herm
import Risch.AlgC.M4.P6.Basis
import Risch.AlgC.M4.P6.PrinRepP
import Risch.AlgC.M4.P4.ResFin
import Risch.AlgC.M4.P3.HermProof
import Risch.GCInt5.Sound
import Risch.AlgC.M2.RB.RemReduce

/-!
# ADR 0062 P7-D6 `remP` (signed off §2.28.27): the remainder `g − c·a′/a` on class P

Inverses on `powB` by adjugates: `M_b` is multiplication by `b` (column `j` holds `b·yʲ`, through `mcPowP`'s structure
constants), and `w = adj(M_b)·e₀` satisfies `b·w = det M_b`. The determinant is nonzero when `b ≠ 0` (it is, up to
sign, the norm of `b`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P6 Matrix
open scoped Differential
open Risch.AlgC.M4.P4 (toGP gP eVal_gP)
open Risch.AlgC.M1 (gin)
open Risch.AlgC.M2 (bReduce)

/-- `FF C` carries Mathlib's derivation on `AdjoinRoot`, which needs `F` monic (as `GCInt/Herm.lean`). -/
local instance instFactMonicRemP (C : Curve) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

/-! ## Definitions -/

/-- Multiplication by `b` on `powB`: column `j` holds the coordinates of `b·yʲ`. -/
def mulMatP (C : Curve) (b : List PQ) : Matrix (Fin C.n) (Fin C.n) PQ :=
  fun i j => lget (cmul (mcPowP C) C.n b (M2.monoUK C.n j 0)) i

/-- `adj(M_b)·e₀`: the numerator of `1/b` (`b·w = det M_b`). -/
def invNumP (C : Curve) (b : List PQ) : List PQ :=
  (List.range C.n).map fun i => if h : i < C.n ∧ 0 < C.n then (mulMatP C b).adjugate ⟨i, h.1⟩ ⟨0, h.2⟩ else 0

/-- `det M_b`: the denominator of `1/b`. -/
def invDenP (C : Curve) (b : List PQ) : PQ := (mulMatP C b).det

/-- `F_y` in coordinates. -/
def fyP (C : Curve) : List PQ := ldy (fL C)

/-- `F_x` in coordinates. -/
def fxP (C : Curve) : List PQ := ldx (fL C)

/-- `y′ = yDerNumP / det M_{F_y}`: `−F_x·adj(M_{F_y})e₀`. -/
def yDerNumP (C : Curve) : List PQ := (cmul (mcPowP C) C.n (fxP C) (invNumP C (fyP C))).map Neg.neg

/-- The first `n` coordinates. -/
def truncP (n : ℕ) (u : List PQ) : List PQ := (List.range n).map (lget u)

/-- `det M_{F_y} · u′` in coordinates. -/
def uDerNumP (C : Curve) (u : List PQ) : List PQ :=
  (List.range C.n).map fun k =>
    invDenP C (fyP C) * lget (ldx u) k + lget (cmul (mcPowP C) C.n (ldy u) (yDerNumP C)) k

/-- **`a′/a` for `a = u/δ`** on `powB`: `(δ·(Dy·u′)·adj(M_u)e₀ − δ′·Dy·Du) / (Dy·Du·δ)`. -/
def ldP (C : Curve) (u : List PQ) (δ : PQ) : BElt :=
  ⟨(List.range C.n).map fun k =>
      δ * lget (cmul (mcPowP C) C.n (uDerNumP C (truncP C.n u)) (invNumP C (truncP C.n u))) k -
        (if k = 0 then CPolynomial.derivative δ * invDenP C (fyP C) * invDenP C (truncP C.n u) else 0),
    invDenP C (fyP C) * invDenP C (truncP C.n u) * δ⟩

/-- **P7-D6′ `remP` (signed off §2.28.27). The remainder `g − c·a′/a`** on `powB`, `a = u/δ` with `u = pc.u` and
`δ = piPow ps pc.aexp`, computed from `inp`, the support and the witness `pc` (rule 9c). -/
def remP {W : Type} (inp : AlgInput) (s : Risch.GC.K.WSuppK ℚ W) (pc : PCert) (c : ℚ) : BElt :=
  bsub inp.C.n (gP inp) (ldP inp.C pc.u (piPow (s.fins.map (·.π)) pc.aexp)) c

/-! ## In the function field -/

section FF

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma vecL_monoUK (j : ℕ) (hj : j < C.n) :
    Risch.GC.K.vecL (powBK C.n) C (M2.monoUK C.n j 0) = yF C ^ j := by
  rw [Risch.GC.K.vecL_powB]
  rw [Finset.sum_eq_single j (fun k hk hkj => ?_) (fun h => absurd (Finset.mem_range.2 hj) h)]
  · simp [M2.monoUK, lget, List.getD_eq_getElem?_getD, List.getElem?_range hj, CPolynomial.toPoly_one]
  · have hk' := Finset.mem_range.1 hk
    simp [M2.monoUK, lget, List.getD_eq_getElem?_getD, List.getElem?_range hk', hkj, CPolynomial.toPoly_zero]

/-- `b · Σⱼ vⱼ yʲ = Σᵢ (M_b v)ᵢ yⁱ`. -/
lemma vecL_mul_coords (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (b : List PQ)
    (v : Fin C.n → Polynomial ℚ) :
    Risch.GC.K.vecL (powBK C.n) C b * ∑ j : Fin C.n, ιA (v j) * yF C ^ (j : ℕ) =
      ∑ i : Fin C.n, ιA (∑ j : Fin C.n, CPolynomial.toPoly (mulMatP C b i j) * v j) * yF C ^ (i : ℕ) := by
  have hcol : ∀ j : Fin C.n, Risch.GC.K.vecL (powBK C.n) C b * yF C ^ (j : ℕ) =
      ∑ i : Fin C.n, ιA (CPolynomial.toPoly (mulMatP C b i j)) * yF C ^ (i : ℕ) := fun j => by
    rw [← vecL_monoUK j j.2, ← Risch.GC.K.vecL_cmul hmax, Risch.GC.K.vecL_powB,
      ← Fin.sum_univ_eq_sum_range (fun i => ιA (CPolynomial.toPoly (lget (cmul (mcPowP C) C.n b
        (M2.monoUK C.n j 0)) i)) * yF C ^ i)]
    rfl
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (Risch.GC.K.vecL (powBK C.n) C b), hcol, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]; ring

/-- **`b · (adj(M_b)·e₀) = det M_b`.** -/
lemma vecL_mul_invNum (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (hn : 0 < C.n) (b : List PQ) :
    Risch.GC.K.vecL (powBK C.n) C b * Risch.GC.K.vecL (powBK C.n) C (invNumP C b) =
      ιA (CPolynomial.toPoly (invDenP C b)) := by
  have hw : Risch.GC.K.vecL (powBK C.n) C (invNumP C b) = ∑ j : Fin C.n,
      ιA (CPolynomial.toPoly ((mulMatP C b).adjugate j ⟨0, hn⟩)) * yF C ^ (j : ℕ) := by
    rw [Risch.GC.K.vecL_powB, ← Fin.sum_univ_eq_sum_range (fun i => ιA (CPolynomial.toPoly
      (lget (invNumP C b) i)) * yF C ^ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [invNumP, lget, List.getD_eq_getElem?_getD, List.getElem?_range j.2, j.2, hn]
  rw [hw, vecL_mul_coords hmax]
  have hadj := congrFun (congrFun (Matrix.mul_adjugate (mulMatP C b)) ⟨0, hn⟩)
  have hrow : ∀ i : Fin C.n, ∑ j : Fin C.n, CPolynomial.toPoly (mulMatP C b i j) *
      CPolynomial.toPoly ((mulMatP C b).adjugate j ⟨0, hn⟩) =
      CPolynomial.toPoly (if i = ⟨0, hn⟩ then invDenP C b else 0) := fun i => by
    have h := congrArg CPolynomial.ringEquiv (congrFun (congrFun (Matrix.mul_adjugate (mulMatP C b)) i) ⟨0, hn⟩)
    rw [Matrix.mul_apply, map_sum] at h
    simp only [map_mul, CPolynomial.ringEquiv_apply] at h
    rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [invDenP]
  simp_rw [hrow]
  rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi => by rw [if_neg hi, CPolynomial.toPoly_zero, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Fin.val_mk, pow_zero, mul_one]

/-- **`det M_b ≠ 0` for `b ≠ 0`.** -/
lemma invDen_ne (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (b : List PQ)
    (hb : Risch.GC.K.vecL (powBK C.n) C b ≠ 0) : invDenP C b ≠ 0 := by
  classical
  intro h0
  set M' : Matrix (Fin C.n) (Fin C.n) (Polynomial ℚ) := (CPolynomial.ringEquiv : PQ ≃+* Polynomial ℚ).toRingHom.mapMatrix
    (mulMatP C b) with hM'
  have hdet : M'.det = 0 := by
    rw [hM', ← RingHom.map_det]; unfold invDenP at h0; rw [h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hsum := vecL_mul_coords hmax b v
  have hz : ∀ i : Fin C.n, ∑ j : Fin C.n, CPolynomial.toPoly (mulMatP C b i j) * v j = 0 := fun i => by
    have := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, hM'] using this
  simp_rw [hz, map_zero, zero_mul, Finset.sum_const_zero] at hsum
  have hv' : ∑ j : Fin C.n, ιA (v j) * yF C ^ (j : ℕ) = 0 := (mul_eq_zero.1 hsum).resolve_left hb
  apply hv0
  funext j
  have := coords_uniqueP hmax (fun k => if h : k < C.n then v ⟨k, h⟩ else 0) (fun _ => 0) (by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ιA (if h : k < C.n then v ⟨k, h⟩ else 0) * yF C ^ k)]
    simp only [Fin.is_lt, dif_pos, Fin.eta, map_zero, zero_mul, Finset.sum_const_zero]
    exact hv') j j.2
  simpa [j.2] using this

/-- The value `(Σₖ cₖ yᵏ)/d` in `FF C`. -/
noncomputable def valF (e : BElt) : FF C :=
  Risch.GC.K.vecL (powBK C.n) C e.c / ιA (CPolynomial.toPoly e.d)

lemma vecL_range (f : ℕ → PQ) :
    Risch.GC.K.vecL (powBK C.n) C ((List.range C.n).map f) =
      ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (f k)) * yF C ^ k := by
  rw [Risch.GC.K.vecL_powB]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_range (Finset.mem_range.1 hk)]

lemma vecL_trunc (u : List PQ) : Risch.GC.K.vecL (powBK C.n) C (truncP C.n u) = Risch.GC.K.vecL (powBK C.n) C u := by
  rw [truncP, vecL_range, Risch.GC.K.vecL_powB]

lemma vecL_neg (u : List PQ) : Risch.GC.K.vecL (powBK C.n) C (u.map Neg.neg) = -Risch.GC.K.vecL (powBK C.n) C u := by
  rw [Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := List.getD_map u 0 (n := k) Neg.neg
  rw [neg_zero] at h
  rw [show lget (u.map Neg.neg) k = -lget u k from h, CPolynomial.toPoly_neg, map_neg, neg_mul]

lemma yval_eq_vecL (hn : 1 ≤ C.n) (u : List PQ) (hu : ∀ i, C.n ≤ i → lget u i = 0) :
    yval C u = Risch.GC.K.vecL (powBK C.n) C u := by
  rw [Risch.GC.K.vecL_powB, yval, Polynomial.eval₂_eq_sum_range' _ (n := C.n)]
  · exact Finset.sum_congr rfl fun k _ => by rw [coeff_toPolyY]
  · by_cases h0 : toPolyY u = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    rw [Polynomial.natDegree_lt_iff_degree_lt h0]
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    rw [coeff_toPolyY, hu m (by exact_mod_cast hm), CPolynomial.toPoly_zero]

lemma lget_ldx_ge (u : List PQ) (i : ℕ) (hu : u.length ≤ i) : lget (ldx u) i = 0 := by
  rw [lget_ldx, Risch.GC.K.lget_eq_zero hu]; exact CPolynomial.derivative_zero

lemma lget_ldy_ge (u : List PQ) (i : ℕ) (hu : u.length ≤ i + 1) : lget (ldy u) i = 0 := by
  rw [lget_ldy, Risch.GC.K.lget_eq_zero hu, mul_zero]

lemma length_truncP (n : ℕ) (u : List PQ) : (truncP n u).length = n := by simp [truncP]

lemma length_fL (hv : C.low.length = C.n) : (fL C).length = C.n + 1 := by simp [fL, hv]

lemma lget_fL_n (hv : C.low.length = C.n) : lget (fL C) C.n = 1 := by
  simp [fL, lget, List.getD_eq_getElem?_getD, List.getElem?_append_right, hv]

/-- **The value of `ldP`: `a′/a` for `a = u/δ`.** -/
theorem valF_ldP (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C)) (hv : C.low.length = C.n) (hn : 2 ≤ C.n)
    (u : List PQ) (δ : PQ) (hU : Risch.GC.K.vecL (powBK C.n) C u ≠ 0) (hδ : δ ≠ 0) :
    valF (ldP C u δ) = (Risch.GC.K.vecL (powBK C.n) C u / ιA (CPolynomial.toPoly δ))′ /
      (Risch.GC.K.vecL (powBK C.n) C u / ιA (CPolynomial.toPoly δ)) := by
  have hn1 : 1 ≤ C.n := by omega
  have hn0 : 0 < C.n := by omega
  have hUt := vecL_trunc (C := C) u
  have hUt0 : Risch.GC.K.vecL (powBK C.n) C (truncP C.n u) ≠ 0 := hUt ▸ hU
  -- the `yval`s are the `vecL`s
  have hyT : yval C (truncP C.n u) = Risch.GC.K.vecL (powBK C.n) C (truncP C.n u) :=
    yval_eq_vecL hn1 _ fun i hi => Risch.GC.K.lget_eq_zero (by rw [length_truncP]; exact hi)
  have hyX : yval C (ldx (truncP C.n u)) = Risch.GC.K.vecL (powBK C.n) C (ldx (truncP C.n u)) :=
    yval_eq_vecL hn1 _ fun i hi => lget_ldx_ge _ _ (by rw [length_truncP]; exact hi)
  have hyY : yval C (ldy (truncP C.n u)) = Risch.GC.K.vecL (powBK C.n) C (ldy (truncP C.n u)) :=
    yval_eq_vecL hn1 _ fun i hi => lget_ldy_ge _ _ (by rw [length_truncP]; omega)
  have hFy : yval C (fyP C) = Risch.GC.K.vecL (powBK C.n) C (fyP C) :=
    yval_eq_vecL hn1 _ fun i hi => lget_ldy_ge _ _ (by rw [length_fL hv]; omega)
  have hFx : yval C (fxP C) = Risch.GC.K.vecL (powBK C.n) C (fxP C) := by
    refine yval_eq_vecL hn1 _ fun i hi => ?_
    rcases eq_or_lt_of_le hi with h | h
    · rw [fxP, lget_ldx, ← h, lget_fL_n hv]
      exact CPolynomial.toPoly_injective (by rw [CPolynomial.derivative_toPoly, CPolynomial.toPoly_one,
        Polynomial.derivative_one, CPolynomial.toPoly_zero])
    · exact lget_ldx_ge _ _ (by rw [length_fL hv]; omega)
  have hFy0 : Risch.GC.K.vecL (powBK C.n) C (fyP C) ≠ 0 := hFy ▸ yval_fy_ne hv hn
  have hDu0 := ιA_ne (C := C) (invDen_ne hmax _ hUt0)
  have hDy0 := ιA_ne (C := C) (invDen_ne hmax _ hFy0)
  have hδ0 := ιA_ne (C := C) hδ
  have hWu := vecL_mul_invNum hmax hn0 (truncP C.n u)
  have hWy := vecL_mul_invNum hmax hn0 (fyP C)
  -- `Dy·y′ = yDerNum`
  have hy' : ιA (CPolynomial.toPoly (invDenP C (fyP C))) * (yF C)′ =
      Risch.GC.K.vecL (powBK C.n) C (yDerNumP C) := by
    have h := yprime (C := C) hv
    rw [show ldy (fL C) = fyP C from rfl, show ldx (fL C) = fxP C from rfl, hFy, hFx] at h
    rw [yDerNumP, vecL_neg, Risch.GC.K.vecL_cmul hmax]
    apply mul_left_cancel₀ hFy0
    rw [← hWy]
    linear_combination (Risch.GC.K.vecL (powBK C.n) C (fyP C) * Risch.GC.K.vecL (powBK C.n) C (invNumP C (fyP C))) * h
  -- `Dy·U′ = uDerNum`
  have hU' : ιA (CPolynomial.toPoly (invDenP C (fyP C))) * (Risch.GC.K.vecL (powBK C.n) C (truncP C.n u))′ =
      Risch.GC.K.vecL (powBK C.n) C (uDerNumP C (truncP C.n u)) := by
    rw [← hyT, deriv_yval, hyX, hyY, uDerNumP, vecL_range]
    simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    have hA : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (invDenP C (fyP C))) *
        ιA (CPolynomial.toPoly (lget (ldx (truncP C.n u)) k)) * yF C ^ k =
        ιA (CPolynomial.toPoly (invDenP C (fyP C))) * Risch.GC.K.vecL (powBK C.n) C (ldx (truncP C.n u)) := by
      rw [Risch.GC.K.vecL_powB, Finset.mul_sum]; simp_rw [mul_assoc]
    have h2 : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget (cmul (mcPowP C) C.n (ldy (truncP C.n u))
        (yDerNumP C)) k)) * yF C ^ k =
        Risch.GC.K.vecL (powBK C.n) C (ldy (truncP C.n u)) * Risch.GC.K.vecL (powBK C.n) C (yDerNumP C) := by
      rw [← Risch.GC.K.vecL_cmul hmax, Risch.GC.K.vecL_powB]
    rw [hA, h2, ← hy']
    ring
  -- the numerator
  have hnum : Risch.GC.K.vecL (powBK C.n) C (ldP C u δ).c =
      ιA (CPolynomial.toPoly δ) * (Risch.GC.K.vecL (powBK C.n) C (uDerNumP C (truncP C.n u)) *
        Risch.GC.K.vecL (powBK C.n) C (invNumP C (truncP C.n u))) -
      ιA (CPolynomial.toPoly (CPolynomial.derivative δ)) * ιA (CPolynomial.toPoly (invDenP C (fyP C))) *
        ιA (CPolynomial.toPoly (invDenP C (truncP C.n u))) := by
    rw [ldP, vecL_range]
    simp only [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Risch.GC.K.vecL_cmul hmax, Risch.GC.K.vecL_powB]
    · rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [if_neg hk, CPolynomial.toPoly_zero, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_range.2 hn0) h), if_pos rfl, pow_zero, mul_one]
      simp only [CPolynomial.toPoly_mul, map_mul]
  -- the derivative of `δ`
  have hδ' : (ιA (CPolynomial.toPoly δ))′ = ιA (CPolynomial.toPoly (CPolynomial.derivative δ)) := by
    rw [deriv_ιA, CPolynomial.derivative_toPoly]
  rw [valF, hnum, ← hUt]
  simp only [ldP, CPolynomial.toPoly_mul, map_mul]
  rw [Derivation.leibniz_div, hδ', smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [← hU'] 
  field_simp
  linear_combination (ιA (CPolynomial.toPoly δ) * (Risch.GC.K.vecL (powBK C.n) C (truncP C.n u))′) * hWu

end FF

/-! ## In a realization -/

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

lemma valF_eq_val {C : Curve} [Fact (Irreducible C.toPolyK)] (e : BElt) :
    valF (C := C) e = e.val C (powB C.n) := by
  rw [valF, BElt.val, Risch.GC.K.vecL_powB, div_eq_mul_inv]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [P3.bE_powB (Finset.mem_range.1 hk)]

/-- `bReduce` keeps the denominator nonzero and the value (on P, through `toGP`). -/
theorem eVal_bReduce_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (e : BElt) (hd : e.d ≠ 0) :
    (bReduce e).d ≠ 0 ∧ (toGP R hC).eVal (powB inp.C.n) (bReduce e) = (toGP R hC).eVal (powB inp.C.n) e := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  unfold bReduce
  dsimp only
  split_ifs with hc
  swap
  · exact ⟨hd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨-, hgm⟩, hdg⟩, hcg⟩ := hc
  have hdd := M2.eq_mul_divByMonic hgm hdg
  have hg0 : e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d ≠ 0 := fun h0 => hd (by rw [hdd, h0, zero_mul])
  have hd' : e.d.divByMonic (e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d) ≠ 0 :=
    fun h0 => hd (by rw [hdd, h0, mul_zero])
  refine ⟨hd', ?_⟩
  have hvg := GReal.vx_ne (toGP R hC) hg0
  rw [GReal.eVal, GReal.eVal]
  conv_rhs => rw [hdd]
  rw [GReal.vx_mul, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hck : lget e.c k = e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d *
      lget (e.c.map (·.divByMonic (e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d))) k := by
    by_cases hk : k < e.c.length
    · rw [lget, lget, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_map]
      exact M2.eq_mul_divByMonic hgm (hcg _ (List.getElem_mem _))
    · rw [lget, lget, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hk),
        mul_zero]
  rw [hck, GReal.vx_mul]
  field_simp

/-- `remIn`'s integrand is the element's value (on P, through `toGP`). -/
lemma gVal_remIn_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (e : BElt) :
    (R.toRem e).gVal = (toGP R hC).eVal (powB inp.C.n) e := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  rw [GReal.eVal, AlgReal.gVal]
  simp only [M1.remIn, List.length_map, List.length_range]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Risch.GC.K.getD_map_range (fun k => lget e.c k) 0 (show k < inp.C.n from Finset.mem_range.1 hk)]
  erw [(toGP R hC).bL_powB k (Finset.mem_range.1 hk)]
  rfl

/-- `gin inp` has the same curve. -/
local instance factGinRemP {inp : AlgInput} [h : Fact (Irreducible inp.C.toPolyK)] :
    Fact (Irreducible (gin inp).C.toPolyK) := h

lemma pq_mul_ne {a b : PQ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h0 => by
  have h := congrArg CPolynomial.toPoly h0
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · exact ha (CPolynomial.toPoly_injective (by rw [h1, CPolynomial.toPoly_zero]))
  · exact hb (CPolynomial.toPoly_injective (by rw [h1, CPolynomial.toPoly_zero]))

lemma eVal_bsub_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (g e : BElt) (a : ℚ) (hg : g.d ≠ 0)
    (he : e.d ≠ 0) : (toGP R hC).eVal (powB inp.C.n) (bsub inp.C.n g e a) =
      (toGP R hC).eVal (powB inp.C.n) g - algebraMap ℚ L a * (toGP R hC).eVal (powB inp.C.n) e :=
  GReal.eVal_bsub (toGP R hC) (powB inp.C.n) g e a hg he

/-- `ldP`'s value in a realization: `a′/a`. -/
lemma eVal_ldP_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (u : List PQ) (δ : PQ)
    (hU : Risch.GC.K.vecL (powBK inp.C.n) inp.C u ≠ 0) (hδ : δ ≠ 0) :
    (toGP R hC).eVal (powB inp.C.n) (ldP inp.C u δ) =
      ((toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C u /
          algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly δ)))′ /
        (toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C u /
          algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly δ)) := by
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hn : 2 ≤ inp.C.n := by have := hC.1.1; omega
  have hv' : (gin inp).C.low.length = (gin inp).C.n := hv
  have hn' : 2 ≤ (gin inp).C.n := hn
  rw [← GReal.toFF_val]
  show (toGP R hC).toFF (BElt.val (gin inp).C (powB (gin inp).C.n) (ldP (gin inp).C u δ)) = _
  rw [← valF_eq_val, valF_ldP (P6.basisFacts_powP (gin inp).C hv' hn') hv' hn' _ _ hU hδ, map_div₀,
    GReal.toFF_deriv]

/-- **The remainder's integrand** (P7-D6′'s soundness): `remP`'s reduced input has integrand `g − c·a′/a` in every
realization, with `a` the image of `u/δ`. -/
theorem gVal_remP (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) {W : Type}
    (s : Risch.GC.K.WSuppK ℚ W) (pc : PCert) (c : ℚ)
    (hU : Risch.GC.K.vecL (powBK inp.C.n) inp.C pc.u ≠ 0) (hδ : piPow (s.fins.map (·.π)) pc.aexp ≠ 0) :
    (bReduce (remP inp s pc c)).d ≠ 0 ∧
    (R.toRem (bReduce (remP inp s pc c))).gVal = R.gVal - algebraMap ℚ L c *
      ((toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C pc.u /
          algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))))′ /
        (toGP R hC).toFF (Risch.GC.K.vecL (powBK (gin inp).C.n) (gin inp).C pc.u /
          algebraMap (Polynomial ℚ) (FF (gin inp).C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))) := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hn : 2 ≤ inp.C.n := by have := hC.1.1; omega
  have hmax := P6.basisFacts_powP inp.C hv hn
  have hU' : Risch.GC.K.vecL (powBK inp.C.n) inp.C (truncP inp.C.n pc.u) ≠ 0 := by rw [vecL_trunc]; exact hU
  have hFy : Risch.GC.K.vecL (powBK inp.C.n) inp.C (fyP inp.C) ≠ 0 := by
    rw [← yval_eq_vecL (C := inp.C) (by omega) (fyP inp.C)
      (fun i hi => lget_ldy_ge _ _ (by rw [length_fL hv]; omega))]
    exact yval_fy_ne hv hn
  have hldd : (ldP inp.C pc.u (piPow (s.fins.map (·.π)) pc.aexp)).d ≠ 0 :=
    pq_mul_ne (pq_mul_ne (invDen_ne hmax _ hFy) (invDen_ne hmax _ hU')) hδ
  have hrd : (remP inp s pc c).d ≠ 0 := pq_mul_ne hd hldd
  obtain ⟨hbd, hbv⟩ := eVal_bReduce_P R hC (remP inp s pc c) hrd
  refine ⟨hbd, ?_⟩
  rw [gVal_remIn_P R hC, hbv, remP, eVal_bsub_P R hC _ _ _ hd hldd, eVal_gP R hC, eVal_ldP_P R hC _ _ hU hδ, mul_div_assoc]

end Real

end Risch.AlgC.M4.P7
