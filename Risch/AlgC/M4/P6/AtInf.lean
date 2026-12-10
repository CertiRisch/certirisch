import Risch.AlgC.M4.P6.Fibre
import Risch.AlgC.M4.InfDeg
import Risch.AlgC.M4.P6.Model

/-!
# ADR 0062 P6 (§2.27, A): the curve at infinity of a class P curve is smooth

`F* = Fst n F` is `F` dehomogenized at `x = 1` (`s = 1/x`, `u = y/x`), the same projective curve in another chart.
For `F` smooth (`SmoothProjP`) with `F_n(1, ·)` separable, `F*` is `SmoothProjP` too:
- at `s ≠ 0`, through `Chart`'s `Fst_eval`, `Fst_eval_y`, `Fst_eval_s` (a singular point of `F*` gives one of `F`);
- at `s = 0`, `F*(0, ·) = F_n(1, ·)` is separable;
- at `F*`'s own infinity, its top form is `F(0, ·)` and the next is `F_x(0, ·)` (`topF_Fst`, `subTopF_Fst`), so the
  clause is `F`'s affine smoothness at `(0, β)`.

With `C.atInf = Fst n F` on class P (`infExp = 1`), the finite-fibre results of `Fibre.lean` apply at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M4

section Forms

variable {L : Type} [Field L] (n : ℕ) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)

include hsh in
/-- `F*`'s top form is `F(0, ·)`. -/
theorem topF_Fst : topF n (Fst n F) = F.map (evalRingHom 0) := by
  ext i
  rw [topF, finsetSum_coeff, coeff_map, coe_evalRingHom, ← coeff_zero_eq_eval_zero]
  by_cases hi : i < n + 1
  · rw [Finset.sum_eq_single i (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 hi) h), coeff_monomial, if_pos rfl, Fst, finsetSum_coeff,
      Finset.sum_eq_single i (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 hi) h), coeff_monomial, if_pos rfl, coeff_reflect, revAt_le le_rfl,
      Nat.sub_self]
  · rw [Finset.sum_eq_zero fun b hb => by
      rw [coeff_monomial, if_neg]; rintro rfl; exact hi (Finset.mem_range.1 hb),
      Risch.AlgC.M4.coeff_eq_zero_gt n F hsh i (by omega), coeff_zero]

include hsh in
/-- `F*`'s next form is `F_x(0, ·)`. -/
theorem subTopF_Fst : subTopF n (Fst n F) = (dXL F).map (evalRingHom 0) := by
  ext i
  rw [subTopF, finsetSum_coeff, coeff_map, coe_evalRingHom, ← coeff_zero_eq_eval_zero, coeff_dXL',
    coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single i (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 hi) h), coeff_monomial, if_pos rfl, Fst, finsetSum_coeff,
      Finset.sum_eq_single i (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), coeff_monomial, if_pos rfl, coeff_reflect,
      revAt_le (by omega), show n - i - (n - 1 - i) = 1 by omega]
  · rw [Finset.sum_eq_zero fun b hb => by
      rw [coeff_monomial, if_neg]; rintro rfl; exact hi (Finset.mem_range.1 hb)]
    by_cases hin : i = n
    · subst hin
      have := Risch.AlgC.M4.natDegree_coeff_le i F hsh i
      rw [Nat.sub_self] at this
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rw [Risch.AlgC.M4.coeff_eq_zero_gt n F hsh i (by omega), coeff_zero]

end Forms

section Smooth

variable {L : Type} [Field L] (n : ℕ) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)

include hsh in
/-- **`F*` is smooth** when `F` is and `F_n(1, ·)` is separable. -/
theorem smoothProjP_Fst (hsm : SmoothProjP n F) (hsep : (topF n F).Separable) : SmoothProjP n (Fst n F) := by
  refine ⟨fun ξ η h0 => ?_, fun β hβ => ?_⟩
  · by_cases hξ : ξ = 0
    · subst hξ
      right
      have hz := Risch.AlgC.M4.Fst_zero n F
      have hroot : (topF n F).eval η = 0 := by rw [← hz]; exact h0
      have := Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id L) hsep (x := η) hroot
      rw [evalAt, ← Polynomial.derivative_map, hz]
      exact this
    · have hX0ne : ξ⁻¹ ≠ 0 := inv_ne_zero hξ
      have hη : η * ξ⁻¹ * ξ = η := by rw [mul_assoc, inv_mul_cancel₀ hξ, mul_one]
      have hE := Risch.AlgC.M4.Fst_eval n F hsh ξ⁻¹ (η * ξ⁻¹) hX0ne
      have hEy := Risch.AlgC.M4.Fst_eval_y n F hsh ξ⁻¹ (η * ξ⁻¹) hX0ne
      have hEs := Risch.AlgC.M4.Fst_eval_s n F hsh ξ⁻¹ (η * ξ⁻¹) hX0ne
      rw [inv_inv, hη] at hE hEy hEs
      have hF0 : evalAt F ξ⁻¹ (η * ξ⁻¹) = 0 := by rw [← hE, h0, zero_mul]
      by_cases hy : evalAt (derivative F) ξ⁻¹ (η * ξ⁻¹) = 0
      · left
        have hx := (hsm.1 _ _ hF0).resolve_right (fun h => h hy)
        simp only [hF0, hy, mul_zero, zero_sub, sub_zero] at hEs
        intro hd
        rw [hd, zero_mul] at hEs
        apply hx
        have : ξ⁻¹ * -(ξ⁻¹ * evalAt (dXL F) ξ⁻¹ (η * ξ⁻¹)) = 0 := hEs.symm
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd h1 hX0ne
        · rw [neg_eq_zero] at h1
          exact (mul_eq_zero.1 h1).resolve_left hX0ne
      · right
        intro hd
        rw [hd, zero_mul] at hEy
        exact hy hEy.symm
  · rw [topF_Fst n F hsh] at hβ
    rw [topF_Fst n F hsh, subTopF_Fst n F hsh]
    have hP : evalAt F 0 β = 0 := hβ
    rcases hsm.1 0 β hP with hx | hy
    · right; exact hx
    · left
      rw [Polynomial.derivative_map]
      exact hy

end Smooth

section Curve

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **On class P the curve at infinity is `F*`** (`infExp = 1`). -/
theorem atInf_toPoly (C : Curve K) (hC : ClassPShape C) (hE : C.infExp = 1) :
    C.atInf.toPoly = Fst C.n C.toPoly := by
  ext i j
  rw [Risch.GC.K.coeff_toPoly_curve C.atInf (Risch.AlgC.M4.atInf_low_length C), Fst, finsetSum_coeff]
  rcases lt_trichotomy i C.n with hi | rfl | hi
  · rw [if_neg (show i ≠ C.atInf.n from Nat.ne_of_lt hi), Finset.sum_eq_single i
      (fun b _ hb => by rw [coeff_monomial, if_neg hb]) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
      coeff_monomial, if_pos rfl, coeff_reflect, Risch.GC.K.coeff_toPoly_curve C hC.2.1, if_neg (Nat.ne_of_lt hi),
      lget, Risch.GC.K.atInf_low C i hi, hE, mul_one, Risch.GC.K.toPoly_recip, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, lget]
    by_cases hj : j ≤ C.n - i
    · rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (Ne.symm hb)]) (fun h => absurd
        (Finset.mem_range.2 (by omega)) h), if_pos rfl, revAt_le hj]
    · rw [Finset.sum_eq_zero fun b hb => by rw [if_neg]; intro h; subst h; exact hj (by
          have := Finset.mem_range.1 hb; omega), revAt_eq_self_of_lt (by omega)]
      have hd := Risch.AlgC.M4.natDegree_low_le C hC i hi
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rw [if_pos (show C.n = C.atInf.n from rfl), Finset.sum_eq_single C.n (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), coeff_monomial, if_pos rfl, Nat.sub_self,
      Risch.GC.K.coeff_toPoly_curve C hC.2.1, if_pos rfl]
    simp [coeff_reflect, coeff_one]
  · rw [if_neg (show i ≠ C.atInf.n from Nat.ne_of_gt hi), lget, List.getD_eq_default _ _ (by
      rw [Risch.AlgC.M4.atInf_low_length]; exact hi.le), CompPoly.CPolynomial.toPoly_zero, coeff_zero,
      Finset.sum_eq_zero (fun b hb => ?_), coeff_zero]
    rw [coeff_monomial, if_neg]
    rintro rfl
    exact absurd (Finset.mem_range.1 hb) (by omega)

/-- **The curve at infinity of a class P curve is smooth** (over `K̄`). -/
theorem smoothProjP_atInf (C : Curve K) (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) :
    SmoothProjP C.atInf.n (C.atInf.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  rw [atInf_toPoly C hC (Risch.AlgC.M4.infExp_eq_one C hC hsq), Risch.AlgC.M4.Fst_map]
  refine smoothProjP_Fst C.n _ ?_ hsm ?_
  · intro i j hij
    rw [coeff_map, coe_mapRingHom, coeff_map] at hij
    exact hC.2.2 i j fun h => hij (by rw [h, map_zero])
  · rw [topF_mapP]; exact hsq.map

end Curve

section FibreInf

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

/-- **A checked fibre at infinity on P** (over `t = 0` of the curve at infinity). -/
theorem exists_fibreInf_P (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hZ : ∀ q : Poly K, q.leadingCoeff = 1 → Irreducible (CompPoly.CPolynomial.toPoly q) → ∃ c, S.check q c = true)
    (cX : W) (hX : S.check (Risch.GC.pXK : Poly K) cX = true) (hXm : (Risch.GC.pXK : Poly K).leadingCoeff = 1) :
    ∃ fw : Risch.GC.K.FibreWK K W, fw.π = Risch.GC.pXK ∧ Risch.GC.K.checkFibreK S C.atInf (powBK C.atInf.n) fw = true :=
  exists_fibre_P C.atInf (smoothProjP_atInf C hC hsq hsm) (Risch.AlgC.M4.atInf_low_length C)
    (by show 2 ≤ C.n; have := hC.1; omega) hZ _ cX hX hXm

end FibreInf

section Supp

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

/-- **P6-S1 (`suppFacts_P`).** For any duplicate-free list of monic irreducible fibre polynomials, a witnessed
support with exactly those fibres has `SuppFacts` on P's bases (`powBK`, `mcPowP`; at infinity the same on
`C.atInf`): the span by `normal_main`, no Round-2 certificate (decision 1). -/
theorem suppFacts_P (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hZ : ∀ q : Poly K, q.leadingCoeff = 1 → Irreducible (CompPoly.CPolynomial.toPoly q) → ∃ c, S.check q c = true)
    (πs : List (Poly K)) (hnd : πs.Nodup)
    (hπs : ∀ π ∈ πs, π.leadingCoeff = 1 ∧ Irreducible (CompPoly.CPolynomial.toPoly π))
    (hXm : (Risch.GC.pXK : Poly K).leadingCoeff = 1)
    (hXirr : Irreducible (CompPoly.CPolynomial.toPoly (Risch.GC.pXK : Poly K))) :
    ∃ s : Risch.GC.K.WSuppK K W, s.fins.map (·.π) = πs ∧
      Risch.GC.K.SuppFacts S C (powBK C.n) (mcPowP C) (powBK C.atInf.n) (mcPowP C.atInf) s := by
  classical
  have hv := hC.2.1
  have hn : 2 ≤ C.n := by have := hC.1; omega
  have hfib : ∀ π ∈ πs, ∃ fw : Risch.GC.K.FibreWK K W, fw.π = π ∧
      Risch.GC.K.checkFibreK S C (powBK C.n) fw = true := by
    intro π hπ
    obtain ⟨cπ, hcπ⟩ := hZ π (hπs π hπ).1 (hπs π hπ).2
    exact exists_fibre_P C hsm hv hn hZ π cπ hcπ (hπs π hπ).1
  let fsel : Poly K → Risch.GC.K.FibreWK K W := fun π => if h : π ∈ πs then (hfib π h).choose else default
  have hfsel : ∀ π ∈ πs, (fsel π).π = π ∧ Risch.GC.K.checkFibreK S C (powBK C.n) (fsel π) = true := by
    intro π hπ
    simp only [fsel, dif_pos hπ]
    exact (hfib π hπ).choose_spec
  obtain ⟨cX, hcX⟩ := hZ _ hXm hXirr
  obtain ⟨fi, hfiπ, hfi⟩ := exists_fibreInf_P C hC hsq hsm hZ cX hcX hXm
  have hmap : (πs.map fsel).map (·.π) = πs := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id πs]
    exact List.map_congr_left fun π hπ => (hfsel π hπ).1
  refine ⟨⟨πs.map fsel, fi⟩, hmap, ⟨basisFacts_powP C hv hn, span_powP C hv hn hsm,
    basisFacts_powP C.atInf (Risch.AlgC.M4.atInf_low_length C) hn, ?_, hfi, hfiπ, ?_⟩⟩
  · intro fw hfw
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hfw
    exact (hfsel π hπ).2
  · intro i j hi hj hij
    have hi' : i < πs.length := by simpa using hi
    have hj' : j < πs.length := by simpa using hj
    have e : ∀ k (hk : k < πs.length), ((πs.map fsel)[k]?.map (·.π)).getD 0 = πs[k] := fun k hk => by
      rw [List.getElem?_map, List.getElem?_eq_getElem hk]
      simp [(hfsel _ (List.getElem_mem hk)).1]
    rw [e i hi', e j hj']
    exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).1 h)

end Supp

end Risch.AlgC.M4.P6
