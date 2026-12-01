import Risch.AlgC.M2.RB.PrinKReadFin
import Risch.G5.K.RedInfVal
import Risch.G5.K.GoodPrime
import Risch.AlgC.M2.LocalBC

/-!
# ADR 0058 part B, B3: values at infinity on a base-changed curve (M2-S11K completeness)

On `C = C₀.baseChange K` (`superM1 C₀`): the curve's data over `K` (`bcCurve_facts`: `f`, `n ≥ 2`,
`deg f ≥ 2`, `gcd(n, deg f) = 1`, a Bézout pair, `infExp`), and at the infinite place the value of
`Σ uₖ(x) yᵏ` (`log_vInf_vecL`: the largest weight `n·deg uₖ + deg f·k`; G5.K's `vInf_RK`) and of a
polynomial (`log_vInf_poly`: `n·deg b`). Milestone 1 read these through expansions (`ord_phi_vec`,
`ord_phi_poly`); over `K` the valuations give them directly.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma natDegree_mapP (p : PQ) : (mapP (K := K) p).natDegree = p.natDegree := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, ebc_toPoly_mapP, Polynomial.natDegree_map]

lemma mapP_eq_zero_iff (p : PQ) : mapP (K := K) p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply CPolynomial.toPoly_injective
    have := congrArg CPolynomial.toPoly h
    rw [ebc_toPoly_mapP, CPolynomial.toPoly_zero, Polynomial.map_eq_zero_iff (Rat.castHom K).injective] at this
    rw [this, CPolynomial.toPoly_zero]
  · rintro rfl; exact map_zero _

lemma infExp_bc (C₀ : Curve) : (C₀.baseChange K).infExp = C₀.infExp := by
  unfold Curve.infExp
  have hn : (C₀.baseChange K).n = C₀.n := rfl
  rw [hn]
  congr 1
  funext acc i
  have hlow : (C₀.baseChange K).low.getD i 0 = mapP (C₀.low.getD i 0) := by
    show (C₀.low.map (CPolynomial.mapRingHom (Rat.castHom K))).getD i 0 = _
    rw [show (0 : Poly K) = mapP (0 : PQ) from (map_zero _).symm, List.getD_map]
  simp only [hlow, natDegree_mapP]
  have hz : (mapP (K := K) (C₀.low.getD i 0) == 0) = (C₀.low.getD i 0 == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact mapP_eq_zero_iff _
  rw [hz]

/-- The base-changed curve's data over `K`. -/
lemma bcCurve_facts (C₀ : Curve) (hS : M1.superM1 C₀ = true) :
    ∃ f : Poly K, Risch.GC.K.superF (C₀.baseChange K) = some f ∧ 2 ≤ C₀.n ∧ 2 ≤ f.natDegree ∧
      Nat.gcd C₀.n f.natDegree = 1 ∧ f.natDegree ≤ C₀.n * C₀.infExp ∧
      ∃ gw : Risch.GC.K.GoodWK K, gw.s * f + gw.t * CPolynomial.derivative f = 1 := by
  obtain ⟨T, hT, hn2, hd2, hgcd, hdk, -⟩ := M1.infData_facts hS
  obtain ⟨f', hf', hsq⟩ := M1.squarefree_of_superM1 hS
  have hTf : T = f' := Option.some.inj (hT.symm.trans hf')
  subst hTf
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  exact ⟨mapP T, cb_superF_bc K C₀ hT, hn2, by rw [natDegree_mapP]; exact hd2,
    by rw [natDegree_mapP]; exact hgcd, by rw [natDegree_mapP]; exact hdk, gwK, hgwK⟩

section Val
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **The value at infinity of `Σ uₖ(x) yᵏ`** (some `uₖ ≠ 0`): `exp` of the largest weight. -/
theorem vInf_vecL (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : Risch.GC.K.GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (w : Risch.GC.K.InfPlace C) (u : List (Poly K)) (hu : ∃ k < C.n, lget u k ≠ 0) :
    ∃ k₀ < C.n, lget u k₀ ≠ 0 ∧
      (∀ k < C.n, lget u k ≠ 0 → C.n * (lget u k).natDegree + f.natDegree * k ≤
        C.n * (lget u k₀).natDegree + f.natDegree * k₀) ∧
      Risch.G5.K.vInf C w (Risch.GC.K.vecL (powBK C.n) C u) =
        WithZero.exp ((C.n * (lget u k₀).natDegree + f.natDegree * k₀ : ℕ) : ℤ) := by
  classical
  have hn : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  set b : Fin C.n → K[X] := fun k => tp (lget u k) with hb
  have hz : Risch.G5.K.InRK C (Risch.GC.K.vecL (powBK C.n) C u) b := by
    rw [Risch.G5.K.InRK, Risch.GC.K.vecL_powB, ← Fin.sum_univ_eq_sum_range (fun i =>
      ιA (tp (lget u i)) * yF C ^ i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply]
  have hb0 : b ≠ 0 := by
    obtain ⟨k, hk, hk0⟩ := hu
    intro h
    have := congrFun h ⟨k, hk⟩
    simp only [hb, Pi.zero_apply] at this
    exact hk0 (CPolynomial.toPoly_injective (by rw [this, CPolynomial.toPoly_zero]))
  obtain ⟨k₀, hk₀, hmax⟩ := Risch.G5.K.exists_maxWtK (d := f.natDegree) b hb0
  obtain ⟨hne, heq⟩ := Risch.G5.K.vInf_RK C f hf hgcd w b _ hz k₀ hk₀ hmax
  rw [Risch.G5.K.log_vInf_xFK C f hf hgcd gw hgw w] at heq
  have hk₀' : lget u k₀ ≠ 0 := fun h => hk₀ (by simp only [hb, h, CPolynomial.toPoly_zero])
  refine ⟨k₀, k₀.2, hk₀', fun k hk hk0 => ?_, ?_⟩
  · have := hmax ⟨k, hk⟩ (fun h => hk0 (CPolynomial.toPoly_injective (by
      simp only [hb] at h; rw [h, CPolynomial.toPoly_zero])))
    simp only [hb, ← CPolynomial.natDegree_toPoly] at this
    linarith
  · have hlog : WithZero.log (Risch.G5.K.vInf C w (Risch.GC.K.vecL (powBK C.n) C u)) =
        ((C.n * (lget u k₀).natDegree + f.natDegree * k₀ : ℕ) : ℤ) := by
      have hn0 : (C.n : ℤ) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
      apply mul_left_cancel₀ hn0
      rw [heq]
      simp only [hb, ← CPolynomial.natDegree_toPoly]
      push_cast; ring
    rw [← hlog, WithZero.exp_log hne]

/-- **The value at infinity of a polynomial:** `exp(n·deg b)`. -/
theorem vInf_poly (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : Risch.GC.K.GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (w : Risch.GC.K.InfPlace C) (b : K[X]) (hb : b ≠ 0) :
    Risch.G5.K.vInf C w (ιA b) = WithZero.exp ((C.n * b.natDegree : ℕ) : ℤ) := by
  rw [Risch.G5.K.vInf_polyK C w b hb, ← WithZero.exp_log (Risch.G5.K.vInf_xF_ne_zeroK C w),
    Risch.G5.K.log_vInf_xFK C f hf hgcd gw hgw w, ← WithZero.exp_nsmul]
  congr 1; push_cast; ring

end Val

end Risch.AlgC.M2
