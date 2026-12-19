import Risch.GC.C6.Prime
import Risch.GC.C6.C5c.RedIntegral
import Risch.GC.C6c3.Defs

/-!
# ADR 0065 C6c-3b G1: the reduced curve keeps `infExp`

Behind C6c-3's gate (`goodRedCK`, which runs `checkAccept` on the reductions with the same `δ`), the reduced curve
`C₀` has `C₀.infExp = C.infExp`: no extra hypothesis (`hE` in the C6c-3b design, §4) is needed.

**Proof.** `checkAccept` holds twice, over `K` with `E = C.infExp` (`hA`) and over `𝔽_p` with `E₀ = C₀.infExp`; both
contain `deltaRelJ`. Reducing the `K` instance (`deltaRelJ_rc`) gives `deltaRelJ` with `E` on the same reduced data.
`checkMaxAt` on `C₀` gives `n ≥ 2` and `det ≠ 0` for `B₀`, so some `B₀_j` has a nonzero `y¹`-coefficient; `checkMaxAt`
on `C₀.atInf` gives `Bi₀`'s denominators nonzero. At `(j, r = 1)` the two identities
`X·t^{a⁺} = Y·t^{a⁻}` (`a = δ_j − E`) and `X·t^{b⁺} = Y·t^{b⁻}` (`b = δ_j − E₀`), with `X ≠ 0`, give `a = b`.

* `recip_ne_zero_of_le`, `eq_of_deltaRelJ`, `exists_num_ne_of_checkMaxAt` (over any field).
* `infExp_rcC_eq` (any `RedData`, any reduced certificates).
* **`infExp_red_eq`** (`redCK`), `infExp_redAll_eq` (`redAll`), `infExp_red_eq_of_gate` (`redGateC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C6

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

section Field

variable {F : Type} [Field F] [DecidableEq F]

/-- `recip a k ≠ 0` for `a ≠ 0` and `deg a ≤ k`: its `X^{k − deg a}` coefficient is `a`'s leading coefficient. -/
lemma recip_ne_zero_of_le {a : Poly F} (ha : a ≠ 0) {k : ℕ} (hk : a.natDegree ≤ k) : recip a k ≠ 0 := by
  intro h0
  have hta : tp a ≠ 0 := fun h => ha (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  have hc := congrArg (fun p => (tp p).coeff (k - a.natDegree)) h0
  simp only [CPolynomial.toPoly_zero, Polynomial.coeff_zero] at hc
  rw [Risch.GC.K.toPoly_recip, Polynomial.finsetSum_coeff] at hc
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega)),
    show k - (k - a.natDegree) = (tp a).natDegree by rw [← CPolynomial.natDegree_toPoly]; omega] at hc
  exact Polynomial.leadingCoeff_ne_zero.2 hta hc

/-- **Two `deltaRelJ` instances on the same data fix `E`**: at some `r ≥ 1` with `num_r ≠ 0` and `deni ≠ 0`. -/
lemma eq_of_deltaRelJ {E E' n r : ℕ} {num : List (Poly F)} {den : Poly F} {numi : List (Poly F)} {deni : Poly F}
    {δ : ℤ} (h : AC.deltaRelJ E n num den numi deni δ = true) (h' : AC.deltaRelJ E' n num den numi deni δ = true)
    (hr : r < n) (hr1 : 1 ≤ r) (hnum : lget num r ≠ 0) (hdeni : deni ≠ 0) : E = E' := by
  unfold AC.deltaRelJ at h h'
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h h'
  have e1 := congrArg CPolynomial.toPoly (h r hr)
  have e2 := congrArg CPolynomial.toPoly (h' r hr)
  set N := (num.map (·.natDegree)).foldl max den.natDegree with hN
  have hdeg : (lget num r).natDegree ≤ N := by
    rw [lget, List.getD_eq_getElem?_getD]
    cases hx : num[r]? with
    | none => exact absurd (by rw [lget, List.getD_eq_getElem?_getD, hx]; rfl) hnum
    | some x => exact (le_foldl_maxN _ _).2 _ (List.mem_map.2 ⟨x, List.mem_of_getElem? hx, rfl⟩)
  simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, Risch.GC.pXK, CPolynomial.X_toPoly] at e1 e2
  set P := tp (recip (lget num r) N) * tp deni with hP
  set Q := tp (lget numi r) * tp (recip den N) with hQ
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero (fun h0 => recip_ne_zero_of_le hnum hdeg (CPolynomial.toPoly_injective ?_))
      (fun h0 => hdeni (CPolynomial.toPoly_injective ?_))
    · rw [h0, CPolynomial.toPoly_zero]
    · rw [h0, CPolynomial.toPoly_zero]
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    exact mul_ne_zero hP0 (pow_ne_zero _ Polynomial.X_ne_zero) e1
  set a : ℤ := δ - ((E * r : ℕ) : ℤ) with ha
  set b : ℤ := δ - ((E' * r : ℕ) : ℤ) with hb
  have key : P * Q * (Polynomial.X ^ (a.toNat + (-b).toNat) : Polynomial F) =
      P * Q * Polynomial.X ^ ((-a).toNat + b.toNat) := by
    rw [pow_add, pow_add]
    linear_combination (Q * Polynomial.X ^ (-b).toNat) * e1 - (Q * Polynomial.X ^ (-a).toNat) * e2
  have hx := congrArg Polynomial.natDegree (mul_left_cancel₀ (mul_ne_zero hP0 hQ0) key)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hx
  have hab : a = b := by omega
  rw [ha, hb] at hab
  have hm : E * r = E' * r := by exact_mod_cast (sub_right_injective hab)
  exact Nat.eq_of_mul_eq_mul_right (by omega) hm

/-- `checkMaxAt` gives `n ≥ 2` and, since `det N ≠ 0`, a basis element with a nonzero `y¹`-coefficient. -/
lemma exists_num_ne_of_checkMaxAt {C : Curve F} {B : OrderBasis F} {c : MaxCert F} (h : checkMaxAt C B c = true) :
    2 ≤ C.n ∧ (∀ j < C.n, lget B.den j ≠ 0) ∧ ∃ j < C.n, lget (B.num.getD j []) 1 ≠ 0 := by
  simp only [checkMaxAt, Curve.Valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, -⟩, -⟩, -⟩, hden⟩, hdet⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨hn2, fun j hj => (hden j hj).1, ?_⟩
  by_contra hall
  push Not at hall
  apply hdet
  apply CPolynomial.toPoly_injective
  rw [Risch.GC.K.toPoly_mdet, CPolynomial.toPoly_zero]
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨1, by omega⟩ fun j => ?_
  have h1 : 1 < C.n := by omega
  simp only [Risch.GC.K.toMat, Matrix.of_apply, mget, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range h1, List.getElem?_range j.2, Option.map_some, Option.getD_some]
  have := hall j j.2
  rw [List.getD_eq_getElem?_getD] at this
  rw [this, CPolynomial.toPoly_zero]

end Field

section Gen

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

/-- **G1 over any `RedData`.** If `checkAccept` holds over `K` and on the reductions (with the same `δ` and any
reduced certificates), the reduced curve keeps `infExp`. -/
theorem infExp_rcC_eq {C : Curve K} {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    {mc0 mci0 : MaxCert Fk} (hB : IB q B) (hBi : IB q Bi) (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hA0 : AC.checkAccept (rcC q C) (rcB q B) mc0 (rcB q Bi) mci0 δ = true) :
    (rcC q C).infExp = C.infExp := by
  simp only [AC.checkAccept, checkMax, Bool.and_eq_true] at hA hA0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrel⟩ := hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM0, -⟩, -⟩, hMI0⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrel0⟩ := hA0
  simp only [List.all_eq_true, List.mem_range] at hrel hrel0
  have hn : (rcC q C).n = C.n := rfl
  obtain ⟨hn2, -, j, hj, hnum⟩ := exists_num_ne_of_checkMaxAt hM0
  obtain ⟨-, hdenI, -⟩ := exists_num_ne_of_checkMaxAt hMI0
  rw [hn] at hj hn2
  have hdeni : lget (rcB q Bi).den j ≠ 0 := hdenI j hj
  have h0 := hrel0 j hj
  have h1 := deltaRelJ_rc q (IL_getD q hB.1 j) (lget_mem q hB.2 j) (IL_getD q hBi.1 j) (lget_mem q hBi.2 j)
    (hrel j hj)
  rw [hn] at h0
  rw [show (rcB q B).num.getD j [] = rcL q (B.num.getD j []) from getD_rcM q B.num j,
    show (rcB q Bi).num.getD j [] = rcL q (Bi.num.getD j []) from getD_rcM q Bi.num j,
    show (rcB q B).den = rcL q B.den from rfl, show (rcB q Bi).den = rcL q Bi.den from rfl,
    lget_rcL, lget_rcL] at h0
  rw [show (rcB q B).num.getD j [] = rcL q (B.num.getD j []) from getD_rcM q B.num j] at hnum
  rw [show (rcB q Bi).den = rcL q Bi.den from rfl, lget_rcL] at hdeni
  exact eq_of_deltaRelJ h0 h1 (by omega) le_rfl hnum hdeni

end Gen

section Prime

variable {K : Type} [Field K] [DecidableEq K] (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

lemma redCK_eq_ofPrime {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K) :
    redCK R C = redCG (RedData.ofPrime R hR) C := by
  have hP : redPK R = redPG (RedData.ofPrime R hR) := by funext a; rfl
  have hL : redLK R = redLG (RedData.ofPrime R hR) := by funext l; simp only [redLK, redLG, hP]
  simp only [redCK, redCG, hL]

lemma redBK_eq_ofPrime {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (B : OrderBasis K) :
    redBK R B = redBG (RedData.ofPrime R hR) B := by
  have hP : redPK R = redPG (RedData.ofPrime R hR) := by funext a; rfl
  have hL : redLK R = redLG (RedData.ofPrime R hR) := by funext l; simp only [redLK, redLG, hP]
  have hM : redMK R = redMG (RedData.ofPrime R hR) := by funext m; simp only [redMK, redMG, hL]
  simp only [redBK, redBG, hL, hM]

/-- **C6c-3b G1 `infExp_red_eq`.** Behind `goodRedCK` (and `checkAccept` over `K`), the reduced curve keeps
`infExp`. No hypothesis on `C.n` is needed: `checkMaxAt` on `C₀` forces `n ≥ 2`. -/
theorem infExp_red_eq {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : goodRedCK R C B mc Bi mci δ = true) {C0 : Curve (ZMod R.p)} (hC0 : redCK R C = some C0) :
    C0.infExp = C.infExp := by
  unfold goodRedCK at hg
  rw [hC0] at hg
  rcases hB : redBK R B with _ | B' <;> rcases hmc : redMCK R mc with _ | mc' <;>
    rcases hBi : redBK R Bi with _ | Bi' <;> rcases hmci : redMCK R mci with _ | mci' <;>
    simp only [hB, hmc, hBi, hmci, reduceCtorEq] at hg
  obtain ⟨-, rfl⟩ := Risch.GC.C5c.OverK.redCG_parts _ (by rw [← redCK_eq_ofPrime R hR]; exact hC0)
  obtain ⟨hIB, rfl⟩ := Risch.GC.C5c.OverK.redBG_parts _ (by rw [← redBK_eq_ofPrime R hR]; exact hB)
  obtain ⟨hIBi, rfl⟩ := Risch.GC.C5c.OverK.redBG_parts _ (by rw [← redBK_eq_ofPrime R hR]; exact hBi)
  exact infExp_rcC_eq _ hIB hIBi hA hg

/-- G1 phrased with C6c-3's `redAll`. -/
theorem infExp_redAll_eq {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : goodRedCK R C B mc Bi mci δ = true) {C0 : Curve (ZMod R.p)} {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)}
    {mc0 mci0 mcs0 : MaxCert (ZMod R.p)}
    (hred : Risch.GC.C6c.Ord.redAll R C B mc Bi mci Bs mcs = some (C0, B0, mc0, Bi0, mci0, Bs0, mcs0)) :
    C0.infExp = C.infExp := by
  refine infExp_red_eq R hR hA hg ?_
  unfold Risch.GC.C6c.Ord.redAll at hred
  cases h1 : redCK R C <;> cases h2 : redBK R B <;> cases h3 : redMCK R mc <;>
    cases h4 : redBK R Bi <;> cases h5 : redMCK R mci <;> cases h6 : redBK R Bs <;> cases h7 : redMCK R mcs <;>
    simp_all [Option.bind_eq_bind]

/-- G1 behind C6c-3's gate `redGateC`. -/
theorem infExp_red_eq_of_gate {W : Type} [Inhabited W] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K}
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} {s : Risch.GC.K.WSuppK K W} {m : Mults}
    (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hgate : Risch.GC.C6c.Ord.redGateC R C B mc Bi mci Bs mcs δ s m = true)
    {C0 : Curve (ZMod R.p)} (hC0 : redCK R C = some C0) : C0.infExp = C.infExp := by
  refine infExp_red_eq R hR hA ?_ hC0
  unfold Risch.GC.C6c.Ord.redGateC at hgate
  simp only [Bool.and_eq_true] at hgate
  exact hgate.1.1.2

end Prime

end Risch.GC.C6c3b
