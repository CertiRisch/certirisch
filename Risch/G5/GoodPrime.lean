import Risch.G5.Det
import Risch.G5.HoloCount
import Risch.G5.TaylorPrefix
import Mathlib.NumberTheory.PrimesCongruentOne
import Risch.G5.K.GoodPrime
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 G5b: G5-S10 (T20′), good primes where the rank check passes exist

For a superelliptic curve in scope and a non-Weierstrass rational point `A` (`nonWeier5`: the
`g × g` Taylor matrix `M` is nonsingular over `ℚ`), the first `d` rows of `M⁻¹` are an exact left
inverse of the first `d` columns of `M` (`d ≤ g`), which are `taylorM … d`
(`Risch.G5.K.sget_taylorRow_monoK`). Every prime `p ≡ 1 (mod n)` above all denominators and numerators involved
(`Nat.exists_prime_gt_modEq_one`) is eligible, makes `A` integral and non-branch, and makes these
exact left inverses `p`-integral.
-/

namespace Risch.G5

open Risch.GC CompPoly

/-! ### Reading rationals at large primes -/

/-- The size bound of a finite list of rationals. -/
def ratBound (Q : List ℚ) : ℕ := (Q.map fun q => q.den + q.num.natAbs).sum

lemma le_ratBound {Q : List ℚ} {q : ℚ} (hq : q ∈ Q) : q.den + q.num.natAbs ≤ ratBound Q :=
  List.le_sum_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩)

lemma pInt_of_lt (p : ℕ) (q : ℚ) (h : q.den + q.num.natAbs < p) : pInt p q = true := by
  unfold pInt
  have : q.den % p = q.den := Nat.mod_eq_of_lt (by omega)
  simp [this, q.den_ne_zero]

lemma pUnit_of_lt (p : ℕ) (q : ℚ) (hq : q ≠ 0) (h : q.den + q.num.natAbs < p) :
    pUnit p q = true := by
  unfold pUnit
  rw [pInt_of_lt p q h, Bool.true_and]
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : (p : ℤ) ∣ q.num := Int.dvd_of_emod_eq_zero hmod
  exact hnum (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simp; omega))

lemma pZero_zero (p : ℕ) (hp : 1 < p) : pZero p 0 = true := by
  unfold pZero
  rw [pInt_of_lt p 0 (by simp; omega)]
  simp

/-! ### List sums against `range` -/

private lemma zip_range_sum (h : List ℚ → ℚ) : ∀ (M : List (List ℚ)) (φ : ℕ → ℚ),
    ((((List.range M.length).map φ).zip M).map fun lr => lr.1 * h lr.2).sum =
      ((List.range M.length).map fun i => φ i * h (M.getD i [])).sum
  | [], _ => by simp
  | r :: rs, φ => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    have := zip_range_sum h rs (φ ∘ Nat.succ)
    simpa [Function.comp_def] using this

/-! ### The exact left inverse -/

section LeftInv

variable (n : ℕ) (f : PQ) (xA yA : ℚ)

/-- The `g × g` Taylor matrix (`nonWeier5`'s). -/
noncomputable def tayMat (g : ℕ) : Matrix (Fin g) (Fin g) ℚ := toMatQ g (taylorM n f xA yA g)

/-- Row `a` of `M⁻¹`, as a function of `ℕ` indices (`0` outside). -/
noncomputable def invEnt (g a i : ℕ) : ℚ :=
  if h : a < g ∧ i < g then (tayMat n f xA yA g)⁻¹ ⟨a, h.1⟩ ⟨i, h.2⟩ else 0

/-- The left inverse of `taylorM … d`: the first `d` rows of `M⁻¹`. -/
noncomputable def invL (g d : ℕ) : List (List ℚ) :=
  (List.range d).map fun a => (List.range g).map fun i => invEnt n f xA yA g a i

lemma invL_mul (g d : ℕ) (hd : d ≤ g) (hlen : (holoIdx n f.natDegree).length = g)
    (hdet : (tayMat n f xA yA g).det ≠ 0) (a b : ℕ) (ha : a < d) (hb : b < d) :
    ((((invL n f xA yA g d).getD a []).zip (taylorM n f xA yA d)).map
      fun lr => lr.1 * sget lr.2 b).sum = if a = b then 1 else 0 :=
  Risch.G5.K.invL_mulK n f xA yA g d hd hlen hdet a b ha hb

end LeftInv

/-! ### G5-S10 -/

set_option linter.unusedVariables false in
/-- `exists_good_prime5` with the left inverses explicit: the first `d` rows of the Taylor matrix's
inverse (`invL`). -/
theorem exists_good_prime5_inv (C : Curve) (f : PQ) (hf : superF C = some f)
    (hs : inScope5 C = true) (xA yA : ℚ) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5 C.n f xA yA = true) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        leftInvP p (invL C.n f xA yA (supGenus C.n f.natDegree) d) (taylorM C.n f xA yA d) d = true := by
  set n := C.n
  set D := f.natDegree
  set g := supGenus n D
  have hn2 : 2 ≤ n := two_le_n_of_superF hf
  have hsc := hs
  unfold inScope5 at hsc
  rw [hf] at hsc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
  obtain ⟨hcop0, hg10⟩ := hsc
  have hcop : Nat.gcd n D = 1 := hcop0
  have hg1 : 1 ≤ g := hg10
  have hlen : (holoIdx n D).length = g := length_holoIdx n D (by omega) hcop
  -- the Taylor matrix is nonsingular
  have hdet : (tayMat n f xA yA g).det ≠ 0 := by
    have hW' := hW
    unfold nonWeier5 at hW'
    rw [bne_iff_ne, ne_eq] at hW'
    rwa [tayMat, ← detQ_eq_det g _ (by simp [taylorM]; exact hlen)
      (fun r hr => by
        simp only [taylorM, List.mem_map] at hr
        obtain ⟨ij, -, rfl⟩ := hr
        exact length_taylorRow _ _ _ _ _ _)]
  -- `f ≠ 0`: its degree is positive (genus ≥ 1)
  have hD : 1 ≤ D := by
    by_contra h
    have h0 : D = 0 := by omega
    have : g = 0 := by
      change supGenus n D = 0
      rw [h0]; simp [supGenus]
    omega
  have hlc : f.coeff f.natDegree ≠ 0 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]
    have hf0 : (f : Polynomial ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by simp [D, CPolynomial.natDegree_toPoly, h0]
      omega
    exact Polynomial.leadingCoeff_ne_zero.2 hf0
  -- the finitely many rationals to read at `p`
  let Q : List ℚ := [xA, yA, f.coeff f.natDegree] ++
    (List.range (D + 1)).map f.coeff ++
    (List.range (gw.s.natDegree + 1)).map gw.s.coeff ++
    (List.range (gw.t.natDegree + 1)).map gw.t.coeff ++
    (List.range (g + 1)).flatMap (fun d => (taylorM n f xA yA d).flatten) ++
    (List.range g).flatMap (fun a => (List.range g).map fun i => invEnt n f xA yA g a i)
  obtain ⟨p, hp, hpN, hpmod⟩ := Nat.exists_prime_gt_modEq_one (ratBound Q + B + 2) (k := n) (by omega)
  have hQ : ∀ q ∈ Q, pInt p q = true := fun q hq => pInt_of_lt p q (by have := le_ratBound hq; omega)
  have hp1 : 1 < p := hp.one_lt
  have hyQ : yA ∈ Q := by simp [Q]
  have hyb := le_ratBound hyQ
  refine ⟨p, by omega, ?_, hQ xA (by simp [Q]), pUnit_of_lt p yA hy (by omega), ?_⟩
  · -- `p` is eligible
    unfold goodRed5
    have hmod : p % n = 1 := by
      have := hpmod
      unfold Nat.ModEq at this
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hpoly : ∀ a : PQ, (∀ i ≤ a.natDegree, pInt p (a.coeff i) = true) → polyInt p a = true := by
      intro a ha
      unfold polyInt
      simp only [List.all_eq_true, List.mem_range]
      intro i hi
      exact ha i (by omega)
    have hpf : polyInt p f = true := hpoly f fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))))
    have hps : polyInt p gw.s = true := hpoly gw.s fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))))
    have hpt : polyInt p gw.t = true := hpoly gw.t fun i hi => hQ _ (by
      simp only [Q, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩)))
    have hlcu : pUnit p (f.coeff f.natDegree) = true := by
      have hmem : f.coeff f.natDegree ∈ Q := by simp [Q]
      have := le_ratBound hmem
      exact pUnit_of_lt p _ hlc (by omega)
    have hp2 : p ≠ 2 := by omega
    rw [hpf, hps, hpt, hlcu]
    simp [hp, hmod, hp2, hgw]
  · -- the left inverses
    intro d hd1 hdg
    unfold leftInvP
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨by simp [invL], ?_⟩, ?_⟩, ?_⟩
    · intro r hr
      simp only [invL, List.mem_map, List.mem_range] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      refine ⟨by simp [taylorM]; exact hlen.symm, ?_⟩
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hQ _ (by simp only [Q, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]; right; exact ⟨a, by omega, i, hi, rfl⟩)
    · intro r hr x hx
      exact hQ _ (by
        simp only [Q, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_flatten]
        left; right; exact ⟨d, by omega, r, hr, hx⟩)
    · intro a ha b hb
      rw [invL_mul n f xA yA g d hdg hlen hdet a b ha hb, sub_self]
      exact pZero_zero p hp1

/-- **G5-S10 (T20′: good primes where the rank check passes exist).** For a superelliptic curve in
scope, a rational affine point `A` with `y_A ≠ 0` that is not a Weierstrass point (`nonWeier5`),
and a Bézout pair over `ℚ`, there are arbitrarily large eligible primes at which `A` is integral
and non-branch and the Taylor matrix has a left inverse mod `p` for **every** `d ≤ g`. So the run
is never stuck on flexes mod `p`: they occur at finitely many primes only. -/
theorem exists_good_prime5 (C : Curve) (f : PQ) (hf : superF C = some f)
    (hs : inScope5 C = true) (xA yA : ℚ) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5 C.n f xA yA = true) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f xA yA d) d = true := by
  obtain ⟨p, R, hB, hR, h1, h2, h3, h4⟩ := Risch.G5.K.exists_good_prime5K Risch.GC.K.degOnePrimeQ
    C f hf ((Risch.K0.G5C.inScope5K_eq C).trans hs) xA yA hA hy ⟨gw.s, gw.t⟩ hgw ((Risch.K0.G5C.nonWeier5K_eq _ _ _ _).trans hW) B
  obtain ⟨rfl, hpr⟩ := Risch.K0.G5C.atPrime_some hR
  have : Fact p.Prime := ⟨hpr⟩
  refine ⟨p, hB, (Risch.K0.G5C.goodRed5K_eq _ _ _).symm.trans h1, (Risch.K0.G5C.pIntK_eq _).symm.trans h2, (Risch.K0.G5C.pUnitK_eq _).symm.trans h3,
    fun d hd1 hd2 => ?_⟩
  obtain ⟨L, hL⟩ := h4 d hd1 hd2
  exact ⟨L, by rw [← Risch.K0.G5C.leftInvPK_eq, ← Risch.K0.G5C.taylorMK_eq]; exact hL⟩

end Risch.G5
