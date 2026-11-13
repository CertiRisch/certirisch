import Risch.Jac.CantorValid
import Risch.Jac.Defs

/-!
# Cantor's algorithm preserves rationality (ADR 0023 J5b–J5h, the rational case's first obligation)

A polynomial over `ℚ(√d)` is *rational* when its `toPoly` is the image of a polynomial over `ℚ`
(equivalently, every coefficient has imaginary part `0`: `isRatP_iff`). Rational polynomials are
closed under `+`, `−`, `*`, `/`, `%` and `monicize`, so `xgcd`, `compose`, `reduceStep`, `reduce`,
`cadd`, `cnsmul` and `czsmul` of rational Mumford pairs are rational (re-review N-3″: "a lemma that
Cantor's operations preserve imaginary part 0", so that `ratRes` makes `B` and `E` rational).
-/

namespace Risch.Jac

open Risch CompPoly Polynomial

local notation "tp" => CompPoly.CPolynomial.toPoly

section Rat

variable {d : ℚ} [Fact (¬ IsSquare d)]

/-- `p` is the image of a polynomial over `ℚ`. -/
def IsRatP (p : Poly (QF d)) : Prop := ∃ p₀ : ℚ[X], tp p = p₀.map (algebraMap ℚ (QF d))

/-- A rational Mumford pair. -/
def IsRatMP (D : MP (QF d)) : Prop := IsRatP D.u ∧ IsRatP D.v

lemma isRatP_iff (p : Poly (QF d)) : IsRatP p ↔ ∀ i, (p.coeff i).im = 0 := by
  constructor
  · rintro ⟨p₀, hp⟩ i
    rw [CPolynomial.coeff_toPoly, hp, Polynomial.coeff_map]; rfl
  · intro h
    refine ⟨∑ i ∈ Finset.range ((tp p).natDegree + 1), Polynomial.C (p.coeff i).re * X ^ i, ?_⟩
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hi
    · rw [← CPolynomial.coeff_toPoly]
      ext
      · rfl
      · rw [h i]; rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hi; omega),
        map_zero]

lemma isRatP_zero : IsRatP (0 : Poly (QF d)) := ⟨0, by rw [CPolynomial.toPoly_zero, Polynomial.map_zero]⟩

lemma isRatP_one : IsRatP (1 : Poly (QF d)) :=
  ⟨1, by rw [CPolynomial.toPoly_one, Polynomial.map_one]⟩

lemma isRatP_C (r : ℚ) : IsRatP (CPolynomial.C (r : QF d)) :=
  ⟨Polynomial.C r, by rw [CPolynomial.C_toPoly, Polynomial.map_C, eq_ratCast]⟩

lemma isRatP_X : IsRatP (CPolynomial.X : Poly (QF d)) :=
  ⟨X, by rw [CPolynomial.X_toPoly, Polynomial.map_X]⟩

lemma isRatP_add {p q : Poly (QF d)} (hp : IsRatP p) (hq : IsRatP q) : IsRatP (p + q) := by
  obtain ⟨p₀, hp⟩ := hp; obtain ⟨q₀, hq⟩ := hq
  exact ⟨p₀ + q₀, by rw [CPolynomial.toPoly_add, hp, hq, Polynomial.map_add]⟩

lemma isRatP_neg {p : Poly (QF d)} (hp : IsRatP p) : IsRatP (-p) := by
  obtain ⟨p₀, hp⟩ := hp
  exact ⟨-p₀, by rw [CPolynomial.toPoly_neg, hp, Polynomial.map_neg]⟩

lemma isRatP_sub {p q : Poly (QF d)} (hp : IsRatP p) (hq : IsRatP q) : IsRatP (p - q) := by
  obtain ⟨p₀, hp⟩ := hp; obtain ⟨q₀, hq⟩ := hq
  exact ⟨p₀ - q₀, by rw [CPolynomial.toPoly_sub, hp, hq, Polynomial.map_sub]⟩

lemma isRatP_mul {p q : Poly (QF d)} (hp : IsRatP p) (hq : IsRatP q) : IsRatP (p * q) := by
  obtain ⟨p₀, hp⟩ := hp; obtain ⟨q₀, hq⟩ := hq
  exact ⟨p₀ * q₀, by rw [CPolynomial.toPoly_mul, hp, hq, Polynomial.map_mul]⟩

lemma isRatP_div {p q : Poly (QF d)} (hp : IsRatP p) (hq : IsRatP q) : IsRatP (p / q) := by
  obtain ⟨p₀, hp⟩ := hp; obtain ⟨q₀, hq⟩ := hq
  exact ⟨p₀ / q₀, by rw [tp_div, hp, hq, Polynomial.map_div]⟩

lemma isRatP_smul_lc {q : Poly (QF d)} (hq : IsRatP q) {r : (QF d)[X]}
    (hr : ∃ r₀ : ℚ[X], r = r₀.map (algebraMap ℚ (QF d))) :
    ∃ r₀ : ℚ[X], (tp q).leadingCoeff⁻¹ • r = r₀.map (algebraMap ℚ (QF d)) := by
  obtain ⟨q₀, hq⟩ := hq; obtain ⟨r₀, rfl⟩ := hr
  refine ⟨q₀.leadingCoeff⁻¹ • r₀, ?_⟩
  rw [hq, Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ (QF d)).injective,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
    map_inv₀ (algebraMap ℚ (QF d)) q₀.leadingCoeff]

lemma isRatP_mod {p q : Poly (QF d)} (hp : IsRatP p) (hq : IsRatP q) : IsRatP (p % q) := by
  have h1 := CPolynomial.mod_toPoly_eq_smul_mod p q
  rw [CPolynomial.leadingCoeff_toPoly] at h1
  obtain ⟨p₀, hp'⟩ := hp; obtain ⟨q₀, hq'⟩ := hq
  obtain ⟨r₀, hr⟩ := isRatP_smul_lc (r := tp p % tp q) ⟨q₀, hq'⟩
    ⟨p₀ % q₀, by rw [hp', hq', Polynomial.map_mod]⟩
  exact ⟨r₀, by rw [show p % q = p.mod q from rfl, h1, hr]⟩

lemma isRatP_monicize {p : Poly (QF d)} (hp : IsRatP p) : IsRatP (monicize p) := by
  obtain ⟨r₀, hr⟩ := isRatP_smul_lc hp hp
  exact ⟨r₀, by rw [tp_monicize, ← Polynomial.smul_eq_C_mul, hr]⟩

lemma isRatP_xgcdAux (th : ℕ) : ∀ (n : ℕ) {r s t r' s' t' : Poly (QF d)}, IsRatP r → IsRatP s →
    IsRatP t → IsRatP r' → IsRatP s' → IsRatP t' →
    IsRatP (CPolynomial.xgcdAux th n r s t r' s' t').1 ∧
      IsRatP (CPolynomial.xgcdAux th n r s t r' s' t').2.1 ∧
      IsRatP (CPolynomial.xgcdAux th n r s t r' s' t').2.2 := by
  intro n
  induction n with
  | zero => intro r s t r' s' t' _ _ _ h4 h5 h6; exact ⟨h4, h5, h6⟩
  | succ k ih =>
    intro r s t r' s' t' h1 h2 h3 h4 h5 h6
    unfold CPolynomial.xgcdAux
    split_ifs
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h4, h5, h6⟩
    · have hq := isRatP_div h4 h1
      exact ih (isRatP_sub h4 (isRatP_mul hq h1)) (isRatP_sub h5 (isRatP_mul hq h2))
        (isRatP_sub h6 (isRatP_mul hq h3)) h1 h2 h3

lemma isRatP_xgcd {p q : Poly (QF d)} (hp : IsRatP p) (hq : IsRatP q) :
    IsRatP (CPolynomial.xgcd p q).1 ∧ IsRatP (CPolynomial.xgcd p q).2.1 ∧
      IsRatP (CPolynomial.xgcd p q).2.2 :=
  isRatP_xgcdAux 0 _ hp isRatP_one isRatP_zero hq isRatP_zero isRatP_one

lemma isRatMP_compose {P : Poly (QF d)} (hP : IsRatP P) {D₁ D₂ : MP (QF d)} (h₁ : IsRatMP D₁)
    (h₂ : IsRatMP D₂) : IsRatMP (compose P D₁ D₂) := by
  obtain ⟨g1, a1, b1⟩ := isRatP_xgcd h₁.1 h₂.1
  obtain ⟨g2, a2, b2⟩ := isRatP_xgcd g1 (isRatP_add h₁.2 h₂.2)
  have hu := isRatP_monicize (isRatP_div (isRatP_mul h₁.1 h₂.1) (isRatP_mul g2 g2))
  refine ⟨hu, isRatP_mod (isRatP_div ?_ g2) hu⟩
  exact isRatP_add (isRatP_add (isRatP_mul (isRatP_mul (isRatP_mul a2 a1) h₁.1) h₂.2)
    (isRatP_mul (isRatP_mul (isRatP_mul a2 b1) h₂.1) h₁.2))
    (isRatP_mul b2 (isRatP_add (isRatP_mul h₁.2 h₂.2) hP))

lemma isRatMP_reduceStep {P : Poly (QF d)} (hP : IsRatP P) {D : MP (QF d)} (h : IsRatMP D) :
    IsRatMP (reduceStep P D) := by
  have hu := isRatP_monicize (isRatP_div (isRatP_sub hP (isRatP_mul h.2 h.2)) h.1)
  exact ⟨hu, isRatP_mod (isRatP_neg h.2) hu⟩

lemma isRatMP_reduce (g : ℕ) {P : Poly (QF d)} (hP : IsRatP P) :
    ∀ (n : ℕ) {D : MP (QF d)}, IsRatMP D → IsRatMP (reduce g P n D) := by
  intro n
  induction n with
  | zero => intro D h; exact h
  | succ n ih =>
    intro D h
    simp only [reduce]
    split_ifs
    · exact h
    · exact ih (isRatMP_reduceStep hP h)

lemma isRatMP_cadd (g : ℕ) {P : Poly (QF d)} (hP : IsRatP P) {D₁ D₂ : MP (QF d)}
    (h₁ : IsRatMP D₁) (h₂ : IsRatMP D₂) : IsRatMP (cadd g P D₁ D₂) :=
  isRatMP_reduce g hP _ (isRatMP_compose hP h₁ h₂)

lemma isRatMP_zero : IsRatMP (MP.zero : MP (QF d)) := ⟨isRatP_one, isRatP_zero⟩

lemma isRatMP_cnsmul (g : ℕ) {P : Poly (QF d)} (hP : IsRatP P) {D : MP (QF d)} (h : IsRatMP D)
    (n : ℕ) : IsRatMP (cnsmul g P D n) := by
  unfold cnsmul
  induction (Nat.bits n) with
  | nil => exact isRatMP_zero
  | cons b l ih =>
    rw [List.foldr_cons]
    have h2 := isRatMP_cadd g hP ih ih
    cases b
    · exact h2
    · exact isRatMP_cadd g hP h2 h

lemma isRatMP_neg {D : MP (QF d)} (h : IsRatMP D) : IsRatMP D.neg := ⟨h.1, isRatP_neg h.2⟩

lemma isRatMP_czsmul (g : ℕ) {P : Poly (QF d)} (hP : IsRatP P) {D : MP (QF d)} (h : IsRatMP D)
    (n : ℤ) : IsRatMP (czsmul g P D n) := by
  unfold czsmul
  split_ifs
  · exact isRatMP_cnsmul g hP h _
  · exact isRatMP_cnsmul g hP (isRatMP_neg h) _

end Rat


section Run

open Risch.G0 Risch.Hyp Risch.HypK Risch.Tor

variable {d : ℚ} [Fact (¬ IsSquare d)]

lemma isRatP_polyQF (P : Lvl 0) : IsRatP (polyQF d P) := by
  rw [polyQF]
  induction (List.range (pdeg P + 1)) with
  | nil => exact isRatP_zero
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    refine isRatP_add (isRatP_mul (isRatP_C _) ?_) ih
    induction i with
    | zero => rw [pow_zero]; exact isRatP_one
    | succ k ihk => rw [pow_succ]; exact isRatP_mul ihk isRatP_X

lemma isRatMP_shift (P : Lvl 0) (i : ℕ) : IsRatMP ((shiftMenu d P).getD i MP.zero) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hget : (shiftMenu d P)[i]? with _ | T
  · exact isRatMP_zero
  · have hmem := List.mem_of_getElem? hget
    simp only [shiftMenu, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨r, -, rfl⟩
    · exact isRatMP_zero
    · exact ⟨isRatP_sub isRatP_X (isRatP_C r), isRatP_zero⟩

lemma isRatMP_of_ratRes {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)]
    (hv : (resDiv inp.P res).Valid (polyQF res.d inp.P)) (h : ratRes inp res = true) :
    IsRatMP (resDiv inp.P res) := by
  simp only [ratRes, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  have key : ∀ (q : Poly (QF res.d)), q.natDegree ≤ (resDiv inp.P res).u.natDegree →
      (∀ i, i < (resDiv inp.P res).u.natDegree + 1 → (q.coeff i).im = 0) → IsRatP q := by
    intro q hq hi
    rw [isRatP_iff]; intro i
    by_cases hlt : i < (resDiv inp.P res).u.natDegree + 1
    · exact hi i hlt
    · rw [CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [← CPolynomial.natDegree_toPoly]; omega)]; rfl
  rw [valid_iff] at hv
  refine ⟨key _ le_rfl (fun i hi => (h i hi).1), key _ ?_ (fun i hi => (h i hi).2)⟩
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
  rcases hv.2.1 with h0 | h0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · exact h0.le

/-- **The rational case's obligation (re-review N-3″):** with `ratRes`, the run's `B` and `E` are
rational. -/
lemma isRatMP_base {inp : HypInput} {c : JacCert} [Fact (¬ IsSquare c.res.d)]
    (hv : (resDiv inp.P c.res).Valid (polyQF c.res.d inp.P)) (h : ratRes inp c.res = true) :
    IsRatMP (baseE inp c) ∧ IsRatMP (baseB inp c) := by
  have hD := isRatMP_of_ratRes hv h
  have hP := isRatP_polyQF (d := c.res.d) inp.P
  have hT := isRatMP_shift (d := c.res.d) inp.P c.jp.shift
  exact ⟨isRatMP_cadd _ hP (isRatMP_cnsmul _ hP hD _) hT,
    isRatMP_cadd _ hP (isRatMP_cnsmul _ hP hD _) hT⟩

end Run

end Risch.Jac
