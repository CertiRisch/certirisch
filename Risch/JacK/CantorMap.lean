import Risch.Jac.CantorValid

/-!
# ADR 0027 K6 (F8): Cantor's algorithm commutes with field embeddings

For an injective `φ : K →+* K'`, if the inputs over `K'` are the images of those over `K` (at the
`toPoly` level), so are `xgcd`, `compose`, `reduceStep`, `reduce`, `cadd`, `cnsmul` and `citer`.
Used for rational residue data at primes not split in `ℚ(√d)`: the run's `X` over `ℚ(√d)` is the
image of the same computation over `ℚ`.

No signed-off definition is changed.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

section XgcdMap

variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')

lemma xgcdAux_map [DecidableEq K] [DecidableEq K'] (r r' : K[X]) : ∀ s t s' t' : K[X],
    EuclideanDomain.xgcdAux (r.map φ) (s.map φ) (t.map φ) (r'.map φ) (s'.map φ) (t'.map φ) =
      ((EuclideanDomain.xgcdAux r s t r' s' t').1.map φ,
       (EuclideanDomain.xgcdAux r s t r' s' t').2.1.map φ,
       (EuclideanDomain.xgcdAux r s t r' s' t').2.2.map φ) := by
  induction r, r' using EuclideanDomain.GCD.induction with
  | H0 x =>
    intro s t s' t'
    rw [Polynomial.map_zero, EuclideanDomain.xgcd_zero_left, EuclideanDomain.xgcd_zero_left]
  | H1 a b ha ih =>
    intro s t s' t'
    rw [EuclideanDomain.xgcdAux_rec ((Polynomial.map_ne_zero_iff φ.injective).2 ha),
      EuclideanDomain.xgcdAux_rec ha, ← Polynomial.map_mod, ← Polynomial.map_div,
      ← Polynomial.map_mul, ← Polynomial.map_sub, ← Polynomial.map_mul, ← Polynomial.map_sub]
    exact ih _ _ _ _

end XgcdMap

section CMap

variable {K K' : Type} [Field K] [DecidableEq K] [Field K'] [DecidableEq K'] (φ : K →+* K')

/-- `p'` is the image of `p` under `φ`. -/
def PMap (p : Poly K) (p' : Poly K') : Prop := tp p' = (tp p).map φ

variable {φ}

lemma tp_xgcd (p q : Poly K) :
    (tp (CPolynomial.xgcd p q).1, tp (CPolynomial.xgcd p q).2.1, tp (CPolynomial.xgcd p q).2.2) =
      EuclideanDomain.xgcdAux (tp p) 1 0 (tp q) 0 1 := by
  have h := CPolynomial.xgcdAux_toPoly_eq_xgcdAux p.val.size p 1 0 q 0 1
    (by
      rw [← CPolynomial.degree_toPoly]
      exact CPolynomial.mem_degreeLT.mp (CPolynomial.mem_degreeLT_iff_size_le.mpr le_rfl))
  rw [CPolynomial.toPoly_one, CPolynomial.toPoly_zero] at h
  exact h

lemma pmap_xgcd {p q : Poly K} {p' q' : Poly K'} (hp : PMap φ p p') (hq : PMap φ q q') :
    PMap φ (CPolynomial.xgcd p q).1 (CPolynomial.xgcd p' q').1 ∧
      PMap φ (CPolynomial.xgcd p q).2.1 (CPolynomial.xgcd p' q').2.1 ∧
      PMap φ (CPolynomial.xgcd p q).2.2 (CPolynomial.xgcd p' q').2.2 := by
  have h := tp_xgcd p' q'
  rw [hp, hq, show (1 : K'[X]) = (1 : K[X]).map φ from (Polynomial.map_one φ).symm,
    show (0 : K'[X]) = (0 : K[X]).map φ from (Polynomial.map_zero φ).symm, xgcdAux_map,
    ← tp_xgcd] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

lemma pmap_add {p q : Poly K} {p' q' : Poly K'} (hp : PMap φ p p') (hq : PMap φ q q') :
    PMap φ (p + q) (p' + q') := by
  unfold PMap at *; rw [CPolynomial.toPoly_add, CPolynomial.toPoly_add, hp, hq, Polynomial.map_add]

lemma pmap_sub {p q : Poly K} {p' q' : Poly K'} (hp : PMap φ p p') (hq : PMap φ q q') :
    PMap φ (p - q) (p' - q') := by
  unfold PMap at *; rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_sub, hp, hq, Polynomial.map_sub]

lemma pmap_mul {p q : Poly K} {p' q' : Poly K'} (hp : PMap φ p p') (hq : PMap φ q q') :
    PMap φ (p * q) (p' * q') := by
  unfold PMap at *; rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, hp, hq, Polynomial.map_mul]

lemma pmap_neg {p : Poly K} {p' : Poly K'} (hp : PMap φ p p') : PMap φ (-p) (-p') := by
  unfold PMap at *; rw [CPolynomial.toPoly_neg, CPolynomial.toPoly_neg, hp, Polynomial.map_neg]

lemma pmap_one : PMap φ (1 : Poly K) (1 : Poly K') := by
  simp only [PMap, CPolynomial.toPoly_one, Polynomial.map_one]

lemma pmap_zero : PMap φ (0 : Poly K) (0 : Poly K') := by
  simp only [PMap, CPolynomial.toPoly_zero, Polynomial.map_zero]

lemma pmap_natDegree {p : Poly K} {p' : Poly K'} (hp : PMap φ p p') :
    p'.natDegree = p.natDegree := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, hp,
    natDegree_map_eq_of_injective φ.injective]

lemma pmap_leadingCoeff {p : Poly K} {p' : Poly K'} (hp : PMap φ p p') :
    p'.leadingCoeff = φ p.leadingCoeff := by
  rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.leadingCoeff_toPoly, hp,
    leadingCoeff_map_of_injective φ.injective]

lemma pmap_div {p q : Poly K} {p' q' : Poly K'} (hp : PMap φ p p') (hq : PMap φ q q') :
    PMap φ (p / q) (p' / q') := by
  rw [PMap, tp_div, tp_div, hp, hq, Polynomial.map_div]

lemma pmap_mod {p q : Poly K} {p' q' : Poly K'} (hp : PMap φ p p') (hq : PMap φ q q') :
    PMap φ (p % q) (p' % q') := by
  have h1 := CPolynomial.mod_toPoly_eq_smul_mod p q
  have h2 := CPolynomial.mod_toPoly_eq_smul_mod p' q'
  rw [PMap]
  change tp (p'.mod q') = (tp (p.mod q)).map φ
  rw [h1, h2, pmap_leadingCoeff hq, hp, hq, ← Polynomial.map_mod, Polynomial.map_smul, map_inv₀]

lemma pmap_monicize {p : Poly K} {p' : Poly K'} (hp : PMap φ p p') :
    PMap φ (monicize p) (monicize p') := by
  rw [PMap, tp_monicize, tp_monicize, hp, Polynomial.map_mul, Polynomial.map_C,
    leadingCoeff_map_of_injective φ.injective, map_inv₀ φ]

/-- `D'` is the image of `D`. -/
def MMap (φ : K →+* K') (D : MP K) (D' : MP K') : Prop := PMap φ D.u D'.u ∧ PMap φ D.v D'.v

lemma mmap_zero : MMap φ (MP.zero : MP K) (MP.zero : MP K') := ⟨pmap_one, pmap_zero⟩

lemma mmap_compose {P : Poly K} {P' : Poly K'} (hP : PMap φ P P') {D₁ D₂ : MP K} {D₁' D₂' : MP K'}
    (h₁ : MMap φ D₁ D₁') (h₂ : MMap φ D₂ D₂') : MMap φ (compose P D₁ D₂) (compose P' D₁' D₂') := by
  obtain ⟨a1, b1, c1⟩ := pmap_xgcd h₁.1 h₂.1
  obtain ⟨a2, b2, c2⟩ := pmap_xgcd a1 (pmap_add h₁.2 h₂.2)
  have hu := pmap_monicize (pmap_div (pmap_mul h₁.1 h₂.1) (pmap_mul a2 a2))
  refine ⟨hu, pmap_mod (pmap_div ?_ a2) hu⟩
  exact pmap_add (pmap_add (pmap_mul (pmap_mul (pmap_mul b2 b1) h₁.1) h₂.2)
    (pmap_mul (pmap_mul (pmap_mul b2 c1) h₂.1) h₁.2))
    (pmap_mul c2 (pmap_add (pmap_mul h₁.2 h₂.2) hP))

lemma mmap_reduceStep {P : Poly K} {P' : Poly K'} (hP : PMap φ P P') {D : MP K} {D' : MP K'}
    (h : MMap φ D D') : MMap φ (reduceStep P D) (reduceStep P' D') := by
  have hu := pmap_monicize (pmap_div (pmap_sub hP (pmap_mul h.2 h.2)) h.1)
  exact ⟨hu, pmap_mod (pmap_neg h.2) hu⟩

lemma mmap_reduce (g : ℕ) {P : Poly K} {P' : Poly K'} (hP : PMap φ P P') :
    ∀ (n : ℕ) {D : MP K} {D' : MP K'}, MMap φ D D' → MMap φ (reduce g P n D) (reduce g P' n D') := by
  intro n
  induction n with
  | zero => intro D D' h; exact h
  | succ n ih =>
    intro D D' h
    simp only [reduce, pmap_natDegree h.1]
    split_ifs
    · exact h
    · exact ih (mmap_reduceStep hP h)

lemma mmap_cadd (g : ℕ) {P : Poly K} {P' : Poly K'} (hP : PMap φ P P') {D₁ D₂ : MP K}
    {D₁' D₂' : MP K'} (h₁ : MMap φ D₁ D₁') (h₂ : MMap φ D₂ D₂') :
    MMap φ (cadd g P D₁ D₂) (cadd g P' D₁' D₂') := by
  unfold cadd
  rw [pmap_natDegree h₁.1, pmap_natDegree h₂.1]
  exact mmap_reduce g hP _ (mmap_compose hP h₁ h₂)

lemma mmap_cnsmul (g : ℕ) {P : Poly K} {P' : Poly K'} (hP : PMap φ P P') {D : MP K} {D' : MP K'}
    (h : MMap φ D D') (n : ℕ) : MMap φ (cnsmul g P D n) (cnsmul g P' D' n) := by
  unfold cnsmul
  induction (Nat.bits n) with
  | nil => exact mmap_zero
  | cons b l ih =>
    simp only [List.foldr_cons]
    have h2 := mmap_cadd g hP ih ih
    cases b
    · exact h2
    · exact mmap_cadd g hP h2 h

lemma mmap_citer (g : ℕ) {P : Poly K} {P' : Poly K'} (hP : PMap φ P P') {D : MP K} {D' : MP K'}
    (h : MMap φ D D') (n : ℕ) : MMap φ (citer g P D n) (citer g P' D' n) := by
  induction n with
  | zero => exact mmap_zero
  | succ n ih =>
    simp only [citer, Function.iterate_succ_apply']
    exact mmap_cadd g hP ih h

end CMap

end Risch.JacK
