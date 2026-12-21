import CompPoly.Univariate.Basic
import CompPoly.Univariate.Raw.Proofs
import Risch.Lint.DroppedHyp

/-!
# Fast CompPoly division, as `@[csimp]` (ADR 0065 amendment D, G5; known-debt 44's F4)

CompPoly's `CPolynomial.div` and `CPolynomial.mod` run `Raw.divModByMonicAux.go`. At every step of the long division
it subtracts `C lc * (q * X.pow k)`, a general multiplication, with `X.pow k` itself `k` multiplications, and adds the
quotient term `C lc * X.pow k`. Measured over `ℚ` (degree 33 by 11, ~200-bit coefficients), `/` and `%` are 43×
slower than array long division (`notes/2026-12-15-debt44-absirr-profile.md` §3).

This file adds two proved equalities, so compiled and interpreted code run the fast versions. Proofs, kernel reduction
and every statement keep CompPoly's definitions.
* `div_eq_divF`: the subtraction by `subScaledShift` (CompPoly's `subScaledShift_eq_sub_C_mul_X_pow`) and the
  quotient accumulated by adding `lc` into an array at index `k` (`divGoA`, `divGoA_coeff`).
* `mod_eq_modF`: CompPoly's remainder-only reduction (`modByMonicRemainderOnly_eq_modByMonic`).
* `instDiv_eq_instDivF`/`instMod_eq_instModF`: the same at the instances. Code written with `/` and `%` reaches
  `div` through the instance, and the `@[csimp]` on `div` alone did not reach it (measured: `/` stayed slow while a
  direct `CPolynomial.div` call was fast).

It is imported by `Risch/Rational/Poly.lean`, so every module of the library that divides `CPolynomial`s is compiled
after it.
-/

namespace CompPoly.CPolynomial.Raw

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R]

/-- `acc` with `c` added at index `k` (extended by zeros if needed). -/
def addAt (acc : Array R) (k : ℕ) (c : R) : Array R :=
  Array.ofFn (n := max acc.size (k + 1)) fun i => acc.getD i.1 0 + if i.1 = k then c else 0

omit [BEq R] [LawfulBEq R] in
lemma getD_addAt (acc : Array R) (k : ℕ) (c : R) (i : ℕ) :
    (addAt acc k c).getD i 0 = acc.getD i 0 + if i = k then c else 0 := by
  unfold addAt
  by_cases hi : i < max acc.size (k + 1)
  · simp [Array.getD_eq_getD_getElem?, hi]
  · have h1 : acc.size ≤ i := by omega
    have h2 : i ≠ k := by omega
    simp [Array.getD_eq_getD_getElem?, hi, Array.getElem?_eq_none h1, h2]

/-- `divModByMonicAux.go`'s quotient, accumulated into `acc` (G5). -/
def divGoA (q : CPolynomial.Raw R) : ℕ → CPolynomial.Raw R → Array R → Array R
  | 0, _, acc => acc
  | n + 1, p, acc =>
    if p.size < q.size then acc
    else divGoA q n (subScaledShift p q p.leadingCoeff (p.size - q.size)) (addAt acc (p.size - q.size) p.leadingCoeff)

lemma divGoA_coeff (q : CPolynomial.Raw R) :
    ∀ (n : ℕ) (p : CPolynomial.Raw R) (acc : Array R) (i : ℕ),
      (divGoA q n p acc).getD i 0 = acc.getD i 0 + (divModByMonicAux.go n p q).1.coeff i := by
  intro n
  induction n with
  | zero => intro p acc i; simp [divGoA, divModByMonicAux.go, coeff]
  | succ n ih =>
    intro p acc i
    unfold divGoA divModByMonicAux.go
    simp only [show ∀ k : ℕ, (X : CPolynomial.Raw R).pow k = X ^ k from fun _ => rfl]
    by_cases hs : p.size < q.size
    · simp [hs, coeff]
    · simp only [hs, if_false]
      have hle : p.size - q.size + q.size ≤ p.size := by omega
      rw [ih, getD_addAt, subScaledShift_eq_sub_C_mul_X_pow p q p.leadingCoeff (p.size - q.size) hle]
      simp only [add_coeff_trimmed, coeff_mul_X_pow]
      have hC : (C p.leadingCoeff).size = 1 := rfl
      rw [hC]
      by_cases hik : i = p.size - q.size
      · subst hik; simp [C, coeff]; ring
      · rw [if_neg hik, if_neg (by omega)]; ring

/-- CompPoly's `div` with `divGoA` (G5). -/
def divA (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  let p0 := C (q.leadingCoeff)⁻¹ • p
  trim (divGoA (C (q.leadingCoeff)⁻¹ * q) p0.size p0 #[])

theorem divA_eq_div (p q : CPolynomial.Raw R) : divA p q = div p q := by
  rw [← div_canonical]
  unfold divA
  apply Trim.eq_of_equiv
  intro i
  show (divGoA _ _ _ #[]).getD i 0 = _
  rw [divGoA_coeff]
  simp [div, divByMonic, divModByMonicAux]

/-- CompPoly's `mod` by the remainder-only reduction (G5). -/
def modA (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  (C (q.leadingCoeff)⁻¹ • p).modByMonicRemainderOnly (C (q.leadingCoeff)⁻¹ * q)

theorem modA_eq_mod (p q : CPolynomial.Raw R) : modA p q = mod p q := by
  unfold modA mod
  exact modByMonicRemainderOnly_eq_modByMonic _ _

end CompPoly.CPolynomial.Raw

namespace CompPoly.CPolynomial

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R]

/-- `div` through `Raw.divA` (G5). -/
def divF (p q : CPolynomial R) : CPolynomial R :=
  ⟨Raw.divA p.val q.val, by rw [Raw.divA_eq_div]; exact (p.div q).property⟩

/-- `mod` through `Raw.modA` (G5). -/
def modF (p q : CPolynomial R) : CPolynomial R :=
  ⟨Raw.modA p.val q.val, by rw [Raw.modA_eq_mod]; exact (p.mod q).property⟩

/-- **G5.** Compiled code runs `divF` for CompPoly's `div`. -/
@[csimp] theorem div_eq_divF : @div = @divF := by
  funext R _ _ _ p q
  exact Subtype.ext (Raw.divA_eq_div _ _).symm

/-- **G5.** Compiled code runs `modF` for CompPoly's `mod`. -/
@[csimp] theorem mod_eq_modF : @mod = @modF := by
  funext R _ _ _ p q
  exact Subtype.ext (Raw.modA_eq_mod _ _).symm

/-- `Div` through `divF`. -/
def instDivF : Div (CPolynomial R) := ⟨divF⟩

/-- `Mod` through `modF`. -/
def instModF : Mod (CPolynomial R) := ⟨modF⟩

/-- **G5.** The same at the instance, so `a / b` (through `Div`) runs `divF`: measured, the `@[csimp]` on `div` alone
does not reach code written with `/`. -/
@[csimp] theorem instDiv_eq_instDivF : @instDivOfLawfulBEq = @instDivF := by
  funext R _ _ _
  show (⟨div⟩ : Div (CPolynomial R)) = ⟨divF⟩
  rw [div_eq_divF]

/-- **G5.** The same for `a % b`. -/
@[csimp] theorem instMod_eq_instModF : @instModOfLawfulBEq = @instModF := by
  funext R _ _ _
  show (⟨mod⟩ : Mod (CPolynomial R)) = ⟨modF⟩
  rw [mod_eq_modF]

end CompPoly.CPolynomial
