import Risch.NumField.Field

/-!
# The modulus of `NF P`, built once (compiled code only)

`modulusC P` builds `zᵈ + Σᵢ cᵢ zⁱ` from powers `pX ^ i` (`d` polynomial powers and products) on every call,
and `NF.ofCPoly a` reads `(a % modulusC P).coeff i` once per coordinate `i`. Both are unchanged here; the
compiled code is replaced, by proved `@[csimp]` equalities:

* `modulusCF P`: the same polynomial, read off `P`'s coefficient vector directly (one array, no products);
* `NF.ofCPolyMod m a`: reduce `a` mod a modulus `m` the caller computed once, then read the coordinates of that
  one remainder;
* `NF.ofCPolyF a = NF.ofCPolyMod (modulusCF P) a`.

Shared: any fast version of a definition that reduces mod `modulusC P` (e.g. `NF.inv`, which reduces twice:
in `normXgcd` and in `NF.ofCPoly`) can compute `modulusCF P` once and pass it to `NF.ofCPolyMod`, proving its
equality from `modulusC_eq_modulusCF` and `NF.ofCPolyMod_modulusC`.
-/

namespace Risch.NumField

open CompPoly CompPoly.Extension Risch.GC Polynomial

variable {P : ExtensionParams ℚ}

/-- The modulus `zᵈ + Σᵢ cᵢ zⁱ`, from `P`'s coefficients: entry `i < d` is `cᵢ`, entry `d` is `1`. -/
def modulusCF (P : ExtensionParams ℚ) : PQ :=
  CPolynomial.ofArray (Array.ofFn fun i : Fin (P.d + 1) => if (i : ℕ) < P.d then P.lowerCoeffNat i else 1)

/-- `a` as an element of `NF P`, reducing mod a modulus `m` computed by the caller (meant: `m = modulusC P`). -/
def NF.ofCPolyMod (m a : PQ) : NF P :=
  let r := a % m
  NF.ofCoord fun i => r.coeff i

/-- `NF.ofCPoly` with the modulus built once, from the coefficients. -/
def NF.ofCPolyF (a : PQ) : NF P := NF.ofCPolyMod (modulusCF P) a

theorem coeff_modulusC (i : ℕ) :
    (modulusC P).coeff i = if i < P.d then P.lowerCoeffNat i else if i = P.d then 1 else 0 := by
  rw [CPolynomial.coeff_toPoly, toPoly_modulusC, ExtensionParams.poly, coeff_add, coeff_X_pow,
    finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : i < P.d
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ite_eq_right fun e => hj (Fin.ext e.symm))
      (fun hn => absurd (Finset.mem_univ _) hn)]
    rw [← P.lowerCoeffNat_coe ⟨i, h⟩]
    simp [h, Nat.ne_of_lt h]
  · rw [Finset.sum_eq_zero fun (j : Fin P.d) _ => ite_eq_right fun (e : i = (j : ℕ)) => h (e ▸ j.isLt)]
    simp only [h, ite_false, add_zero]

theorem coeff_modulusCF (i : ℕ) :
    (modulusCF P).coeff i = if i < P.d then P.lowerCoeffNat i else if i = P.d then 1 else 0 := by
  rw [modulusCF, CPolynomial.coeff_ofArray]
  by_cases h : i < P.d + 1
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h]
    simp only [Option.getD_some]
    by_cases h' : i < P.d
    · simp [h']
    · have : i = P.d := by omega
      simp [this]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_right h]
    simp only [Option.getD_none]
    have h1 : ¬ i < P.d := by omega
    have h2 : i ≠ P.d := by omega
    simp [h1, h2]

theorem modulusC_eq_modulusCF (P : ExtensionParams ℚ) : modulusC P = modulusCF P :=
  CPolynomial.eq_iff_coeff.mpr fun i => by rw [coeff_modulusC, coeff_modulusCF]

@[csimp] theorem modulusC_eq_F : @modulusC = @modulusCF := by
  funext P; exact modulusC_eq_modulusCF P

theorem NF.ofCPolyMod_modulusC (a : PQ) : NF.ofCPolyMod (P := P) (modulusC P) a = NF.ofCPoly a := rfl

@[csimp] theorem NF.ofCPoly_eq_F : @NF.ofCPoly = @NF.ofCPolyF := by
  funext P a
  rw [NF.ofCPolyF, ← modulusC_eq_modulusCF, NF.ofCPolyMod_modulusC]

end Risch.NumField
