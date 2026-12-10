import Risch.AlgC.M4.P4.InfSer
import Risch.AlgC.M1.ResZero
import Risch.Fac.Defs

/-!
# ADR 0062 P4-D2, P4-D4, P4-D5 (decision 3′): the residue polynomials by resultants, and the routing tests

- `sylL`: Mathlib's `Polynomial.sylvester` as a list matrix; `resL` its `mdet`.
- **P4-D2** `resFinP`: `R_fin(Z) = Res_x(V, Res_y(F, Z − a))`, `a = G·t mod V` (`hermP`'s remainder `G/V` on `gP`, its
  Bézout pair `s·V + t·V′ = 1`), interpolated in `Z` through its values at `0, …, D − 1` (`D = n·deg V`, monic).
- **P4-D4** `resInfP`: `R_∞(Z) = Res_Y(topF, Z − ρ)` (`ρ = rhoP`), interpolated the same way (`D = n`).
- **P4-D5** `resZeroP`, `resRatP`.
-/

namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M4.P3

/-- Mathlib's `sylvester f g m n` as a list matrix: column `j < m` holds `g` shifted by `j`, column `m + j₁` holds `f`
shifted by `j₁`. -/
def sylL (f g : List PQ) (m n : ℕ) : Mat :=
  (List.range (m + n)).map fun i => (List.range (m + n)).map fun j =>
    if j < m then (if j ≤ i ∧ i ≤ j + n then lget g (i - j) else 0)
    else (if j - m ≤ i ∧ i ≤ j - m + m then lget f (i - (j - m)) else 0)

/-- `Res(f, g)` with sizes `m`, `n`. -/
def resL (f g : List PQ) (m n : ℕ) : PQ := mdet (sylL f g m n) (m + n)

/-- A polynomial's coefficients as constants. -/
def coeffL (p : PQ) : List PQ := (List.range (p.natDegree + 1)).map fun j => pC (p.coeff j)

/-- `a = G·t mod V`, by coordinates. -/
def aCoords (n : ℕ) (r : BElt) (t : PQ) : List PQ := (List.range n).map fun k => (lget r.c k * t) % r.d

/-- `z − a(x, y)` as a list in `y` over `ℚ[x]`. -/
def zMinus (n : ℕ) (a : List PQ) (z : ℚ) : List PQ :=
  (List.range n).map fun k => (if k = 0 then pC z else 0) - lget a k

/-- `R_fin(z) = Res_x(V, Res_y(F, z − a))` at a rational `z`. -/
def rFinAt (C : Curve) (V : PQ) (a : List PQ) (z : ℚ) : ℚ :=
  let N := resL (fList C) (zMinus C.n a z) C.n (C.n - 1)
  (resL (coeffL V) (coeffL N) V.natDegree N.natDegree).coeff 0

/-- A monic polynomial of degree `D` through its values at `0, …, D − 1`. -/
def interpMonic (D : ℕ) (val : ℚ → ℚ) : PQ :=
  pX ^ D + CPolynomial.CLagrange.interpolate (Finset.range D) (fun i : ℕ => (i : ℚ))
    (fun i => val (i : ℚ) - (i : ℚ) ^ D)

/-- **P4-D2 (decision 3′).** The finite residue polynomial. -/
def resFinP (inp : AlgInput) : PQ :=
  let hw := hermP inp.C (gP inp)
  let V := hw.r.d
  let a := aCoords inp.C.n hw.r hw.t
  interpMonic (inp.C.n * V.natDegree) (rFinAt inp.C V a)

/-- **P4-D4 (decision 3′).** The residue polynomial at infinity. -/
def resInfP (inp : AlgInput) : PQ :=
  let ρ := rhoP inp.C (hermP inp.C (gP inp)).r
  interpMonic inp.C.n fun z =>
    (resL (coeffL (topB inp.C)) (coeffL (pC z - ρ)) inp.C.n (inp.C.n - 1)).coeff 0

/-- **P4-D5.** Residue-free: both polynomials are monomials. -/
def resZeroP (inp : AlgInput) : Bool := Risch.AlgC.M1.isMonoZ (resFinP inp) && Risch.AlgC.M1.isMonoZ (resInfP inp)

/-- **P4-D5.** Rational residues: every irreducible factor of both polynomials is linear. -/
def resRatP (inp : AlgInput) : Bool :=
  (factorQ (resFinP inp)).all (fun fe => fe.1.natDegree == 1) &&
    (factorQ (resInfP inp)).all fun fe => fe.1.natDegree == 1

/-! ### `resL` is Mathlib's resultant -/

section Spec

open Polynomial

local notation "tp" => CPolynomial.toPoly

theorem toMat_sylL (f g : List PQ) (m n : ℕ) :
    toMat (sylL f g m n) (m + n) = Polynomial.sylvester (toPolyY f) (toPolyY g) m n := by
  ext i j
  rw [toMat, Matrix.of_apply, Polynomial.sylvester, Matrix.of_apply]
  have hi : (i : ℕ) < m + n := i.2
  have hj : (j : ℕ) < m + n := j.2
  simp only [mget, sylL, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · rw [Fin.addCases_left]
    simp only [Fin.coe_castAdd, j₁.2, ↓reduceIte, Set.mem_Icc]
    split_ifs <;> simp [coeff_toPolyY, lget, List.getD_eq_getElem?_getD]
  · rw [Fin.addCases_right]
    simp only [Fin.coe_natAdd, show ¬ (m + (j₁ : ℕ) < m) by omega, ↓reduceIte, Set.mem_Icc,
      Nat.add_sub_cancel_left]
    split_ifs <;> simp [coeff_toPolyY, lget, List.getD_eq_getElem?_getD]

/-- **`resL` computes Mathlib's resultant.** -/
theorem toPoly_resL (f g : List PQ) (m n : ℕ) :
    tp (resL f g m n) = Polynomial.resultant (toPolyY f) (toPolyY g) m n := by
  rw [resL, toPoly_mdet, toMat_sylL]; rfl

theorem toPolyY_fList' (C : Curve) (hv : C.low.length = C.n) : toPolyY (fList C) = C.toPoly :=
  Risch.AlgC.M4.PB.toPolyY_fList C hv

theorem natDegree_toPolyY_lt (u : List PQ) (n : ℕ) (hu : u.length ≤ n) (hn : 0 < n) :
    (toPolyY u).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_toPolyY, lget, List.getD_eq_default _ _ (by omega)]; rfl

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `a(α, β) = Σₖ aₖ(α)βᵏ`. -/
noncomputable def aEval (n : ℕ) (a : List PQ) (α β : Ck) : Ck :=
  ∑ k ∈ Finset.range n, (tp (lget a k)).eval₂ (algebraMap ℚ Ck) α * β ^ k

/-- **The inner resultant at `x = α`:** `Res_y(F, z − a)(α) = ∏_{F(α, β) = 0} (z − a(α, β))`. -/
theorem inner_eval (C : Curve) (hv : C.low.length = C.n) (hn : 0 < C.n) (a : List PQ) (z : ℚ) (α : Ck) :
    (tp (resL (fList C) (zMinus C.n a z) C.n (C.n - 1))).eval₂ (algebraMap ℚ Ck) α =
      ((((FCk Ck C).map (evalRingHom α)).roots).map fun β => (algebraMap ℚ Ck z - aEval C.n a α β)).prod := by
  set φ : ℚ[X] →+* Ck := eval₂RingHom (algebraMap ℚ Ck) α
  have hF : (toPolyY (fList C)).map φ = (FCk Ck C).map (evalRingHom α) := by
    rw [toPolyY_fList' C hv, FCk, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun q => ?_
    simp [φ, eval_map]
  have hm : ((FCk Ck C).map (evalRingHom α)).Monic := (FCk_monic Ck C).map _
  have hdeg : ((FCk Ck C).map (evalRingHom α)).natDegree = C.n := by
    rw [(FCk_monic Ck C).natDegree_map, FCk_natDegree Ck C hv]
  have hlen : (zMinus C.n a z).length ≤ C.n := by simp [zMinus]
  rw [toPoly_resL, show (Polynomial.resultant (toPolyY (fList C)) (toPolyY (zMinus C.n a z)) C.n (C.n - 1)).eval₂
    (algebraMap ℚ Ck) α = φ (Polynomial.resultant (toPolyY (fList C)) (toPolyY (zMinus C.n a z)) C.n (C.n - 1)) from rfl,
    ← Polynomial.resultant_map_map, hF]
  have key := Polynomial.resultant_eq_prod_eval ((FCk Ck C).map (evalRingHom α)) ((toPolyY (zMinus C.n a z)).map φ)
    (C.n - 1) (natDegree_map_le.trans (natDegree_toPolyY_lt _ _ hlen hn)) (IsAlgClosed.splits _)
  rw [hdeg, hm.leadingCoeff, one_pow, one_mul] at key
  rw [key]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [eval_map, toPolyY, eval₂_finsetSum]
  have hl : (zMinus C.n a z).length = C.n := by simp [zMinus]
  rw [hl, aEval]
  obtain ⟨n', hn'⟩ : ∃ n', C.n = n' + 1 := ⟨C.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, zMinus, lget, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, ↓reduceIte, pow_zero, mul_one]
  have hterm : ∀ i ∈ Finset.range n', φ (tp (((List.range (n' + 1)).map fun k =>
      (if k = 0 then pC z else 0) - a[k]?.getD 0)[i + 1]?.getD 0)) * β ^ (i + 1) =
      -(eval₂ (algebraMap ℚ Ck) α (tp (a[i + 1]?.getD 0)) * β ^ (i + 1)) := fun i hi => by
    rw [List.getElem?_map, List.getElem?_range (by simp at hi; omega)]
    simp [φ, CPolynomial.toPoly_sub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  simp only [CPolynomial.toPoly_sub, pC, CPolynomial.C_toPoly, map_sub, φ, coe_eval₂RingHom, eval₂_C]
  ring

end Spec

end Risch.AlgC.M4.P4
