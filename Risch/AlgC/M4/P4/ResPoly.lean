import Risch.AlgC.M4.P4.InfSer
import Risch.AlgC.M1.ResZero
import Risch.Fac.Defs
import Risch.GC.DetGE

/-!
# ADR 0062 P4-D2, P4-D4, P4-D5 (decision 3′): the residue polynomials by resultants, and the routing tests

- `sylL`: Mathlib's `Polynomial.sylvester` as a list matrix; `resL` its `mdet`.
- **P4-D2** `resFinP`: `R_fin(Z) = Res_x(V, Res_y(F, Z − a))`, `a = G·t mod V` (`hermP`'s remainder `G/V` on `gP`, its
  Bézout pair `s·V + t·V′ = 1`), interpolated in `Z` through its values at `0, …, D − 1` (`D = n·deg V`, monic).
- **P4-D4** `resInfP`: `R_∞(Z) = Res_Y(topF, Z − ρ)` (`ρ = rhoP`), interpolated the same way (`D = n`).
- **P4-D5** `resZeroP`, `resRatP`.
-/

namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P3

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

/-! ### `resL` is Mathlib's resultant -/

section Res0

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
    simp only [Fin.val_castAdd, j₁.2, ↓reduceIte, Set.mem_Icc]
    split_ifs <;> simp [coeff_toPolyY, lget, List.getD_eq_getElem?_getD]
  · rw [Fin.addCases_right]
    simp only [Fin.val_natAdd, show ¬ (m + (j₁ : ℕ) < m) by omega, ↓reduceIte, Set.mem_Icc,
      Nat.add_sub_cancel_left]
    split_ifs <;> simp [coeff_toPolyY, lget, List.getD_eq_getElem?_getD]

/-- **`resL` computes Mathlib's resultant.** -/
theorem toPoly_resL (f g : List PQ) (m n : ℕ) :
    tp (resL f g m n) = Polynomial.resultant (toPolyY f) (toPolyY g) m n := by
  rw [resL, toPoly_mdet, toMat_sylL]; rfl

theorem toPolyY_coeffL (p : PQ) : toPolyY (coeffL p) = (tp p).map Polynomial.C := by
  ext1 i
  rw [coeff_toPolyY, coeff_map, coeffL, lget, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < p.natDegree + 1
  · rw [List.getElem?_range hi, Option.map_some, Option.getD_some, pC, CPolynomial.C_toPoly,
      CPolynomial.coeff_toPoly]
  · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none, CPolynomial.toPoly_zero,
      coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega), map_zero]

/-- The outer resultant of constant-coefficient lists is the resultant over `ℚ`. -/
theorem resL_coeffL (p q : PQ) (m n : ℕ) :
    (resL (coeffL p) (coeffL q) m n).coeff 0 = Polynomial.resultant (tp p) (tp q) m n := by
  rw [CPolynomial.coeff_toPoly, toPoly_resL, toPolyY_coeffL, toPolyY_coeffL, Polynomial.resultant_map_map, coeff_C_zero]

end Res0

/-! ### §2.26.2 (signed off 2026-12-10): the outer resultant by Gaussian elimination, by `csimp` -/

/-- **P4-D2b.** `rFinAt` with the outer resultant by `resGE` (Gaussian elimination, `O(k³)`) in place of `mdet`'s
Laplace expansion (`k!`). Compiled code uses it through `rFinAt_eq_rFinAtQ`. -/
def rFinAtQ (C : Curve) (V : PQ) (a : List PQ) (z : ℚ) : ℚ :=
  let N := resL (fList C) (zMinus C.n a z) C.n (C.n - 1)
  resGE V.coeff N.coeff V.natDegree N.natDegree

/-- **§2.26.2.** `rFinAt = rFinAtQ`, used by the compiler (`csimp`) in `resFinP` and everything that calls it. -/
@[csimp] theorem rFinAt_eq_rFinAtQ : @rFinAt = @rFinAtQ := by
  funext C V a z
  have hc : ∀ p : PQ, p.coeff = (CPolynomial.toPoly p).coeff := fun p => funext (CPolynomial.coeff_toPoly p)
  simp only [rFinAt, rFinAtQ, resL_coeffL, hc, resGE_eq]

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

/-! ### `resL` is Mathlib's resultant (continued) -/

section Spec

open Polynomial

local notation "tp" => CPolynomial.toPoly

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

/-- **Interpolation.** A monic `P` of degree `D` over `Ck` taking the sampled values at `0, …, D − 1` is the image of
`interpMonic D val`. -/
theorem interpMonic_map (D : ℕ) (val : ℚ → ℚ) (P : Ck[X]) (hP : P.Monic) (hPd : P.natDegree = D)
    (hv : ∀ i < D, P.eval ((i : ℕ) : Ck) = algebraMap ℚ Ck (val (i : ℚ))) :
    (tp (interpMonic D val)).map (algebraMap ℚ Ck) = P := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) (Finset.range D) := fun a _ b _ h => Nat.cast_injective h
  set I := Lagrange.interpolate (Finset.range D) (fun i : ℕ => (i : ℚ)) (fun i => val (i : ℚ) - (i : ℚ) ^ D)
  have hI : tp (interpMonic D val) = X ^ D + I := by
    rw [interpMonic, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, pX, CPolynomial.X_toPoly,
      CompPoly.CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  have hIdeg : I.degree < D := by
    have := Lagrange.degree_interpolate_lt (s := Finset.range D) (v := fun i : ℕ => (i : ℚ))
      (fun i => val (i : ℚ) - (i : ℚ) ^ D) hinj
    rwa [Finset.card_range] at this
  set Q := (tp (interpMonic D val)).map (algebraMap ℚ Ck)
  have hQ : Q = X ^ D + I.map (algebraMap ℚ Ck) := by
    show (tp (interpMonic D val)).map (algebraMap ℚ Ck) = _
    rw [hI, Polynomial.map_add, Polynomial.map_pow, map_X]
  -- `Q − P` has degree `< D`
  have hlt : (Q - P).degree < ((Finset.range D).image fun i : ℕ => (i : Ck)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have h1 : (Q - P) = I.map (algebraMap ℚ Ck) - (P - X ^ D) := by rw [hQ]; ring
    rw [h1]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · rw [degree_map]; exact hIdeg
    · by_cases hD : D = 0
      · subst hD
        rw [Polynomial.eq_one_of_monic_natDegree_zero hP hPd, pow_zero, sub_self, degree_zero]
        exact WithBot.bot_lt_coe _
      · have := Polynomial.degree_sub_lt_left (p := P) (q := X ^ D)
          (by rw [degree_X_pow, degree_eq_natDegree hP.ne_zero, hPd]) hP.ne_zero
          (by rw [hP.leadingCoeff, leadingCoeff_X_pow])
        rwa [degree_eq_natDegree hP.ne_zero, hPd] at this
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq _ hlt fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_range] at hi
  rw [hv i hi, Polynomial.eval_natCast_map, hI, eval_add, eval_pow, eval_X]
  rw [Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.2 hi)]
  ring

/-- **`R_fin(z)` over `Ck`:** `∏_{V(α)=0} ∏_{F(α,β)=0} (z − a(α, β))`. -/
theorem rFinAt_map (C : Curve) (hv : C.low.length = C.n) (hn : 0 < C.n) (V : PQ) (hVm : (tp V).Monic)
    (a : List PQ) (z : ℚ) :
    algebraMap ℚ Ck (rFinAt C V a z) = ((((tp V).map (algebraMap ℚ Ck)).roots).map fun α =>
      ((((FCk Ck C).map (evalRingHom α)).roots).map fun β => (algebraMap ℚ Ck z - aEval C.n a α β)).prod).prod := by
  set N := resL (fList C) (zMinus C.n a z) C.n (C.n - 1)
  rw [rFinAt, resL_coeffL, ← Polynomial.resultant_map_map]
  have hdV : V.natDegree = ((tp V).map (algebraMap ℚ Ck)).natDegree := by
    rw [hVm.natDegree_map, CPolynomial.natDegree_toPoly]
  have key := Polynomial.resultant_eq_prod_eval ((tp V).map (algebraMap ℚ Ck)) ((tp N).map (algebraMap ℚ Ck))
    N.natDegree (by rw [natDegree_map, CPolynomial.natDegree_toPoly]) (IsAlgClosed.splits _)
  rw [(hVm.map _).leadingCoeff, one_pow, one_mul] at key
  rw [hdV, key]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [eval_map, ← inner_eval C hv hn a z α]

/-- `hermP`'s `V` is monic (`g.d ≠ 0`). -/
theorem hermV_monic (C : Curve) (hC : ClassP C) [Fact (Irreducible C.toPolyK)] (gd : PQ) (hgd : gd ≠ 0) :
    (tp (hermV C gd)).Monic := by
  have hS1 := checkDeriv_derivP C hC
  have hE0 : tp (derivP C).E ≠ 0 := tp_ne (Risch.GCInt.checkDeriv_E hS1)
  have hF0 : tp gd * tp (derivP C).E ≠ 0 := mul_ne_zero (tp_ne hgd) hE0
  set R := radP (gd * (derivP C).E)
  have hRt : tp R = Risch.AlgC.M1.SqfPart.sq (tp gd * tp (derivP C).E) := by rw [toPoly_radP, CPolynomial.toPoly_mul]
  have hR0 : tp R ≠ 0 := hRt ▸ (Risch.AlgC.M1.SqfPart.squarefree_sq hF0).ne_zero
  have hVt : tp (hermV C gd) = Polynomial.C (tp R).leadingCoeff⁻¹ * tp R := by
    rw [hermV, CPolynomial.toPoly_mul, pC, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly]
  rw [hVt]
  exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hR0))

/-- The product `∏_{V(α)=0} ∏_{F(α,β)=0} (Z − a(α, β))` over `Ck`. -/
noncomputable def pFin (C : Curve) (V : PQ) (a : List PQ) : Ck[X] :=
  ((((tp V).map (algebraMap ℚ Ck)).roots).map fun α =>
    ((((FCk Ck C).map (evalRingHom α)).roots).map fun β => X - Polynomial.C (aEval C.n a α β)).prod).prod

/-- **P4-D2's specification.** Over `Ck`, `R_fin = ∏_{V(α)=0} ∏_{F(α,β)=0} (Z − a(α, β))`, each point counted with its
multiplicity `e`. -/
theorem resFinP_map (inp : AlgInput) (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) :
    (tp (resFinP inp)).map (algebraMap ℚ Ck) =
      pFin inp.C (hermP inp.C (gP inp)).r.d (aCoords inp.C.n (hermP inp.C (gP inp)).r (hermP inp.C (gP inp)).t) := by
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hn : 0 < inp.C.n := by have := hC.1.1; omega
  set V := (hermP inp.C (gP inp)).r.d
  set a := aCoords inp.C.n (hermP inp.C (gP inp)).r (hermP inp.C (gP inp)).t
  have hVm : (tp V).Monic := hermV_monic inp.C hC inp.den hd
  have hroots : ∀ α : Ck, (((FCk Ck inp.C).map (evalRingHom α)).roots).card = inp.C.n := fun α => by
    rw [IsAlgClosed.card_roots_eq_natDegree, (FCk_monic Ck inp.C).natDegree_map, FCk_natDegree Ck inp.C hv]
  refine interpMonic_map _ _ _ ?_ ?_ fun i _ => ?_
  · refine monic_multiset_prod_of_monic _ _ fun α _ => monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  · rw [pFin, natDegree_multiset_prod_of_monic _ fun f hf => ?_]
    · rw [Multiset.map_map]
      have : ∀ α : Ck, (fun α => ((((FCk Ck inp.C).map (evalRingHom α)).roots).map fun β =>
          X - Polynomial.C (aEval inp.C.n a α β)).prod.natDegree) α = inp.C.n := fun α => by
        simp only
        rw [natDegree_multiset_prod_of_monic _ fun f hf => by
          obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hf; exact monic_X_sub_C _, Multiset.map_map]
        simp [natDegree_X_sub_C, hroots]
      simp only [Function.comp_def, this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
      rw [IsAlgClosed.card_roots_eq_natDegree, hVm.natDegree_map, ← CPolynomial.natDegree_toPoly, mul_comm]
    · obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hf
      exact monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  · rw [pFin, eval_multiset_prod, Multiset.map_map, rFinAt_map inp.C hv hn V hVm a]
    congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp

theorem topB_monic (C : Curve) (hv : C.low.length = C.n) : (tp (topB C)).Monic := by
  rw [Risch.AlgC.M4.PB.toPoly_topB C hv, Monic, leadingCoeff, topF_natDegree C hv, coeff_topF, if_pos (by omega),
    Risch.GC.K.coeff_toPoly_curve _ hv, if_pos rfl, Nat.sub_self, coeff_one_zero]

theorem natDegree_amod_lt (C : Curve) (hv : C.low.length = C.n) (hn : 0 < C.n) (p : PQ) :
    (tp (amod C p)).natDegree ≤ C.n - 1 := by
  have hm := topB_monic C hv
  have hdeg : (tp (topB C)).natDegree = C.n := by rw [Risch.AlgC.M4.PB.toPoly_topB C hv, topF_natDegree C hv]
  rw [amod, Risch.GC.toPoly_mod_monic hm, Polynomial.mod_def, hm.leadingCoeff, inv_one, Polynomial.C_1, mul_one]
  by_cases h0 : tp p %ₘ tp (topB C) = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  · have := natDegree_modByMonic_lt (tp p) hm (fun h => by rw [h, natDegree_one] at hdeg; omega)
    omega

theorem natDegree_rhoP (C : Curve) (hv : C.low.length = C.n) (hn : 0 < C.n) (r : BElt) :
    (tp (rhoP C r)).natDegree ≤ C.n - 1 := by
  unfold rhoP
  dsimp only
  split_ifs
  · rw [CPolynomial.toPoly_zero, natDegree_zero]; exact Nat.zero_le _
  · exact natDegree_amod_lt C hv hn _

theorem resInfP_eq (inp : AlgInput) : resInfP inp = interpMonic inp.C.n (fun z =>
    (resL (coeffL (topB inp.C)) (coeffL (pC z - rhoP inp.C (hermP inp.C (gP inp)).r)) inp.C.n (inp.C.n - 1)).coeff 0) :=
  rfl

/-- **P4-D4's specification.** Over `Ck`, `R_∞ = ∏_{topF(β)=0} (Z − ρ(β))`. -/
theorem resInfP_map (inp : AlgInput) (hC : ClassP inp.C) :
    (tp (resInfP inp)).map (algebraMap ℚ Ck) =
      ((((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).roots).map fun β =>
        X - Polynomial.C ((tp (rhoP inp.C (hermP inp.C (gP inp)).r)).eval₂ (algebraMap ℚ Ck) β)).prod := by
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hn : 0 < inp.C.n := by have := hC.1.1; omega
  rw [resInfP_eq]
  have hρd0 := natDegree_rhoP inp.C hv hn (hermP inp.C (gP inp)).r
  generalize rhoP inp.C (hermP inp.C (gP inp)).r = ρ at hρd0 ⊢
  have hρd := hρd0
  have hT := Risch.AlgC.M4.PB.toPoly_topB inp.C hv
  have hTm : (topF inp.C.n inp.C.toPoly).Monic := hT ▸ topB_monic inp.C hv
  have hTd : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).natDegree = inp.C.n := by
    rw [hTm.natDegree_map, topF_natDegree inp.C hv]
  refine interpMonic_map _ _ _ ?_ ?_ fun i _ => ?_
  · exact monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  · rw [natDegree_multiset_prod_of_monic _ fun f hf => by
      obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hf; exact monic_X_sub_C _, Multiset.map_map]
    simp only [Function.comp_def, natDegree_X_sub_C, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_one]
    rw [IsAlgClosed.card_roots_eq_natDegree, hTd]
  · rw [resL_coeffL, ← Polynomial.resultant_map_map, hT]
    have hg : ((tp (pC (i : ℚ) - ρ)).map (algebraMap ℚ Ck)).natDegree ≤ inp.C.n - 1 := by
      refine natDegree_map_le.trans ?_
      rw [CPolynomial.toPoly_sub, pC, CPolynomial.C_toPoly]
      exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
        (hρd))
    have key := Polynomial.resultant_eq_prod_eval ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck))
      ((tp (pC (i : ℚ) - ρ)).map (algebraMap ℚ Ck)) (inp.C.n - 1) hg (IsAlgClosed.splits _)
    rw [(hTm.map _).leadingCoeff, one_pow, one_mul, hTd] at key
    rw [key, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp [CPolynomial.toPoly_sub, pC, CPolynomial.C_toPoly, eval_map]

end Spec

end Risch.AlgC.M4.P4
