import Risch.AlgC.M1.HermExist
import Risch.Linear.Solve
import Risch.Linear.SolveF
import Risch.Rational.HermiteReduce
import Mathlib.RingTheory.Polynomial.Radical

/-!
# ADR 0054 stage P4 (M1⁰): the Hermite producer (M1-D12, M1-S7)

`hermOf`: common denominators `Hd = g.d`, `Rd` = the squarefree part of `g.d·T` (`hermDen`), and for
each coordinate `k` the Horowitz system for `D_k h = h′ + (kT′/(nT))h`, solved by `Risch/Linear`'s
`solve` (`hermCoord`); the polynomial part goes into the remainder. `hermCoord_spec`: the solution
satisfies `Φ(H, R) = A·Rd` (`mulVec_eq_hermL`, consistency from `hermL_surjective`).
`checkHerm_hermOf` (M1-S7, verbatim) follows with `phiL_clear`; `r.d` is squarefree, so its
Bézout pair from `normXgcd` is exact.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5

/-- The common denominators and the exact quotients: `Hd = g.d`, `Rd` the squarefree part of
`g.d·T`, `Z = Hd′·Rd/Hd`, `Y = T′·Rd/T`. -/
def hermDen (C : Curve) (gd : PQ) : PQ × PQ × PQ × PQ :=
  match superF C with
  | some T =>
    let F := gd * T
    let Rd := F / (CPolynomial.normXgcd F (CPolynomial.derivative F)).1
    (gd, Rd, CPolynomial.derivative gd * Rd / gd, CPolynomial.derivative T * Rd / T)
  | none => (1, 1, 0, 0)

/-- Horowitz's numerator `Φ(H, R)`. -/
def phiP (n k : ℕ) (Hd Rd Z Y H R : PQ) : PQ :=
  CPolynomial.derivative H * Rd - H * Z + pC ((k : ℚ) / n) * (H * Y) + R * Hd

/-- The producer's column `c`. -/
def hcol (n k : ℕ) (Hd Rd Z Y : PQ) (c : ℕ) : PQ :=
  if c < Hd.natDegree then phiP n k Hd Rd Z Y (pX ^ c) 0
  else phiP n k Hd Rd Z Y 0 (pX ^ (c - Hd.natDegree))

/-- One coordinate's Hermite reduction: `(H_k, R_k)` from the solved Horowitz system and the
polynomial part `S·Rd`. -/
def hermCoord (n k : ℕ) (Hd Rd Z Y A : PQ) : PQ × PQ :=
  let h := Hd.natDegree
  let q := Rd.natDegree
  let N := A * Rd
  let S := N / (Hd * Rd)
  let Rem := N - S * (Hd * Rd)
  let Mx : Matrix (Fin (h + q)) (Fin (h + q)) ℚ := Matrix.of fun r c => (hcol n k Hd Rd Z Y c).coeff r
  let u : Fin (h + q) → ℚ := fun r => Rem.coeff r
  match Risch.Linear.solveF (h + q) (h + q) Mx u with
  | .inl x =>
    let x' (c : ℕ) : ℚ := if hc : c < h + q then x ⟨c, hc⟩ else 0
    (((List.range h).map fun c => pC (x' c) * pX ^ c).sum,
      ((List.range q).map fun c => pC (x' (h + c)) * pX ^ c).sum + S * Rd)
  | .inr _ => (0, A)

/-- **M1-D12. Diagonal Hermite reduction** (Trager App. A), computed. -/
def hermOf (C : Curve) (g : BElt) : HermW :=
  let D := hermDen C g.d
  let cs := (List.range C.n).map fun k => hermCoord C.n k D.1 D.2.1 D.2.2.1 D.2.2.2 (lget g.c k)
  let bz := CPolynomial.normXgcd D.2.1 (CPolynomial.derivative D.2.1)
  ⟨⟨cs.map (·.1), D.1⟩, ⟨cs.map (·.2), D.2.1⟩, bz.2.1, bz.2.2⟩


section Bridge

open Polynomial

local notation "tp" => CPolynomial.toPoly

lemma toPoly_phiP (n k : ℕ) (Hd Rd Z Y H R : PQ) :
    tp (phiP n k Hd Rd Z Y H R) = SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y) (tp H, tp R) := by
  rw [SqfPart.phiL_apply, phiP]
  simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, pC, CPolynomial.C_toPoly]

lemma coeff_polyOf (h : ℕ) (v : Fin h → ℚ) (c : ℕ) :
    (SqfPart.polyOf h v).coeff c = if hc : c < h then v ⟨c, hc⟩ else 0 := by
  split_ifs with hc
  · have := congrFun ((degreeLTEquiv ℚ h).apply_symm_apply v) ⟨c, hc⟩
    simpa [degreeLTEquiv, SqfPart.polyOf] using this
  · have hm := mem_degreeLT.1 (SqfPart.polyOf_mem h v)
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hm (by exact_mod_cast (by omega : h ≤ c)))

lemma polyOf_eq_sum (h : ℕ) (v : Fin h → ℚ) :
    SqfPart.polyOf h v = ∑ c : Fin h, Polynomial.C (v c) * X ^ (c : ℕ) := by
  ext j
  rw [coeff_polyOf, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb => if_neg (fun h' => hb (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
  · symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro h'
    exact hj (h' ▸ b.2)

end Bridge

section Coord

open Polynomial

local notation "tp" => CPolynomial.toPoly

lemma toPoly_pX_pow (c : ℕ) : tp (pX ^ c) = X ^ c := by
  rw [CPolynomial.toPoly_pow, pX, CPolynomial.X_toPoly]

/-- The producer's matrix is `hermL` in coordinates. -/
lemma mulVec_eq_hermL (n k : ℕ) (Hd Rd Z Y : PQ) (x : Fin (Hd.natDegree + Rd.natDegree) → ℚ) :
    (Matrix.of fun (r c : Fin (Hd.natDegree + Rd.natDegree)) =>
        (hcol n k Hd Rd Z Y c).coeff r).mulVec x =
      SqfPart.hermL n k (tp Hd) (tp Rd) (tp Z) (tp Y) Hd.natDegree Rd.natDegree
        (fun i => x (Fin.castAdd _ i), fun j => x (Fin.natAdd _ j)) := by
  funext r
  simp only [SqfPart.hermL, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
    lcoeff_apply, polyOf_eq_sum]
  have hlin : SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y)
      (∑ c : Fin Hd.natDegree, Polynomial.C (x (Fin.castAdd Rd.natDegree c)) * X ^ (c : ℕ),
        ∑ c : Fin Rd.natDegree, Polynomial.C (x (Fin.natAdd Hd.natDegree c)) * X ^ (c : ℕ)) =
      ∑ c : Fin Hd.natDegree, x (Fin.castAdd Rd.natDegree c) • SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y) (X ^ (c : ℕ), 0) +
      ∑ c : Fin Rd.natDegree, x (Fin.natAdd Hd.natDegree c) • SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y) (0, X ^ (c : ℕ)) := by
    rw [show (∑ c : Fin Hd.natDegree, Polynomial.C (x (Fin.castAdd Rd.natDegree c)) * X ^ (c : ℕ),
        ∑ c : Fin Rd.natDegree, Polynomial.C (x (Fin.natAdd Hd.natDegree c)) * X ^ (c : ℕ)) =
        (∑ c : Fin Hd.natDegree, x (Fin.castAdd Rd.natDegree c) • ((X : ℚ[X]) ^ (c : ℕ), (0 : ℚ[X]))) +
        (∑ c : Fin Rd.natDegree, x (Fin.natAdd Hd.natDegree c) • ((0 : ℚ[X]), (X : ℚ[X]) ^ (c : ℕ))) by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Polynomial.smul_eq_C_mul]]
    rw [map_add, map_sum, map_sum]
    simp only [map_smul]
  rw [hlin, coeff_add, finset_sum_coeff, finset_sum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.of_apply, hcol, Fin.coe_castAdd, if_pos c.2, ← CPolynomial.toPoly_coeff,
      toPoly_phiP, toPoly_pX_pow, CPolynomial.toPoly_zero]
    ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.of_apply, hcol, Fin.coe_natAdd, if_neg (show ¬ (Hd.natDegree + (c : ℕ) < Hd.natDegree) by omega),
      Nat.add_sub_cancel_left, ← CPolynomial.toPoly_coeff, toPoly_phiP, toPoly_pX_pow,
      CPolynomial.toPoly_zero]
    ring

end Coord

section Spec

lemma solve_consistent {m : ℕ} (Mx : Matrix (Fin m) (Fin m) ℚ) (u : Fin m → ℚ)
    (h : ∃ x, Mx.mulVec x = u) : ∃ x, Risch.Linear.solveF m m Mx u = .inl x ∧ Mx.mulVec x = u := by
  rw [Risch.Linear.solveF_eq]
  have spec := Risch.Linear.solve_spec m m Mx u
  rcases hs : Risch.Linear.solve m m Mx u with x | y
  · rw [hs] at spec; exact ⟨x, rfl, spec⟩
  · rw [hs] at spec
    obtain ⟨x, hx⟩ := h
    exfalso
    apply spec.2
    rw [← hx, Matrix.dotProduct_mulVec, spec.1, zero_dotProduct]

open Polynomial

local notation "tp" => CPolynomial.toPoly

theorem hermCoord_spec {n k : ℕ} {Hd Rd Z Y : PQ} {T : ℚ[X]} (hn : n ≠ 0) (hkn : k < n)
    (hT : Squarefree T) (hRd : Squarefree (tp Rd)) (hHd : tp Hd ≠ 0)
    (hrad : ∀ V, Prime V → V ∣ tp Hd → V ∣ tp Rd)
    (hZ : tp Hd * tp Z = derivative (tp Hd) * tp Rd) (hY : T * tp Y = derivative T * tp Rd)
    (hZd : (tp Z).natDegree < (tp Rd).natDegree) (hYd : (tp Y).natDegree < (tp Rd).natDegree)
    (A : PQ) :
    SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y)
      (tp (hermCoord n k Hd Rd Z Y A).1, tp (hermCoord n k Hd Rd Z Y A).2) = tp A * tp Rd := by
  have hsurj := SqfPart.hermL_surjective hn hkn hT hRd hHd hrad hZ hY hZd hYd
  rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly] at hsurj
  set h := Hd.natDegree with hh
  set q := Rd.natDegree with hq
  obtain ⟨N, hN⟩ : ∃ N, N = A * Rd := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = A * Rd / (Hd * Rd) := ⟨_, rfl⟩
  obtain ⟨Rem, hRem⟩ : ∃ Rem, Rem = A * Rd - A * Rd / (Hd * Rd) * (Hd * Rd) := ⟨_, rfl⟩
  obtain ⟨⟨v, w⟩, hvw⟩ := hsurj fun r => (tp Rem).coeff r
  obtain ⟨xs, hx, hMx⟩ := solve_consistent
    (Matrix.of fun (r c : Fin (h + q)) => (hcol n k Hd Rd Z Y c).coeff r)
    (fun r => (A * Rd - A * Rd / (Hd * Rd) * (Hd * Rd)).coeff r) ⟨Fin.append v w, by
      have e1 : (fun i => Fin.append v w (Fin.castAdd q i)) = v := funext fun i => Fin.append_left v w i
      have e2 : (fun j => Fin.append v w (Fin.natAdd h j)) = w := funext fun j => Fin.append_right v w j
      rw [mulVec_eq_hermL, e1, e2, hvw, hRem]; funext r; exact CPolynomial.toPoly_coeff _ _⟩
  simp only [hermCoord]
  rw [hx]
  rw [← hRem] at hMx
  rw [← hS]
  have hq1 : 1 ≤ q := by rw [hq, CPolynomial.natDegree_toPoly]; omega
  -- the produced polynomials are `polyOf` of the solution's halves
  have hHp : tp (((List.range h).map fun c => pC (if hc : c < h + q then xs ⟨c, hc⟩ else 0) * pX ^ c).sum) =
      SqfPart.polyOf h (fun i => xs (Fin.castAdd q i)) := by
    rw [Risch.toPoly_list_sum, List.map_map, polyOf_eq_sum, Risch.GC.list_sum_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPoly_mul, pC, CPolynomial.C_toPoly, toPoly_pX_pow,
      dif_pos (show (c : ℕ) < h + q by omega)]
    rfl
  have hRp : tp (((List.range q).map fun c => pC (if hc : h + c < h + q then xs ⟨h + c, hc⟩ else 0) * pX ^ c).sum) =
      SqfPart.polyOf q (fun j => xs (Fin.natAdd h j)) := by
    rw [Risch.toPoly_list_sum, List.map_map, polyOf_eq_sum, Risch.GC.list_sum_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPoly_mul, pC, CPolynomial.C_toPoly, toPoly_pX_pow,
      dif_pos (show h + (c : ℕ) < h + q by omega)]
    rfl
  have hkey := mulVec_eq_hermL n k Hd Rd Z Y xs
  rw [hMx] at hkey
  set Hm := SqfPart.polyOf h (fun i => xs (Fin.castAdd q i))
  set Rm := SqfPart.polyOf q (fun j => xs (Fin.natAdd h j))
  have hdegRem : (tp Rem).natDegree < h + q := by
    have hD0 : (tp Hd * tp Rd).natDegree = h + q := by
      rw [natDegree_mul hHd hRd.ne_zero, hh, hq, CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly]
    have e : tp Rem = tp N % (tp Hd * tp Rd) := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      rw [hRem, hN, CPolynomial.toPoly_sub]
      simp only [CPolynomial.toPoly_mul]
      rw [Risch.Poly.toPoly_div']
      simp only [CPolynomial.toPoly_mul]
      ring
    rw [e]
    have := natDegree_mod_lt (tp N) (q := tp Hd * tp Rd) (by omega)
    omega
  have hdegPhi : (SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y) (Hm, Rm)).natDegree < h + q := by
    have hRm : Rm.natDegree < q := SqfPart.natDegree_polyOf_lt hq1 _
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · have hHm : Hm = 0 := by
        have hm := mem_degreeLT.1 (SqfPart.polyOf_mem h (fun i => xs (Fin.castAdd q i)))
        have hm' : Hm.degree < ((0 : ℕ) : WithBot ℕ) := hm.trans_eq (congrArg _ h0)
        rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff] at hm'
        exact Polynomial.degree_eq_bot.1 hm'
      rw [hHm, SqfPart.phiL_apply]
      simp only [derivative_zero, zero_mul, sub_zero, mul_zero, add_zero, zero_add]
      have := natDegree_mul_le (p := Rm) (q := tp Hd)
      rw [← CPolynomial.natDegree_toPoly] at this; omega
    · exact SqfPart.natDegree_phiL_lt (CPolynomial.natDegree_toPoly Hd).symm
        (CPolynomial.natDegree_toPoly Rd).symm (lt_of_lt_of_eq hZd (by rw [hq, CPolynomial.natDegree_toPoly]))
        (lt_of_lt_of_eq hYd (by rw [hq, CPolynomial.natDegree_toPoly])) (SqfPart.natDegree_polyOf_lt hpos _) hRm
  have hphi : SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y) (Hm, Rm) = tp Rem := by
    ext r
    by_cases hr : r < h + q
    · have := congrFun hkey ⟨r, hr⟩
      simp only [SqfPart.hermL, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
        lcoeff_apply] at this
      rw [← this, CPolynomial.toPoly_coeff]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hHp, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, hRp]
  have hsplit : SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y) (Hm, Rm + tp S * tp Rd) =
      SqfPart.phiL n k (tp Hd) (tp Rd) (tp Z) (tp Y) (Hm, Rm) + tp S * tp Rd * tp Hd := by
    rw [SqfPart.phiL_apply, SqfPart.phiL_apply]; ring
  rw [hsplit, hphi]
  rw [hRem, hS]
  simp only [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul]
  ring

end Spec

section Final

open Polynomial UniqueFactorizationMonoid EuclideanDomain

local notation "tp" => CPolynomial.toPoly

/-- The denominators on G5's curves. -/
lemma hermDen_facts {C : Curve} {T : PQ} (hT : superF C = some T) (hTsq : Squarefree (tp T))
    (hTd : 1 ≤ T.natDegree) {gd : PQ} (hgd : tp gd ≠ 0) :
    let D := hermDen C gd
    D.1 = gd ∧ Squarefree (tp D.2.1) ∧ (∀ V, Prime V → V ∣ tp gd → V ∣ tp D.2.1) ∧
      tp gd * tp D.2.2.1 = derivative (tp gd) * tp D.2.1 ∧
      tp T * tp D.2.2.2 = derivative (tp T) * tp D.2.1 ∧
      (tp D.2.2.1).natDegree < (tp D.2.1).natDegree ∧ (tp D.2.2.2).natDegree < (tp D.2.1).natDegree := by
  intro D
  have hT0 : tp T ≠ 0 := hTsq.ne_zero
  have hF : tp gd * tp T ≠ 0 := mul_ne_zero hgd hT0
  have hRd : tp D.2.1 = SqfPart.sq (tp gd * tp T) := by
    simp only [D, hermDen, hT]
    rw [Risch.Poly.toPoly_div', CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_mul,
      CPolynomial.derivative_toPoly, CPolynomial.toPoly_mul]
    rfl
  have hsq := SqfPart.squarefree_sq hF
  have hrad : ∀ V, Prime V → V ∣ tp gd → V ∣ tp D.2.1 := fun V hV hVg => by
    rw [hRd]; exact SqfPart.prime_dvd_sq hF hV (hVg.trans (dvd_mul_right _ _))
  have hTR : tp T ∣ tp D.2.1 := by
    rw [hRd]; exact SqfPart.dvd_sq_of_squarefree hF hTsq (dvd_mul_left _ _)
  have hR0 : tp D.2.1 ≠ 0 := by rw [hRd]; exact hsq.ne_zero
  -- `gd ∣ gd′·Rd` (`divRadical gd ∣ gd′`, `radical gd ∣ Rd`)
  have hgdR : tp gd ∣ derivative (tp gd) * tp D.2.1 := by
    have h1 : divRadical (tp gd) ∣ derivative (tp gd) := divRadical_dvd_derivative _
    have h2 : radical (tp gd) ∣ tp D.2.1 := by
      rw [radical_dvd_iff_primeFactors_subset hR0]
      intro x hx
      rw [mem_primeFactors] at hx ⊢
      have hxp : Prime x := UniqueFactorizationMonoid.prime_of_normalized_factor x hx
      have hxS := hrad x hxp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hx)
      obtain ⟨y, hy, hxy⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hR0 hxp.irreducible hxS
      have hxn := UniqueFactorizationMonoid.normalize_normalized_factor x hx
      have hyn := UniqueFactorizationMonoid.normalize_normalized_factor y hy
      rw [← hxn, normalize_eq_normalize hxy.dvd hxy.symm.dvd, hyn]; exact hy
    have := mul_dvd_mul h1 h2
    rwa [divRadical_mul_radical] at this
  have hZ : tp gd * tp D.2.2.1 = derivative (tp gd) * tp D.2.1 := by
    simp only [D, hermDen, hT]
    rw [Risch.Poly.toPoly_div', CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly]
    exact EuclideanDomain.mul_div_cancel' hgd (by simpa [D, hermDen, hT] using hgdR)
  have hY : tp T * tp D.2.2.2 = derivative (tp T) * tp D.2.1 := by
    simp only [D, hermDen, hT]
    rw [Risch.Poly.toPoly_div', CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly]
    exact EuclideanDomain.mul_div_cancel' hT0 (dvd_mul_of_dvd_right (by simpa [D, hermDen, hT] using hTR) _)
  have hq : (tp T).natDegree ≤ (tp D.2.1).natDegree := natDegree_le_of_dvd hTR hR0
  have hTd' : 1 ≤ (tp T).natDegree := by rw [← CPolynomial.natDegree_toPoly]; exact hTd
  refine ⟨by simp [D, hermDen, hT], by rw [hRd]; exact hsq, hrad, hZ, hY, ?_, ?_⟩
  · -- `deg Z = deg gd′ + q − deg gd < q`
    by_cases hZ0 : tp D.2.2.1 = 0
    · rw [hZ0, natDegree_zero]; omega
    · have := congrArg natDegree hZ
      rw [natDegree_mul hgd hZ0] at this
      have hd' := natDegree_mul_le (p := derivative (tp gd)) (q := tp D.2.1)
      have := natDegree_derivative_le (tp gd)
      have hpos : derivative (tp gd) ≠ 0 := fun h0 => hZ0 (by
        rw [h0, zero_mul] at hZ; exact (mul_eq_zero.1 hZ).resolve_left hgd)
      have : 1 ≤ (tp gd).natDegree := by
        by_contra h'; apply hpos
        exact derivative_of_natDegree_zero (by omega)
      omega
  · have := congrArg natDegree hY
    by_cases hY0 : tp D.2.2.2 = 0
    · rw [hY0, natDegree_zero]; omega
    · rw [natDegree_mul hT0 hY0] at this
      have := natDegree_mul_le (p := derivative (tp T)) (q := tp D.2.1)
      have := natDegree_derivative_le (tp T)
      omega


lemma mget_derivOf {C : Curve} {T : PQ} (hT : superF C = some T) (i k : ℕ) (hi : i < C.n) (hk : k < C.n) :
    mget (derivOf C).M i k = if i = k then pC ((i : ℕ) : ℚ) * CPolynomial.derivative T else 0 := by
  simp only [derivOf, hT, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hk, Option.map_some, Option.getD_some]

lemma derivOf_E {C : Curve} {T : PQ} (hT : superF C = some T) : (derivOf C).E = pC (C.n : ℚ) * T := by
  simp [derivOf, hT]

/-- **M1-S7, from its inputs** (ADR 0060 S3: generalized in place; `superM1` gave only these): on
`yⁿ = T` with `T` squarefree, the produced Hermite witness passes ADR 0032's check. -/
theorem checkHerm_hermOf_of {C : Curve} {T : PQ} (hT : superF C = some T) (hTsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) [Fact (Irreducible C.toPolyK)] (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivOf C) g (hermOf C g) = true := by
  have hn2 : 2 ≤ C.n := two_le_n_of_superF hT
  have hgd : tp g.d ≠ 0 := fun h0 => hg (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  obtain ⟨hD1, hRsq, hrad, hZ, hY, hZd, hYd⟩ := hermDen_facts hT hTsq hd1 hgd
  set D := hermDen C g.d with hDdef
  have hR0 : tp D.2.1 ≠ 0 := hRsq.ne_zero
  have hRd0 : D.2.1 ≠ 0 := fun h0 => hR0 (by rw [h0, CPolynomial.toPoly_zero])
  -- the Bézout pair of `Rd`
  have hbz : (CPolynomial.normXgcd D.2.1 (CPolynomial.derivative D.2.1)).2.1 * D.2.1 +
      (CPolynomial.normXgcd D.2.1 (CPolynomial.derivative D.2.1)).2.2 * CPolynomial.derivative D.2.1 = 1 := by
    have hb := CPolynomial.normXgcd_bezout D.2.1 (CPolynomial.derivative D.2.1) 0
    simp only [CPolynomial.Bezout] at hb
    rw [← hb]
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one, CPolynomial.derivative_toPoly,
      normalize_eq_one, EuclideanDomain.gcd_isUnit_iff]
    exact (PerfectField.separable_iff_squarefree.2 hRsq)
  have hHk : ∀ k < C.n, lget (hermOf C g).h.c k = (hermCoord C.n k D.1 D.2.1 D.2.2.1 D.2.2.2 (lget g.c k)).1 := by
    intro k hk; simp [hermOf, ← hDdef, lget, List.getD_eq_getElem?_getD, hk]
  have hRk : ∀ k < C.n, lget (hermOf C g).r.c k = (hermCoord C.n k D.1 D.2.1 D.2.2.1 D.2.2.2 (lget g.c k)).2 := by
    intro k hk; simp [hermOf, ← hDdef, lget, List.getD_eq_getElem?_getD, hk]
  unfold checkHerm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨checkDeriv_derivOf_of hT hd1, hg⟩, ?_⟩, ?_⟩, ?_⟩, fun k hk => ?_⟩
  · show D.1 ≠ 0; rw [hD1]; exact hg
  · exact hRd0
  · exact hbz
  · have hn0 : C.n ≠ 0 := by omega
    have hD1' : tp D.1 = tp g.d := by rw [hD1]
    have hspec := hermCoord_spec (n := C.n) (k := k) hn0 hk hTsq hRsq (hD1' ▸ hgd)
      (fun V hV hVd => hrad V hV (hD1' ▸ hVd)) (hD1' ▸ hZ) hY hZd hYd (lget g.c k)
    set Hk := (hermCoord C.n k D.1 D.2.1 D.2.2.1 D.2.2.2 (lget g.c k)).1
    set Rk := (hermCoord C.n k D.1 D.2.1 D.2.2.1 D.2.2.2 (lget g.c k)).2
    have hclear := SqfPart.phiL_clear (k := k) hn0 (hD1' ▸ hZ) hY (tp Hk) (tp Rk)
    rw [hspec] at hclear
    have hsum : ∑ j ∈ Finset.range C.n, lget (hermOf C g).h.c j * mget (derivOf C).M j k =
        Hk * (pC ((k : ℕ) : ℚ) * CPolynomial.derivative T) := by
      rw [Finset.sum_eq_single k]
      · rw [hHk k hk, mget_derivOf hT k k hk hk, if_pos rfl]
      · intro j hj hjk
        rw [mget_derivOf hT j k (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
      · intro h'; exact absurd (Finset.mem_range.2 hk) h'
    show lget g.c k * (D.1 * D.1 * (derivOf C).E * D.2.1) =
      g.d * D.2.1 * dcoord C.n (derivOf C) (hermOf C g).h k + lget (hermOf C g).r.c k *
        (g.d * D.1 * D.1 * (derivOf C).E)
    have hhd : (hermOf C g).h.d = D.1 := rfl
    rw [dcoord, hRk k hk, hHk k hk, derivOf_E hT, Risch.GC.list_sum_range, hsum, hhd]
    apply CPolynomial.toPoly_injective
    rw [show g.d = D.1 from hD1.symm]
    simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_add, CPolynomial.toPoly_sub,
      CPolynomial.derivative_toPoly, pC, CPolynomial.C_toPoly, map_natCast]
    linear_combination (CPolynomial.toPoly D.1) * hclear


/-- **M1-S7 (P4 complete).** On G5's curves the produced Hermite witness passes ADR 0032's check
(`g = h′ + r`, `r.d` squarefree). -/
theorem checkHerm_hermOf (C : Curve) (h : superM1 C = true) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivOf C) g (hermOf C g) = true := by
  obtain ⟨T, hT, hTsq⟩ := squarefree_of_superM1 h
  obtain ⟨T', hT', -, hd2, -⟩ := infData_facts h
  rw [hT] at hT'; obtain rfl := Option.some.inj hT'
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf C h)⟩
  exact checkHerm_hermOf_of hT hTsq (by omega) g hg
end Final

end Risch.AlgC.M1
