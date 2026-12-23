import Risch.GK.M2.RB.PsiRowK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): a linear block's contribution to a row

Port of `Risch/AlgC/M2/RB/PsiRowQ.lean` over `K` ("linear" means linear over `K`, decision 6): for `Rᵢ = z − r`,
`r ∈ K`, `K(r) = K`, so `R_j` is the minimal polynomial over it of each root `β`, `π_r(β) = −R_{j,d−1}/d` (relative to
`K`, `avgOverK_K_root`), and `psiBlockQ`'s row contribution is `Σ_{R_j(β)=0} βˡ·ψᵢ^{(r)}(π_r(β))` (`blockRowK_Q`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.M2

open Polynomial CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK IntermediateField

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

/-- `0` as the default. -/
local instance instInhabitedKQ : Inhabited K := ⟨0⟩

/-- `K → K(r)` is onto for `r ∈ K`. -/
lemma algebraMap_adjoin_K_surj (r : K) :
    Function.Surjective (algebraMap K (IntermediateField.adjoin K {algebraMap K Ck r})) := by
  rintro ⟨w, hw⟩
  have hbot : IntermediateField.adjoin K {algebraMap K Ck r} = ⊥ :=
    adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ r)
  rw [hbot] at hw
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hw
  exact ⟨q, rfl⟩

/-- **`π_r` (relative to `K`) of a root of a monic irreducible `R_j` over `K`**, `r ∈ K`: the average of its roots. -/
theorem avgOverK_K_root (r : K) (Rj : Poly K) (hm : Rj.leadingCoeff = 1) (hirr : Irreducible (tp Rj))
    (β : Ck) (hβ : (tp Rj).eval₂ (algebraMap K Ck) β = 0) :
    avgOverF K (algebraMap K Ck r) β = algebraMap K Ck (-Rj.coeff (Rj.natDegree - 1) / Rj.natDegree) := by
  set E := IntermediateField.adjoin K {algebraMap K Ck r}
  set e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E)
    ⟨(algebraMap K E).injective, algebraMap_adjoin_K_surj r⟩
  have hmon : (tp Rj).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hm]
  have hnat : (tp Rj).natDegree = Rj.natDegree := (CPolynomial.natDegree_toPoly Rj).symm
  have hd : 1 ≤ Rj.natDegree := by rw [← hnat]; exact hirr.natDegree_pos
  have hmin : minpoly E β = (tp Rj).map e.toRingHom := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (hmon.map _)).symm
    · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).2 hirr
      simpa using this
    · rw [aeval_def, eval₂_map]
      have : (algebraMap E Ck).comp e.toRingHom = algebraMap K Ck := RingHom.ext fun _ => rfl
      rw [this, hβ]
  have hnc : (tp Rj).nextCoeff = Rj.coeff (Rj.natDegree - 1) := by
    rw [nextCoeff, hnat, ite_eq_right_iff.2 (fun h0 => absurd h0 (show ¬ Rj.natDegree = 0 by omega))]
    exact (CPolynomial.coeff_toPoly Rj _).symm
  rw [avgOverF, hmin, natDegree_map, nextCoeff_map (f := e.toRingHom) e.injective, hnc, hnat]
  have hc : ((e.toRingHom (Rj.coeff (Rj.natDegree - 1)) : E) : Ck) = algebraMap K Ck (Rj.coeff (Rj.natDegree - 1)) :=
    rfl
  rw [hc, map_div₀, map_neg, map_natCast]

lemma coordAtK_one (r : Ck) (q : K) : coordAtK (K := K) 1 r (algebraMap K Ck q) 0 = q := by
  have hex : ∃ a : Fin 1 → K, algebraMap K Ck q = ∑ j, algebraMap K Ck (a j) * r ^ (j : ℕ) :=
    ⟨fun _ => q, by simp⟩
  unfold coordAtK
  rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true (by norm_num : 0 < 1))]
  have h := Classical.choose_spec hex
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_zero, pow_zero, mul_one,
    Finset.sum_singleton] at h
  exact (algebraMap K Ck).injective h.symm

/-- `psiBlockQ`'s single row. -/
lemma cellK_psiBlockQ [ClassCBase K] (Rj : Poly K) (l : ℕ) (hl : l < Rj.natDegree) :
    cellK (psiBlockQ Rj) 0 l =
      -(((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray[Rj.natDegree - 1]!) /
        (Rj.natDegree : K) *
      (Risch.AlgC.M2.psGen castK ((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
        Rj.natDegree Rj.natDegree)[l]! := by
  unfold cellK psiBlockQ
  simp only []
  rw [getElem!_pos _ 0 (by simp), getElem!_pos _ l (by simp [hl])]
  simp

/-- **Block `i`'s contribution to row `(j, l)`, `Rᵢ` linear over `K`.** -/
theorem blockRowK_Q [ClassCBase K] (Ri Rj : Poly K) (h1 : Ri.natDegree = 1) (hmi : Ri.leadingCoeff = 1)
    (hmj : Rj.leadingCoeff = 1) (hirr : Irreducible (tp Rj)) (c : List (Poly K))
    (hc : ∀ k < Ri.natDegree, (c.getD k 0).natDegree < Ri.natDegree) (l : ℕ) (hl : l < Rj.natDegree) :
    algebraMap K Ck (blockRowK (psiBlockQ Rj) c Ri.natDegree l) =
      ∑ β ∈ rootsZK Ck Rj, β ^ l * ∑ ρ ∈ rootsZK Ck Ri, psiAtK c Ri.natDegree ρ (avgOverF K ρ β) := by
  classical
  set r : K := -Ri.coeff 0
  have hRi : tp Ri = X - Polynomial.C r := by
    have hmon : (tp Ri).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hmi]
    rw [hmon.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly, h1]), ← CPolynomial.coeff_toPoly]
    simp [r, sub_eq_add_neg]
  have hroots : rootsZK Ck Ri = {algebraMap K Ck r} := by
    rw [rootsZK, hRi, Polynomial.map_sub, map_X, Polynomial.map_C, roots_X_sub_C]
    simp
  have harr : ((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff) =
      (List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k := by
    simp [hmj]
  have hd : 1 ≤ Rj.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
  have hpi : -(((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray[Rj.natDegree - 1]!) /
      (Rj.natDegree : K) = -Rj.coeff (Rj.natDegree - 1) / Rj.natDegree := by
    rw [harr, getElem!_pos _ _ (by simp only [List.size_toArray, List.length_map, List.length_range]; omega)]
    simp
  have hc0 : (c.getD 0 0).natDegree = 0 := by have := hc 0 (by omega); omega
  have hcval : ∀ ρ : Ck, cvalK ρ (c.getD 0 0) = algebraMap K Ck ((c.getD 0 0).coeff 0) := fun ρ => by
    rw [cvalK, eq_C_of_natDegree_eq_zero (p := tp (c.getD 0 0)) (by rw [← CPolynomial.natDegree_toPoly]; exact hc0),
      eval₂_C, ← CPolynomial.coeff_toPoly]
  have hps : algebraMap K Ck ((Risch.AlgC.M2.psGen castK
      ((List.range (Rj.natDegree + 1)).map fun k => Rj.coeff k / Rj.leadingCoeff).toArray
        Rj.natDegree Rj.natDegree)[l]!) = Risch.AlgC.M2.psumR ((tp Rj).map (algebraMap K Ck)) l := by
    have := psK_cast (Ck := Ck) Rj hmj Rj.natDegree l hl
    rw [show (psK Rj Rj.natDegree).getD l 0 = (psK Rj Rj.natDegree)[l]! by
      rw [Array.getElem!_eq_getD]; rfl] at this
    exact this
  rw [blockRowK, h1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_mod, Nat.zero_div, mul_one]
  rw [cellK_psiBlockQ Rj l hl, hpi, map_mul, map_mul, hps, hroots]
  simp only [Finset.sum_singleton]
  have hstep : ∀ β ∈ rootsZK Ck Rj, β ^ l * psiAtK c 1 (algebraMap K Ck r) (avgOverF K (algebraMap K Ck r) β) =
      β ^ l * (algebraMap K Ck ((c.getD 0 0).coeff 0) *
        algebraMap K Ck (-Rj.coeff (Rj.natDegree - 1) / Rj.natDegree)) := by
    intro β hβ
    have hRj0 : Rj ≠ 0 := ne_zero_of_lcK hmj
    rw [avgOverK_K_root r Rj hmj hirr β ((mem_rootsZK hRj0 β).1 hβ), psiAtK]
    simp only [Finset.range_one, Finset.sum_singleton, hcval, coordAtK_one]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, sum_rootsZK_pow Rj hirr]
  ring

end Risch.GK.M2
