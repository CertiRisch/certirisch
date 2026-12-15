import Risch.GC.C3.Lemma1

/-!
# ADR 0065 C3-S6: Trager's Hermite reduction on C1's basis always passes `checkHerm`

P3's H5–H7 (`M4/P3/HermProof.lean`) with the basis `B` in place of the power basis: `vvalB`, `deriv_vvalB`,
`loop_valB`, `checkHerm_of_valB` (the converse of `herm_sound`, by the independence of `B`), and the top level
**`checkHerm_hermC`**, from S1 (`checkDeriv_derivC`), S2 (`squarefree_derivC_E`) and S5 (`det_coprime_C`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C3

open Polynomial Risch.GC CompPoly Risch.GCInt Risch.AlgC.M4.P3
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3h (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

section Val

variable (B) in
/-- `Σᵢ Xᵢ bᵢ / V^m`. -/
noncomputable def vvalB (V : PQ) (X : List PQ) (m : ℕ) : FF C := BElt.val C B ⟨X, V ^ m⟩

lemma vvalB_eq (V : PQ) (X : List PQ) (m : ℕ) :
    vvalB (C := C) B V X m = (∑ i ∈ Finset.range C.n, ιA (tp (lget X i)) * bE C B i) * (ιA (tp V) ^ m)⁻¹ := by
  rw [vvalB, BElt.val, CPolynomial.toPoly_pow, map_pow]

/-- **H5 on `B`.** `(X/V^k)′ = S/V^{k+1}` for `k ≥ 1`, `T·E = V`. -/
theorem deriv_vvalB {w : DerivW} (hw : checkDeriv C B w = true) (V T : PQ) (hV : V ≠ 0)
    (hTE : tp T * tp w.E = tp V) (k : ℕ) (hk : 1 ≤ k) (X : List PQ) :
    (vvalB (C := C) B V X k)′ = vvalB (C := C) B V (stepS C.n V T w.M k X) (k + 1) := by
  have hE := checkDeriv_E hw
  have hVk : V ^ k ≠ 0 := fun h => by
    have := congrArg CPolynomial.toPoly h
    rw [CPolynomial.toPoly_pow, CPolynomial.toPoly_zero] at this
    exact hV (CPolynomial.toPoly_injective (by rw [pow_eq_zero_iff (by omega)] at this; rw [this,
      CPolynomial.toPoly_zero]))
  have h1 := deriv_val hw ⟨X, V ^ k⟩ hVk
  have hE0 : ιA (tp w.E) ≠ 0 := ιA_ne hE
  have hV0 : ιA (tp V) ≠ 0 := ιA_ne hV
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hd : ∀ i ∈ Finset.range C.n, tp (dcoord C.n w ⟨X, V ^ (k' + 1)⟩ i) =
      tp V ^ k' * tp w.E * tp (lget (stepS C.n V T w.M (k' + 1) X) i) := fun i hi => by
    rw [tp_dcoord, lget_stepS _ _ _ _ _ _ (Finset.mem_range.1 hi)]
    simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
      CPolynomial.derivative_toPoly, toPoly_list_sum, List.map_map, Function.comp_def, pC, CPolynomial.C_toPoly,
      Polynomial.derivative_pow]
    rw [list_sum_range]
    simp only [Finset.mul_sum]
    rw [← hTE]
    push_cast
    have hs : ∑ j ∈ Finset.range C.n, (tp T * tp w.E) ^ (k' + 1) * (tp (lget X j) * tp (mget w.M j i)) =
        (tp T * tp w.E) ^ k' * tp w.E * ∑ j ∈ Finset.range C.n, tp T * (tp (lget X j) * tp (mget w.M j i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]; ring
  have h2 : ∑ i ∈ Finset.range C.n, ιA (tp (dcoord C.n w ⟨X, V ^ (k' + 1)⟩ i)) * bE C B i =
      ιA (tp V) ^ k' * ιA (tp w.E) *
        ∑ i ∈ Finset.range C.n, ιA (tp (lget (stepS C.n V T w.M (k' + 1) X) i)) * bE C B i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hd i hi]
    simp only [map_mul, map_pow]; ring
  rw [h2] at h1
  change (BElt.val C B ⟨X, V ^ (k' + 1)⟩)′ = _
  rw [vvalB_eq]
  simp only [CPolynomial.toPoly_pow, map_pow] at h1
  apply mul_left_cancel₀ (mul_ne_zero hE0 (pow_ne_zero 2 (pow_ne_zero (k' + 1) hV0)))
  rw [h1]
  field_simp
  ring

lemma vvalB_split (V : PQ) (hV : V ≠ 0) (A S A' : List PQ) (k : ℕ)
    (h : ∀ i < C.n, tp (lget A i) = tp (lget S i) + tp V * tp (lget A' i)) :
    vvalB (C := C) B V A (k + 1) = vvalB (C := C) B V S (k + 1) + vvalB (C := C) B V A' k := by
  have hV0 : ιA (tp V) ≠ 0 := ιA_ne hV
  rw [vvalB_eq, vvalB_eq, vvalB_eq]
  rw [Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]]
  simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib]
  field_simp
  rw [add_mul]; congr 1
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma vvalB_nil (V : PQ) (k : ℕ) : vvalB (C := C) B V [] k = 0 := by
  rw [vvalB_eq]; simp [lget]

lemma vvalB_ladd (V : PQ) (hV : V ≠ 0) (X H : List PQ) (k : ℕ) :
    vvalB (C := C) B V (ladd X (lscale V H)) (k + 1) = vvalB (C := C) B V X (k + 1) + vvalB (C := C) B V H k := by
  refine vvalB_split V hV _ _ _ k fun i _ => ?_
  rw [lget_ladd, lget_lscale, CPolynomial.toPoly_add, CPolynomial.toPoly_mul]

/-- **H6 on `B` (the loop).** -/
theorem loop_valB {w : DerivW} (hw : checkDeriv C B w = true) (V T : PQ) (hV : V ≠ 0)
    (hTE : tp T * tp w.E = tp V)
    (hsolve : ∀ (k : ℕ), 1 ≤ k → ∀ A : List PQ, ∀ i < C.n,
      tp V ∣ tp (lget A i) - tp (lget (stepS C.n V T w.M k (hermStep C.n V T w.M k A).1) i)) :
    ∀ (K : ℕ) (A : List PQ), vvalB (C := C) B V A (K + 1) =
      (vvalB (C := C) B V (hermLoop C.n V T w.M K A).1 K)′ + vvalB (C := C) B V (hermLoop C.n V T w.M K A).2 1 := by
  intro K
  induction K with
  | zero => intro A; simp only [hermLoop]; rw [vvalB_nil, Derivation.map_zero]; simp
  | succ K ih =>
    intro A
    set st := hermStep C.n V T w.M (K + 1) A with hst
    have hS : ∀ i < C.n, tp (lget A i) = tp (lget (stepS C.n V T w.M (K + 1) st.1) i) + tp V * tp (lget st.2 i) := by
      intro i hi
      obtain ⟨q, hq⟩ := hsolve (K + 1) (by omega) A i hi
      rw [← hst] at hq
      have h2 : lget st.2 i = (lget A i - lget (stepS C.n V T w.M (K + 1) st.1) i) / V := by
        simp [hst, hermStep, stepS, lget, List.getD_eq_getElem?_getD, List.getElem?_range hi]
      rw [h2, Risch.Poly.toPoly_div', CPolynomial.toPoly_sub, hq, mul_div_cancel_left₀ _ (by
        intro h0; exact hV (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))]
      linear_combination hq
    rw [vvalB_split V hV _ _ _ (K + 1) hS, ← deriv_vvalB hw V T hV hTE (K + 1) (by omega) st.1, ih st.2]
    simp only [hermLoop, ← hst]
    rw [vvalB_ladd V hV, Derivation.map_add]
    ring

lemma val_mul_dB (H : BElt) (hH : H.d ≠ 0) :
    H.val C B * ιA (tp H.d) = ∑ k ∈ Finset.range C.n, ιA (tp (lget H.c k)) * bE C B k := by
  rw [BElt.val, mul_assoc, inv_mul_cancel₀ (ιA_ne hH), mul_one]

/-- **The converse of `herm_sound` on `B`:** `g = h′ + r` in `FF C` gives `checkHerm`'s coordinate identities. -/
theorem checkHerm_of_valB (hmax : Risch.GC.K.BasisFacts C B mc) {w : DerivW} (hw : checkDeriv C B w = true)
    (g : BElt) (W : HermW) (hg : g.d ≠ 0) (hH : W.h.d ≠ 0) (hR : W.r.d ≠ 0)
    (hbz : W.s * W.r.d + W.t * CPolynomial.derivative W.r.d = 1)
    (hval : g.val C B = (W.h.val C B)′ + W.r.val C B) :
    checkHerm C B w g W = true := by
  have hE := checkDeriv_E hw
  unfold checkHerm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨hw, hg⟩, hH⟩, hR⟩, hbz⟩, fun k hk => ?_⟩
  set Δ : ℕ → ℚ[X] := fun k => tp (lget g.c k) * (tp W.h.d * tp W.h.d * tp w.E * tp W.r.d) -
    (tp g.d * tp W.r.d * tp (dcoord C.n w W.h k) + tp (lget W.r.c k) * (tp g.d * tp W.h.d * tp W.h.d * tp w.E))
    with hΔ
  have hsum : ∑ i ∈ Finset.range C.n, ιA (Δ i) * bE C B i = 0 := by
    have hd := deriv_val hw W.h hH
    have hg' := val_mul_dB (C := C) (B := B) g hg
    have hr' := val_mul_dB (C := C) (B := B) W.r hR
    simp only [hΔ, map_sub, map_add, map_mul, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have e1 : ∑ i ∈ Finset.range C.n, ιA (tp (lget g.c i)) * (ιA (tp W.h.d) * ιA (tp W.h.d) * ιA (tp w.E) *
        ιA (tp W.r.d)) * bE C B i = ιA (tp W.h.d) * ιA (tp W.h.d) * ιA (tp w.E) * ιA (tp W.r.d) *
        (g.val C B * ιA (tp g.d)) := by
      rw [hg', Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ Finset.range C.n, ιA (tp g.d) * ιA (tp W.r.d) * ιA (tp (dcoord C.n w W.h i)) * bE C B i =
        ιA (tp g.d) * ιA (tp W.r.d) * (ιA (tp w.E) * ιA (tp W.h.d) ^ 2 * (W.h.val C B)′) := by
      rw [hd, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i ∈ Finset.range C.n, ιA (tp (lget W.r.c i)) * (ιA (tp g.d) * ιA (tp W.h.d) * ιA (tp W.h.d) *
        ιA (tp w.E)) * bE C B i = ιA (tp g.d) * ιA (tp W.h.d) * ιA (tp W.h.d) * ιA (tp w.E) *
        (W.r.val C B * ιA (tp W.r.d)) := by
      rw [hr', Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3, hval]; ring
  have hG : ∑ i : Fin C.n, (algebraMap ℚ[X] (RatFunc ℚ) (Δ i)) • bE C B i = 0 := by
    rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun i => ιA (Δ i) * bE C B i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h0 := (Fintype.linearIndependent_iff.1 (Risch.GC.K.bE_indep_of C hmax)) _ hG ⟨k, hk⟩
  have hΔk : Δ k = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by rw [map_zero]; exact h0)
  apply CPolynomial.toPoly_injective
  simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_add]
  exact sub_eq_zero.1 hΔk

end Val

/-- **C3-S6 (C3's totality).** On C1's basis, Trager's Hermite reduction always passes `checkHerm`. -/
theorem checkHerm_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C B (derivC C B) g (hermC C B g) = true := by
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hS1 := checkDeriv_derivC hB
  set w := derivC C B with hw
  have hE0 : tp w.E ≠ 0 := tp_ne (checkDeriv_E hS1)
  have hEsq : Squarefree (tp w.E) := squarefree_derivC_E hB
  set M : Fin C.n → Fin C.n → ℚ[X] := fun i j => tp (mget w.M i j)
  have hM : ∀ i : Fin C.n, ιA (tp w.E) * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k := fun i => by
    rw [derivC_matId hmax i.2, ← Fin.sum_univ_eq_sum_range (fun k => ιA (tp (mget w.M i k)) * bE C B k)]
  have hgd := tp_ne hg
  set F := tp g.d * tp w.E with hF
  have hF0 : F ≠ 0 := mul_ne_zero hgd hE0
  set R := radP (g.d * w.E) with hR
  have hRt : tp R = Risch.AlgC.M1.SqfPart.sq F := by rw [hR, toPoly_radP, CPolynomial.toPoly_mul]
  have hRsq : Squarefree (tp R) := hRt ▸ Risch.AlgC.M1.SqfPart.squarefree_sq hF0
  set V := hermVw w.E g.d with hVdef
  have hVt : tp V = Polynomial.C (tp R).leadingCoeff⁻¹ * tp R := by
    rw [hVdef, hermVw, tp_monicP]
  have hlc : (tp R).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hRsq.ne_zero
  have hVm : (tp V).Monic := hVt ▸ monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hV0 : tp V ≠ 0 := hVm.ne_zero
  have hVne : V ≠ 0 := ne_of_tp hV0
  have hVsq : Squarefree (tp V) := by
    rw [hVt, (associated_unit_mul_left _ _ (isUnit_C.2 (inv_ne_zero hlc).isUnit)).squarefree_iff]; exact hRsq
  have hVcop : IsCoprime (tp V) (derivative (tp V)) := PerfectField.separable_iff_squarefree.2 hVsq
  have hdvdV : ∀ p : ℚ[X], p ∣ tp R → p ∣ tp V := fun p hp => hVt ▸ dvd_mul_of_dvd_right hp _
  have hEV : tp w.E ∣ tp V := hdvdV _ (hRt ▸ Risch.AlgC.M1.SqfPart.dvd_sq_of_squarefree hF0 hEsq (dvd_mul_left _ _))
  set T := V / w.E with hT
  have hTE : tp T * tp w.E = tp V := by
    rw [hT, Risch.Poly.toPoly_div', mul_comm]; exact EuclideanDomain.mul_div_cancel' hE0 hEV
  set K := g.d.natDegree with hK
  have hgV : tp g.d ∣ tp V ^ (K + 1) := dvd_pow_of_primes _ _ hgd hV0
    (fun p hp hpd => hdvdV p (hRt ▸ Risch.AlgC.M1.SqfPart.prime_dvd_sq hF0 hp (dvd_mul_of_dvd_left hpd _)))
    (K + 1) (by rw [hK, CPolynomial.natDegree_toPoly]; omega)
  set A0 := g.c.map fun c => c * (V ^ (K + 1) / g.d) with hA0
  have hsolve : ∀ (k : ℕ), 1 ≤ k → ∀ A : List PQ, ∀ i < C.n,
      tp V ∣ tp (lget A i) - tp (lget (stepS C.n V T w.M k (hermStep C.n V T w.M k A).1) i) := by
    intro k hk A i hi
    refine solve_correct C.n k V T w.M hVm ?_ A i hi
    have hmat : toMat (sysMat C.n k V T w.M) C.n = trMat 1 (tp V) (tp T) M k := by
      refine Matrix.ext fun a b => ?_
      rw [toMat_sysMat, trMat, mul_one]
      congr 1
      by_cases hab : (b : ℕ) = a
      · rw [ite_eq_left hab, ite_eq_left (Fin.ext hab)]
      · rw [ite_eq_right hab, ite_eq_right fun h => hab (congrArg Fin.val h)]
    rw [hmat]
    exact det_coprime_C hB 1 (tp V) (tp T) (tp w.E) hV0 hVcop isCoprime_one_left (by rw [hTE, one_mul]) M hM k hk
  have hloop := loop_valB (C := C) (B := B) hS1 V T hVne hTE hsolve K A0
  have hgA : g.val C B = vvalB (C := C) B V A0 (K + 1) := by
    obtain ⟨q, hq⟩ := hgV
    have hdiv : tp (V ^ (K + 1) / g.d) = q := by
      rw [Risch.Poly.toPoly_div', CPolynomial.toPoly_pow, hq, mul_div_cancel_left₀ _ hgd]
    have hgd0 : algebraMap ℚ[X] (FF C) (tp g.d) ≠ 0 := ιA_ne hg
    have hV0' : algebraMap ℚ[X] (FF C) (tp V) ≠ 0 := ιA_ne hVne
    rw [vvalB_eq, BElt.val]
    simp only [hA0, lget_map_mul, CPolynomial.toPoly_mul, hdiv]
    have hq' : algebraMap ℚ[X] (FF C) q =
        algebraMap ℚ[X] (FF C) (tp V) ^ (K + 1) * (algebraMap ℚ[X] (FF C) (tp g.d))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hgd0, ← map_pow, ← map_mul, mul_comm, ← hq]
    simp only [map_mul, hq']
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hbz := normXgcd_inv (p := V) (q := CPolynomial.derivative V)
    (by rw [CPolynomial.derivative_toPoly]; exact hVcop)
  refine checkHerm_of_valB hmax hS1 g (hermC C B g) hg ?_ hVne ?_ ?_
  · change V ^ K ≠ 0
    exact ne_of_tp (by rw [CPolynomial.toPoly_pow]; exact pow_ne_zero _ hV0)
  · change _ * V + _ * CPolynomial.derivative V = 1
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, CPolynomial.toPoly_one]; exact hbz
  · change g.val C B = (BElt.val C B ⟨(hermLoop C.n V T w.M K A0).1, V ^ K⟩)′ +
      BElt.val C B ⟨(hermLoop C.n V T w.M K A0).2, V⟩
    rw [hgA, hloop]
    have hr : BElt.val C B ⟨(hermLoop C.n V T w.M K A0).2, V⟩ = vvalB (C := C) B V (hermLoop C.n V T w.M K A0).2 1 := by
      rw [vvalB, pow_one]
    rw [hr]; rfl

end Risch.GC.C3
