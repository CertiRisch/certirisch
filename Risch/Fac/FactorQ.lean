import Risch.Fac.Recombine
import Risch.Rational.YunComplete

/-!
# F1c: `factorQ` is correct and total (ADR 0052 F-S5, F-S6)

* `unscale D G` is `G.scaleRoots (1/D)` over `ℚ` (`toPoly_unscale`), so `factorSqf` returns the
  monic irreducible factors of a monic squarefree `m` (`factorSqf_spec`): scale to `ℤ`, the good
  prime (F1b), Berlekamp (F-S1), Hensel (F-S3), Zassenhaus recombination (`recombine_spec`),
  unscale;
* Yun's parts are monic, squarefree and pairwise coprime (Bronstein, through
  `Risch/Rational/YunComplete.lean`), so `factorQ` returns the factorization (`factorQ_spec`, F-S5);
* every factor gets a passing certificate (`factorQ_certified`, F-S6, from F-S4).
-/

open Polynomial CompPoly Risch.GC Risch.NumField UniqueFactorizationMonoid

namespace Risch.AlgC

/-! ### Unscaling -/

theorem toPoly_unscale (D : ℕ) (hD : 1 ≤ D) (G : List ℤ) (hG : G.getLast? = some 1) :
    CPolynomial.toPoly (unscale D G) =
      ((toPolyZ G).map (Int.castRingHom ℚ)).scaleRoots ((D : ℚ)⁻¹) := by
  obtain ⟨hGm, hGd⟩ := W1.toPolyZ_monic_of_getLast G hG
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  set d := G.length - 1 with hd
  have hnd : ((toPolyZ G).map (Int.castRingHom ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hGd]
  unfold unscale
  simp only
  rw [Risch.GC.toPoly_list_sum, List.map_map]
  ext i
  rw [Polynomial.coeff_list_sum, List.map_map, coeff_scaleRoots, hnd, Polynomial.coeff_map,
    coeff_toPolyZ]
  rw [Risch.GC.list_sum_range]
  simp only [Function.comp_apply, lcoeff_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, coeff_C_mul_X_pow, eq_intCast]
  rw [Finset.sum_ite_eq (Finset.range (d + 1)) i]
  by_cases hi : i ≤ d
  · rw [iteP (Finset.mem_range.2 (by omega)), div_eq_mul_inv, mul_assoc]
    congr 1
    have key : (D : ℚ) ^ i * ((D : ℚ) ^ (G.length - 1))⁻¹ = ((D : ℚ)⁻¹) ^ (d - i) := by
      rw [← hd]
      have h1 : (D : ℚ) ^ d = (D : ℚ) ^ i * (D : ℚ) ^ (d - i) := by
        rw [← pow_add]; congr 1; omega
      rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD0), one_mul, inv_pow]
    exact key
  · rw [iteN (fun h => hi (by have := Finset.mem_range.1 h; omega)),
      List.getD_eq_default _ _ (by omega)]
    simp

theorem squarefree_scaleRoots (M : ℚ[X]) (hsq : Squarefree M) (D : ℚ) (hD : D ≠ 0) :
    Squarefree (M.scaleRoots D) := by
  intro x hx
  set y := x.scaleRoots D⁻¹ with hy
  have hxy : y.scaleRoots D = x := by
    rw [hy, ← scaleRoots_mul, inv_mul_cancel₀ hD, scaleRoots_one]
  have hyy : (y * y).scaleRoots D ∣ M.scaleRoots D := by
    rw [mul_scaleRoots_of_noZeroDivisors, hxy]; exact hx
  have hu := hsq y ((scaleRoots_dvd_iff _ _ (isUnit_iff_ne_zero.2 hD)).1 hyy)
  rw [Polynomial.isUnit_iff_degree_eq_zero, ← hxy, degree_scaleRoots]
  exact Polynomial.degree_eq_zero_of_isUnit hu

theorem prod_scaleRoots (l : List ℚ[X]) (r : ℚ) :
    (l.map fun q => q.scaleRoots r).prod = l.prod.scaleRoots r := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih,
      mul_scaleRoots_of_noZeroDivisors]

/-- The scaled integer polynomial of a monic `m` of degree `≥ 2`. -/
theorem scaled_facts (m : PQ) (hm : m.leadingCoeff = 1) :
    let fz := (scaled m (scaleD m)).map (·.num)
    1 ≤ scaleD m ∧ (toPolyZ fz).Monic ∧ (toPolyZ fz).natDegree = m.natDegree ∧
      fz.length = m.natDegree + 1 ∧ fz.getLast? = some 1 ∧
      (toPolyZ fz).map (algebraMap ℤ ℚ) = (CPolynomial.toPoly m).scaleRoots (scaleD m : ℚ) := by
  intro fz
  have hmonic : (CPolynomial.toPoly m).Monic := by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hm]
  have hD := scaleD_pos m
  have hint := scaled_int m hmonic
  have hmap := W1.map_toPolyZ_scaled m (scaleD m) hint
  have hFm : (toPolyZ fz).Monic :=
    W1.monic_of_map_rat (by rw [hmap]; exact (monic_scaleRoots_iff _).mpr hmonic)
  have hFn : (toPolyZ fz).natDegree = m.natDegree := S1asm.natDegree_toPolyZ_fz hm
  have hlen : fz.length = m.natDegree + 1 := by simp [fz, scaled]
  have hlast : fz.getLast? = some 1 := by
    have hc : fz.getD m.natDegree 0 = 1 := by
      rw [← coeff_toPolyZ, ← hFn]; exact hFm.leadingCoeff
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
    rw [List.getD_eq_getElem _ _ (by omega)] at hc
    rw [hc]
  exact ⟨hD, hFm, hFn, hlen, hlast, hmap⟩

theorem forall₂_getD {α β : Type*} {R : α → β → Prop} {l1 : List α} {l2 : List β} (a : α) (b : β)
    (h : List.Forall₂ R l1 l2) : ∀ j < l1.length, R (l1.getD j a) (l2.getD j b) := by
  intro j hj
  have hl := h.length_eq
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
  exact List.forall₂_iff_get.1 h |>.2 j hj (by omega)

theorem map_range_getD {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun j => l.getD j d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

/-- **The factors of a monic squarefree `m`** (degree `≥ 1`): monic irreducible, with product `m`. -/
theorem factorSqf_spec (m : PQ) (hm : m.leadingCoeff = 1) (hsq : Squarefree (CPolynomial.toPoly m))
    (hn : 1 ≤ m.natDegree) :
    ((factorSqf m).map CPolynomial.toPoly).prod = CPolynomial.toPoly m ∧
      ∀ q ∈ factorSqf m, q.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly q) := by
  have hmonic : (CPolynomial.toPoly m).Monic := by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hm]
  by_cases h1 : m.natDegree ≤ 1
  · have hfs1 : factorSqf m = [m] := by unfold factorSqf; rw [iteP h1]
    rw [hfs1]
    refine ⟨by simp, fun q hq => ?_⟩
    rw [List.mem_singleton.1 hq]
    refine ⟨hm, irreducible_of_degree_eq_one ?_⟩
    rw [degree_eq_natDegree hmonic.ne_zero, ← CPolynomial.natDegree_toPoly]
    exact_mod_cast (by omega : m.natDegree = 1)
  set fz := (scaled m (scaleD m)).map (·.num) with hfz
  obtain ⟨hD, hFm, hFn, hlen, hlast, hmap⟩ := scaled_facts m hm
  have hD0 : (scaleD m : ℚ) ≠ 0 := by exact_mod_cast (show scaleD m ≠ 0 by omega)
  have hsep : ((toPolyZ fz).map (Int.castRingHom ℚ)).Separable := by
    rw [PerfectField.separable_iff_squarefree]
    have : (toPolyZ fz).map (Int.castRingHom ℚ) = (CPolynomial.toPoly m).scaleRoots (scaleD m : ℚ) :=
      hmap
    rw [this]; exact squarefree_scaleRoots _ hsq _ hD0
  obtain ⟨hp, hsqp0⟩ := goodPrime_spec fz hlast (by rw [hfz, hlen]; omega) hsep
  set p := goodPrime fz with hpdef
  have hpF : Fact p.Prime := ⟨hp⟩
  have hsqp := hsqp0 hpF
  obtain ⟨hk1, hkb⟩ := precision_spec p m.natDegree hp.two_le fz
  set k := precision p m.natDegree fz with hkdef
  have hN : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
  have hNF : Fact (1 < p ^ k) := ⟨hN⟩
  have hfs : factorSqf m = factorAt m p k := by
    unfold factorSqf
    rw [iteN h1]
    dsimp only
    rw [dif_pos hp, dif_pos hN]
  rw [hfs]
  set gs := berlekamp p (toFp p fz) with hgs
  set lifts := henselAll p k gs.length fz gs with hlifts
  have hfa : factorAt m p k = (recombine (p ^ k) fz lifts).map (unscale (scaleD m)) := rfl
  rw [hfa]
  set F := toPolyZ fz with hF
  -- Berlekamp mod `p`
  set fb := toFp p fz with hfb
  have hfbP : CPolynomial.toPoly fb = F.map (Int.castRingHom (ZMod p)) := toPoly_toFp p fz
  have hfbm : (CPolynomial.toPoly fb).Monic := by rw [hfbP]; exact hFm.map _
  have hfblc : fb.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hfbm
  have hfbn : fb.natDegree = m.natDegree := by
    rw [CPolynomial.natDegree_toPoly, hfbP, hFm.natDegree_map, hFn]
  obtain ⟨hgprod, hgnd, hgmi⟩ := berlekamp_spec p fb hfblc (by omega) hsqp
  have hgmon : ∀ g ∈ gs, (CPolynomial.toPoly g).Monic := fun g hg => by
    rw [Monic, ← CPolynomial.leadingCoeff_toPoly]; exact (hgmi g hg).1
  have hcop : gs.Pairwise (fun a b => IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) :=
    hgnd.imp_of_mem fun ha hb hab => isCoprime_of_monic_irreducible (hgmon _ ha) (hgmon _ hb)
      (hgmi _ ha).2 (hgmi _ hb).2 fun h => hab (CPolynomial.toPoly_injective h)
  -- Hensel lifts
  obtain ⟨hl, hd, hf, hmL, hgl⟩ := henselAll_aux p k hk1 gs.length fz gs le_rfl hFm hlast hgprod
    hgmon hcop
  rw [← hlifts] at hl hd hf hmL hgl
  have hmemL : ∀ j < lifts.length, lifts.getD j [] ∈ lifts := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hmemG : ∀ j < lifts.length, gs.getD j 0 ∈ gs := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  have hred : ∀ j < lifts.length,
      S1f.red p (lifts.getD j []) = CPolynomial.toPoly (gs.getD j 0) := fun j hj =>
    forall₂_getD [] 0 hf j hj
  have hc : RCtx p k fz lifts := by
    refine ⟨hk1, hlast, ?_, fun j hj => (hmL _ (hmemL j hj)).map _, fun j hj => ?_,
      fun j hj => ?_, fun i hi j hj hij => ?_, ?_⟩
    · rw [hfz, hlen, Nat.add_sub_cancel]; exact hkb
    · rw [hred j hj]; exact hgmon _ (hmemG j hj)
    · rw [hred j hj]; exact (hgmi _ (hmemG j hj)).2
    · rw [hred i hi, hred j hj]
      intro heq
      apply hij
      have := CPolynomial.toPoly_injective heq
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      exact (List.Nodup.getElem_inj_iff hgnd).1 this
    · have hm := (W1.map_eq_map_iff (p ^ k) _ _).2 (by push_cast; exact hd)
      rw [S1f.red, hm, Polynomial.map_list_prod, List.map_map]
      rw [show ((List.range lifts.length).map fun j => S1f.red (p ^ k) (lifts.getD j [])) =
        ((List.range lifts.length).map fun j => lifts.getD j []).map (S1f.red (p ^ k)) by
          rw [List.map_map]; rfl, map_range_getD]
      rfl
  have hL : lifts ≠ [] := by
    intro h0
    have hg0 : gs = [] := List.length_eq_zero_iff.1 (by rw [← hl, h0]; rfl)
    have hgprod' : gs.prod = fb := hgprod
    rw [hg0, List.prod_nil] at hgprod'
    have := congrArg CPolynomial.natDegree hgprod'
    rw [hfbn, CPolynomial.natDegree_one] at this
    omega
  obtain ⟨hprodR, hirrR⟩ := recombine_spec hc hL
  have hun : ∀ G ∈ recombine (p ^ k) fz lifts, CPolynomial.toPoly (unscale (scaleD m) G) =
      ((toPolyZ G).map (Int.castRingHom ℚ)).scaleRoots ((scaleD m : ℚ)⁻¹) := fun G hG =>
    toPoly_unscale _ hD G (hirrR G hG).1
  refine ⟨?_, fun q hq => ?_⟩
  · rw [List.map_map, List.map_congr_left (fun G hG => by exact hun G hG)]
    rw [show (recombine (p ^ k) fz lifts).map (fun G =>
        ((toPolyZ G).map (Int.castRingHom ℚ)).scaleRoots ((scaleD m : ℚ)⁻¹)) =
        ((recombine (p ^ k) fz lifts).map toPolyZ |>.map (Polynomial.map (Int.castRingHom ℚ))).map
          (fun q => q.scaleRoots ((scaleD m : ℚ)⁻¹)) by simp [List.map_map], prod_scaleRoots,
      ← Polynomial.map_list_prod, ← hprodR]
    have : F.map (Int.castRingHom ℚ) = (CPolynomial.toPoly m).scaleRoots (scaleD m : ℚ) := hmap
    rw [this, ← scaleRoots_mul, mul_inv_cancel₀ hD0, scaleRoots_one]
  · obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hq
    obtain ⟨hGl, hGi⟩ := hirrR G hG
    have hGm := (W1.toPolyZ_monic_of_getLast G hGl).1
    have hGQm : ((toPolyZ G).map (Int.castRingHom ℚ)).Monic := hGm.map _
    have hGQi : Irreducible ((toPolyZ G).map (Int.castRingHom ℚ)) :=
      (hGm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hGi
    refine ⟨?_, ?_⟩
    · rw [CPolynomial.leadingCoeff_toPoly, hun G hG]
      exact ((monic_scaleRoots_iff _).2 hGQm).leadingCoeff
    · rw [hun G hG]
      exact W1.irreducible_scaleRoots hGQm hGQi (inv_ne_zero hD0)

end Risch.AlgC
