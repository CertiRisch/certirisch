import Risch.NumField.Irreducible
import Risch.NumField.ModFacComplete
import Risch.GC.Places.Defs

/-!
# Milestone W, W1: the completeness of `checkIrrZ` (ADR 0033's Zassenhaus certificate)

**G-S1** `Risch.G5.checkIrrZ_complete` (signed off by the lead): every monic irreducible
`m ∈ ℚ[z]` has a `ZCert` that `checkIrrZ` accepts; its corollary `Risch.G5.checkIrrQZ_complete`
for `checkIrrQZ` (`Risch/GC/Places/Defs.lean`).

The certificate built (the scope note's steps 1–8): the scale `D` = the product of `m`'s
coefficient denominators (W1a); one pattern prime `p` with `fz mod p` squarefree (W1b); its factors
are the Hensel lifts mod `p^k` (W1e, `liftList`) of `fz mod p`'s monic irreducible factors (W1c),
with Rabin witnesses (W1d); `k` past the Mignotte bound; the exhaustion passes because a zero
remainder would give a monic integer factor of `fz` of degree strictly between `0` and `n` (W1f).
-/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

namespace W1

/-! ## W1a: the scale -/

theorem den_mul_eq_one (q : ℚ) (j : ℤ) : (q * (((q.den : ℤ) * j : ℤ) : ℚ)).den = 1 := by
  have : q * (((q.den : ℤ) * j : ℤ) : ℚ) = ((q.num * j : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this]
  exact Rat.den_intCast _

/-- The product of the coefficient denominators makes every scaled coefficient integral. -/
theorem exists_scale (m : PQ) (hm : (CPolynomial.toPoly m).Monic) :
    ∃ D : ℕ, 1 ≤ D ∧ (scaled m D).all (·.den == 1) = true := by
  set n := m.natDegree with hn
  refine ⟨∏ i ∈ Finset.range (n + 1), (m.coeff i).den,
    Finset.prod_pos fun i _ => (m.coeff i).den_pos, ?_⟩
  set D := ∏ i ∈ Finset.range (n + 1), (m.coeff i).den with hD
  simp only [scaled, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
    beq_iff_eq]
  intro i hi
  rcases Nat.lt_or_ge i n with hlt | hge
  · obtain ⟨j, hj⟩ : (m.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    have : (D : ℚ) ^ (n - i) = (((m.coeff i).den : ℤ) * (j * (D : ℤ) ^ (n - i - 1)) : ℤ) := by
      rw [show n - i = (n - i - 1) + 1 by omega, pow_succ]
      push_cast
      rw [hj]; push_cast; ring
    rw [this]
    exact den_mul_eq_one _ _
  · have hi' : i = n := by omega
    have hc : m.coeff n = 1 := by
      rw [CPolynomial.coeff_toPoly, hn, CPolynomial.natDegree_toPoly, ← leadingCoeff, hm]
    rw [hi', hc, Nat.sub_self, pow_zero, mul_one]
    rfl

/-- `fz` maps to `m.scaleRoots D` over `ℚ` (as in `exists_int_factor`). -/
theorem map_toPolyZ_scaled (m : PQ) (D : ℕ) (hint : (scaled m D).all (·.den == 1) = true) :
    (toPolyZ ((scaled m D).map (·.num))).map (algebraMap ℤ ℚ) =
      (CPolynomial.toPoly m).scaleRoots (D : ℚ) := by
  have hn : m.natDegree = (CPolynomial.toPoly m).natDegree := CPolynomial.natDegree_toPoly m
  have hlen : (scaled m D).length = m.natDegree + 1 := by simp [scaled]
  ext i
  rw [coeff_map, coeff_scaleRoots, coeff_toPolyZ]
  by_cases hi : i < m.natDegree + 1
  · have hi' : i < (scaled m D).length := by rw [hlen]; exact hi
    have hget : (scaled m D)[i] = m.coeff i * (D : ℚ) ^ (m.natDegree - i) := by
      simp [scaled]
    have hden : ((scaled m D)[i]).den = 1 := by
      have := List.all_eq_true.mp hint _ (List.getElem_mem hi')
      simpa using this
    rw [List.getD_eq_getElem _ _ (by simpa using hi')]
    simp only [List.getElem_map, eq_intCast]
    rw [Rat.coe_int_num_of_den_eq_one hden, hget, CPolynomial.coeff_toPoly, hn]
  · rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]
    have : (CPolynomial.toPoly m).coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]

theorem monic_of_map_rat {F : ℤ[X]} (h : (F.map (algebraMap ℤ ℚ)).Monic) : F.Monic := by
  unfold Monic at h ⊢
  rw [leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))] at h
  exact (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h, map_one])

/-- Scaling the roots by a nonzero factor keeps a monic polynomial irreducible (it is inverted by
scaling by the inverse). -/
theorem irreducible_scaleRoots {M : ℚ[X]} (hM : M.Monic) (hirr : Irreducible M) {D : ℚ}
    (hD : D ≠ 0) : Irreducible (M.scaleRoots D) := by
  have hMs := (monic_scaleRoots_iff D).mpr hM
  refine hMs.irreducible_iff_natDegree.mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have h0 := congrArg natDegree h1
    rw [natDegree_scaleRoots, natDegree_one, hM.natDegree_eq_zero] at h0
    exact hirr.not_isUnit (h0 ▸ isUnit_one)
  · have hback : M = f.scaleRoots D⁻¹ * g.scaleRoots D⁻¹ := by
      rw [← mul_scaleRoots' _ _ _ (by rw [hf.leadingCoeff, hg.leadingCoeff]; norm_num), hfg,
        ← scaleRoots_mul, mul_inv_cancel₀ hD, scaleRoots_one]
    have := (hM.irreducible_iff_natDegree.mp hirr).2 _ _ ((monic_scaleRoots_iff _).mpr hf)
      ((monic_scaleRoots_iff _).mpr hg) hback.symm
    simpa [natDegree_scaleRoots] using this

/-- A monic integer divisor of a monic `F` irreducible over `ℚ` has degree `0` or `deg F`. -/
theorem natDegree_of_dvd {F : ℤ[X]} (hF : F.Monic) (hirr : Irreducible (F.map (algebraMap ℤ ℚ)))
    {G : ℤ[X]} (hG : G.Monic) (hd : G ∣ F) : G.natDegree = 0 ∨ G.natDegree = F.natDegree := by
  obtain ⟨H, rfl⟩ := hd
  have hH : H.Monic := by
    have := hF.leadingCoeff
    rwa [leadingCoeff_monic_mul hG] at this
  rw [Polynomial.map_mul] at hirr
  rcases ((hG.map _).mul (hH.map _)).irreducible_iff_natDegree.mp hirr |>.2 _ _ (hG.map _)
    (hH.map _) rfl with h | h
  · left; rwa [hG.natDegree_map] at h
  · right; rw [hH.natDegree_map] at h; rw [hG.natDegree_mul hH, h, add_zero]

/-! ## W1f: `checkLift`'s converse -/

theorem eq_of_mem_zip_self {α : Type*} : ∀ (l : List α) (a b : α), (a, b) ∈ l.zip l → a = b
  | [], _, _, h => by simp at h
  | x :: l, a, b, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · rw [Prod.mk.injEq] at h; rw [h.1, h.2]
    · exact eq_of_mem_zip_self l a b h

theorem natDegree_list_prod_of_monic {R : Type*} [CommSemiring R] [Nontrivial R] (l : List R[X])
    (h : ∀ x ∈ l, x.Monic) : l.prod.natDegree = (l.map natDegree).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      (h a List.mem_cons_self).natDegree_mul (monic_list_prod l fun x hx =>
        h x (List.mem_cons_of_mem _ hx)), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- An integer list ending in `1` is a monic polynomial of degree `length − 1`. -/
theorem toPolyZ_monic_of_getLast (cs : List ℤ) (h : cs.getLast? = some 1) :
    (toPolyZ cs).Monic ∧ (toPolyZ cs).natDegree = cs.length - 1 := by
  have hlen : 0 < cs.length := by
    rcases cs with _ | _ <;> simp_all
  have hc : (toPolyZ cs).coeff (cs.length - 1) = 1 := by
    rw [coeff_toPolyZ]
    rw [List.getLast?_eq_getElem?] at h
    simp [List.getD_eq_getElem?_getD, h]
  have hle : (toPolyZ cs).natDegree ≤ cs.length - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [coeff_toPolyZ, List.getD_eq_default _ _ (by omega)]
  have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hnd, hc], hnd⟩

/-- **`checkLift`'s converse.** Monic integer lifts with product `fz` mod `p^k`, past the bound,
pass `checkLift` (lifts used as their own pattern factors) for any allowed set of degrees in
`(0, n)`, when `fz` has no monic integer factor of degree strictly between `0` and `n`. -/
theorem checkLift_of (p k : ℕ) (hp : 1 < p) (hk : 1 ≤ k) (fz : List ℤ) (n : ℕ)
    (allowed : List ℕ) (rabin : List (List (List ℤ × List ℤ))) (ls : List ℤ[X])
    (hmon : ∀ l ∈ ls, l.Monic)
    (hprod : (ls.map (Polynomial.map (Int.castRingHom (ZMod (p ^ k))))).prod =
      (toPolyZ fz).map (Int.castRingHom (ZMod (p ^ k))))
    (hb : 4 * (n / 2).choose (n / 4) ^ 2 * (fz.map fun a => a.natAbs ^ 2).sum < (p ^ k) ^ 2)
    (hallowed : ∀ d ∈ allowed, 0 < d ∧ d < n)
    (hnodiv : ∀ G : ℤ[X], G.Monic → G ∣ toPolyZ fz → G.natDegree = 0 ∨ n ≤ G.natDegree) :
    checkLift fz n allowed ⟨p, ls.map coeffList, rabin⟩ k (ls.map coeffList) = true := by
  have hN : 1 < p ^ k := Nat.one_lt_pow (by omega) hp
  have : Fact (1 < p ^ k) := ⟨hN⟩
  have : Fact (1 < p) := ⟨hp⟩
  set lifts := ls.map coeffList with hlifts
  set lsN := lifts.map (polyZ (p ^ k)) with hlsN
  have hlsNP : lsN.map CPolynomial.toPoly =
      ls.map (Polynomial.map (Int.castRingHom (ZMod (p ^ k)))) := by
    simp only [hlsN, hlifts, List.map_map]
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply, toPoly_polyZ_coeffList]
  have hlen : lsN.length = ls.length := by simp [hlsN, hlifts]
  have hmonN : ∀ x ∈ lsN, (CPolynomial.toPoly x).Monic := by
    intro x hx
    simp only [hlsN, hlifts, List.map_map, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [Function.comp_apply, toPoly_polyZ_coeffList]
    exact (hmon l hl).map _
  unfold checkLift
  dsimp only
  simp only [hN, hp, and_self, ↓reduceDIte]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨hk, trivial⟩, fun x hx => ?_⟩, fun x hx => ?_⟩, ?_⟩, hb⟩, fun S hS => ?_⟩
  · rw [CPolynomial.leadingCoeff_toPoly]; exact hmonN x hx
  · obtain ⟨a, b⟩ := x
    rw [eq_of_mem_zip_self _ a b hx]
  · apply CPolynomial.toPoly_injective
    rw [toPoly_list_prod, hlsNP, hprod, toPoly_polyZ]
  · -- the exhaustion
    rw [List.mem_sublists] at hS
    have hSlt : ∀ j ∈ S, j < lsN.length := fun j hj => by
      rw [hlen]; simpa [hlifts] using List.mem_range.mp (hS.subset hj)
    set G := (S.map fun j => lsN.getD j 0).prod with hG
    have hGP : CPolynomial.toPoly G = (S.map fun j => CPolynomial.toPoly (lsN.getD j 0)).prod := by
      rw [hG, toPoly_list_prod, List.map_map]; rfl
    have hGm : (CPolynomial.toPoly G).Monic := by
      rw [hGP]
      apply monic_list_prod
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact hmonN _ (List.getD_eq_getElem _ _ (hSlt j hj) ▸ List.getElem_mem _)
    have hGd : (CPolynomial.toPoly G).natDegree =
        (S.map fun j => ((lifts.map (polyZ (p ^ k))).map (·.natDegree)).getD j 0).sum := by
      rw [hGP, natDegree_list_prod_of_monic _ (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact hmonN _ (List.getD_eq_getElem _ _ (hSlt j hj) ▸ List.getElem_mem _)), List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := hSlt j hj
      rw [← hlsN, Function.comp_apply, List.getD_eq_getElem _ _ hj',
        List.getD_eq_getElem _ _ (by simpa using hj')]
      simp [CPolynomial.natDegree_toPoly]
    set d := (S.map fun j => ((lifts.map (polyZ (p ^ k))).map (·.natDegree)).getD j 0).sum
    by_cases hc : allowed.contains d = true
    · right
      have hd := hallowed d (List.contains_iff_mem.mp hc)
      have hlast := candidate_getLast (p ^ k) lsN S (by
        rw [CPolynomial.leadingCoeff_toPoly]; exact hGm)
      obtain ⟨hcm, hcd⟩ := toPolyZ_monic_of_getLast _ hlast
      have hclen : (candidate (p ^ k) lsN S).length = G.natDegree + 1 := by
        simp [candidate, hG]
      rw [hclen, Nat.add_sub_cancel, CPolynomial.natDegree_toPoly, hGd] at hcd
      by_contra hz
      have hall : (remMonic fz (candidate (p ^ k) lsN S)).all (· == 0) = true := by
        rw [List.all_eq_true]
        intro x hx
        by_contra hx0
        exact hz (List.any_eq_true.mpr ⟨x, hx, by simpa using hx0⟩)
      have hdvd := (remMonic_eq_zero_iff fz _ hlast).mp hall
      rcases hnodiv _ hcm hdvd with h0 | h0 <;> omega
    · left
      rw [Bool.not_eq_true] at hc
      rw [hc, Bool.false_and]

/-! ## W1g: assembly -/

/-- **G-S1, the proof.** -/
theorem checkIrrZ_complete_aux (m : PQ) (hm : (CPolynomial.toPoly m).Monic)
    (hirr : Irreducible (CPolynomial.toPoly m)) : ∃ c : ZCert, checkIrrZ m c = true := by
  have hlc : m.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hm
  have hn1 : 1 ≤ m.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
  by_cases hn : m.natDegree = 1
  · exact ⟨default, by simp [checkIrrZ, hlc, hn]⟩
  set n := m.natDegree with hndef
  -- W1a: the scale
  obtain ⟨D, hD, hint⟩ := exists_scale m hm
  set fz := (scaled m D).map (·.num) with hfz
  set F := toPolyZ fz with hF
  have hmap := map_toPolyZ_scaled m D hint
  have hFm : F.Monic := monic_of_map_rat (by rw [hmap]; exact (monic_scaleRoots_iff _).mpr hm)
  have hFn : F.natDegree = n := S1asm.natDegree_toPolyZ_fz hlc
  have hirrQ : Irreducible (F.map (algebraMap ℤ ℚ)) := by
    rw [hmap]; exact irreducible_scaleRoots hm hirr (by exact_mod_cast (show D ≠ 0 by omega))
  -- W1b: the prime
  obtain ⟨p, hp, hsq⟩ := exists_prime_squarefree F hirrQ.separable
  have : Fact p.Prime := ⟨hp⟩
  -- W1c: the factors mod `p`
  obtain ⟨gs, hgsprod, hgsnd, hgsmi⟩ := exists_factors p _ (hFm.map _) hsq
  have hpw : gs.Pairwise IsCoprime := hgsnd.imp_of_mem fun ha hb hab =>
    isCoprime_of_monic_irreducible (hgsmi _ ha).1 (hgsmi _ hb).1 (hgsmi _ ha).2 (hgsmi _ hb).2 hab
  -- the precision
  set B := 4 * (n / 2).choose (n / 4) ^ 2 * (fz.map fun a => a.natAbs ^ 2).sum with hB
  have hkB : B < (p ^ (B + 1)) ^ 2 :=
    calc B < 2 ^ (B + 1) := lt_trans (Nat.lt_succ_self B) Nat.lt_two_pow_self
      _ ≤ p ^ (B + 1) := Nat.pow_le_pow_left hp.two_le _
      _ ≤ (p ^ (B + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  -- W1e: the lifts
  obtain ⟨ls, hlsm, hlsp, hlsN⟩ := liftList p (B + 1) hp.one_lt (by omega) gs F hFm hgsprod.symm
    (fun g hg => (hgsmi g hg).1) hpw
  -- W1c, W1d: the pattern
  obtain ⟨rabin, ds, hpc⟩ := checkModFac_of p fz ls
    (fun l hl => ⟨hlsm l hl, (hgsmi _ (hlsp ▸ List.mem_map_of_mem hl)).2⟩) (hlsp ▸ hgsnd)
    (by rw [hlsp, hgsprod])
  refine ⟨⟨D, [⟨p, ls.map coeffList, rabin⟩], B + 1, ls.map coeffList⟩, ?_⟩
  simp only [checkIrrZ, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨hlc, hn1⟩, Or.inr ⟨⟨hD, hint⟩, ?_⟩⟩
  simp only [List.mapM_cons, List.mapM_nil, ← hfz, hpc]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Bool.or_eq_true]
  right
  -- W1f: the lifted prime
  refine checkLift_of p (B + 1) hp.one_lt (by omega) fz n _ rabin ls hlsm hlsN hkB ?_ ?_
  · intro d hd
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact ⟨hd.2.1, hd.1⟩
  · intro G hG hdvd
    rcases natDegree_of_dvd hFm hirrQ hG hdvd with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h, hFn])

end W1

end Risch.NumField

namespace Risch.G5

open Polynomial Risch.GC CompPoly

/-- **G-S1 (milestone W, W1; signed off by the lead).** Every monic irreducible `m ∈ ℚ[z]` has a
Zassenhaus certificate that `checkIrrZ` accepts. -/
theorem checkIrrZ_complete (m : PQ) (hm : (CPolynomial.toPoly m).Monic)
    (hirr : Irreducible (CPolynomial.toPoly m)) :
    ∃ c : Risch.NumField.ZCert, Risch.NumField.checkIrrZ m c = true :=
  Risch.NumField.W1.checkIrrZ_complete_aux m hm hirr

/-- The corollary W uses: `checkIrrQZ` accepts every monic irreducible `m` (through the
`ZCert` branch). -/
lemma checkIrrQZ_complete (m : PQ) (hm : (CPolynomial.toPoly m).Monic)
    (hirr : Irreducible (CPolynomial.toPoly m)) :
    ∃ (c : IrrCert) (z : Option Risch.NumField.ZCert), checkIrrQZ m c z = true := by
  obtain ⟨z, hz⟩ := checkIrrZ_complete m hm hirr
  exact ⟨default, some z, by simp [checkIrrQZ, hz]⟩

end Risch.G5
