import Risch.G5.K.SheetZero
import Risch.G5.Base.SheetZero

/-!
# K0-3: ADR 0038 P4, part 13b (step 3) over `K`: `W^N ∣ ψ₀` on sheet `0`

`sheet0_vanish_ofσ`: if `ord_v z ≥ N·E(v)` at every finite place and every place of `E` lies in `A`'s
disc, the sheet-`0` expansion of `z` (integral coordinates; coefficients through `σ₀`, which realizes
the degree-1 prime `R`) is divisible over `ℤ_p` by the distinguished
`W = ∏_{E(w) ≠ 0} π_w(σ₀ x_A + s)^{N·E(w)}` of degree `N·deg E` (P3c at each place,
`div_on_sheet0_ofσ`; the factors are pairwise coprime: distinct fibres have distinct `π`
(`shift_coprimeσ`), and a fibre has one disc place, `disc_place_unique_ofσ`). So its first `N·deg E`
coefficients lie in `p·ℤ_p`. Class σ (kind 1): `σ₀` only through `R.Realizes σ₀`. `main`'s
`sheet0_vanish` (the `checkSupp` form) is not reached by scope (a) and is not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.GCInt Polynomial IsDedekindDomain CompPoly

set_option maxHeartbeats 400000 in
/-- **Sheet `0`.** -/
theorem sheet0_vanish_ofσ (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s) (E : Mults)
    (hE : Risch.GC.K.checkMults s E = true)
    (hE0 : ∀ x : LPlaceK s, 0 ≤ multAtK s E x) (xA yA : K) (hyA : pUnitK R yA = true)
    (hdiscE : ∀ x : LPlaceK s, multAtK s E x ≠ 0 → inDiscK R xA yA s.fins[x.1].places[x.2] = true)
    (Y₀ : PowerSeries ℚ_[R.p]) (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA)
    (b : Fin C.n → Polynomial K) (hb : ∀ j i, pIntK R ((b j).coeff i) = true)
    (z : FF C) (hz : InRK C z b) (N : ℕ)
    (hval : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.Place.val C (.inl v) z ≤
        WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun C s E (.inl v)))) :
    ∀ i : ℕ, (i : ℤ) < N * degEK s E → ‖PowerSeries.coeff i (sheetExpσ σ₀ xA Y₀ b)‖ < 1 := by
  classical
  obtain ⟨hx, hY₀, hS⟩ := intPS_sheetExpσ R hR C f hf gw hp xA yA hyA Y₀ hY hY0 b hb
  have hB_basis := hsupp.fin
  have hB_span := hsupp.span
  have hfib := hsupp.fibs
  have hdist := hsupp.dist
  have hmax := hB_basis
  set I : Finset (LPlaceK s) := Finset.univ.filter fun x => multAtK s E x ≠ 0 with hIdef
  have hI : ∀ x ∈ I, multAtK s E x ≠ 0 := fun x hx => (Finset.mem_filter.1 hx).2
  -- the disc facts at each place of `E`
  have hfacts : ∀ x ∈ I, ∃ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.PlaceIs C s.fins[x.1].places[x.2] v.asIdeal ∧
      s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree ∧
      (CPolynomial.toPoly s.fins[x.1].π).Monic ∧
      DiscPoly (((qpPolyσ σ₀ s.fins[x.1].π).comp (X + Polynomial.C (σ₀ xA))).map
        (algebraMap ℚ_[R.p] (PadicAlgCl R.p))) := by
    intro x hx
    obtain ⟨v, -, -, -, huniq, -, -⟩ := Risch.GC.K.fibre_place B mc hmax s.fins[x.1]
      (hfib _ (List.getElem_mem _)) ⟨x.2, x.2.2⟩
    have hv : Risch.GC.K.PlaceIs C s.fins[x.1].places[x.2] v.asIdeal := (huniq v).2 rfl
    obtain ⟨h1, h2, h3⟩ := disc_place_facts_ofσ R hR C f hf gw hp B mc Bi mci s hsupp v s.fins[x.1]
      (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) hv xA yA hyA
      (hdiscE x (Finset.mem_filter.1 hx).2)
    exact ⟨v, hv, h1, h2, h3⟩
  choose vx hvx hdegx hmonx hdiscx using hfacts
  -- the factors
  let Pq : LPlaceK s → ℚ_[R.p][X] := fun x =>
    (qpPolyσ σ₀ s.fins[x.1].π).comp (X + Polynomial.C (σ₀ xA))
  let D : LPlaceK s → ℤ_[R.p][X] := fun x =>
    if h : x ∈ I then liftZP (Pq x) (int_of_disc _ (hdiscx x h)) ^ (N * (multAtK s E x).toNat) else 1
  have hpc : ∀ x : LPlaceK s, Risch.GC.K.PlaceCheck S C B s.fins[x.1].π s.fins[x.1].places[x.2] := fun x =>
    (placeCheck_of_supp_ofK C B mc Bi mci s hsupp _ (List.getElem_mem _) _ (List.getElem_mem _)).2.2
  have hDd : ∀ x ∈ I, (D x).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[R.p]) := fun x h => by
    simp only [D, h, ↓reduceDIte]
    exact isDistinguishedAt_pow (isDistinguishedAt_liftZP _ (hdiscx x h)) _
  have hDmap : ∀ x (h : x ∈ I), (D x).map (algebraMap ℤ_[R.p] ℚ_[R.p]) = Pq x ^ (N * (multAtK s E x).toNat) := fun x h => by
    simp only [D, h, ↓reduceDIte, Polynomial.map_pow, map_liftZP]
  -- coprimality
  have hcop : (I : Set (LPlaceK s)).Pairwise fun x y => IsCoprime ((D x).map (algebraMap ℤ_[R.p] ℚ_[R.p])) ((D y).map (algebraMap ℤ_[R.p] ℚ_[R.p])) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rw [hDmap x hx, hDmap y hy]
    refine IsCoprime.pow ?_
    obtain ⟨k, i⟩ := x
    obtain ⟨k', j⟩ := y
    by_cases hkk : k = k'
    · subst hkk
      exfalso
      have hi : inDiscK R xA yA (s.fins[k].places.get i) = true := by
        rw [List.get_eq_getElem]; exact hdiscE ⟨k, i⟩ (hI _ hx)
      have hj : inDiscK R xA yA (s.fins[k].places.get j) = true := by
        rw [List.get_eq_getElem]; exact hdiscE ⟨k, j⟩ (hI _ hy)
      have hij : i = j := disc_place_unique_ofσ R hR C f hf gw hp B mc hB_basis s.fins[k] (hfib _ (List.getElem_mem _))
        xA yA hyA i j hi hj
      exact hxy (by rw [hij])
    · have hne : s.fins[k].π ≠ s.fins[k'].π := by
        have := hdist k k' k.2 k'.2 (fun h => hkk (Fin.ext h))
        simpa [List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem k'.2] using this
      exact shift_coprimeσ σ₀ _ _ (S.sound _ _ (hpc ⟨k, i⟩).πIrr)
        (S.sound _ _ (hpc ⟨k', j⟩).πIrr) (hmonx _ hx) (hmonx _ hy) hne xA
  -- each factor divides the lifted expansion
  have hdiv : ∀ x ∈ I, (D x : PowerSeries ℤ_[R.p]) ∣ liftZ _ hS := by
    intro x hx
    set k : ℕ := N * (multAtK s E x).toNat with hkdef
    have hwd := Risch.GC.K.wdivFun_inl_of C hsupp hE x.1 x.1.2 x.2 x.2.2 (vx x hx) (hvx x hx)
    have hk : Risch.GC.K.Place.val C (.inl (vx x hx)) z ≤ WithZero.exp (-(k : ℤ)) := by
      have h := hval (vx x hx)
      rw [hwd] at h
      have : ((N : ℤ) * (E.fin.getD x.1 []).getD x.2 0) = (k : ℤ) := by
        rw [hkdef]; push_cast
        rw [Int.toNat_of_nonneg (hE0 x)]; rfl
      rwa [this] at h
    obtain ⟨q, hq, heq⟩ := div_on_sheet0_ofσ R hR C f hf gw hp B mc Bi mci s hsupp (vx x hx) s.fins[x.1]
      (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) (hvx x hx) xA yA hyA
      (hdiscE x (hI x hx)) Y₀ hY hY0 b hb z hz k hk
    have hπpos : 0 < s.fins[x.1].π.natDegree := by
      rw [CPolynomial.natDegree_toPoly]
      exact natDegree_pos_iff_degree_pos.2
        (degree_pos_of_irreducible (S.sound _ _ (hpc x).πIrr))
    have hrat : s.fins[x.1].places[x.2].μ.natDegree / s.fins[x.1].π.natDegree = 1 := by
      rw [hdegx x hx]; exact Nat.div_self hπpos
    have hlc : σ₀ (s.fins[x.1].π.coeff s.fins[x.1].π.natDegree) = 1 := by
      have := hmonx x hx
      rw [Monic, leadingCoeff] at this
      rw [CPolynomial.natDegree_toPoly, CPolynomial.coeff_toPoly, this]; simp
    rw [hrat, mul_one, hlc, inv_one, map_one, one_mul] at heq
    refine ⟨liftZ q hq, map_ι_injective ?_⟩
    rw [map_liftZ, map_mul, map_liftZ, ← Polynomial.polynomial_map_coe, hDmap x hx, heq,
      Polynomial.coe_pow]
    rfl
  -- combine
  obtain ⟨g, hg⟩ := dvd_prod_of_dvd_dist I D hDd hcop hdiv
  have hWd := dist_prod I D hDd
  -- the degree of `W`
  have hdegD : ∀ x ∈ I, (D x).natDegree =
      N * (multAtK s E x).toNat * s.fins[x.1].places[x.2].μ.natDegree := by
    intro x hx
    have hinj : Function.Injective (algebraMap ℤ_[R.p] ℚ_[R.p]) := FaithfulSMul.algebraMap_injective _ _
    rw [← natDegree_map_eq_of_injective hinj, hDmap x hx, natDegree_pow, hdegx x hx]
    congr 1
    simp only [Pq, qpPolyσ]
    rw [natDegree_comp, natDegree_map_eq_of_injective σ₀.injective,
      natDegree_X_add_C, mul_one, CPolynomial.natDegree_toPoly]
  have hdegW : ((∏ x ∈ I, D x).natDegree : ℤ) = N * degEK s E := by
    rw [natDegree_prod_of_monic _ _ fun x hx => (hDd x hx).monic, degE_eq_sumK s E hE,
      Finset.mul_sum, Nat.cast_sum, hIdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [hdegD x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
      push_cast
      rw [Int.toNat_of_nonneg (hE0 x)]; ring
    · rw [not_not.1 h]; ring
  intro i hi
  have hiW : i < (∏ x ∈ I, D x).natDegree := by omega
  have hc : PowerSeries.coeff i (liftZ _ hS) ∈ IsLocalRing.maximalIdeal ℤ_[R.p] := by
    rw [hg, PowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun ab hab => ?_
    have hab' : ab.1 + ab.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    refine Ideal.mul_mem_right _ _ ?_
    rw [Polynomial.coeff_coe]
    exact hWd.mem (by omega)
  have hcoe : PowerSeries.coeff i (sheetExpσ σ₀ xA Y₀ b) = (algebraMap ℤ_[R.p] ℚ_[R.p]) (PowerSeries.coeff i (liftZ _ hS)) := by
    conv_lhs => rw [← map_liftZ _ hS]
    rw [PowerSeries.coeff_map]
  rw [hcoe]
  change ‖((PowerSeries.coeff i (liftZ _ hS) : ℤ_[R.p]) : ℚ_[R.p])‖ < 1
  rw [PadicInt.norm_coe]
  rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hc

end Risch.G5.K
