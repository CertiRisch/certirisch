import Risch.G5.K.RankLeftInv
import Risch.G5.K.DiscPlace
import Risch.G5.K.DiscUnique
import Risch.G5.K.DivSheet
import Risch.G5.K.SheetZero
import Risch.G5.Base.RankLeftInv

/-!
# K0-3 step 5: ADR 0038 P6, part 1 over `K`: `W^N ∣ ψ₀` on sheet `0`, as divisibility

`main`'s `sheet0_div_of` (and `sheet0_facts_of`, `sheet0_factor_of`, `pi_of_shift_dvd`) at the service
prime `R`, with `algebraMap ℚ ℚ_[p]` replaced by `σ₀` and `R.Realizes σ₀` (class σ (kind 1); `PlaceIs`,
class E, as `main`). Irreducibility from `S.sound`. `main`'s `checkSupp` forms are not reached by (a).
`dvd_prod_of_dvd_dist`, `dist_prod`, `int_of_disc`, `liftZP` and the `ℤ_p` lemmas are reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Risch.GCInt Polynomial IsDedekindDomain CompPoly
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

local notation "𝕂" => PadicAlgCl R.p
local notation "ι" => (algebraMap ℤ_[R.p] ℚ_[R.p])

/-- A monic irreducible `π ∈ ℚ[x]` whose shift `π(x_A + t)` divides `tᵐ` is `x − x_A`. -/
lemma pi_of_shift_dvdσ (σ₀ : K →+* ℚ_[R.p]) (π : Poly K) (hirr : Irreducible (CPolynomial.toPoly π))
    (hmon : (CPolynomial.toPoly π).Monic) (xA : K) (M : ℕ)
    (h : (qpPolyσ σ₀ π).comp (X + Polynomial.C (σ₀ xA)) ∣ X ^ M) :
    CPolynomial.toPoly π = X - Polynomial.C xA := by
  obtain ⟨m, -, hass⟩ := (dvd_prime_pow (prime_X (R := ℚ_[R.p])) _).1 h
  have hPqmon : ((qpPolyσ σ₀ π).comp (X + Polynomial.C (σ₀ xA))).Monic :=
    (hmon.map _).comp_X_add_C _
  have hPqX := eq_of_monic_of_associated hPqmon (monic_X_pow m) hass
  have hback : qpPolyσ σ₀ π = ((X : ℚ_[R.p][X]) ^ m).comp (X - Polynomial.C (σ₀ xA)) := by
    rw [← hPqX, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hπmap : (CPolynomial.toPoly π).map σ₀ =
      (((X : K[X]) - Polynomial.C xA) ^ m).map σ₀ := by
    show qpPolyσ σ₀ π = _
    rw [hback, X_pow_comp, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  have hπ := map_injective _ σ₀.injective hπmap
  rw [hπ] at hirr ⊢
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · exact absurd hirr (by rw [pow_zero]; exact not_irreducible_one)
    · rw [pow_one]
  · exfalso
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [pow_succ] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · have := natDegree_eq_zero_of_isUnit h
      rw [natDegree_pow, natDegree_X_sub_C] at this; omega
    · have := natDegree_eq_zero_of_isUnit h
      rw [natDegree_X_sub_C] at this; omega

/-- The disc facts at one place of `E` (`fibre_place`, `disc_place_facts`). -/
lemma sheet0_facts_ofσ (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s) (xA yA : K) (hyA : pUnitK R yA = true) (x : LPlaceK s)
    (hdx : inDiscK R xA yA s.fins[x.1].places[x.2] = true) :
    ∃ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.PlaceIs C s.fins[x.1].places[x.2] v.asIdeal ∧
      s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree ∧
      (CPolynomial.toPoly s.fins[x.1].π).Monic ∧
      G5.DiscPoly (((qpPolyσ σ₀ s.fins[x.1].π).comp (X + Polynomial.C (σ₀ xA))).map
        (algebraMap ℚ_[R.p] 𝕂)) := by
  have hB_basis := hsupp.fin
  have hB_span := hsupp.span
  have hfib := hsupp.fibs
  have hmax := hB_basis
  obtain ⟨v, -, -, -, huniq, -, -⟩ := Risch.GC.K.fibre_place B mc hmax s.fins[x.1]
    (hfib _ (List.getElem_mem _)) ⟨x.2, x.2.2⟩
  have hv : Risch.GC.K.PlaceIs C s.fins[x.1].places[x.2] v.asIdeal := (huniq v).2 rfl
  obtain ⟨h1, h2, h3⟩ := disc_place_facts_ofσ R hR C f hf gw hp B mc Bi mci s hsupp v s.fins[x.1]
    (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) hv xA yA hyA hdx
  exact ⟨v, hv, h1, h2, h3⟩

/-- One place's factor `π(x_A + t)^{N·E(x)}` divides the sheet-`0` expansion, with integral
quotient (`div_on_sheet0`). -/
lemma sheet0_factor_ofσ (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s) (E : Mults) (hE : Risch.GC.K.checkMults s E = true)
    (hE0 : ∀ x : LPlaceK s, 0 ≤ multAtK s E x) (xA yA : K) (hyA : pUnitK R yA = true) (x : LPlaceK s)
    (hdx : inDiscK R xA yA s.fins[x.1].places[x.2] = true) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C s.fins[x.1].places[x.2] v.asIdeal)
    (hdeg : s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree)
    (hmon : (CPolynomial.toPoly s.fins[x.1].π).Monic)
    (Y₀ : PowerSeries ℚ_[R.p]) (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA)
    (b : Fin C.n → Polynomial K) (hb : ∀ j i, pIntK R ((b j).coeff i) = true)
    (z : FF C) (hz : InRK C z b) (N : ℕ)
    (hval : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun C s E (.inl v)))) :
    ∃ q : PowerSeries ℚ_[R.p], IntPS q ∧
      sheetExpσ σ₀ xA Y₀ b = shiftQpσ σ₀ s.fins[x.1].π xA ^ (N * (multAtK s E x).toNat) * q := by
  set k : ℕ := N * (multAtK s E x).toNat with hkdef
  have hwd := Risch.GC.K.wdivFun_inl_of C hsupp hE x.1 x.1.2 x.2 x.2.2 v hv
  have hk : Risch.GC.K.Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) := by
    have h := hval v
    rw [hwd] at h
    have : ((N : ℤ) * (E.fin.getD x.1 []).getD x.2 0) = (k : ℤ) := by
      rw [hkdef]; push_cast
      rw [Int.toNat_of_nonneg (hE0 x)]; rfl
    rwa [this] at h
  obtain ⟨q, hq, heq⟩ := div_on_sheet0_ofσ R hR C f hf gw hp B mc Bi mci s hsupp v s.fins[x.1]
    (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) hv xA yA hyA
    hdx Y₀ hY hY0 b hb z hz k hk
  have hpc : Risch.GC.K.PlaceCheck S C B s.fins[x.1].π s.fins[x.1].places[x.2] :=
    (placeCheck_of_supp_ofK C B mc Bi mci s hsupp _ (List.getElem_mem _) _ (List.getElem_mem _)).2.2
  have hπpos : 0 < s.fins[x.1].π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    exact natDegree_pos_iff_degree_pos.2
      (degree_pos_of_irreducible (S.sound _ _ hpc.πIrr))
  have hrat : s.fins[x.1].places[x.2].μ.natDegree / s.fins[x.1].π.natDegree = 1 := by
    rw [hdeg]; exact Nat.div_self hπpos
  have hlc : σ₀ (s.fins[x.1].π.coeff s.fins[x.1].π.natDegree) = 1 := by
    rw [Monic, leadingCoeff] at hmon
    rw [CPolynomial.natDegree_toPoly, CPolynomial.coeff_toPoly, hmon]; simp
  rw [hrat, mul_one, hlc, inv_one, map_one, one_mul] at heq
  exact ⟨q, hq, heq⟩

/-- **Sheet `0`, divisibility form.** -/
theorem sheet0_div_ofσ (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsupp : Risch.GC.K.SuppFacts S C B mc Bi mci s) (E : Mults) (hE : Risch.GC.K.checkMults s E = true)
    (hE0 : ∀ x : LPlaceK s, 0 ≤ multAtK s E x) (xA yA : K) (hyA : pUnitK R yA = true)
    (hdiscE : ∀ x : LPlaceK s, multAtK s E x ≠ 0 → inDiscK R xA yA s.fins[x.1].places[x.2] = true)
    (Y₀ : PowerSeries ℚ_[R.p]) (hY : Y₀ ^ C.n = shiftQpσ σ₀ f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = σ₀ yA)
    (b : Fin C.n → Polynomial K) (hb : ∀ j i, pIntK R ((b j).coeff i) = true)
    (z : FF C) (hz : InRK C z b) (N : ℕ)
    (hval : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * Risch.GC.K.wdivFun C s E (.inl v))))
    (hS : IntPS (sheetExpσ σ₀ xA Y₀ b)) :
    ∃ W : ℤ_[R.p][X], W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[R.p]) ∧
      (W.natDegree : ℤ) = degEK s E ∧
      ((W ^ N : ℤ_[R.p][X]) : PowerSeries ℤ_[R.p]) ∣ liftZ (sheetExpσ σ₀ xA Y₀ b) hS ∧
      (W = X ^ W.natDegree → ∀ x : LPlaceK s, multAtK s E x ≠ 0 →
        CPolynomial.toPoly s.fins[x.1].π = X - Polynomial.C xA) := by
  classical
  obtain ⟨hx, hY₀, -⟩ := intPS_sheetExpσ R hR C f hf gw hp xA yA hyA Y₀ hY hY0 b hb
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
      G5.DiscPoly (((qpPolyσ σ₀ s.fins[x.1].π).comp (X + Polynomial.C (σ₀ xA))).map
        (algebraMap ℚ_[R.p] 𝕂)) := by
    intro x hx
    exact sheet0_facts_ofσ R hR C f hf gw hp B mc Bi mci s hsupp xA yA hyA x (hdiscE x (hI x hx))
  choose vx hvx hdegx hmonx hdiscx using hfacts
  -- the factors
  let Pq : LPlaceK s → ℚ_[R.p][X] := fun x =>
    (qpPolyσ σ₀ s.fins[x.1].π).comp (X + Polynomial.C (σ₀ xA))
  let WP : LPlaceK s → ℤ_[R.p][X] := fun x =>
    if h : x ∈ I then liftZP (Pq x) (int_of_disc _ (hdiscx x h)) ^ (multAtK s E x).toNat else 1
  let D : LPlaceK s → ℤ_[R.p][X] := fun x => WP x ^ N
  have hpc : ∀ x : LPlaceK s, Risch.GC.K.PlaceCheck S C B s.fins[x.1].π s.fins[x.1].places[x.2] := fun x =>
    (placeCheck_of_supp_ofK C B mc Bi mci s hsupp _ (List.getElem_mem _) _ (List.getElem_mem _)).2.2
  have hWPd : ∀ x ∈ I, (WP x).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[R.p]) := fun x h => by
    simp only [WP, h, ↓reduceDIte]
    exact isDistinguishedAt_pow (isDistinguishedAt_liftZP _ (hdiscx x h)) _
  have hDd : ∀ x ∈ I, (D x).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[R.p]) := fun x h =>
    isDistinguishedAt_pow (hWPd x h) N
  have hWPmap : ∀ x (h : x ∈ I), (WP x).map ι = Pq x ^ (multAtK s E x).toNat := fun x h => by
    simp only [WP, h, ↓reduceDIte, Polynomial.map_pow, map_liftZP]
  have hDmap : ∀ x (h : x ∈ I), (D x).map ι = Pq x ^ (N * (multAtK s E x).toNat) := fun x h => by
    simp only [D, Polynomial.map_pow, hWPmap x h, ← pow_mul, mul_comm]
  -- coprimality
  have hcop : (I : Set (LPlaceK s)).Pairwise fun x y => IsCoprime ((D x).map ι) ((D y).map ι) := by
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
    obtain ⟨q, hq, heq⟩ := sheet0_factor_ofσ R hR C f hf gw hp B mc Bi mci s hsupp E hE hE0 xA yA hyA x
      (hdiscE x (hI x hx)) (vx x hx) (hvx x hx) (hdegx x hx) (hmonx x hx) Y₀ hY hY0 b hb z hz N hval
    refine ⟨liftZ q hq, map_ι_injective ?_⟩
    rw [map_liftZ, map_mul, map_liftZ, ← Polynomial.polynomial_map_coe, hDmap x hx, heq,
      Polynomial.coe_pow]
    rfl
  -- combine
  obtain ⟨g, hg⟩ := dvd_prod_of_dvd_dist I D hDd hcop hdiv
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨W, hWdef⟩ : ∃ W, W = ∏ x ∈ I, WP x := ⟨_, rfl⟩
  have hWd : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[R.p]) := hWdef ▸ dist_prod I WP hWPd
  have hprod : ∏ x ∈ I, D x = W ^ N := by rw [hWdef, ← Finset.prod_pow]
  -- the degree of `W`
  have hdegWP : ∀ x ∈ I, (WP x).natDegree =
      (multAtK s E x).toNat * s.fins[x.1].places[x.2].μ.natDegree := by
    intro x hx
    rw [← natDegree_map_eq_of_injective hinj, hWPmap x hx, natDegree_pow, hdegx x hx]
    congr 1
    simp only [Pq, qpPolyσ]
    rw [natDegree_comp, natDegree_map_eq_of_injective σ₀.injective,
      natDegree_X_add_C, mul_one, CPolynomial.natDegree_toPoly]
  have hdegW : (W.natDegree : ℤ) = degEK s E := by
    rw [hWdef, natDegree_prod_of_monic _ _ fun x hx => (hWPd x hx).monic, degE_eq_sumK s E hE,
      Nat.cast_sum, hIdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [hdegWP x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
      push_cast
      rw [Int.toNat_of_nonneg (hE0 x)]
    · rw [not_not.1 h]; ring
  refine ⟨W, hWd, hdegW, ⟨g, by rw [← hprod]; exact hg⟩, fun hWX x hx0 => ?_⟩
  -- `W = Xᵐ`: every factor `π_w(x_A + t)` is a power of `t`, so `π_w = x − x_A`
  have hx : x ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩
  have hk1 : 1 ≤ (multAtK s E x).toNat := by
    have := hE0 x; omega
  have hdvdW : liftZP (Pq x) (int_of_disc _ (hdiscx x hx)) ∣ W := by
    rw [hWdef]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem WP hx)
    simp only [WP, hx, ↓reduceDIte]
    exact dvd_pow_self _ (by omega)
  have hdvdX : Pq x ∣ X ^ W.natDegree := by
    have := Polynomial.map_dvd ι hdvdW
    rwa [map_liftZP, hWX, Polynomial.map_pow, map_X] at this
  exact pi_of_shift_dvdσ R σ₀ _ (S.sound _ _ (hpc x).πIrr) (hmonx x hx) xA _
    hdvdX

end Risch.G5.K
