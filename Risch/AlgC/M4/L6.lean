import Risch.AlgC.M4.ParAt
import Risch.AlgC.M4.Recentre
import Risch.AlgC.M4.TubeNorm
import Risch.AlgC.M4.TubeFactor

/-! # ADR 0062: Lemma 6′, S1–S6 (statements signed off provisionally, 2026-12-08; proofs in progress). Definitions: `L6Defs.lean`; S7–S8: `ParAt.lean`. -/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- **M4-L6′-S1.** On the open unit disc, re-centring is a ring homomorphism. -/
theorem recentre_ringHom (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) :
    ∃ φ : PowerSeries ℤ_[p] →+* PowerSeries ℂ_[p], ⇑φ = recentre t₀ :=
  ⟨recentreHom t₀ ht, rfl⟩

/-- **M4-L6′-S2.** The re-centred Hensel factors stay pairwise coprime (item 2 of the proof). -/
theorem recentreP_coprime {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X])
    (hmon : ∀ i, (R i).Monic) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) {i j : ι} (hij : i ≠ j) :
    IsCoprime (recentreP t₀ (R i)) (recentreP t₀ (R j)) := by
  rw [recentreP_eq_map t₀ ht, recentreP_eq_map t₀ ht]
  exact (isCoprime_of_redPT (hmon i) (hmon j) (hcop hij)).map (mapRingHom (recentreHom t₀ ht))

open Classical in
/-- **M4-L6′-S3 (point by point).** Over `t₀`, the re-centred tube factor `R_j(t₀ + u, y)` splits into one local
factor `S_η` per point `(x_A + t₀, η)` of the tube: `S_η` is monic of degree the multiplicity of `η`, reduces to
`(y − η)^mult` at `u = 0`, and its norm of `a(x_A + t₀ + u, y)` has `u`-order `ord_P(a)`. -/
theorem lemma6'_local (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (xA : ℤ_[p])
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (Xs Ys : ℂ_[p] → PowerSeries ℂ_[p])
    (hpar : ∀ η ∈ (evalP t₀ (R j)).roots, ParAt F (jz xA + t₀) η (Xs η) (Ys η)) (a : Biv p) :
    ∃ S : ℂ_[p] → (PowerSeries ℂ_[p])[X],
      recentreP t₀ (R j) = ∏ η ∈ (evalP t₀ (R j)).roots.toFinset, S η ∧
      ∀ η ∈ (evalP t₀ (R j)).roots.toFinset,
        (S η).Monic ∧ (S η).natDegree = (evalP t₀ (R j)).rootMultiplicity η ∧
        (S η).map PowerSeries.constantCoeff = (X - C η) ^ (evalP t₀ (R j)).rootMultiplicity η ∧
        (resultant (S η) (shiftC (jz xA + t₀) a)).order = (evalSer a (Xs η) (Ys η)).order := by
  have hB : ∀ η ∈ (evalP t₀ (R j)).roots.toFinset, Nonempty (Branch (jz xA + t₀) η (Xs η) (Ys η)) :=
    fun η hη => have hp := hpar η (Multiset.mem_toFinset.1 hη)
      exists_branch _ η _ _ hp.1 (local_mult_le F hFm hF _ η _ _ hp).1
  let S : ℂ_[p] → (PowerSeries ℂ_[p])[X] := fun η =>
    if h : η ∈ (evalP t₀ (R j)).roots.toFinset then (Classical.choice (hB η h)).S else 1
  have hloc : ∀ η (h : η ∈ (evalP t₀ (R j)).roots.toFinset),
      S η = (Classical.choice (hB η h)).S ∧ (Classical.choice (hB η h)).S ∣ recentreP t₀ (R j) ∧
      (evalP t₀ (R j)).rootMultiplicity η = (Classical.choice (hB η h)).e ∧
      (resultant (Classical.choice (hB η h)).S (shiftC (jz xA + t₀) a)).order = (evalSer a (Xs η) (Ys η)).order :=
    fun η h => ⟨dite_eq_left h, tube_local F hFm hF xA R hmon hprod hcop t₀ ht j η (Multiset.mem_toFinset.1 h)
      (Xs η) (Ys η) (hpar η (Multiset.mem_toFinset.1 h)) _ a⟩
  have hfacts : ∀ η ∈ (evalP t₀ (R j)).roots.toFinset,
      (S η).Monic ∧ (S η).natDegree = (evalP t₀ (R j)).rootMultiplicity η ∧
        (S η).map PowerSeries.constantCoeff = (X - C η) ^ (evalP t₀ (R j)).rootMultiplicity η ∧
        (resultant (S η) (shiftC (jz xA + t₀) a)).order = (evalSer a (Xs η) (Ys η)).order := by
    intro η h
    obtain ⟨hS, -, hm, hres⟩ := hloc η h
    rw [hS, hm]
    exact ⟨Branch.S_monic _, Branch.S_natDegree _,
      Branch.S_reduce _ (hpar η (Multiset.mem_toFinset.1 h)).2.1, hres⟩
  refine ⟨S, ?_, hfacts⟩
  -- the factorization: pairwise coprime local factors, each dividing `R_j(t₀ + u, ·)`, of total degree `deg R_j`
  have hPm : (recentreP t₀ (R j)).Monic := by rw [recentreP_eq_map t₀ ht]; exact (hmon j).map _
  have hcopS : ((evalP t₀ (R j)).roots.toFinset : Set ℂ_[p]).Pairwise (Function.onFun IsCoprime S) := by
    intro η hη η' hη' hne
    obtain ⟨h1, h2, h3, -⟩ := hfacts η hη
    obtain ⟨h1', h2', h3', -⟩ := hfacts η' hη'
    refine isCoprime_of_cc h1 h1' ?_
    rw [h3, h3']
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne))).pow
  have hdvd : (∏ η ∈ (evalP t₀ (R j)).roots.toFinset, S η) ∣ recentreP t₀ (R j) :=
    Finset.prod_dvd_of_coprime hcopS fun η h => by rw [(hloc η h).1]; exact (hloc η h).2.1
  have hmonS : (∏ η ∈ (evalP t₀ (R j)).roots.toFinset, S η).Monic :=
    monic_prod_of_monic _ _ fun η h => (hfacts η h).1
  refine (eq_of_monic_of_dvd_of_natDegree_le hmonS hPm hdvd ?_)
  rw [natDegree_prod_of_monic _ _ fun η h => (hfacts η h).1,
    Finset.sum_congr rfl fun η h => (hfacts η h).2.1, sum_rootMultiplicity, evalP_eq_map, hPm.natDegree_map]

/-- **M4-L6′-S4 (point by point).** The multiplicity of `η` as a root of `R_j(t₀, ·)` is `e_P`, the order of
`X(v) − (x_A + t₀)`. -/
theorem rootMultiplicity_eq_ram (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (xA : ℤ_[p])
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (η : ℂ_[p]) (hη : η ∈ (evalP t₀ (R j)).roots)
    (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt F (jz xA + t₀) η Xs Ys) :
    ((evalP t₀ (R j)).rootMultiplicity η : ℕ∞) = (Xs - PowerSeries.C (jz xA + t₀)).order := by
  obtain ⟨B⟩ := exists_branch (jz xA + t₀) η Xs Ys hpar.1 (local_mult_le F hFm hF _ η Xs Ys hpar).1
  obtain ⟨-, hm, -⟩ := tube_local F hFm hF xA R hmon hprod hcop t₀ ht j η hη Xs Ys hpar B 0
  rw [hm, B.hord]

open Classical in
/-- **M4-L6′-S5 (Lemma 6′).** `ord_{t₀} N_j(a) = Σ_{P ∈ T_j, x(P) = x_A + t₀} ord_P(a)`, the sum over the distinct
points of tube `j` over `t₀`, each read through its own parametrization. -/
theorem lemma6' (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (xA : ℤ_[p])
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (Xs Ys : ℂ_[p] → PowerSeries ℂ_[p])
    (hpar : ∀ η ∈ (evalP t₀ (R j)).roots, ParAt F (jz xA + t₀) η (Xs η) (Ys η)) (a : Biv p) :
    orderAt t₀ (tubeNorm (R j) xA a) =
      ∑ η ∈ (evalP t₀ (R j)).roots.toFinset, (evalSer a (Xs η) (Ys η)).order := by
  obtain ⟨S, hS, hSp⟩ := lemma6'_local F hFm hF xA R hmon hprod hcop t₀ ht j Xs Ys hpar a
  set T := (evalP t₀ (R j)).roots.toFinset
  set A := shiftT xA a
  have hRj : (R j).map (recentreHom t₀ ht) = ∏ η ∈ T, S η := by rw [← recentreP_eq_map t₀ ht]; exact hS
  have hdegR : (R j).natDegree = (∏ η ∈ T, S η).natDegree := by rw [← hRj, (hmon j).natDegree_map]
  have hlc : ∏ η ∈ T, (S η).leadingCoeff ≠ 0 := by
    rw [Finset.prod_eq_one fun η hη => (hSp η hη).1.leadingCoeff]; exact one_ne_zero
  have hdegA : (A.map (recentreHom t₀ ht)).natDegree ≤ A.natDegree := natDegree_map_le
  unfold orderAt tubeNorm
  change ((recentreHom t₀ ht) (resultant (R j) A)).order = _
  rw [← resultant_map_map, hRj, hdegR, shiftT_recentre t₀ ht xA a,
    resultant_prod_left _ _ _ _ hlc (by rw [← shiftT_recentre t₀ ht xA a]; exact hdegA), order_finset_prod]
  refine Finset.sum_congr rfl fun η hη => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (shiftC (jz xA + t₀) a).natDegree ≤ A.natDegree by
    rw [← shiftT_recentre t₀ ht xA a]; exact hdegA)
  rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, (hSp η hη).1.coeff_natDegree, one_pow, one_mul]
  exact (hSp η hη).2.2.2

/-- **M4-L6′-S6 (Extension to `K`).** If `F` is irreducible over `ℂ_p` and does not divide `a`, then `N_j(a) ≠ 0`. -/
theorem tubeNorm_ne_zero (F : Biv p) (hFm : F.Monic) (xA : ℤ_[p])
    (hirr : Irreducible (F.map (mapRingHom jz)))
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (_hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (j : ι) (a : Biv p)
    (ha : ¬ F.map (mapRingHom jz) ∣ a.map (mapRingHom jz)) :
    tubeNorm (R j) xA a ≠ 0 := by
  intro h0
  refine ha (not_dvd_contra F a hFm xA hirr fun hcop => ?_)
  have hdvd : R j ∣ shiftT xA F := hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hcopj : IsCoprime ((R j).map toLaurent) ((shiftT xA a).map toLaurent) :=
    hcop.of_isCoprime_of_dvd_left (Polynomial.map_dvd _ hdvd)
  have hres : resultant ((R j).map toLaurent) ((shiftT xA a).map toLaurent) = 0 := by
    rw [natDegree_map_eq_of_injective toLaurent_injective, natDegree_map_eq_of_injective toLaurent_injective,
      resultant_map_map]
    unfold tubeNorm at h0
    rw [h0, map_zero]
  exact (resultant_eq_zero_iff.1 hres).2 hcopj

end Risch.AlgC.M4
