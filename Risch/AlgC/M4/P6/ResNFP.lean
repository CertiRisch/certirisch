import Risch.AlgC.M4.P6.FibQFibreP
import Risch.AlgC.M1.FibreNF

/-!
# ADR 0062 P6-S1 for `supportP`: milestone 1's residue data `resNF`, without the Kummer curve

`resNF_facts`: for a monic irreducible factor `g` over `ℚ(α) = NF P` (`P.poly = π`), `resNF`'s data `(μ, A, B, rg)` has
`μ` monic irreducible of degree `deg π · deg g`, `A` a root of `π` and `B` a root of `g` (at `α ↦ A`), and the residue
generator's value is `z`. This is `placeNF_spec`'s residue part, with the Kummer conditions removed.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ}

theorem resNF_facts (n : ℕ) (hn2 : 2 ≤ n) (π : PQ) (hπ : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) [Fact (Irreducible P.poly)] (hP : P.poly = tp π) (hd : P.d = π.natDegree)
    (g : Poly (NF P)) (hg : g.leadingCoeff = 1) (hgirr : Irreducible (tp g)) :
    ∃ μ A B : PQ, ∃ rg : List PQ, resNF n π g = (μ, A, B, rg) ∧ μ.natDegree = π.natDegree * g.natDegree ∧
      (tp μ).Monic ∧ Irreducible (tp μ) ∧
      ∃ hA : Polynomial.aeval (ev μ A) P.poly = 0, (tp g).eval₂ (nfLift _ hA) (ev μ B) = 0 ∧
        ∑ i ∈ Finset.range n, Polynomial.aeval (ev μ A) (tp (lget rg i)) * ev μ B ^ i = ev μ pX := by
  classical
  have hgm : (tp g).Monic := by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hg
  by_cases hg1 : g.natDegree ≤ 1
  · -- linear: `μ = π`, `x(0) = α`, `y(0) = −g₀`
    have hdg : g.natDegree = 1 := by
      have := hgirr.natDegree_pos; rw [CPolynomial.natDegree_toPoly] at hg1; rw [CPolynomial.natDegree_toPoly]; omega
    have : Fact (Irreducible (tp π)) := ⟨hπirr⟩
    have hAπ : Polynomial.aeval (ev π pX) (tp π) = 0 := (aeval_ev_pX π).trans (ev_self π)
    have hA : Polynomial.aeval (ev π pX) P.poly = 0 := by rw [hP]; exact hAπ
    set σ := nfLift (ev π pX) hA with hσ
    have hBev : ev π (-(g.coeff 0)).toCPoly = σ (-(g.coeff 0)) := by rw [hσ, nfLift_apply]; erw [aeval_ev_pX]
    have hroot : (tp g).eval₂ σ (σ (-(g.coeff 0))) = 0 := by
      rw [hgm.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly]; exact hdg), Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_C, ← CPolynomial.coeff_toPoly, map_neg, neg_add_cancel]
    refine ⟨π, pX, (-(g.coeff 0)).toCPoly, (List.range n).map fun i => if i = 0 then pX else 0,
      by rw [resNF, if_pos hg1], by rw [hdg, mul_one], monic_of_lc hπ, hπirr, hA, by rw [hBev]; exact hroot, ?_⟩
    rw [Finset.sum_eq_single 0]
    · rw [lget_map_range _ (by omega), if_pos rfl, pow_zero, mul_one]
      erw [aeval_ev_pX (μ := π) pX]
    · intro k hk hk0
      rw [lget_map_range _ (Finset.mem_range.1 hk), if_neg hk0, CPolynomial.toPoly_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · -- `μ = Norm(g(z − sα))`, `x(0) = A(θ)`, `y(0) = θ − sA(θ)`
    set s := findShift g (shiftBound g) with hs
    have hsq : Squarefree (tp (normQ (shiftNF (s : ℚ) g))) :=
      (sqfreeQ_iff _).1 (findShift_spec g hg hgirr.squarefree)
    have hshift : tp (shiftNF (s : ℚ) g) = shiftEquiv (NF.ofRat (-(s : ℚ)) * NF.gen) (tp g) := by
      rw [← toPoly_shiftNF_neg, neg_neg]
    have hgsm : (tp (shiftNF (s : ℚ) g)).Monic := by rw [hshift, shiftEquiv_apply]; exact hgm.comp_X_add_C _
    have hgsirr : Irreducible (tp (shiftNF (s : ℚ) g)) := by
      rw [hshift]; exact (MulEquiv.irreducible_iff _).2 hgirr
    set μ := normQ (shiftNF (s : ℚ) g) with hμ
    have hμirr : Irreducible (tp μ) := irreducible_normQ _ hgsm hgsirr hsq
    have hμm : (tp μ).Monic := monic_normQ _ hgsm
    have hμlc : μ.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hμm.leadingCoeff
    have hμdeg : μ.natDegree = π.natDegree * g.natDegree := by
      rw [CPolynomial.natDegree_toPoly, natDegree_normQ _ hgsm, hd, CPolynomial.natDegree_toPoly (shiftNF _ g),
        hshift, shiftEquiv_apply, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
        CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly g]
    have h2 : 2 ≤ μ.natDegree := by
      rw [hμdeg]
      have := hπirr.natDegree_pos; rw [← CPolynomial.natDegree_toPoly] at this
      nlinarith
    have hchk : checkIrrZ μ (zcertOf μ) = true := zcertOf_complete μ hμlc hμirr
    haveI hPμI : Fact (Irreducible (nfParams μ h2).poly) := fact_irreducible_of_checkIrrZ μ h2 (zcertOf μ) hchk
    have hPμ : (nfParams μ h2).poly = tp μ := nfParams_poly μ h2 hμlc
    obtain ⟨hA, hgA⟩ := alphaIn_spec π hP g s hsq hPμ
    set A := alphaIn (nfParams μ h2) π s (csOf g) with hAdef
    set τ := nfLift (ev μ pX) (aeval_ev_pX_poly hPμ) with hτ
    have hsR : (NF.ofRat (s : ℚ) : NF (nfParams μ h2)) = (s : NF (nfParams μ h2)) := by
      rw [ofRat_eq_algebraMap, map_natCast]
    have hAev : ev μ A.toCPoly = τ A := ev_toCPoly hPμ _ A
    have hBev : ev μ ((NF.gen : NF (nfParams μ h2)) - NF.ofRat (s : ℚ) * A).toCPoly = ev μ pX - (s : Kμ μ) * τ A := by
      rw [ev_toCPoly hPμ (aeval_ev_pX_poly hPμ), map_sub, map_mul, nfLift_gen, hsR, map_natCast]
    have hA' : Polynomial.aeval (τ A) P.poly = 0 := by rw [aeval_map_ringHom, hA, map_zero]
    have hroot : (tp g).eval₂ (nfLift (τ A) hA') (τ (NF.gen - (s : NF (nfParams μ h2)) * A)) = 0 := by
      rw [← comp_nfLift τ hA hA', ← Polynomial.hom_eval₂, hgA, map_zero]
    have hτB : τ (NF.gen - (s : NF (nfParams μ h2)) * A) = ev μ pX - (s : Kμ μ) * τ A := by
      rw [map_sub, map_mul, nfLift_gen, map_natCast]
    rw [hτB] at hroot
    refine ⟨μ, A.toCPoly, ((NF.gen : NF (nfParams μ h2)) - NF.ofRat (s : ℚ) * A).toCPoly,
      (List.range n).map fun i => if i = 0 then pC (s : ℚ) * pX else if i = 1 then 1 else 0,
      ?_, hμdeg, hμm, hμirr, by rw [hAev]; exact hA', ?_, ?_⟩
    · rw [resNF, if_neg hg1]
      simp only []
      rw [dif_pos ⟨h2, hchk⟩]
      rfl
    · rw [nfLift_congr hAev _ hA', hBev]; exact hroot
    · rw [← Finset.sum_subset (s₁ := {0, 1}) (fun k hk => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega) (fun k hk hk01 => by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk01
          rw [lget_map_range _ (Finset.mem_range.1 hk), if_neg hk01.1, if_neg hk01.2, CPolynomial.toPoly_zero,
            map_zero, zero_mul]),
        Finset.sum_pair (by norm_num), lget_map_range _ (by omega), lget_map_range _ (by omega), if_pos rfl,
        if_neg (by norm_num), if_pos rfl, aeval_pC_mul_pX, CPolynomial.toPoly_one, map_one, pow_zero, mul_one,
        pow_one, one_mul, hAev, hBev, map_natCast]
      ring


end Risch.AlgC.M1
