import Risch.AlgC.M2.TorA
import Risch.AlgC.M3.TorTexts3
import Risch.AlgC.M3.BaseChange3
import Risch.AlgC.M3.B2Inf3

/-!
# ADR 0060 stage S5b2: `torsion_iff_red_a3` (TD-S at a route (a) prime on K1), verbatim

Milestone 2's route (a) (`TorA.lean`) on K1:
* `exists_checkedK_divBC3`: bridge B2 on K1 (`b2_main3`: the finite places by milestone 2's `_of`
  lemmas, the places at infinity by `bc_inf_liesOver`);
* `tora_K3` (`deg F ≥ 2`, over `K = ℚ[Y]/(F)`): B2, B3 (`redEq_baseChange3`) and `torsion_iff_red_bK3`;
* `tora_Q3` (`deg F = 1`): `torsion_iff_red_bK3` at `K = ℚ`.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M3

/-- **Bridge B2 on K1.** From ℚ's checked degree-0 support of `D` (`checkSuppP3`), a checked support
over `K = NF P` of `divBC D`, of degree 0. -/
theorem exists_checkedK_divBC3 {W : Type} [Inhabited W] (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S : IrrCertSystem (Risch.NumField.NF P) W)
    (Fs : FactorSystem (Risch.NumField.NF P)) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)]
    (s : WSupp) (hs : checkSuppP3 C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    ∃ (B : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mc : Risch.GC.MaxCert (Risch.NumField.NF P))
      (Bi : Risch.GC.OrderBasis (Risch.NumField.NF P)) (mci : Risch.GC.MaxCert (Risch.NumField.NF P))
      (sK : Risch.GC.K.WSuppK (Risch.NumField.NF P) W) (mK : Mults),
      Risch.GC.K.SuppFacts S (C.baseChange (Risch.NumField.NF P)) B mc Bi mci sK ∧
      Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧
      ⇑(divBC (Risch.NumField.NF P) C D) = Risch.GC.K.wdivFun (C.baseChange (Risch.NumField.NF P)) sK mK := by
  have hS : kumSqf C = true := by
    simp only [checkSuppP3, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.1
  have hdeg' : degWK (Risch.GC.K.WSupp.toK s) m = 0 := by
    rw [← hdeg]
    unfold degWK degW
    rw [Risch.K0.G5C.degEK_toK]
    congr 1
    simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map]
    rfl
  exact b2_main3 (Risch.NumField.NF.isAlgebraic (P := P)) Risch.GC.K.irrQZ S Fs C hS (Risch.GC.K.WSupp.toK s)
    (suppFacts_toK C (checkSuppP3_facts hs)) m ((Risch.GC.K.checkMults_toK s m).trans hm) hdeg' D
    (hD.trans (Risch.K0.Wrap.wdivFun_eq C s m).symm)

section KCase

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (x₀ : ℤ) (p : ℕ) [Fact p.Prime] (hp5 : goodRed5 p C.n f gw = true)
    (ha : pUnit p (f.eval (x₀ : ℚ)) = true)
    (hL : ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true)
    (s : WSupp) (hs : checkSuppP3 C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : Risch.AlgC.M3.LinEqK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDiv3 (p := p) C f D) 0)

include h hf hgw hp5 ha hL hs hm hdeg hD hN hred in
/-- Route (a)'s step a3–a4 on K1 when the Hensel factor `F` has degree `≥ 2`: over `K = ℚ[Y]/(F)`. -/
lemma tora_K3 (F : PQ) (hF1 : F.leadingCoeff = 1) (hd : 2 ≤ F.natDegree)
    (hFirr : Irreducible (CPolynomial.toPoly F))
    (hdvd : CPolynomial.toPoly F ∣ Polynomial.X ^ C.n - Polynomial.C (f.eval (x₀ : ℚ)))
    (β : ℤ_[p]) (hβ : Polynomial.aeval (β : ℚ_[p]) (CPolynomial.toPoly F) = 0)
    (k : ℕ) (hk : 1 ≤ k) (a : FF C) (hka : PrincipalRel C (k • D) 0 a) :
    ∃ a, PrincipalRel C (N • D) 0 a := by
  classical
  obtain ⟨hn2, hg, hdf⟩ := kumSqf_shape h hf
  set P := Risch.NumField.nfParams F hd with hP
  have hPpoly : P.poly = CPolynomial.toPoly F := Risch.NumField.nfParams_poly F hd hF1
  haveI : Fact (Irreducible P.poly) := ⟨hPpoly ▸ hFirr⟩
  set K := Risch.NumField.NF P
  have hK : Algebra.IsAlgebraic ℚ K := inferInstance
  have hpn : p % C.n = 1 := by
    have := hp5; unfold goodRed5 at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.2
  have hdp := isDegOnePrime_hensel p C.n hn2 hpn _ ha F hF1 hd hdvd β hβ
  obtain ⟨σ, hR⟩ := Risch.GC.K.nfAt_realizes (P := P) C.n p hdp
  haveI : Fact (Risch.GC.K.nfAt P p).p.Prime := ‹Fact p.Prime›
  set α : K := Risch.NumField.NF.gen
  have hαF : Polynomial.aeval α (CPolynomial.toPoly F) = 0 := by
    apply (Risch.NumField.NF.equivAdjoinRoot P).injective
    set e : K →+* AdjoinRoot P.poly := (Risch.NumField.NF.equivAdjoinRoot P).toRingHom
    have h1 := Polynomial.hom_eval₂ (CPolynomial.toPoly F) (algebraMap ℚ K) e α
    rw [RingHom.ext_rat (e.comp (algebraMap ℚ K)) (algebraMap ℚ (AdjoinRoot P.poly))] at h1
    have h2 : e α = AdjoinRoot.root P.poly := Risch.NumField.equivAdjoinRoot_gen
    rw [map_zero, Polynomial.aeval_def]
    change e _ = 0
    rw [h1, h2, ← Polynomial.aeval_def, ← hPpoly]
    exact Risch.NumField.aeval_root_poly
  set a0 := f.eval (x₀ : ℚ)
  have hαn : α ^ C.n = (a0 : K) := by
    obtain ⟨G, hG⟩ := hdvd
    have := congrArg (Polynomial.aeval α) hG
    rw [map_mul, hαF, zero_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [sub_eq_zero] at this
    rw [this]; rfl
  -- the base change
  obtain ⟨f', hf', hsq⟩ := squarefree_of_kumSqf h
  have hff : f' = f := Option.some.inj (hf'.symm.trans hf)
  subst hff
  haveI : Fact (Irreducible (C.baseChange K).toPolyK) :=
    ⟨irreducible_baseChange_superF K C f' hf hsq (by omega)⟩
  set fK : Poly K := mapP f'
  have hfK : Risch.GC.K.superF (C.baseChange K) = some fK := cb_superF_bc (K := K) C hf
  have hdegK : fK.natDegree = f'.natDegree := natDegree_mapRingHom _ f'
  have hnK : (C.baseChange K).n = C.n := rfl
  set gwK : Risch.GC.K.GoodWK K := ⟨mapP gw.s, mapP gw.t⟩
  have hgwK : gwK.s * fK + gwK.t * CPolynomial.derivative fK = 1 := by
    simp only [gwK, fK]
    rw [derivative_mapRingHom, ← map_mul, ← map_mul, ← map_add, hgw, map_one]
  have hA : α ^ (C.baseChange K).n = fK.eval ((x₀ : ℚ) : K) := by
    rw [hnK, hαn]
    have := eval_mapRingHom' (Rat.castHom K) f' (x₀ : ℚ)
    simpa [fK] using this.symm
  have hp5K : Risch.GC.K.goodRed5K (Risch.GC.K.nfAt P p) (C.baseChange K).n fK gwK = true :=
    goodRed5K_of_goodRed5 (Risch.GC.K.nfAt P p) σ hR C.n f' gw hp5
  have hxp : pInt p ((x₀ : ℤ) : ℚ) = true := by
    unfold pInt
    rw [Rat.den_intCast, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
    decide
  have hx : Risch.GC.K.pIntK (Risch.GC.K.nfAt P p) ((x₀ : ℚ) : K) = true :=
    pIntK_ratCast (Risch.GC.K.nfAt P p) hR _ hxp
  have hy : Risch.GC.K.pUnitK (Risch.GC.K.nfAt P p) α = true := by
    refine Risch.G5.K.pUnitK_of_normσ (Risch.GC.K.nfAt P p) hR α ?_
    let σ' : K →+* ℚ_[p] := σ
    have h1 : ‖σ' α‖ ^ C.n = 1 := by
      have h2 : σ' α ^ C.n = ((a0 : ℚ) : ℚ_[p]) := by
        rw [← map_pow, hαn, map_ratCast]
      rw [← norm_pow, h2]
      exact norm_rat_eq_one_of_pUnit _ ha
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  have hLK : ∀ d, 1 ≤ d → d ≤ kumGenus (C.baseChange K).n fK.natDegree →
      ∃ L, Risch.GC.K.leftInvPK (Risch.GC.K.nfAt P p) L
        (Risch.GC.K.taylorMK (C.baseChange K).n fK ((x₀ : ℚ) : K) α d) d = true := by
    intro d hd1 hdg
    rw [hdegK, hnK] at hdg
    exact leftInvPK_route_a (Risch.GC.K.nfAt P p) σ hR C.n f' x₀ α hy d (hL d hd1 hdg)
  obtain ⟨B, mc, Bi, mci, sK, mK, hsK, hmK, hdegK', hDK⟩ :=
    exists_checkedK_divBC3 P (Risch.AlgC.F2.irrCertNF P) (Risch.AlgC.F2.factorSystemNF P) C s hs m hm hdeg D hD
  let σ' : K →+* ℚ_[p] := σ
  have hredK := redEq_baseChange3 P C h f' hf σ' D N hred
  have hgK : 1 ≤ kumGenus (C.baseChange K).n fK.natDegree := by rw [hdegK]; exact hg
  have bK := torsion_iff_red_bK3 hK (Risch.AlgC.F2.irrCertNF P) (C.baseChange K) fK hfK hgK gwK
    hgwK _ α hA (Risch.GC.K.nfAt P p) σ hR hp5K hx hy hLK B mc Bi mci sK hsK mK hmK hdegK'
    (divBC K C D) hDK N hN hredK
  have hkK := divBC_principal K C hK (k • D) a hka
  rw [divBC_nsmul] at hkK
  obtain ⟨b, hb⟩ := bK.2 ⟨k, hk, _, hkK⟩
  rw [← divBC_nsmul] at hb
  exact principal_of_baseChange P C (N • D) ⟨b, hb⟩

include h hf hgw hp5 ha hL hs hm hdeg hD hN hred in
/-- Route (a)'s step a3 on K1 when `a = T(x₀)` is an `n`-th power `y₀ⁿ` in ℚ: over `K = ℚ`. -/
lemma tora_Q3 (y₀ : ℚ) (hy₀ : y₀ ^ C.n = f.eval (x₀ : ℚ))
    (k : ℕ) (hk : 1 ≤ k) (a : FF C) (hka : PrincipalRel C (k • D) 0 a) :
    ∃ a, PrincipalRel C (N • D) 0 a := by
  classical
  obtain ⟨hn2, hg, -⟩ := kumSqf_shape h hf
  have hKQ : Algebra.IsAlgebraic ℚ ℚ := inferInstance
  have hσ := Risch.K0.G5C.realizes_alg (p := p)
  have hp5Q : Risch.GC.K.goodRed5K (Risch.K0.G5C.Rp p) C.n f ⟨gw.s, gw.t⟩ = true :=
    (Risch.K0.G5C.goodRed5K_eq C.n f gw).trans hp5
  have hxp : pInt p ((x₀ : ℤ) : ℚ) = true := by
    unfold pInt
    rw [Rat.den_intCast, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
    decide
  have hx : Risch.GC.K.pIntK (Risch.K0.G5C.Rp p) ((x₀ : ℤ) : ℚ) = true :=
    (Risch.K0.G5C.pIntK_eq _).trans hxp
  have hy : Risch.GC.K.pUnitK (Risch.K0.G5C.Rp p) y₀ = true := by
    refine Risch.G5.K.pUnitK_of_normσ (Risch.K0.G5C.Rp p) hσ y₀ ?_
    have h1 : ‖algebraMap ℚ ℚ_[p] y₀‖ ^ C.n = 1 := by
      rw [← norm_pow, ← map_pow, hy₀]
      exact norm_rat_eq_one_of_pUnit _ ha
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  have hmap : CPolynomial.mapRingHom (Rat.castHom ℚ) f = f := by
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mapRingHom, RingHom.ext_rat (Rat.castHom ℚ) (RingHom.id ℚ),
      Polynomial.map_id]
  have hLQ : ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
      ∃ L, Risch.GC.K.leftInvPK (Risch.K0.G5C.Rp p) L
        (Risch.GC.K.taylorMK C.n f ((x₀ : ℤ) : ℚ) y₀ d) d = true := by
    intro d hd1 hdg
    have := leftInvPK_route_a (Risch.K0.G5C.Rp p) (algebraMap ℚ ℚ_[p]) hσ C.n f x₀ y₀ hy d (hL d hd1 hdg)
    rwa [hmap, Rat.cast_id] at this
  have hsQ := suppFacts_toK C (checkSuppP3_facts hs)
  have hmQ : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK s) m = true :=
    (Risch.GC.K.checkMults_toK s m).trans hm
  have hdegQ : degWK (Risch.GC.K.WSupp.toK s) m = 0 := by
    rw [← hdeg]
    simp only [degWK, Risch.GC.K.degEK, degW, degE, Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK,
      List.zip_map_left, List.flatMap_map, List.map_map, Function.comp_def, Risch.GC.K.PlaceW.toK]
    congr 2
    · refine List.flatMap_congr fun fm _ => ?_
      simp only [Prod.map_fst, Prod.map_snd, id, Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map,
        Function.comp_def, Prod.map, Risch.GC.K.PlaceW.toK]
  have hDQ : ⇑D = Risch.GC.K.wdivFun C (Risch.GC.K.WSupp.toK s) m := by
    rw [Risch.K0.Wrap.wdivFun_eq]; exact hD
  have hredQ : Risch.AlgC.M3.LinEqK3 C.n (Risch.G5.K.redPolyσ (algebraMap ℚ ℚ_[p]) (CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDivσ3 (algebraMap ℚ ℚ_[p]) C f D) 0 := by
    erw [Risch.K0.G5C.redPolyσ_eq (p := p), Risch.AlgC.M3.redDivσ3_eq (p := p)]; exact hred
  have bK := torsion_iff_red_bK3 hKQ Risch.GC.K.irrQZ C f hf hg ⟨gw.s, gw.t⟩ hgw
    ((x₀ : ℤ) : ℚ) y₀ hy₀ (Risch.K0.G5C.Rp p) (algebraMap ℚ ℚ_[p]) hσ hp5Q hx hy hLQ _ _ _ _ _ hsQ m hmQ hdegQ
    D hDQ N hN hredQ
  obtain ⟨b, hb⟩ := bK.2 ⟨k, hk, a, (Risch.K0.Wrap.PrincipalRel_iff C _ _ _).2 hka⟩
  exact ⟨b, (Risch.K0.Wrap.PrincipalRel_iff C _ _ _).1 hb⟩

end KCase

end Risch.AlgC.M2

section
namespace Risch.AlgC.M2
open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open Risch.AlgC.M3
/-- **M3-K1-torsion_iff_red_a (`torsion_iff_red_a`; source: M1-S12ᵃ [new; D2 option [A]: TD-S at a route [a] prime; supersedes M1-S12]).** Generated K1 text (ADR 0060 part 2). -/
theorem torsion_iff_red_a3 (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (x₀ : ℤ) (p : ℕ) [Fact p.Prime] (hp5 : goodRed5 p C.n f gw = true)
    (ha : pUnit p (f.eval (x₀ : ℚ)) = true)
    (hroot : ∃ y : ZMod p,
      y ^ C.n * ((f.eval (x₀ : ℚ)).den : ZMod p) = ((f.eval (x₀ : ℚ)).num : ZMod p))
    (hL : ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f x₀ 1 d) d = true)
    (s : WSupp) (hs : checkSuppP3 C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : Risch.AlgC.M3.LinEqK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDiv3 (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a  := by
  classical
  constructor
  · rintro ⟨a, ha'⟩
    exact ⟨N, hN, a, ha'⟩
  · rintro ⟨k, hk, a, hka⟩
    obtain ⟨hn2, -, -⟩ := kumSqf_shape h hf
    obtain ⟨y, hy⟩ := hroot
    have hpn : ¬ p ∣ C.n := by
      have := hp5; unfold goodRed5 at this
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact sp_not_dvd (Fact.out : p.Prime) hn2 this.1.1.1.1.1.2
    obtain ⟨F, hFm, hFirr, hdvd, β, -, hβ⟩ :=
      exists_hensel_factor p C.n (by omega) hpn _ ha y hy
    by_cases hF1 : F.natDegree = 1
    · -- `F = X − y₀`: `a` is an `n`-th power in ℚ
      set y₀ := -F.coeff 0
      have hFeq : F = Polynomial.X - Polynomial.C y₀ := by
        rw [hFm.eq_X_add_C hF1]; simp [y₀, sub_eq_add_neg]
      have hroot0 : Polynomial.aeval y₀ (Polynomial.X ^ C.n - Polynomial.C (f.eval (x₀ : ℚ))) = 0 := by
        obtain ⟨G, hG⟩ := hdvd
        rw [hG, map_mul, hFeq]; simp
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hroot0
      exact tora_Q3 C h f hf gw hgw x₀ p hp5 ha hL s hs m hm hdeg D hD N hN hred y₀ hroot0 k hk a hka
    · set F' : PQ := (CPolynomial.ringEquiv (R := ℚ)).symm F
      have hF' : CPolynomial.toPoly F' = F := by
        rw [← CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
      have hd : 2 ≤ F'.natDegree := by
        rw [CPolynomial.natDegree_toPoly, hF']
        have := hFirr.natDegree_pos; omega
      have hF1' : F'.leadingCoeff = 1 := by
        rw [CPolynomial.leadingCoeff_toPoly, hF']; exact hFm
      exact tora_K3 C h f hf gw hgw x₀ p hp5 ha hL s hs m hm hdeg D hD N hN hred F' hF1' hd
        (hF' ▸ hFirr) (hF' ▸ hdvd) β (hF' ▸ hβ) k hk a hka
end Risch.AlgC.M2
end
