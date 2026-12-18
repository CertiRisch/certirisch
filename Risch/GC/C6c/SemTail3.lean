import Risch.GC.C6c.SemTail2

/-!
# ADR 0065 C6c-6, toward S12: the residues lie in the ℚ-span of the residue factors' roots

Class P's `res_root_P'` for class C (`hspan` of `logBlocks_resC`). At a `DPlace` over a listed place `w` of C4's
support (seen through any `Kᵢ`, `dplace_overK`), the residue is `e·r_w(θ)` (`res_fin_coreK`, `res_inf_coreK`) with `θ`
a root of `μ_w`, and `r_w(θ)/e_w` is a root of `R_fin` (`readFin_root_hermC`, `ev_evalMod`) or of `R_∞`
(`normPoly_root_iff` in `ℚ̄`, carried to `Ck` along an embedding `ℚ̄ → Ck`), hence of `resPolyC` and of one of
`resFactorsC`. Elsewhere the residue is `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure ℚ

local instance instFactMonicST3 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Alg

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- Every root in `Ck` of a nonzero rational polynomial comes from `ℚ̄` along a given embedding. -/
lemma exists_preimage_root (ι : Qb →ₐ[ℚ] Ck) {f : ℚ[X]} (hf : f ≠ 0) {θ : Ck}
    (hθ : f.eval₂ (algebraMap ℚ Ck) θ = 0) : ∃ θ₀ : Qb, f.eval₂ (algebraMap ℚ Qb) θ₀ = 0 ∧ ι θ₀ = θ := by
  classical
  have hf' : f.map (algebraMap ℚ Qb) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Qb).injective).2 hf
  have hroots := Polynomial.roots_map_of_injective_of_card_eq_natDegree (p := f.map (algebraMap ℚ Qb))
    (f := (ι : Qb →+* Ck)) ι.toRingHom.injective IsAlgClosed.card_roots_eq_natDegree
  have hmap : (f.map (algebraMap ℚ Qb)).map (ι : Qb →+* Ck) = f.map (algebraMap ℚ Ck) := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  have hmem : θ ∈ (f.map (algebraMap ℚ Ck)).roots := by
    rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℚ Ck).injective).2 hf), IsRoot,
      Polynomial.eval_map]
    exact hθ
  rw [← hmap, ← hroots] at hmem
  obtain ⟨θ₀, h0, rfl⟩ := Multiset.mem_map.1 hmem
  refine ⟨θ₀, ?_, rfl⟩
  rw [Polynomial.mem_roots hf', IsRoot, Polynomial.eval_map] at h0
  exact h0

/-- Evaluation at a root `θ` of `μ` through `ℚ(θ) = ℚ[X]/(μ)`. -/
noncomputable def evAt {μ : PQ} {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    Risch.GC.K.Kμ μ →ₐ[ℚ] Ck :=
  AdjoinRoot.liftAlgHom (tp μ) (Algebra.ofId ℚ Ck) θ
    (by rw [show ((Algebra.ofId ℚ Ck : ℚ →ₐ[ℚ] Ck) : ℚ →+* Ck) = algebraMap ℚ Ck from rfl]; exact hθ)

lemma evAt_ev {μ : PQ} {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) (a : PQ) :
    evAt hθ (Risch.GC.K.ev μ a) = (tp a).eval₂ (algebraMap ℚ Ck) θ := by
  rw [Risch.GC.K.ev_apply]
  rfl

/-- `nred` is invisible at a root of `μ`. -/
lemma eval_nred {μ : PQ} (hμ : (tp μ).Monic) {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) (a : PQ) :
    (tp (nred μ a)).eval₂ (algebraMap ℚ Ck) θ = (tp a).eval₂ (algebraMap ℚ Ck) θ := by
  rw [← evAt_ev hθ, Risch.GC.K.ev_nred hμ, evAt_ev hθ]

/-- `evalMod μ P z = 0` makes `z(θ)` a root of `P`. -/
lemma root_of_evalMod {μ : PQ} (hμ : (tp μ).Monic) {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (P z : PQ) (h : C4.evalMod μ P z = 0) :
    (tp P).eval₂ (algebraMap ℚ Ck) ((tp z).eval₂ (algebraMap ℚ Ck) θ) = 0 := by
  have h1 := C4.ev_evalMod hμ P z
  rw [h, map_zero] at h1
  have h2 := (Polynomial.aeval_algHom_apply (evAt hθ) (Risch.GC.K.ev μ z) (tp P)).symm
  rw [← h1, map_zero, evAt_ev hθ, Polynomial.aeval_def] at h2
  exact h2.symm

end Alg

section Span

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **A root of `R_fin` or `R_∞` gives the span** (with a nonlinear factor, `resPolyC` answers and is nonzero). -/
lemma span_of_root_C {C : Curve} {B : OrderBasis} {mc : MaxCert} {r : BElt}
    (hnl : ∃ Ri ∈ C6a.resFactorsC C B mc r, 2 ≤ Ri.natDegree) (n : ℕ) (z : Ck)
    (hz : (tp (C4.resFinC C.n mc r)).eval₂ (algebraMap ℚ Ck) z = 0 ∨
      ∀ p₀, C4.resInfC C B r = some p₀ → (tp p₀).eval₂ (algebraMap ℚ Ck) z = 0) :
    (n : Ck) * z ∈ Submodule.span ℚ (⋃ Ri ∈ C6a.resFactorsC C B mc r, (rootsZ Ck Ri : Set Ck)) := by
  classical
  obtain ⟨R0, hR0, -⟩ := hnl
  unfold C6a.resFactorsC at hR0 ⊢
  rcases hg : C6a.resPolyC C B mc r with _ | g
  · rw [hg] at hR0; simp at hR0
  rw [hg] at hR0
  dsimp only at hR0 ⊢
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [factorQ] at hR0
  obtain ⟨p₀, hp₀, rfl⟩ := Option.map_eq_some_iff.1 hg
  have hroot : (tp (C4.resFinC C.n mc r * p₀)).eval₂ (algebraMap ℚ Ck) z = 0 := by
    rw [CPolynomial.toPoly_mul, Polynomial.eval₂_mul]
    rcases hz with h | h
    · rw [h, zero_mul]
    · rw [h p₀ hp₀, mul_zero]
  obtain ⟨fe, hfe, hzfe⟩ := (mem_rootsZ_iff_factorQ hg0 z).1 ((mem_rootsZ hg0 z).2 hroot)
  have hlc := ((factorQ_spec _ hg0).2.2 fe hfe).1
  have hmem : z ∈ ⋃ Ri ∈ (factorQ (C4.resFinC C.n mc r * p₀)).map
      (fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1), (rootsZ Ck Ri : Set Ck) := by
    simp only [Set.mem_iUnion, Finset.mem_coe]
    refine ⟨fe.1, List.mem_map.2 ⟨fe, hfe, ?_⟩, hzfe⟩
    rw [hlc, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  have := Submodule.smul_mem (Submodule.span ℚ _) (n : ℚ) (Submodule.subset_span hmem)
  rwa [Rat.smul_def, Rat.cast_natCast] at this

/-- The residue factors' field `Kᵢ` of a nonlinear factor has an irreducible modulus. -/
lemma factResFieldC_of_mem {C : Curve} {B : OrderBasis} {mc : MaxCert} {r : BElt} {i : ℕ}
    (hi : i < (C6a.resFactorsC C B mc r).length) (h2 : 2 ≤ ((C6a.resFactorsC C B mc r).getD i 0).natDegree) :
    Irreducible (C6a.resFieldC C B mc r i).poly := by
  have hmem : (C6a.resFactorsC C B mc r).getD i 0 ∈ C6a.resFactorsC C B mc r := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hmi := (resFactorsC_spec C B mc r).2 _ hmem
  rw [resFieldC_poly C B mc r i h2 hmi.1]
  exact hmi.2

/-- With a nonlinear factor, `R_∞` answers. -/
lemma resInfC_some_of_hnl {C : Curve} {B : OrderBasis} {mc : MaxCert} {r : BElt}
    (hnl : ∃ Ri ∈ C6a.resFactorsC C B mc r, 2 ≤ Ri.natDegree) : ∃ p₀, C4.resInfC C B r = some p₀ := by
  obtain ⟨R0, hR0, -⟩ := hnl
  unfold C6a.resFactorsC at hR0
  rcases hg : C6a.resPolyC C B mc r with _ | g
  · rw [hg] at hR0; simp at hR0
  obtain ⟨p₀, hp₀, -⟩ := Option.map_eq_some_iff.1 hg
  exact ⟨p₀, hp₀⟩

/-- **The residues lie in the ℚ-span of the residue factors' roots** (class P's `res_root_P'`). -/
theorem res_span_C [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res R.gVal ∈
      Submodule.span ℚ (⋃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), (rootsZ Ck Ri : Set Ck)) := by
  classical
  by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (M1.embR R a)).order ≠ 0
  swap
  · push Not at hseen
    rw [res_unseen_C R p hseen]
    exact Submodule.zero_mem _
  -- a nonlinear factor, its field, a root
  obtain ⟨R0, hR0, h20⟩ := hnl
  obtain ⟨i, hi, hRi⟩ := List.getElem_of_mem hR0
  have h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree := by
    rw [List.getD_eq_getElem _ _ hi, hRi]; exact h20
  have : Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly) := ⟨factResFieldC_of_mem hi h2⟩
  have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
    ⟨irreducible_bc_of_accept _ hA⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ck, aeval ρ (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly = 0 := by
    have hirr : Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly := Fact.out
    have hdeg : ((C6a.resFieldC inp.C B mc (remC inp B mc) i).poly.map (algebraMap ℚ Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ρ, by rw [aeval_def, ← Polynomial.eval_map]; exact hρ⟩
  generalize hP : C6a.resFieldC inp.C B mc (remC inp B mc) i = P at *
  have hseenK : ∃ z : FF (inp.C.baseChange (NF P)), z ≠ 0 ∧ (p.φ (embRK (NF P) R (embAt P ρ hρ) z)).order ≠ 0 := by
    obtain ⟨a, ha, ho⟩ := hseen
    exact ⟨bcMap (NF P) inp.C a, (_root_.map_ne_zero _).2 ha, by rw [embRK_bcMap]; exact ho⟩
  obtain ⟨Q, e, hpQ⟩ := dplace_overK (NF P) R (embAt P ρ hρ) p hseenK
  generalize embAt P ρ hρ = τ at hpQ
  have hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree := ⟨R0, hR0, h20⟩
  -- the setting
  have hB := checkMax_of_accept hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := by
    intro h0
    change (C3.hermC inp.C B (gC inp B mc)).r.d = 0 at h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨Bi', mci', hfin, hfac⟩ := C4.inf_setting (C := inp.C) hC.hn hC.hl
  have hBi := checkMax_atInf hC.hn hC.hl hfin
  have hBiA := Risch.GC.K.checkMaxAt_of_checkMax hBi
  have hsQ := Risch.GC.K.checkSupp_facts inp.C (C4.checkSupp_resSupp hB hC.hn hC.hl (remC inp B mc) hrd hfin)
  have hsK := C6a.suppFacts_bcSupp C4.F P C4.S inp.C hC.hn hB hBiA _ hsQ
  rw [res_gVal hC hB hd R p]
  rcases Q with v | w'
  · by_cases hl : ∃ fK ∈ (C6a.bcSupp C4.F P inp.C mc mci'
        ⟨(factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1),
          C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX⟩).fins, ∃ wK ∈ fK.places,
        Risch.GC.K.PlaceIs (inp.C.baseChange (NF P)) wK v.asIdeal
    · obtain ⟨fK, hfK, wK, hwK, hPl⟩ := hl
      have hfK' := hfK
      rw [C6a.bcSupp_fins] at hfK'
      obtain ⟨zb, hzb, hfeq⟩ := List.mem_map.1 hfK'
      obtain ⟨z, hz, hzb'⟩ := List.mem_flatMap.1 hzb
      obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb'
      rw [← hfeq] at hwK
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hwK
      obtain ⟨haw, haμ, hapi⟩ := M4.P8.mem_tPK ha
      obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hz
      have hπ : qe.1 ∈ (factorQ (remC inp B mc).d).map (·.1) := List.mem_map.2 ⟨qe, hqe, rfl⟩
      rw [C2.fibreC2_π] at hapi
      subst hapi
      rw [hfeq] at hwK
      obtain ⟨-, -, θ, hθ, -, -, hres⟩ := res_fin_coreK R P hC hB hsK (remC inp B mc) hR hπ haw haμ hfK hwK v hPl
        τ p e hpQ
      -- the place's data
      obtain ⟨hlc, hirr, -⟩ := (factorQ_spec _ hrd).2.2 qe hqe
      have hfw := C2.checkFibre_fibreC2 C4.F C4.S hB
        (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
        (Risch.GC.K.span_eq_integralClosure inp.C B mc hB) qe.1 hlc hirr
      have pc := C4.placeCheck_ofK hfw (C2.fibreC2_π C4.F C4.S inp.C B mc qe.1) haw
      have hμm : (tp a.1.μ).Monic := monic_of_checkIrrQZ pc.μIrr
      have he0 : (a.1.e : Ck) ≠ 0 := by have := pc.e_pos; exact_mod_cast (show a.1.e ≠ 0 by
        change 1 ≤ a.1.e at this; omega)
      have hμ0 : mapP (K := NF P) a.1.μ ≠ 0 := by
        rw [Ne, mapRingHom_eq_zero_iff]
        intro h0
        exact hμm.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
      have hθw := (root_of_factor P τ hμm (b2_facs_dvd (C4.F P) hμ0 haμ)
        (by rw [Polynomial.eval_map] at hθ; exact hθ)).1
      obtain ⟨rv, hrv, hroot⟩ := C4.readFin_root_hermC hB (gC inp B mc) hg qe.1 hπ a.1 haw
      rw [hres rv hrv]
      have hz := root_of_evalMod hμm hθw _ _ hroot
      rw [eval_nred hμm hθw, CPolynomial.toPoly_mul, Polynomial.eval₂_mul, C4.tp_pC, Polynomial.eval₂_C] at hz
      have h := span_of_root_C (Ck := Ck) hnl (e * a.1.e) _ (Or.inl hz)
      convert h using 1
      push_cast
      field_simp
    · push Not at hl
      have hv : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (inp.C.baseChange (NF P)))
          ((tp (remC inp B mc).d).map (algebraMap ℚ _)) ∉ v.asIdeal := by
        intro hv
        obtain ⟨fK, hfK, wK, hwK, hPl⟩ := C6a.listed_bcSupp C4.F P C4.S inp.C hC.hn hB hBiA _ hsQ
          (remC inp B mc).d (fun v' hv' => by
            obtain ⟨k, hk, j, hj, hPl⟩ := C4.listed_of_mem hB (remC inp B mc) hrd v' hv'
            exact ⟨_, List.getElem_mem hk, _, List.getElem_mem hj, hPl⟩) v hv
        exact hl fK hfK wK hwK hPl
      rw [res_fin_unlistedK R hC hB hsK.fin (remC inp B mc) v hv τ p e hpQ]
      exact Submodule.zero_mem _
  · obtain ⟨j, hj, hPl⟩ := Risch.GC.K.inf_listed_of _ hsK w'
    have hpl := C6a.bcSupp_inf_places C4.F P inp.C mc mci'
      ⟨(factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1),
        C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX⟩
    have hmem := List.getElem_mem hj
    have hPl' := hPl
    obtain ⟨wK, hwK, hwKeq⟩ : ∃ wK, wK ∈ _ ∧ wK = _ := ⟨_, hmem, rfl⟩
    rw [← hwKeq] at hPl'
    rw [hpl] at hwK
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hwK
    obtain ⟨ha1, ha2, -⟩ := M4.P8.mem_tPK ha
    have hwK' := hmem
    rw [← hwKeq] at hwK'
    obtain ⟨-, -, θ, hθ, -, -, hres⟩ := res_inf_coreK R P hC hB hBi hsK (remC inp B mc) hrd ha1 ha2 hwK' w' hPl'
      τ p e hpQ
    -- the place's data
    have hfa := hfac (C4.ofK a.1) (List.mem_map.2 ⟨a.1, ha1, rfl⟩)
    obtain ⟨hμm, -, he1⟩ := hfa
    have he0 : (a.1.e : Ck) ≠ 0 := by exact_mod_cast (show a.1.e ≠ 0 by change 1 ≤ a.1.e at he1; omega)
    have hμm' : (tp a.1.μ).Monic := hμm
    have hμ0 : mapP (K := NF P) a.1.μ ≠ 0 := by
      rw [Ne, mapRingHom_eq_zero_iff]
      intro h0
      exact hμm'.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
    have hθw := (root_of_factor P τ hμm' (b2_facs_dvd (C4.F P) hμ0 ha2)
      (by rw [Polynomial.eval_map] at hθ; exact hθ)).1
    -- the reading at `w`, an entry of `R_∞`
    obtain ⟨p₀, hp₀⟩ := resInfC_some_of_hnl hnl
    have hp₀' := hp₀
    rw [C4.resInfC_eq B (remC inp B mc) hfin] at hp₀'
    obtain ⟨zs, hzs, hzp⟩ := Option.map_eq_some_iff.1 hp₀'
    obtain ⟨b, hb, hfb⟩ := (C4.mapM_mem _ _ _ hzs).1 (C4.ofK a.1) (List.mem_map.2 ⟨a.1, ha1, rfl⟩)
    obtain ⟨rv, hrv, rfl⟩ := Option.map_eq_some_iff.1 hfb
    rw [hres rv hrv]
    -- through `ℚ̄`
    let ι : Qb →ₐ[ℚ] Ck := IsAlgClosed.lift
    obtain ⟨θ₀, hθ₀, hιθ⟩ := exists_preimage_root ι hμm'.ne_zero hθw
    have hn := (C4.normPoly_root_iff zs (C4.entries_monic B (remC inp B mc) hfac hzs)
      (Polynomial.aeval θ₀ (tp (nred a.1.μ (pC (1 / (a.1.e : ℚ)) * rv))))).2
      ⟨_, hb, θ₀, by rw [Polynomial.aeval_def]; exact hθ₀, rfl⟩
    have hz : (tp p₀).eval₂ (algebraMap ℚ Ck)
        ((tp (nred a.1.μ (pC (1 / (a.1.e : ℚ)) * rv))).eval₂ (algebraMap ℚ Ck) θ) = 0 := by
      have h1 := congrArg ι hn
      rw [map_zero, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply ι θ₀, hιθ, hzp] at h1
      rw [← Polynomial.aeval_def, ← Polynomial.aeval_def]
      exact h1
    rw [eval_nred hμm' hθw, CPolynomial.toPoly_mul, Polynomial.eval₂_mul, C4.tp_pC, Polynomial.eval₂_C] at hz
    have h := span_of_root_C (Ck := Ck) hnl (e * a.1.e) _ (Or.inr fun p₁ h1 => by
      rw [hp₀] at h1; cases h1; exact hz)
    convert h using 1
    push_cast
    field_simp
end Span

end Risch.GC.C6c
