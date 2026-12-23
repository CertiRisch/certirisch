import Risch.GK.C6c.SemRBTail2

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the residues lie in the `K`-span of the residue factors' roots

Port of `Risch/GC/C6c/SemTail3.lean` (`res_span_C`, class P's `res_root_P'`) over `K` (`hspan` of `logBlocks_resK`). At
a `DPlace` over a listed place of the run's residue support over `Kᵢ` (any nonlinear factor's field, `τ = embP` at one
of its roots; listed: `bcSupp_fins`, `mem_tPK`; at infinity every place is listed, `inf_listed_of`), the residue is
`e·r_w(θ)` (`res_fin_coreKK`, `res_inf_coreKK`) with `θ` a root of `μ_w`, and `r_w(θ)/e_w` is a root of `R_fin`
(`readFin_root`, `ev_evalMod`) or of `R_∞` (`normPoly_root_iff` in `K̄`, carried to `Ck` along a `K`-embedding
`K̄ → Ck`), hence of `resPolyC` and of one of `resFactorsC`. At an unlisted finite place (`res_fin_unlistedKK`) and
where nothing is seen (`res_unseen_K`) the residue is `0`.

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField IsDedekindDomain
open Risch.GCInt (DPlace)
open Risch.GC.C6c (dover_gen DOverG)
open Risch.GK.C4 (Fk Sk FDk)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Alg

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

/-- Every root in `Ck` of a nonzero polynomial over `K` comes from `K̄` along a given `K`-embedding. -/
lemma exists_preimage_rootK (ι : AlgebraicClosure K →ₐ[K] Ck) {f : K[X]} (hf : f ≠ 0) {θ : Ck}
    (hθ : f.eval₂ (algebraMap K Ck) θ = 0) :
    ∃ θ₀ : AlgebraicClosure K, f.eval₂ (algebraMap K (AlgebraicClosure K)) θ₀ = 0 ∧ ι θ₀ = θ := by
  classical
  have hf' : f.map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K (AlgebraicClosure K)).injective).2 hf
  have hroots := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := f.map (algebraMap K (AlgebraicClosure K))) (f := (ι : AlgebraicClosure K →+* Ck)) ι.toRingHom.injective
    IsAlgClosed.card_roots_eq_natDegree
  have hmap : (f.map (algebraMap K (AlgebraicClosure K))).map (ι : AlgebraicClosure K →+* Ck) =
      f.map (algebraMap K Ck) := by
    rw [Polynomial.map_map]; congr 1; ext k; exact ι.commutes k
  have hmem : θ ∈ (f.map (algebraMap K Ck)).roots := by
    rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (algebraMap K Ck).injective).2 hf), IsRoot,
      Polynomial.eval_map]
    exact hθ
  rw [← hmap, ← hroots] at hmem
  obtain ⟨θ₀, h0, rfl⟩ := Multiset.mem_map.1 hmem
  refine ⟨θ₀, ?_, rfl⟩
  rw [Polynomial.mem_roots hf', IsRoot, Polynomial.eval_map] at h0
  exact h0

/-- Evaluation at a root `θ` of `μ` through `K(θ) = K[X]/(μ)`. -/
noncomputable def evAtK {μ : Poly K} {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap K Ck) θ = 0) :
    Risch.GC.K.Kμ μ →ₐ[K] Ck :=
  AdjoinRoot.liftAlgHom (tp μ) (Algebra.ofId K Ck) θ
    (by rw [show ((Algebra.ofId K Ck : K →ₐ[K] Ck) : K →+* Ck) = algebraMap K Ck from rfl]; exact hθ)

lemma evAtK_ev {μ : Poly K} {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap K Ck) θ = 0) (a : Poly K) :
    evAtK hθ (Risch.GC.K.ev μ a) = (tp a).eval₂ (algebraMap K Ck) θ := by
  rw [Risch.GC.K.ev_apply]
  rfl

/-- `nred` is invisible at a root of `μ`. -/
lemma eval_nredK {μ : Poly K} (hμ : (tp μ).Monic) {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap K Ck) θ = 0)
    (a : Poly K) :
    (tp (nred μ a)).eval₂ (algebraMap K Ck) θ = (tp a).eval₂ (algebraMap K Ck) θ := by
  rw [← evAtK_ev hθ, Risch.GC.K.ev_nred hμ, evAtK_ev hθ]

/-- `evalMod μ P z = 0` makes `z(θ)` a root of `P`. -/
lemma root_of_evalModK {μ : Poly K} (hμ : (tp μ).Monic) {θ : Ck} (hθ : (tp μ).eval₂ (algebraMap K Ck) θ = 0)
    (P z : Poly K) (h : Risch.GK.C4.evalMod μ P z = 0) :
    (tp P).eval₂ (algebraMap K Ck) ((tp z).eval₂ (algebraMap K Ck) θ) = 0 := by
  have h1 := Risch.GK.C4.ev_evalMod hμ P z
  rw [h, map_zero] at h1
  have h2 := (Polynomial.aeval_algHom_apply (evAtK hθ) (Risch.GC.K.ev μ z) (tp P)).symm
  rw [← h1, map_zero, evAtK_ev hθ, Polynomial.aeval_def] at h2
  exact h2.symm

end Alg

variable [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSRT3 (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Span

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **A root of `R_fin` or `R_∞` gives the span** (with a nonlinear factor, `resPolyC` answers and is nonzero). -/
lemma span_of_root_CK {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {r : BElt K}
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC C B mc r, 2 ≤ Ri.natDegree) (n : ℕ) (z : Ck)
    (hz : (tp (Risch.GK.C4.resFinC C.n mc r)).eval₂ (algebraMap K Ck) z = 0 ∨
      ∀ p₀, Risch.GK.C4.resInfC C B r = some p₀ → (tp p₀).eval₂ (algebraMap K Ck) z = 0) :
    (n : Ck) * z ∈ Submodule.span K (⋃ Ri ∈ Risch.GK.C6a.resFactorsC C B mc r, (rootsZK Ck Ri : Set Ck)) := by
  classical
  obtain ⟨R0, hR0, -⟩ := hnl
  unfold Risch.GK.C6a.resFactorsC at hR0 ⊢
  rcases hg : Risch.GK.C6a.resPolyC C B mc r with _ | g
  · rw [hg] at hR0; simp at hR0
  rw [hg] at hR0
  dsimp only at hR0 ⊢
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [Risch.GK.M4.P8.factorK] at hR0
  obtain ⟨p₀, hp₀, rfl⟩ := Option.map_eq_some_iff.1 hg
  have hroot : z ∈ rootsZK Ck (Risch.GK.C4.resFinC C.n mc r * p₀) := by
    rw [Risch.GK.M2.mem_rootsZK hg0, CPolynomial.toPoly_mul, Polynomial.eval₂_mul]
    rcases hz with h | h
    · rw [h, zero_mul]
    · rw [h p₀ hp₀, mul_zero]
  obtain ⟨fe, hfe, hzfe⟩ := (mem_rootsZK_iff_factorK hg0 z).1 hroot
  have hlc := ((factorK_spec _ hg0).2.2 fe hfe).1
  have hmem : z ∈ ⋃ Ri ∈ (Risch.GK.M4.P8.factorK (Risch.GK.C4.resFinC C.n mc r * p₀)).map
      (fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1), (rootsZK Ck Ri : Set Ck) := by
    simp only [Set.mem_iUnion, Finset.mem_coe]
    refine ⟨fe.1, List.mem_map.2 ⟨fe, hfe, ?_⟩, hzfe⟩
    rw [hlc, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  have := Submodule.smul_mem (Submodule.span K _) (n : K) (Submodule.subset_span hmem)
  rwa [Algebra.smul_def, map_natCast] at this

/-- With a nonlinear factor, `R_∞` answers. -/
lemma resInfC_some_of_hnlK {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {r : BElt K}
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC C B mc r, 2 ≤ Ri.natDegree) :
    ∃ p₀, Risch.GK.C4.resInfC C B r = some p₀ := by
  obtain ⟨R0, hR0, -⟩ := hnl
  unfold Risch.GK.C6a.resFactorsC at hR0
  rcases hg : Risch.GK.C6a.resPolyC C B mc r with _ | g
  · rw [hg] at hR0; simp at hR0
  obtain ⟨p₀, hp₀, -⟩ := Option.map_eq_some_iff.1 hg
  exact ⟨p₀, hp₀⟩

/-- **The residues lie in the `K`-span of the residue factors' roots** (`res_span_C` over `K`). -/
theorem res_span_CK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0)
    (hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (R : AlgRealK inp Ck L) (p : DPlace Ck L) :
    p.res R.gVal ∈
      Submodule.span K (⋃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), (rootsZK Ck Ri : Set Ck)) := by
  classical
  by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (phiK R hC a)).order ≠ 0
  swap
  · push Not at hseen
    rw [res_unseen_K R hC p hseen]
    exact Submodule.zero_mem _
  -- a nonlinear factor, its field, a root
  obtain ⟨R0, hR0, h20⟩ := hnl
  obtain ⟨i, hi, hRi⟩ := List.getElem_of_mem hR0
  have hmem : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈
      Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have h2 : 2 ≤ ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree := by
    rw [List.getD_eq_getElem _ _ hi, hRi]; exact h20
  obtain ⟨hmonπ, hirrπ⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have : Fact (Irreducible (tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))) := ⟨hirrπ⟩
  have h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)
      (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i) = true :=
    PresComplete.complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmonπ) hirrπ
      (le_trans h2 (Nat.le_mul_of_pos_right _ Risch.GK.M4.P6.d_pos))
  have := Risch.GK.M2.fact_presField _ _ h
  have : Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ _ h) inp.C).toPolyK) := ⟨irr_mapC_of_acceptK _ hA⟩
  have hπ0 : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ≠ 0 := fun h0 => by
    rw [h0, CPolynomial.toPoly_zero] at hmonπ; exact Polynomial.not_monic_zero hmonπ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ck, (tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)).eval₂
      (algebraMap K Ck) ρ = 0 := by
    have hdeg : ((tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0)).map
        (algebraMap K Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirrπ).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ρ, by rw [← Polynomial.eval_map]; exact hρ⟩
  set ι := Risch.GK.M2.presHom _ _ h with hιdef
  set τ := Risch.GK.M2.embP _ _ h ρ hρ with hτdef
  have hτ : ∀ q, τ (ι q) = algebraMap K Ck q := embP_presHom _ _ h ρ hρ
  have hseenK : ∃ z : FF (CM.mapC ι inp.C), z ≠ 0 ∧ (p.φ (embRKK ι R τ hτ z)).order ≠ 0 := by
    obtain ⟨a, ha, ho⟩ := hseen
    exact ⟨Risch.GK.BC.bcMap ι inp.C a, (_root_.map_ne_zero _).2 ha, by rw [embRKK_bcMap]; exact ho⟩
  obtain ⟨Q, e, hpQ⟩ := dover_gen _ τ (embRKK_C ι R τ hτ) p hseenK
  have hnl : ∃ Ri ∈ Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree := ⟨R0, hR0, h20⟩
  -- the setting
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := fun h0 => hVm.ne_zero (by
    show CPolynomial.toPoly (remC inp B mc).d = 0; rw [h0]; rfl)
  have hfk := Risch.GK.C4.factorK_eq hrd
  obtain ⟨Bs, mcs, hf, hfac⟩ := Risch.GK.C4.inf_setting (C := inp.C) hC.hn hC.hl
  have hcs := Risch.GK.C4.checkSupp_resSuppK hB hC.hn hC.hl (remC inp B mc) hrd hf
  have hsQ : Risch.GC.K.SuppFacts (Sk K) inp.C B mc Bs mcs (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bs mcs) := by
    unfold Risch.GK.C4.resSuppK
    rw [hfk]
    exact Risch.GC.K.checkSupp_facts inp.C hcs
  have hBs : checkMaxAt inp.C.atInf Bs mcs = true := by
    have h' := hcs
    simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.2
  have hK := isAlgebraic_NF (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i)) ι
  have hsK := Risch.GK.BC.suppFacts_bcSupp ι (FDk (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i)))
    (Sk K) inp.C hC.hn hK hB hBs _ hsQ
  rw [res_gValK R hC hB hd p]
  rcases Q with v | w'
  · by_cases hl : ∃ fK ∈ (Risch.GK.BC.bcSupp ι (FDk (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i))).toIrrCert
        (FDk (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i))) inp.C mc mcs
        (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bs mcs)).fins, ∃ wK ∈ fK.places,
        Risch.GC.K.PlaceIs (CM.mapC ι inp.C) wK v.asIdeal
    · -- a listed place: `bcAt w μₖ` over a `K`-place of a fibre over a factor of `r.d`
      obtain ⟨fK, hfK, wK, hwK, hP⟩ := hl
      have hfK' := hfK
      rw [Risch.GK.BC.bcSupp_fins] at hfK'
      obtain ⟨zb, hzb, hfeq⟩ := List.mem_map.1 hfK'
      obtain ⟨z, hz, hzb'⟩ := List.mem_flatMap.1 hzb
      obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb'
      rw [← hfeq] at hwK
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hwK
      obtain ⟨haw, haμ, hapi⟩ := Risch.GK.BC.mem_tPK ha
      simp only [Risch.GK.C4.resSuppK, hfk] at hz
      obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hz
      have hπ : qe.1 ∈ ((Fk K).factor (remC inp B mc).d).map (·.1) := List.mem_map.2 ⟨qe, hqe, rfl⟩
      rw [Risch.GK.C2.fibreC2_π] at hapi
      subst hapi
      rw [hfeq] at hwK
      obtain ⟨-, -, θ, -, hθμ, -, hres⟩ := res_fin_coreKK ι R _ hC hB hsK (remC inp B mc) hR hπ haw
        haμ hfK hwK v hP τ hτ p e hpQ
      obtain ⟨hμm, -, he1⟩ := Risch.GK.C4.fibre_mu hB hrd hπ haw
      obtain ⟨rv, hrv, hroot⟩ := Risch.GK.C4.readFin_root inp.C B mc hB (remC inp B mc) hR hVm qe.1 hπ a.1 haw
      rw [hres rv hrv]
      have he0 : (a.1.e : K) ≠ 0 := by exact_mod_cast (show a.1.e ≠ 0 by omega)
      have hz := root_of_evalModK hμm hθμ _ _ hroot
      rw [eval_nredK hμm hθμ, CPolynomial.toPoly_mul, Polynomial.eval₂_mul, Risch.GK.C4.tp_pC,
        Polynomial.eval₂_C] at hz
      have hsp := span_of_root_CK (Ck := Ck) hnl (e * a.1.e) _ (Or.inl hz)
      convert hsp using 1
      have he0' : algebraMap K Ck (a.1.e : K) ≠ 0 := (_root_.map_ne_zero _).2 he0
      rw [map_natCast] at he0'
      rw [one_div, map_inv₀, map_natCast]
      push_cast
      field_simp
    · -- not listed: `r.d` is a unit there; the residue is `0`
      push Not at hl
      have hv : algebraMap (Polynomial (NF (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i))))
          (Risch.GC.K.OC (CM.mapC ι inp.C)) ((tp (remC inp B mc).d).map ι) ∉ v.asIdeal := by
        intro hv
        obtain ⟨fK, hfK, wK, hwK, hP⟩ := Risch.GK.BC.listed_bcSupp ι
          (FDk (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i))) (Sk K) inp.C hC.hn hK hB hBs _ hsQ
          (remC inp B mc).d (fun v' hv' => by
            obtain ⟨k, hk, j, hj, hP⟩ := Risch.GK.C4.listed_of_memK hB (remC inp B mc) hrd v' hv'
            refine ⟨_, ?_, _, List.getElem_mem hj, hP⟩
            have := List.getElem_mem hk
            simp only [Risch.GK.C4.resSuppK, hfk]; exact this) v hv
        exact hl fK hfK wK hwK hP
      rw [res_fin_unlistedKK ι R hC hsK.fin (remC inp B mc) v hv τ hτ p e hpQ]
      exact Submodule.zero_mem _
  · -- at infinity: every place is listed
    have hBi := checkMax_atInfK hC.hn hC.hl hf
    obtain ⟨jj, hj, hP⟩ := Risch.GC.K.inf_listed_of _ hsK w'
    have hpl := Risch.GK.BC.bcSupp_inf_places ι
      (FDk (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i))).toIrrCert
      (FDk (presField (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i))) inp.C mc mcs
      (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bs mcs)
    have hmemj := List.getElem_mem hj
    have hP' := hP
    obtain ⟨wK, hwK, hwKeq⟩ : ∃ wK, wK ∈ _ ∧ wK = _ := ⟨_, hmemj, rfl⟩
    rw [← hwKeq] at hP'
    rw [hpl] at hwK
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hwK
    obtain ⟨ha1, ha2, -⟩ := Risch.GK.BC.mem_tPK ha
    have hwK' := hmemj
    rw [← hwKeq] at hwK'
    obtain ⟨-, -, θ, -, hθμ, -, hres⟩ := res_inf_coreKK ι R _ hC hB hBi hsK (remC inp B mc) hrd ha1 ha2
      hwK' w' hP' τ hτ p e hpQ
    obtain ⟨hμm, -, he1⟩ := hfac a.1 ha1
    have he0 : (a.1.e : K) ≠ 0 := by exact_mod_cast (show a.1.e ≠ 0 by omega)
    -- the reading at `w`, an entry of `R_∞`
    obtain ⟨p₀, hp₀⟩ := resInfC_some_of_hnlK hnl
    have hp₀' := hp₀
    rw [Risch.GK.C4.resInfC_eq B (remC inp B mc) hf] at hp₀'
    obtain ⟨zs, hzs, hzp⟩ := Option.map_eq_some_iff.1 hp₀'
    obtain ⟨b, hb, hfb⟩ := (Risch.GC.C4.mapM_mem _ _ _ hzs).1 a.1 ha1
    obtain ⟨rv, hrv, rfl⟩ := Option.map_eq_some_iff.1 hfb
    rw [hres rv hrv]
    -- through `K̄`
    let ιc : AlgebraicClosure K →ₐ[K] Ck := IsAlgClosed.lift
    obtain ⟨θ₀, hθ₀, hιθ⟩ := exists_preimage_rootK ιc hμm.ne_zero hθμ
    have hn := (Risch.GK.C4.normPoly_root_iff zs (Risch.GK.C4.entries_monic B (remC inp B mc) hfac hzs)
      (Polynomial.aeval θ₀ (tp (nred a.1.μ (pCK (1 / (a.1.e : K)) * rv))))).2
      ⟨_, hb, θ₀, by rw [Polynomial.aeval_def]; exact hθ₀, rfl⟩
    have hz : (tp p₀).eval₂ (algebraMap K Ck)
        ((tp (nred a.1.μ (pCK (1 / (a.1.e : K)) * rv))).eval₂ (algebraMap K Ck) θ) = 0 := by
      have h1 := congrArg ιc hn
      rw [map_zero, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply ιc θ₀, hιθ, hzp] at h1
      rw [← Polynomial.aeval_def, ← Polynomial.aeval_def]
      exact h1
    rw [eval_nredK hμm hθμ, CPolynomial.toPoly_mul, Polynomial.eval₂_mul, Risch.GK.C4.tp_pC,
      Polynomial.eval₂_C] at hz
    have hsp := span_of_root_CK (Ck := Ck) hnl (e * a.1.e) _ (Or.inr fun p₁ h1 => by
      rw [hp₀] at h1; cases h1; exact hz)
    convert hsp using 1
    have he0' : algebraMap K Ck (a.1.e : K) ≠ 0 := (_root_.map_ne_zero _).2 he0
    rw [map_natCast] at he0'
    rw [one_div, map_inv₀, map_natCast]
    push_cast
    field_simp

end Span

end Risch.GK.C6c
