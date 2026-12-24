import Risch.GK.C6c.SemResKK4
import Risch.GK.C6c.SemResDivK
import Risch.GK.C6c.SemRBCore

/-!
# ADR 0065 GK group 5 (over a constant field `K`): S2 over `Kᵢ` (`resDivCK_resK`) and the residues' algebraicity

Port of `Risch/GC/C6c/SemRes7.lean` (`resDivCK_res`, C6c-6-S2) and `SemRes8.lean` (`res_isAlgebraic_C`) over `K`, with
decisions (5)–(7) (§28.53), in one statement: at a `DPlace` over a place `Q` of `C_{Kᵢ}` (index `e`, through
`embRKK presHom R τ hτ`), the residue of `g` is algebraic over `K`, and for every coordinate `(k, j)` there is
`a ∈ Kᵢ` with `τ a = π_ρ(res_p g)` (`ρ = τ(θ)`, `π_ρ` relative to `K`) and `m·crdKQ(a)ₖⱼ = e·wdiv(Δ_{k,j})(Q)`.
`resDivCK` is `(mCK, bcSupp, mDsCK)` (`resDivCK_eqK`); at a listed `bcAt w μₖ` (finite: `bcSupp_fins`, `mem_tPK`;
at infinity every place is listed, `inf_listed_of`) `res_fin_coreKK`/`res_inf_coreKK` give a root `θ` of `τ(μₖ)` with
`res_p = e·r_w(θ)`, and `avg_stepK` averages it to `τ(e·Tr(r_w mod μₖ)/deg μₖ)`, whose coordinate `(k, j)` is `e/m`
times the divisor's entry (`resDivCK_specK`, `mDsCK_inf`). At an unlisted finite place `res_p = 0`
(`res_fin_unlistedKK`) and the entry is `0`.

Then the `hS2`/`halg` hypotheses of `torsion_of_elementary_CKK_of`, `rbCoreKK_of`, `rbGateKK_of`, `rbPrinKK_of` are
discharged: `rbCoreKK`, `rbGateKK`, `rbPrinKK` at the run's `resDivCK`. Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField IsDedekindDomain
open Risch.GCInt (DPlace)
open Risch.GC.C6c (DOverG)
open Risch.GK.C4 (Fk Sk FDk)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- Coordinates of `n·a`. -/
lemma crdKQ_natMul (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))]
    (hm : (tp π).Monic) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] (ρ : Ck)
    (hρ : (tp π).eval₂ (algebraMap K Ck) ρ = 0) (n : ℕ) (a : NF (presField w)) (k : ℕ) (j : Fin (ClassCBase.d K)) :
    Risch.GK.C6a.crdKQ (K := K) π.natDegree w ((n : NF (presField w)) * a) k j =
      (n : ℚ) * Risch.GK.C6a.crdKQ (K := K) π.natDegree w a k j := by
  have hn : (n : NF (presField w)) = Risch.GK.M2.presHom π w h (n : K) := by rw [map_natCast]
  show coordLin j (Risch.GK.M2.crdK π.natDegree w _ k) = _ * coordLin j (Risch.GK.M2.crdK π.natDegree w _ k)
  rw [hn, crdK_presHom_mul π w h hm ρ hρ, show ((n : K) * _) = ((n : ℚ) : K) * _ by push_cast; rfl,
    ← Rat.smul_def, map_smul, smul_eq_mul]

/-- Coordinates of `0`. -/
lemma crdKQ_zero (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))]
    (hm : (tp π).Monic) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] (ρ : Ck)
    (hρ : (tp π).eval₂ (algebraMap K Ck) ρ = 0) (k : ℕ) (j : Fin (ClassCBase.d K)) :
    Risch.GK.C6a.crdKQ (K := K) π.natDegree w 0 k j = 0 := by
  have := crdKQ_natMul π w h hm ρ hρ 0 0 k j
  rwa [Nat.cast_zero, zero_mul, Nat.cast_zero, zero_mul] at this

omit [ClassCBase K] in
/-- `e·r(θ)` is algebraic over `K` for `θ` algebraic over `K`. -/
lemma isAlg_evalK {Ck : Type} [Field Ck] [Algebra K Ck] {θ : Ck} (hθ : IsAlgebraic K θ) (e : ℕ) (r : Poly K) :
    IsAlgebraic K ((e : Ck) * (tp r).eval₂ (algebraMap K Ck) θ) := by
  have hθi := hθ.isIntegral
  have he : IsIntegral K (e : Ck) := by
    have := isIntegral_algebraMap (R := K) (A := Ck) (x := (e : K))
    rwa [map_natCast] at this
  refine IsIntegral.isAlgebraic (he.mul ?_)
  rw [Polynomial.eval₂_eq_sum_range]
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (hθi.pow i)

local instance instFactMonicSRKK5 {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) :
    Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Semantic

variable [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **C6c-6-S2 over `Kᵢ` (`resDivCK_resK`), with the residues' algebraicity over `K`.** -/
theorem resDivCK_resK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (w : PresW) (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs))
    (R : AlgRealK inp Ck L) (τ : NF (presField w) →+* Ck)
    (hτ : ∀ q, τ (Risch.GK.M2.presHom _ w h q) = algebraMap K Ck q) (p : DPlace Ck L)
    (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C)) (e : ℕ)
    (hpQ : DOverG (embRKK (Risch.GK.M2.presHom _ w h) R τ hτ) p Q e) :
    IsAlgebraic K (p.res R.gVal) ∧
      ∀ k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree,
        ∀ j : Fin (ClassCBase.d K), ∃ a : NF (presField w),
          τ a = Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) (p.res R.gVal) ∧
          (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
            w a k j = (e : ℚ) * (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s
              (mDs.getD (Risch.GK.C6a.crdIdx k j) default) Q : ℚ) := by
  classical
  have hmem : ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) ∈ (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)) := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmonπ, hirrπ⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have : Fact (Irreducible (tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))) := ⟨hirrπ⟩
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := fun h0 => hVm.ne_zero (by
    show CPolynomial.toPoly (remC inp B mc).d = 0; rw [h0]; rfl)
  have hρ := root_of_embK ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h τ hτ
  obtain ⟨m', s', mDs', Bi', mci', hres, hfin, -, hsK, hlen, hmults, hfinR, hlist⟩ :=
    resDivCK_specK inp.C B mc hB hC.hn hC.hl (remC inp B mc) hR hVm i w h
  rw [hs] at hres
  obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ s = s' ∧ mDs = mDs' := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hres; exact hres
  -- the run's value of `resDivCK`
  have hfk := Risch.GK.C4.factorK_eq hrd
  have hF : ∀ z ∈ (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci').fins, ∀ w' ∈ z.places,
      Risch.GK.C4.readFinC inp.C B (remC inp B mc) w' = some (rdFK inp.C B (remC inp B mc) w') := by
    intro z hz w' hw'
    simp only [Risch.GK.C4.resSuppK, hfk, List.mem_map] at hz
    obtain ⟨qe, hqe, rfl⟩ := hz
    obtain ⟨v, hv, -⟩ := Risch.GK.C4.fin_reading_root hB (remC inp B mc) hR hVm qe.1
      (List.mem_map.2 ⟨qe, hqe, rfl⟩) w' hw'
    rw [rdFK, hv]; rfl
  have hI : ∀ w' ∈ (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci').inf.places,
      Risch.GK.C4.readInfC inp.C B (remC inp B mc) w' = some (rdIK inp.C B (remC inp B mc) w') := by
    intro w' hw'
    obtain ⟨v, hv⟩ := Risch.GK.C4.readInfC_isSome_fibre hC.hn hC.hl hB hrd hfin hw'
    rw [rdIK, hv]; rfl
  have heq := resDivCK_eqK inp.C B mc (remC inp B mc) i w h hfin hF hI
  rw [hs] at heq
  obtain ⟨hm, hsdef, hmdef⟩ : m = _ ∧ s = _ ∧ mDs = _ := by
    simp only [Option.some.injEq, Prod.mk.injEq] at heq; exact heq
  rw [res_gValK R hC hB hd p]
  have hidx : ∀ k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree, ∀ j : Fin (ClassCBase.d K), Risch.GK.C6a.crdIdx k j < mDs.length := by
    intro k hk j
    rw [hlen]; unfold Risch.GK.C6a.crdIdx
    have := j.2
    nlinarith
  -- the common shape: `res_p = e·r(θ)` at a root `θ` of `τ(μₖ)`
  have hfinish : ∀ (μk : Poly (NF (presField w))) (rv : Poly K) (θ : Ck), μk.leadingCoeff = 1 →
      Irreducible (tp μk) → ((tp μk).map τ).eval θ = 0 → IsAlgebraic K θ →
      p.res (phiK R hC (BElt.val inp.C B (remC inp B mc))) = (e : Ck) * (tp rv).eval₂ (algebraMap K Ck) θ →
      (∀ k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree, ∀ j : Fin (ClassCBase.d K), (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) inp.C) s
        (mDs.getD (Risch.GK.C6a.crdIdx k j) default) Q : ℚ) = (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree w
          (Risch.AlgC.M2.trK μk (nred μk (CM.pm (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) rv)) / (μk.natDegree : NF (presField w))) k j) →
      IsAlgebraic K (p.res (phiK R hC (BElt.val inp.C B (remC inp B mc)))) ∧
        ∀ k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree, ∀ j : Fin (ClassCBase.d K), ∃ a : NF (presField w),
          τ a = Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) (p.res (phiK R hC (BElt.val inp.C B (remC inp B mc)))) ∧
          (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree w a k j = (e : ℚ) *
            (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) inp.C) s (mDs.getD (Risch.GK.C6a.crdIdx k j) default) Q : ℚ) := by
    intro μk rv θ hlc hirr hθ hθa hres' hwd
    rw [hres']
    refine ⟨isAlg_evalK hθa e rv, fun k hk j => ⟨(e : NF (presField w)) *
      (Risch.AlgC.M2.trK μk (nred μk (CM.pm (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) rv)) / (μk.natDegree : NF (presField w))), ?_, ?_⟩⟩
    · exact avg_stepK ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h hmonπ τ hτ μk hlc hirr θ hθ hθa rv e
    · rw [hwd k hk j, crdKQ_natMul ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h hmonπ _ hρ]
      ring
  rcases Q with v | w'
  · by_cases hl : ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,
        Risch.GC.K.PlaceIs (CM.mapC (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) inp.C) wK v.asIdeal
    · -- a listed place: `bcAt w μₖ` over a `K`-place of a fibre over a factor of `r.d`
      obtain ⟨fK, hfK, wK, hwK, hP⟩ := hl
      have hfK' := hfK
      rw [hsdef, Risch.GK.BC.bcSupp_fins] at hfK'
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
      obtain ⟨rv, hrv, hwd⟩ := hfinR qe.1 a.1 hπ haw a.2 haμ v hP
      obtain ⟨hlc, hirr, θ, hθ, hθμ, hμ0, hres'⟩ := res_fin_coreKK (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) R (FDk (presField w)) hC hB hsK (remC inp B mc) hR hπ haw
        haμ hfK hwK v hP τ hτ p e hpQ
      have hθa : IsAlgebraic K θ := ⟨tp a.1.μ, fun h0 => hμ0 (CPolynomial.toPoly_injective
        (by rw [h0, CPolynomial.toPoly_zero])), by rw [aeval_def]; exact hθμ⟩
      exact hfinish a.2 rv θ hlc hirr hθ hθa (hres' rv hrv) hwd
    · -- not listed: `r.d` is a unit there; residue and entry `0`
      push Not at hl
      have hz0 : ∀ (k : ℕ) (j : Fin (ClassCBase.d K)), Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) inp.C) s
          (mDs.getD (Risch.GK.C6a.crdIdx k j) default) (.inl v) = 0 := fun k j =>
        Risch.GC.K.wdivFun_inl_zero _ v fun fw hfw x hx hPx => hl fw hfw x hx hPx
      have hv : algebraMap (Polynomial (NF (presField w))) (Risch.GC.K.OC (CM.mapC (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) inp.C))
          ((tp (remC inp B mc).d).map (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h)) ∉ v.asIdeal := by
        intro hv
        obtain ⟨fK, hfK, wK, hwK, hP⟩ := hlist v hv
        exact hl fK hfK wK hwK hP
      rw [res_fin_unlistedKK (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) R hC hsK.fin (remC inp B mc) v hv τ hτ p e hpQ]
      refine ⟨isAlgebraic_zero, fun k hk j => ⟨0, ?_, ?_⟩⟩
      · rw [map_zero, ← map_zero (algebraMap K Ck), Risch.GK.M2.avgOverF_algebraMap]
      · rw [hz0, crdKQ_zero ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h hmonπ _ hρ]; simp
  · -- at infinity: every place is listed
    have hBi := checkMax_atInfK hC.hn hC.hl hfin
    obtain ⟨jj, hj, hP⟩ := Risch.GC.K.inf_listed_of _ hsK w'
    have hpl := Risch.GK.BC.bcSupp_inf_places (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) (FDk (presField w)).toIrrCert (FDk (presField w)) inp.C mc mci'
      (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci')
    rw [← hsdef] at hpl
    have hjT : jj < (Risch.GK.BC.tPK (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) (FDk (presField w)) (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci').inf
        s.inf.π).length := by
      have := hj; rw [hpl, List.length_map] at this; exact this
    set a := (Risch.GK.BC.tPK (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) (FDk (presField w)) (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci').inf s.inf.π)[jj]
      with hadef
    have hwj : s.inf.places[jj] = Risch.GK.BC.PlaceWK.bcAt (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) (FDk (presField w)).toIrrCert a.1 a.2 s.inf.π := by
      rw [List.getElem_of_eq hpl hj, List.getElem_map]
    have hmemT : a ∈ Risch.GK.BC.tPK (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) (FDk (presField w)) (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci').inf
        s.inf.π := List.getElem_mem hjT
    obtain ⟨ha1, ha2, -⟩ := Risch.GK.BC.mem_tPK hmemT
    have hwK : Risch.GK.BC.PlaceWK.bcAt (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) (FDk (presField w)).toIrrCert a.1 a.2 s.inf.π ∈ s.inf.places :=
      hwj ▸ List.getElem_mem hj
    have hP' := hP
    rw [hwj] at hP'
    obtain ⟨hlc, hirr, θ, hθ, hθμ, hμ0, hres'⟩ := res_inf_coreKK (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h) R (FDk (presField w)) hC hB hBi hsK (remC inp B mc) hrd ha1 ha2
      hwK w' hP' τ hτ p e hpQ
    have hθa : IsAlgebraic K θ := ⟨tp a.1.μ, fun h0 => hμ0 (CPolynomial.toPoly_injective
      (by rw [h0, CPolynomial.toPoly_zero])), by rw [aeval_def]; exact hθμ⟩
    refine hfinish a.2 (rdIK inp.C B (remC inp B mc) a.1) θ hlc hirr hθ hθa (hres' _ (hI a.1 ha1))
      fun k hk j => ?_
    have hπs : s.inf.π = (Risch.GK.BC.b2_facs (FDk (presField w)) (CM.pm (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h)
        (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci').inf.π)).headD pXK := by rw [hsdef]; rfl
    have hden := mCK_den_inf ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w h inp.C B (remC inp B mc) (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci')
      hπs hmemT hk j
    rw [Risch.GC.K.wdivFun_inr_of _ hsK (hmults _ (hidx k hk j)) jj hj w' hP, hmdef,
      mDsCK_inf _ _ _ _ _ _ _ mc mci' _ k hk j, ← hsdef,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjT), List.getElem_map, ← hadef,
      mul_comm ((mCK _ _ _ _ _ _ _ _ : ℕ) : ℚ), Risch.AlgC.M4.P7.num_mul_of_den_dvd _ _ hden, ← hm]
    exact mul_comm _ _

end Semantic

/-! ## `hS2`, `halg` discharged at the run -/

section Run

open Risch.GC.C6c (precNC prinOfC liftSuppC)
open Risch.AlgC.M2 (scaleOf divMults degWK)

variable [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **The `Kᵢ` branch's core at the run, per coordinate divisor** (`rbCoreKK_of` with S2, `resDivCK_resK`): under an
elementary integral, the scaled coordinate divisor `D₁ = wdiv s (Δ/g)`, `Δ = mDs[crdIdx k j]`, has degree `0`. -/
theorem rbCoreKK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (w : PresW) (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs)) {Bs : OrderBasis K}
    {mcs : MaxCert K} (hf : Risch.GC.R2.finite inp.C.atInf = some (Bs, mcs)) (k : ℕ)
    (hk : k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (j : Fin (ClassCBase.d K)) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    Risch.GC.K.checkMults s (divMults (scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default))
        (mDs.getD (Risch.GK.C6a.crdIdx k j) default)) = true ∧
      ∃ D₁ : Risch.GC.K.Divisor (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C),
        ⇑D₁ = Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s
          (divMults (scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default))
            (mDs.getD (Risch.GK.C6a.crdIdx k j) default)) ∧
        C5c.Divisor.deg (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) D₁ = 0 := by
  have hmem : (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0 ∈
      Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc) := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  haveI : Fact (Irreducible (tp ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0))) := ⟨hirr⟩
  have hsF := suppFacts_runK hA hC.hn hC.hl hd i w h hs hf
  have hlen := resDivCK_length inp.C B mc (remC inp B mc) i w h hs
  have hcm : Risch.GC.K.checkMults s (mDs.getD (Risch.GK.C6a.crdIdx k j) default) = true := by
    have hlt : Risch.GK.C6a.crdIdx k j < mDs.length := by
      rw [hlen]; unfold Risch.GK.C6a.crdIdx; have := j.2; nlinarith
    exact resDivCK_checkMults inp.C B mc (remC inp B mc) i w h hs _
      (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
  exact rbCoreKK_of R hC hA _ w h hmon hsF hcm k j hel
    (fun τ hτ p Q e hpQ => (resDivCK_resK hC hA hd i hi w h hs R τ hτ p Q e hpQ).2 k hk j)
    (fun τ hτ p Q e hpQ => (resDivCK_resK hC hA hd i hi w h hs R τ hτ p Q e hpQ).1)

/-- **The degree gate over `Kᵢ` at the run, per coordinate divisor**: `degWK s (Δ/g) = 0`. -/
theorem rbGateKK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (w : PresW) (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs)) {Bs : OrderBasis K}
    {mcs : MaxCert K} (hf : Risch.GC.R2.finite inp.C.atInf = some (Bs, mcs)) (k : ℕ)
    (hk : k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (j : Fin (ClassCBase.d K)) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    degWK s (divMults (scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default))
      (mDs.getD (Risch.GK.C6a.crdIdx k j) default)) = 0 := by
  obtain ⟨hm₁, D₁, hD₁, hdeg⟩ := rbCoreKK R hC hA hd i hi w h hs hf k hk j hel
  rw [← Risch.GC.C6c.deg_wdiv_eq_degWK _ _ s (suppFacts_runK hA hC.hn hC.hl hd i w h hs hf) _ hm₁ D₁ hD₁, hdeg]

/-- **`prinOfC` answers over `Kᵢ` at genus `0` at the run, per coordinate divisor**, on the support lifted far
enough. -/
theorem rbPrinKK (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hone : mc.one.length ≤ inp.C.n) (hg : C5c.genusC δ = 0) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (w : PresW) (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true)
    [Fact (Irreducible (presField w).poly)]
    [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mDs : List Mults}
    (hs : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h = some (m, s, mDs)) {Bs : OrderBasis K}
    {mcs : MaxCert K} (hf : Risch.GC.R2.finite inp.C.atInf = some (Bs, mcs)) (k : ℕ)
    (hk : k < ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    (j : Fin (ClassCBase.d K)) (hel : HasElementaryIntegralAnyConstants L R.gVal) (Nl : ℕ)
    (hNl : precNC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (CM.mapB (Risch.GK.M2.presHom _ w h) B)
      (CM.mapB (Risch.GK.M2.presHom _ w h) Bi) δ s
      (divMults (scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default))
        (mDs.getD (Risch.GK.C6a.crdIdx k j) default)) ≤ Nl) :
    (prinOfC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) (CM.mapB (Risch.GK.M2.presHom _ w h) B)
      (CM.mapMC (Risch.GK.M2.presHom _ w h) mc) (CM.mapB (Risch.GK.M2.presHom _ w h) Bi) δ
      (liftSuppC (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C) s Nl)
      (divMults (scaleOf (mDs.getD (Risch.GK.C6a.crdIdx k j) default))
        (mDs.getD (Risch.GK.C6a.crdIdx k j) default))).isSome := by
  obtain ⟨hm₁, D₁, hD₁, hdeg⟩ := rbCoreKK R hC hA hd i hi w h hs hf k hk j hel
  have hsF := suppFacts_runK hA hC.hn hC.hl hd i w h hs hf
  have hAK := checkAccept_runK (Risch.GK.M2.presHom _ w h) hA
  obtain ⟨-, φ, hφ⟩ := C5c.principal_of_genus0 hAK hg D₁ hdeg
  obtain ⟨hs', hcm', hw, -⟩ := Risch.GC.C6c.liftSuppC_spec _ _ s hsF Nl
  have hone' : (CM.mapMC (Risch.GK.M2.presHom _ w h) mc).one.length ≤
      (CM.mapC (Risch.GK.M2.presHom _ w h) inp.C).n := by
    simp only [CM.mapMC, List.length_map]; exact hone
  exact Risch.GC.C6c.prinOfC_complete _ _ hAK hone' _ hs' _ (by rw [hcm']; exact hm₁)
    (Risch.GC.C6c.precC_liftSuppC _ _ hAK s hsF _ hm₁ _ hNl) ⟨D₁, φ, by rw [hw]; exact hD₁, hφ⟩

end Run

end Risch.GK.C6c
