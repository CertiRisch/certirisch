import Risch.GC.C6c.SemRes6
import Risch.GC.C6c.SemRes3

/-!
# ADR 0065 C6c-6: S2 `resDivCK_res` (C6-4 over `Kᵢ`)

Statement verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d6/frozen-v2/Draft.lean`). `resDivCK` is
`(mC, bcSupp, mDsC)` (C6a's `resDivCK_eq`); at a `K`-place over a listed `bcAt w μₖ` (finite, through `bcSupp_fins`
and `mem_tPK`; at infinity every place is listed, `inf_listed_of`), `res_fin_coreK`/`res_inf_coreK` give a root `θ`
of `τ(μₖ)` with `res_p = e·r_w(θ)`, and P8's `avg_step` averages it to `τ(e·Tr(r_w mod μₖ)/deg μₖ)`, whose coordinate
`k` is `e/m` times the divisor's entry (C6a's `resDivCK_spec`, `mDsC_inf`). At an unlisted finite place `r` and `x`
are regular (`res_fin_unlistedK`) and the entry is `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicSR7 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Semantic

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **At a finite `K`-place not containing `r.d`:** `res_p(r) = 0`. -/
theorem res_fin_unlistedK [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (hC : CHyp inp.C)
    {B : OrderBasis} {mc : MaxCert} (hB : checkMax inp.C B mc = true) {K : Type} [Field K] [DecidableEq K]
    [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
    (hmaxK : Risch.GC.K.BasisFacts (inp.C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc)) (r : BElt)
    (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K)))
    (hv : algebraMap (Polynomial K) (Risch.GC.K.OC (inp.C.baseChange K)) ((tp r.d).map (algebraMap ℚ K)) ∉ v.asIdeal)
    (τ : K →+* Ck) (p : DPlace Ck L) (e : ℕ) (hpQ : DOverK K R τ p (.inl v) e) :
    p.res (phiC R hC (BElt.val inp.C B r)) = 0 := by
  set V := v.valuation (FF (inp.C.baseChange K))
  have h : RelV (embRK K R τ) V p e := hpQ
  have hO : ∀ a : Risch.GC.K.OC (inp.C.baseChange K), V (algebraMap _ (FF (inp.C.baseChange K)) a) ≤ 1 := fun a =>
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := FF (inp.C.baseChange K)) v a
  have hι : ∀ q : Polynomial K, algebraMap (Polynomial K) (FF (inp.C.baseChange K)) q =
      algebraMap (Risch.GC.K.OC (inp.C.baseChange K)) (FF (inp.C.baseChange K))
        (algebraMap (Polynomial K) (Risch.GC.K.OC (inp.C.baseChange K)) q) := fun q =>
    IsScalarTower.algebraMap_apply _ _ _ q
  have hd1 : V (algebraMap (Polynomial K) (FF (inp.C.baseChange K)) ((tp r.d).map (algebraMap ℚ K))) = 1 := by
    rw [hι]
    refine le_antisymm (hO _) (not_lt.1 fun hlt => hv ?_)
    exact (v.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange K)) _).1 hlt
  have hg : V (bcMap K inp.C (BElt.val inp.C B r)) ≤ 1 := by
    rw [val_eq_vecL, map_mul, map_inv₀]
    erw [bcMap_vecL]
    rw [bcMap_iota, Valuation.map_mul, Valuation.map_inv,
      show (tp r.d).map (Rat.castHom K) = (tp r.d).map (algebraMap ℚ K) from rfl, hd1, inv_one, mul_one]
    exact hO (Risch.GC.K.zOC hmaxK (r.c.map (mapP (K := K))))
  have hx : V (xF (inp.C.baseChange K)) ≤ 1 := by
    rw [Risch.GC.K.xF_eq_algebraMap, hι]; exact hO _
  rw [DPlace.res, M1.DPlace.w_eq R p, ← embRK_xF R τ, ← embRK_bcMap_phiC R hC τ]
  exact res_mul_of_ot (h.ot_nonneg hg) (ot_ld_of_ot (h.ot_nonneg hx))

/-- **C6c-6-S2 `resDivCK_res`** (C6-4 over `Kᵢ`; P8's `resDivPK_spec`, semantic conjunct). -/
theorem resDivCK_res [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (R : AlgReal inp Ck L) (τ : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i) →+* Ck) (p : DPlace Ck L)
    (Q : Risch.GC.K.Place (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))) (e : ℕ)
    (hpQ : DOverK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) R τ p Q e) :
    ∃ a : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i), τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
      (m : ℚ) * crdK (C6a.resFieldC inp.C B mc (remC inp B mc) i) a k =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
          (mDs.getD k default) Q : ℚ) := by
  classical
  have hB := checkMax_of_accept hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := by
    intro h0
    change (C3.hermC inp.C B (gC inp B mc)).r.d = 0 at h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨m', s', mDs', Bi', mci', hres, hfin, -, hsK, hlen, hmults, hfinR, hlist⟩ :=
    C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hR hVm i hi h2
  rw [hs] at hres
  obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ s = s' ∧ mDs = mDs' := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hres; exact hres
  -- the run's value of `resDivCK`
  obtain ⟨pinf, hpinf⟩ : ∃ q, C4.resInfC inp.C B (remC inp B mc) = some q := by
    unfold C6a.resFactorsC at hi
    cases h : C6a.resPolyC inp.C B mc (remC inp B mc) with
    | none => rw [h] at hi; simp at hi
    | some q =>
      unfold C6a.resPolyC at h
      obtain ⟨q', hq', -⟩ := Option.map_eq_some_iff.1 h
      exact ⟨q', hq'⟩
  have hI : ∀ w ∈ (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX).places,
      C4.readInfC inp.C B (remC inp B mc) (C4.ofK w) = some (C6a.rdI inp.C B (remC inp B mc) w) := by
    intro w hw
    rw [C4.resInfC_eq B (remC inp B mc) hfin] at hpinf
    obtain ⟨zs, hzs, -⟩ := Option.map_eq_some_iff.1 hpinf
    obtain ⟨b, -, hb⟩ := (C4.mapM_mem _ _ _ hzs).1 (C4.ofK w) (List.mem_map_of_mem hw)
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hb
    rw [C6a.rdI, hv]; rfl
  have hF : ∀ z ∈ (factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1), ∀ w ∈ z.places,
      C4.readFinC inp.C B (remC inp B mc) (C4.ofK w) = some (C6a.rdF inp.C B (remC inp B mc) w) := by
    intro z hz w hw
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hz
    obtain ⟨v, hv, -⟩ := C4.fin_reading_root hB (remC inp B mc) hR hVm qe.1 (List.mem_map.2 ⟨qe, hqe, rfl⟩) w hw
    rw [C6a.rdF, hv]; rfl
  have heq := C6a.resDivCK_eq inp.C B mc (remC inp B mc) i hfin hF hI
  rw [hs] at heq
  obtain ⟨hm, hsdef, hmdef⟩ : m = _ ∧ s = _ ∧ mDs = _ := by
    simp only [Option.some.injEq, Prod.mk.injEq] at heq; exact heq
  rw [res_gVal hC hB hd R p]
  have hkd : k < ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree := hlen ▸ hk
  rcases Q with v | w'
  · by_cases hl : ∃ fK ∈ s.fins, ∃ wK ∈ fK.places,
        Risch.GC.K.PlaceIs (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) wK v.asIdeal
    · -- a listed place: `bcAt w μₖ` over a ℚ-place `w` of a fibre over a factor of `r.d`
      obtain ⟨fK, hfK, wK, hwK, hP⟩ := hl
      have hfK' := hfK
      rw [hsdef, C6a.bcSupp_fins] at hfK'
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
      obtain ⟨rv, hrv, hwd⟩ := hfinR qe.1 a.1 hπ haw a.2 haμ v hP
      obtain ⟨hlc, hirr, θ, hθ, hθi, -, hres⟩ := res_fin_coreK R (C6a.resFieldC inp.C B mc (remC inp B mc) i) hC hB
        hsK (remC inp B mc) hR hπ haw haμ hfK hwK v hP τ p e hpQ
      refine ⟨(e : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) *
        (trK a.2 (nred a.2 (mapP rv)) / (a.2.natDegree : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))), ?_, ?_⟩
      · rw [hres rv hrv]; exact M4.P8.avg_step _ τ a.2 hlc hirr θ hθ hθi rv e
      · rw [hwd k hk, show ((e : ℕ) : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) =
          ((e : ℚ) : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) by push_cast; rfl, crdK_ratMul]
        ring
    · -- not listed: `r.d` is a unit there; residue and entry `0`
      push Not at hl
      have hz0 : Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
          (mDs.getD k default) (.inl v) = 0 :=
        Risch.GC.K.wdivFun_inl_zero _ v fun fw hfw x hx hPx => hl fw hfw x hx hPx
      have hv : algebraMap (Polynomial (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
          (Risch.GC.K.OC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))))
          ((tp (remC inp B mc).d).map (algebraMap ℚ _)) ∉ v.asIdeal := by
        intro hv
        obtain ⟨fK, hfK, wK, hwK, hP⟩ := hlist v hv
        exact hl fK hfK wK hwK hP
      refine ⟨0, ?_, ?_⟩
      · rw [map_zero, res_fin_unlistedK R hC hB hsK.fin (remC inp B mc) v hv τ p e hpQ, avgOver_zero']
      · rw [hz0, crdK_zero]; simp
  · -- at infinity: every place is listed
    have hBi := checkMax_atInf hC.hn hC.hl hfin
    obtain ⟨j, hj, hP⟩ := Risch.GC.K.inf_listed_of _ hsK w'
    have hpl := C6a.bcSupp_inf_places C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i) inp.C mc mci'
      ⟨(factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1),
        C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX⟩
    rw [← hsdef] at hpl
    have hjT : j < (M4.P8.tPK (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i))
        (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX) s.inf.π).length := by
      have := hj; rw [hpl, List.length_map] at this; exact this
    set a := (M4.P8.tPK (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i))
      (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX) s.inf.π)[j] with hadef
    have hwj : s.inf.places[j] = PlaceWK.bcAt (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i)).toIrrCert a.1 a.2
        s.inf.π := by
      rw [List.getElem_of_eq hpl hj, List.getElem_map]
    have hmemT : a ∈ M4.P8.tPK (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i))
        (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX) s.inf.π := List.getElem_mem hjT
    obtain ⟨ha1, ha2, -⟩ := M4.P8.mem_tPK hmemT
    have hwK : PlaceWK.bcAt (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i)).toIrrCert a.1 a.2 s.inf.π ∈
        s.inf.places := hwj ▸ List.getElem_mem hj
    have hP' := hP
    rw [hwj] at hP'
    obtain ⟨hlc, hirr, θ, hθ, hθi, -, hres⟩ := res_inf_coreK R (C6a.resFieldC inp.C B mc (remC inp B mc) i) hC hB
      hBi hsK (remC inp B mc) hrd ha1 ha2 hwK w' hP' τ p e hpQ
    refine ⟨(e : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) *
      C6a.avgVI (C6a.resFieldC inp.C B mc (remC inp B mc) i) inp.C B (remC inp B mc) a.1 a.2, ?_, ?_⟩
    · rw [hres _ (hI a.1 ha1)]; exact M4.P8.avg_step _ τ a.2 hlc hirr θ hθ hθi _ e
    · have hπs : s.inf.π = (b2_facs (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i))
          (mapP (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX).π)).headD pXK := by rw [hsdef]; rfl
      have hmem' : (a.1, a.2) ∈ M4.P8.tPK (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i))
          (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX) ((b2_facs (C4.F (C6a.resFieldC inp.C B mc (remC inp B mc) i))
          (mapP (C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX).π)).headD pXK) := by
        rw [← hπs]; exact hmemT
      have hden := mC_den_inf (C6a.resFieldC inp.C B mc (remC inp B mc) i) inp.C B (remC inp B mc)
        ⟨(factorQ (remC inp B mc).d).map (fun qe => C2.fibreC2 C4.F C4.S inp.C B mc qe.1),
          C2.fibreC2 C4.F C4.S inp.C.atInf Bi' mci' pX⟩ hmem' hkd
      rw [Risch.GC.K.wdivFun_inr_of _ hsK (hmults k hk) j hj w' hP, hmdef,
        C6a.mDsC_inf _ _ _ _ _ mc mci' _ k hkd, ← hsdef, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjT),
        List.getElem_map, ← hadef, mul_comm ((C6a.mC _ _ _ _ _ _ : ℕ) : ℚ),
        M4.P7.num_mul_of_den_dvd _ _ hden, ← hm,
        show ((e : ℕ) : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) =
          ((e : ℚ) : NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) by push_cast; rfl, crdK_ratMul]
      ring

end Semantic

end Risch.GC.C6c
