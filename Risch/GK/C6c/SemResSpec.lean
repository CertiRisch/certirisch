import Risch.GK.C6c.SemRem
import Risch.GK.C4.ResZero
import Risch.Algebraic.Generic.GC.C4.ResDiv
import Risch.Algebraic.Generic.GC.C4.ResInf

/-!
# ADR 0065 GK group 5 (over a constant field `K`): C4-S5/S6 for the residue divisor by coordinates

Ported from `Risch/GC/C4/{ResFin,ResInf,ResDiv}.lean` (`resFin_lin_iff`, `resInf_lin_iff`, `resRatC_iff`,
`checkSupp_resSupp`, `listed_of_mem`, `resDivC_spec`), over `K` for GK's `resRatC` ("every residue lies in `K`") and
`resSharedK`/`resCoordK` (decision 1): the readings are constants of `K`, and at each listed place coordinate `j`'s
entry is `m·coordQ(q)ⱼ` (`resCoordK_spec`). Same proofs with GK's C4 lemmas (`fin_reading_root`, `root_readFin`,
`inf_reading_root`, `inf_root_reading`, `allLinear_iff_roots` at the run's `Fk`). Internal, unsigned. The ℚ files are
unchanged.

* `resRatC_iffK`: `resRatC` holds iff every reading, finite and at infinity, is a constant `q ∈ K`;
* `checkSupp_resSuppK`, `listed_of_memK`;
* **`resSharedK_spec`**: under `resRatC`, `resSharedK` answers with a support `checkSuppK` accepts, every
  coordinate divisor of the right shape, and `wdivFun = m·coordQ(q)ⱼ` at every listed place, `q` the reading.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding resInfC resZeroC prec_fibreC2 readFin_root fibre_mu fin_reading_root root_readFin
  resFin_mono_iff resInfC_eq inf_setting readInfC_isSome_fibre resInfC_isSome entries_monic inf_reading_root
  inf_root_reading resInf_mono_iff resZeroC_iff resZeroC_iff_hermC exists_hom_of_eigen exists_emb readFinC_red
  readInfC_red resFinC_monic sigma_u_pC exists_factor_root leftMulMatrix_bOC dvd_of_mem_factorQ ev_evalMod
  readFin_root_W readFin_value_W emb_eq_iff infEntry hermC_V normAt readInfC readFinC resFinC evalMod multMat
  exists_sigma resRatC resSuppC resDivC checkSupp_resSupp listed_of_mem resDivC_spec resDivC_spec_hermC
  resFin_lin_iff resInf_lin_iff resRatC_iff resRatC_iff_hermC

open Risch.AlgC (IrrCertSystem FactorSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2 IsDedekindDomain
open Risch.GC hiding BasisFacts IsExpansion Kμ PlaceCheck algebraMap_injective bE checkMaxAt_basis
  checkMaxAt_of_checkMax eps_algebraMap ev ev_nred ev_pC hk rhoW toPoly_denAll_ne_zero vecL xPS

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure K

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

lemma factorK_eq {g : Poly K} (hg : g ≠ 0) : Risch.GK.M4.P8.factorK g = (Fk K).factor g := by
  rw [Risch.GK.M4.P8.factorK, if_neg hg]

lemma coeff_pCK_zero (q : K) : (pCK q).coeff 0 = q := by
  rw [CPolynomial.coeff_toPoly, tp_pC, Polynomial.coeff_C_zero]

/-- **S5 over `K`, the finite half.** -/
theorem resFin_lin_iffK (hB : checkMax C B mc = true) (R : BElt K) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) :
    ((Risch.GK.M4.P8.factorK (resFinC C.n mc R)).all fun fe => fe.1.natDegree == 1) = true ↔
      ∀ π ∈ ((Fk K).factor R.d).map (·.1), ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places,
        ∃ q : K, readFinC C B R w = some (pCK q) := by
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  have hm := resFinC_monic C.n mc R hR hVm
  have h0 : resFinC C.n mc R ≠ 0 := fun h => by
    rw [h, CPolynomial.toPoly_zero] at hm; exact not_monic_zero hm
  rw [factorK_eq h0, allLinear_iff_roots (Fk K) h0]
  constructor
  · intro h π hπ w hw
    obtain ⟨v, hv, y, hy, hiff⟩ := fin_reading_root hB R hR hVm π hπ w hw
    obtain ⟨r, hr⟩ := h y hy
    exact ⟨w.e * r, by rw [hv, (hiff r).1 hr]⟩
  · intro h z hz
    obtain ⟨π, hπ, w, hw, v, hv, σ, hσ⟩ := root_readFin C B mc hB R hR hVm z hz
    obtain ⟨hμm, -, -⟩ := fibre_mu hB hd hπ hw
    obtain ⟨q, hq⟩ := h π hπ w hw
    have hvq : v = pCK q := Option.some.inj (hv.symm.trans hq)
    refine ⟨1 / w.e * q, ?_⟩
    rw [← hσ, hvq]
    erw [sigma_u_pC hμm σ.toRingHom (fun a => σ.commutes a)]

/-- **S5 over `K`, the half at infinity.** -/
theorem resInf_lin_iffK (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (B : OrderBasis K) (R : BElt K) :
    (match resInfC C B R with
      | some p => (Risch.GK.M4.P8.factorK p).all fun fe => fe.1.natDegree == 1 | none => false) = true ↔
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places,
          ∃ q : K, readInfC C B R w = some (pCK q) := by
  obtain ⟨Bi, mci, hfin, hfac⟩ := inf_setting hn hl
  rw [resInfC_eq B R hfin]
  have h0 : ∀ zs : List (Poly K × Poly K), (∀ p ∈ zs, (tp p.1).Monic) → normPoly zs ≠ 0 := fun zs hm h => by
    have := normPoly_monic zs hm
    rw [h, CPolynomial.toPoly_zero] at this; exact not_monic_zero this
  constructor
  · intro h
    refine ⟨Bi, mci, hfin, fun w hw => ?_⟩
    cases hzs : ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R) with
    | none => rw [hzs] at h; exact absurd h (by simp)
    | some zs =>
      rw [hzs] at h
      simp only [Option.map_some] at h
      rw [factorK_eq (h0 zs (entries_monic B R hfac hzs))] at h
      obtain ⟨v, hv, y, hy, hiff⟩ := inf_reading_root B R hfac hzs _ hw
      obtain ⟨r, hr⟩ := (allLinear_iff_roots (Fk K) (h0 zs (entries_monic B R hfac hzs))).1 h y hy
      exact ⟨w.e * r, by rw [hv, (hiff r).1 hr]⟩
  · rintro ⟨Bi', mci', hfin', h⟩
    have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
    obtain ⟨hB1, hB2⟩ := Prod.mk.inj hBB
    subst hB1 hB2
    obtain ⟨zs, hzs⟩ := mapM_some_of (infEntry C B R)
      ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places) fun a ha => by
        obtain ⟨q, hq⟩ := h a ha
        simp [infEntry, hq]
    rw [hzs]
    simp only [Option.map_some]
    rw [factorK_eq (h0 zs (entries_monic B R hfac hzs))]
    refine (allLinear_iff_roots (Fk K) (h0 zs (entries_monic B R hfac hzs))).2 fun z hz => ?_
    obtain ⟨a, ha, v, hv, σ, rfl⟩ := inf_root_reading B R hfac hzs z hz
    obtain ⟨q, hq⟩ := h a ha
    have hvq : v = pCK q := Option.some.inj (hv.symm.trans hq)
    refine ⟨1 / (a.e : K) * q, ?_⟩
    rw [hvq, ev_u (hfac _ ha).1, Risch.GC.K.ev_apply, tp_pC, AdjoinRoot.mk_C, map_mul, ← AdjoinRoot.algebraMap_eq,
      σ.commutes, σ.commutes, ← map_mul]

/-- **C4-S5 over `K`.** `resRatC` holds iff every reading, finite and at infinity, is a constant of `K`. -/
theorem resRatC_iffK (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt K)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resRatC C B mc R = true ↔
      (∀ π ∈ ((Fk K).factor R.d).map (·.1), ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places,
        ∃ q : K, readFinC C B R w = some (pCK q)) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places,
          ∃ q : K, readInfC C B R w = some (pCK q) := by
  rw [resRatC, Bool.and_eq_true]
  exact and_congr (resFin_lin_iffK hB R hR hVm) (resInf_lin_iffK hn hl B R)

/-- `checkSuppK` accepts the residue support over `K`. -/
lemma checkSupp_resSuppK (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt K)
    (hd : R.d ≠ 0) {Bi : OrderBasis K} {mci : MaxCert K} (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci)) :
    Risch.GC.K.checkSuppK (Sk K) C B mc Bi mci
      ⟨((Fk K).factor R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1),
        Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK⟩ = true := by
  classical
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi', mci', hfin', hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
  obtain ⟨hB1, hB2⟩ := Prod.mk.inj hBB
  subst hB1 hB2
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  obtain ⟨-, hnd, hfac⟩ := (Fk K).spec _ hd
  have hπs : (((Fk K).factor R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1)).map (·.π) =
      ((Fk K).factor R.d).map (·.1) := by
    rw [List.map_map]
    exact List.map_congr_left fun qe _ => Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C B mc qe.1
  simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.mem_range]
  refine ⟨⟨⟨⟨⟨hB, Risch.GC.K.checkMaxAt_of_checkMax hBi⟩, (fun fw hfw => ?_)⟩, ?_⟩,
    Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) _ _ _ _⟩, ?_⟩
  · obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hfw
    obtain ⟨hlc, hirr, -⟩ := hfac qe hqe
    exact Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmax hspan qe.1 hlc hirr
  · exact Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hBi hmaxI hspanI pXK (by simp [pXK])
      (by rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
          exact Polynomial.irreducible_X)
  · intro i hi j hj
    rw [hπs] at hi hj ⊢
    by_cases hij : i = j
    · left; simp [hij]
    · right
      simp only [lget, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      intro h
      exact hij ((List.Nodup.getElem_inj_iff hnd).1 h)

/-- **Every finite place containing `V` is listed** (over `K`). -/
lemma listed_of_memK (hB : checkMax C B mc = true) (R : BElt K) (hd : R.d ≠ 0)
    (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : algebraMap (Polynomial K) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal) :
    ∃ k, ∃ hk : k < (((Fk K).factor R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1)).length,
      ∃ i, ∃ hi : i < (((Fk K).factor R.d).map
          (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1))[k].places.length,
        Risch.GC.K.PlaceIs C (((Fk K).factor R.d).map
          (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1))[k].places[i] v.asIdeal := by
  classical
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  haveI := v.isMaximal
  letI : Field (Risch.GC.K.OC C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  set ψ : Polynomial K →+* (Risch.GC.K.OC C ⧸ v.asIdeal) :=
    (Ideal.Quotient.mk v.asIdeal).comp (algebraMap (Polynomial K) (Risch.GC.K.OC C))
  letI : Algebra K (Risch.GC.K.OC C ⧸ v.asIdeal) := (ψ.comp Polynomial.C).toAlgebra
  have hψ : ∀ p : Polynomial K, Polynomial.aeval (ψ Polynomial.X) p = ψ p := fun p => by
    have : (Polynomial.aeval (ψ Polynomial.X) : Polynomial K →ₐ[K] _).toRingHom = ψ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, RingHom.algebraMap_toAlgebra,
          RingHom.coe_comp, Function.comp_apply]) (by simp)
    exact congrArg (· p) this
  have hV : Polynomial.aeval (ψ Polynomial.X) (tp R.d) = 0 := by
    rw [hψ]; exact Ideal.Quotient.eq_zero_iff_mem.2 hv
  obtain ⟨qe, hqe, hqz⟩ := exists_factor_root (Fk K) hd hV
  rw [hψ] at hqz
  have hmem : algebraMap (Polynomial K) (Risch.GC.K.OC C) (tp qe.1) ∈ v.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.1 hqz
  obtain ⟨hlc, hirr, -⟩ := ((Fk K).spec _ hd).2.2 qe hqe
  set fw := Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmax hspan qe.1 hlc hirr
  have hlo : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) := by
    rw [Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C B mc qe.1]
    refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible hirr).eq_of_le
      (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  obtain ⟨Pf, -, hexp, -, hcover⟩ := Risch.GC.K.fibre_complete (S := Sk K) C B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcover _ v.isPrime hlo
  obtain ⟨ε, hε, hPV⟩ := hexp i
  obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hqe
  have hfk : (((Fk K).factor R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1))[k]'
      (by simpa using hk) = fw := by
    simp [hkq, fw]
  refine ⟨k, by simpa using hk, i.1, by rw [hfk]; exact i.2, ?_⟩
  have : (((Fk K).factor R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1))[k]'
      (by simpa using hk) |>.places[i.1]' (by rw [hfk]; exact i.2) = fw.places.get i := by simp [hfk]
  rw [this]
  exact ⟨ε, hε, hi ▸ hPV⟩

/-- **C4-S6 over `K`, by coordinates (`resSharedK_spec`).** When `resRatC` holds, `resSharedK` answers `sh` with: its
pair the run's pair at infinity; its support C2's fibres over `V`'s factors and at infinity, which `checkSuppK`
accepts; every coordinate divisor `resCoordK sh m j` of the support's shape; at each listed place a reading `q ∈ K`
recorded in `sh` with `wdivFun = m·coordQ(q)ⱼ` for every `j`; and every finite place over a root of `V` listed. -/
theorem resSharedK_spec (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt K)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) (hrat : resRatC C B mc R = true) :
    ∃ sh Bi mci, resSharedK C B mc R = some sh ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      sh.Bs = Bi ∧ sh.mcs = mci ∧
      sh.s.fins = ((Fk K).factor R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1) ∧
      sh.s.inf = Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK ∧
      Risch.GC.K.checkSuppK (Sk K) C B mc Bi mci sh.s = true ∧
      (∀ j, Risch.GC.K.checkMults sh.s (resCoordK sh (resDenK sh) j) = true) ∧
      (∀ k (hk : k < sh.s.fins.length) i (hi : i < sh.s.fins[k].places.length)
          (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C sh.s.fins[k].places[i] v.asIdeal →
          ∃ q : K, readFinC C B R sh.s.fins[k].places[i] = some (pCK q) ∧ q ∈ sh.qs.flatten ++ sh.qi ∧
            ∀ j, (Risch.GC.K.wdivFun C sh.s (resCoordK sh (resDenK sh) j) (.inl v) : ℚ) =
              resDenK sh * Risch.AlgCK.ClassCBase.coordQ q j) ∧
      (∀ i (hi : i < sh.s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf sh.s.inf.places[i] w.1.asIdeal →
          ∃ q : K, readInfC C B R sh.s.inf.places[i] = some (pCK q) ∧ q ∈ sh.qs.flatten ++ sh.qi ∧
            ∀ j, (Risch.GC.K.wdivFun C sh.s (resCoordK sh (resDenK sh) j) (.inr w) : ℚ) =
              resDenK sh * Risch.AlgCK.ClassCBase.coordQ q j) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
        algebraMap (Polynomial K) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →
          ∃ k, ∃ hk : k < sh.s.fins.length, ∃ i, ∃ hi : i < sh.s.fins[k].places.length,
            Risch.GC.K.PlaceIs C sh.s.fins[k].places[i] v.asIdeal) := by
  classical
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨hfinR, Bi, mci, hfin, hinfR⟩ := (resRatC_iffK hB hn hl R hR hVm).1 hrat
  set fins := ((Fk K).factor R.d).map (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1) with hfins
  set s : Risch.GC.K.WSuppK K Unit := ⟨fins, Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK⟩
  have hrf : ∀ k (hk : k < fins.length) i (hi : i < fins[k].places.length),
      ∃ q : K, readFinC C B R fins[k].places[i] = some (pCK q) := fun k hk i hi => by
    have hk' : k < ((Fk K).factor R.d).length := by simpa [fins] using hk
    have hfk : fins[k] = Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc (((Fk K).factor R.d)[k]).1 := by simp [fins]
    refine hfinR _ (List.mem_map.2 ⟨_, List.getElem_mem hk', rfl⟩) _ ?_
    rw [← hfk]; exact List.getElem_mem hi
  set ff := fun fw : Risch.GC.K.FibreWK K Unit => fw.places.mapM fun w => (readFinC C B R w).map (·.coeff 0)
  set fi := fun w : Risch.GC.K.PlaceWK K Unit => (readInfC C B R w).map (·.coeff 0)
  obtain ⟨qs, hqs⟩ := mapM_some_of ff fins fun fw hfw => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
    obtain ⟨r, hr⟩ := mapM_some_of (fun w => (readFinC C B R w).map (·.coeff 0)) (fins[k]).places
      fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        obtain ⟨q, hq⟩ := hrf k hk i hi
        simp [hq]
    show (ff fins[k]).isSome = true
    rw [show ff fins[k] = some r from hr]; rfl
  obtain ⟨qi, hqi⟩ := mapM_some_of fi (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places
    fun w hw => by
      obtain ⟨q, hq⟩ := hinfR w hw
      simp [fi, hq]
  set sh : ResShared K := ⟨Bi, mci, s, qs, qi⟩
  have hqsq : sh.qs = qs := rfl
  have hqiq : sh.qi = qi := rfl
  have hssq : sh.s = s := rfl
  have hres : resSharedK C B mc R = some sh := by
    unfold resSharedK
    rw [hfin]
    simp only [Option.bind_eq_bind]
    unfold resSuppK
    rw [factorK_eq hd]
    change (fins.mapM ff).bind _ = _
    rw [hqs]
    simp only [Option.bind_some]
    change ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places.mapM fi).bind _ = _
    rw [hqi]
    rfl
  obtain ⟨hql, hqget⟩ := Risch.GC.C4.mapM_getElem ff fins qs hqs
  obtain ⟨hil, higet⟩ := Risch.GC.C4.mapM_getElem fi _ qi hqi
  have hinner : ∀ k (hk : k < fins.length) (hk' : k < qs.length),
      qs[k].length = fins[k].places.length ∧ ∀ i (hi : i < fins[k].places.length) (hi' : i < qs[k].length),
        (readFinC C B R fins[k].places[i]).map (·.coeff 0) = some qs[k][i] := fun k hk hk' =>
    Risch.GC.C4.mapM_getElem _ _ _ (hqget k hk hk')
  have hm : ∀ j, Risch.GC.K.checkMults s (resCoordK sh (resDenK sh) j) = true := fun j => by
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, resCoordK, List.length_map,
      hqsq, hqiq]
    refine ⟨⟨hql, fun fm hfm => ?_⟩, hil⟩
    obtain ⟨j', hj, hjeq⟩ := List.getElem_of_mem hfm
    simp only [List.length_zip, List.length_map] at hj
    rw [← hjeq]
    simp only [List.getElem_zip, List.getElem_map, List.length_map]
    exact (hinner j' (by omega) (by omega)).1
  have hs := checkSupp_resSuppK hB hn hl R hd hfin
  refine ⟨sh, Bi, mci, hres, hfin, rfl, rfl, rfl, rfl, hs, hm, ?_, ?_, ?_⟩
  · intro k hk i hi v hv
    change k < fins.length at hk
    change i < fins[k].places.length at hi
    obtain ⟨q, hq⟩ := hrf k hk i hi
    have hk' : k < qs.length := by omega
    obtain ⟨hil', hget⟩ := hinner k hk hk'
    have hi' : i < qs[k].length := by omega
    have hqk := hget i hi hi'
    rw [hq, Option.map_some, coeff_pCK_zero, Option.some.injEq] at hqk
    have hmem : q ∈ sh.qs.flatten ++ sh.qi :=
      List.mem_append_left _ (List.mem_flatten.2 ⟨qs[k], List.getElem_mem hk', hqk ▸ List.getElem_mem hi'⟩)
    refine ⟨q, hq, hmem, fun j => ?_⟩
    rw [Risch.GC.K.wdivFun_inl C hs (hm j) k hk i hi v hv]
    simp only [resCoordK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some, List.getElem?_eq_getElem hi', hqsq]
    rw [← hqk]
    exact resCoordK_spec sh q hmem j
  · intro i hi w hw
    change i < (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places.length at hi
    obtain ⟨q, hq⟩ := hinfR _ (List.getElem_mem hi)
    have hi' : i < qi.length := by omega
    have hqk := higet i hi hi'
    simp only [fi] at hqk
    rw [hq, Option.map_some, coeff_pCK_zero, Option.some.injEq] at hqk
    have hmem : q ∈ sh.qs.flatten ++ sh.qi := List.mem_append_right _ (hqk ▸ List.getElem_mem hi')
    refine ⟨q, hq, hmem, fun j => ?_⟩
    rw [Risch.GC.K.wdivFun_inr C hs (hm j) i hi w hw]
    simp only [resCoordK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some, hqiq]
    rw [← hqk]
    exact resCoordK_spec sh q hmem j
  · exact listed_of_memK hB R hd

end Risch.GK.C4
