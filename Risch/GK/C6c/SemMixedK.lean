import Risch.GK.C6c.SemRBTail4

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the genus-0 mixed dispatch is sound

Every answer of `logBranchC0K` (decision 6: zero residues ↦ `residueFreeC`; every residue in `K` ↦ `ratBranchC0K`;
otherwise ↦ `rbBranchC0K`) holds. Ports over `K` of `Risch/GC/C6c/SemRes3.lean`'s `residueFree_of_resZeroC` and
`Risch/GC/C6c/SemSound5.lean`'s `hnl_of_resRat`:

* `residueFree_of_resZeroCK`: under `resZeroC`, every residue of `g` is `0` (C4-S4 over `K`, `resZeroC_iff_hermC`:
  every reading is `0`; `resK_fin_core`, `resK_inf_core`, `resK_fin_unlisted`, `res_unseen_K`);
* `hnl_of_resRatK`: when not every residue lies in `K` (`resRatC = false`), some residue factor is nonlinear over `K`;
* `residueFreeC_holdsK`: C4b's `integral` answer holds;
* **`logBranchC0K_sound`** (section binders `[Differential K]`, `Fact`) and **`logBranchC0K_holds`** (none; `hone`
  discharged from the run's `absIrrDecide` answer by `absIrrDecide_one_length`).

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain
open Risch.GCInt (DPlace)
open Risch.GC.C6c (dover_gen)
open Risch.GK.C4 (Fk Sk FDk)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSMK (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- **A nonlinear residue factor** when not every residue lies in `K` (`hnl_of_resRat` over `K`). -/
theorem hnl_of_resRatK {C : Curve K} [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B : OrderBasis K} {mc : MaxCert K} (hB : checkMax C B mc = true) {r : BElt K}
    (hR : IsCoprime (tp r.d) (Polynomial.derivative (tp r.d))) (hVm : (tp r.d).Monic)
    (hrr : Risch.GK.C4.resRatC C B mc r = false) :
    ∃ Ri ∈ Risch.GK.C6a.resFactorsC C B mc r, 2 ≤ Ri.natDegree := by
  classical
  have hrd : r.d ≠ 0 := fun h0 => hVm.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  obtain ⟨p₀, hp₀⟩ := Risch.GK.C4.resInfC_isSome hn hl hB hrd
  have hF0 : Risch.GK.C4.resFinC C.n mc r ≠ 0 := fun h0 => (Risch.GK.C4.resFinC_monic C.n mc r hR hVm).ne_zero
    (by rw [h0, CPolynomial.toPoly_zero])
  have hp0 : p₀ ≠ 0 := by
    obtain ⟨Bi, mci, hfin, hfac⟩ := Risch.GK.C4.inf_setting (C := C) hn hl
    have h := hp₀
    rw [Risch.GK.C4.resInfC_eq B r hfin] at h
    obtain ⟨zs, hzs, rfl⟩ := Option.map_eq_some_iff.1 h
    intro h0
    have := Risch.GK.C4.normPoly_monic zs (Risch.GK.C4.entries_monic B r hfac hzs)
    rw [h0, CPolynomial.toPoly_zero] at this
    exact Polynomial.not_monic_zero this
  have hg0 : Risch.GK.C4.resFinC C.n mc r * p₀ ≠ 0 := by
    intro h0
    have := congrArg CPolynomial.toPoly h0
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_zero, mul_eq_zero] at this
    rcases this with h | h
    · exact hF0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
    · exact hp0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  -- a nonlinear factor of `R_fin` or `R_∞`, dividing `resPolyC`
  obtain ⟨f, hfirr, hfm, hf2, hfdvd⟩ : ∃ f : Poly K, Irreducible (tp f) ∧ (tp f).Monic ∧ 2 ≤ f.natDegree ∧
      tp f ∣ tp (Risch.GK.C4.resFinC C.n mc r * p₀) := by
    unfold Risch.GK.C4.resRatC at hrr
    rw [hp₀] at hrr
    dsimp only at hrr
    rw [Bool.and_eq_false_iff] at hrr
    have key : ∀ q : Poly K, q ≠ 0 → (Risch.GK.M4.P8.factorK q).all (fun fe => fe.1.natDegree == 1) = false →
        tp q ∣ tp (Risch.GK.C4.resFinC C.n mc r * p₀) →
        ∃ f : Poly K, Irreducible (tp f) ∧ (tp f).Monic ∧ 2 ≤ f.natDegree ∧
          tp f ∣ tp (Risch.GK.C4.resFinC C.n mc r * p₀) := by
      intro q hq hall hdq
      obtain ⟨fe, hfe, hne⟩ := List.all_eq_false.1 hall
      obtain ⟨hlc, hirr, -⟩ := (factorK_spec q hq).2.2 fe hfe
      have hdeg := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
      rw [Risch.GK.C4.factorK_eq hq] at hfe
      refine ⟨fe.1, hirr, by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc], ?_,
        (Risch.GK.C4.dvd_of_mem_factorQ (Fk K) hq hfe).trans hdq⟩
      rw [CPolynomial.natDegree_toPoly]
      have : fe.1.natDegree ≠ 1 := by simpa using hne
      rw [CPolynomial.natDegree_toPoly] at this
      omega
    rcases hrr with h | h
    · exact key _ hF0 h (by rw [CPolynomial.toPoly_mul]; exact dvd_mul_right _ _)
    · exact key _ hp0 h (by rw [CPolynomial.toPoly_mul]; exact dvd_mul_left _ _)
  -- a root in `K̄`
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (tp f)
    (by rw [Polynomial.degree_eq_natDegree hfm.ne_zero, ← CPolynomial.natDegree_toPoly]; exact_mod_cast
      (show f.natDegree ≠ 0 by omega))
  have hzg : z ∈ rootsZK (AlgebraicClosure K) (Risch.GK.C4.resFinC C.n mc r * p₀) := by
    rw [Risch.GK.M2.mem_rootsZK hg0]
    obtain ⟨q, hq⟩ := hfdvd
    rw [hq, Polynomial.eval₂_mul, ← Polynomial.aeval_def, hz, zero_mul]
  obtain ⟨fe, hfe, hzfe⟩ := (mem_rootsZK_iff_factorK hg0 z).1 hzg
  obtain ⟨hlc, hirr, -⟩ := (factorK_spec _ hg0).2.2 fe hfe
  have hfe0 : fe.1 ≠ 0 := Risch.GK.M2.ne_zero_of_lcK hlc
  have hzfe' := (Risch.GK.M2.mem_rootsZK hfe0 z).1 hzfe
  have hmin1 := minpoly.eq_of_irreducible_of_monic hfirr hz hfm
  have hmin2 := minpoly.eq_of_irreducible_of_monic (x := z) hirr (by rw [Polynomial.aeval_def]; exact hzfe')
    (by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc])
  refine ⟨fe.1, ?_, ?_⟩
  · unfold Risch.GK.C6a.resFactorsC Risch.GK.C6a.resPolyC
    rw [hp₀]
    refine List.mem_map.2 ⟨fe, hfe, ?_⟩
    rw [hlc, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  · rw [CPolynomial.natDegree_toPoly, hmin2, ← hmin1, ← CPolynomial.natDegree_toPoly]
    exact hf2

section Semantic

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **Under `resZeroC`, every residue of `g` is `0`** (`residueFree_of_resZeroC` over `K`). -/
theorem residueFree_of_resZeroCK [Fact (Irreducible inp.C.toPolyK)] (R : AlgRealK inp Ck L) (hC : CHypK inp.C)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hz : Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) = true) (p : DPlace Ck L) : p.res R.gVal = 0 := by
  classical
  by_cases hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (phiK R hC a)).order ≠ 0
  swap
  · push Not at hp
    exact res_unseen_K R hC p hp
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hfinZ, Bi', mci', hfin, hinfZ⟩ :=
    (Risch.GK.C4.resZeroC_iff_hermC hB hC.hn hC.hl (gC inp B mc) hg).1 hz
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  have hrd : (remC inp B mc).d ≠ 0 := fun h0 => hVm.ne_zero (by
    show CPolynomial.toPoly (remC inp B mc).d = 0; rw [h0]; rfl)
  have hpC0 : (0 : Poly K) = pCK 0 := (Risch.GK.C4.pC_zero).symm
  rw [res_gValK R hC hB hd p]
  obtain ⟨Q, e, hQ⟩ := dover_gen (phiK R hC) (algebraMap K Ck) (phiK_const R hC) p hp
  have hpQ : DOverK R hC p Q e := hQ
  rcases Q with v | w'
  · by_cases hv : algebraMap (Polynomial K) (Risch.GC.K.OC inp.C) (tp (remC inp B mc).d) ∈ v.asIdeal
    · obtain ⟨k, hk, i, hi, hP⟩ := Risch.GK.C4.listed_of_memK hB (remC inp B mc) hrd v hv
      have hk' : k < ((Fk K).factor (remC inp B mc).d).length := by simpa using hk
      have hw : (((Fk K).factor (remC inp B mc).d).map
          (fun qe => Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C B mc qe.1))[k].places[i] ∈
          (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C B mc (((Fk K).factor (remC inp B mc).d)[k]).1).places := by
        simp
      have hπ : (((Fk K).factor (remC inp B mc).d)[k]).1 ∈ ((Fk K).factor (remC inp B mc).d).map (·.1) :=
        List.mem_map.2 ⟨_, List.getElem_mem hk', rfl⟩
      have hq := hfinZ _ hπ _ hw
      rw [hpC0] at hq
      rw [resK_fin_core R hC hB (remC inp B mc) hR hπ hw v hP 0 hq p e hpQ]
      simp
    · exact resK_fin_unlisted R hC hB (remC inp B mc) v hv p e hpQ
  · have hBi := checkMax_atInfK hC.hn hC.hl hfin
    have hcs := Risch.GK.C4.checkSupp_resSuppK hB hC.hn hC.hl (remC inp B mc) hrd hfin
    have hsQ : Risch.GC.K.SuppFacts (Sk K) inp.C B mc Bi' mci'
        (Risch.GK.C4.resSuppK inp.C B mc (remC inp B mc) Bi' mci') := by
      unfold Risch.GK.C4.resSuppK
      rw [Risch.GK.C4.factorK_eq hrd]
      exact Risch.GC.K.checkSupp_facts inp.C hcs
    obtain ⟨i, hi, hP⟩ := Risch.GC.K.inf_listed_of inp.C hsQ w'
    have hw := List.getElem_mem hi
    have hq := hinfZ _ hw
    rw [hpC0] at hq
    rw [resK_inf_core R hC hB hBi (remC inp B mc) hrd hw w' hP 0 hq p e hpQ]
    simp

/-- **C4b's `integral` answer holds** (over `K`). -/
theorem residueFreeC_holdsK [Fact (Irreducible inp.C.toPolyK)] (R : AlgRealK inp Ck L) (hC : CHypK inp.C)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (a : AlgAntider2K K)
    (h : residueFreeC inp B mc δ = .integral a) : (AlgResult2K.integral a : AlgResult2K K inp).Holds R := by
  obtain ⟨hb, hden, hval⟩ := rf_holdsK R hC hA hd a h
  refine ⟨fun b hb' => (by rw [hb] at hb'; cases hb'), hden, fun b hb' => (by rw [hb] at hb'; cases hb'), ?_⟩
  rw [hb, List.map_nil, List.sum_nil, add_zero]
  exact hval

end Semantic

section Sound

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **The genus-0 dispatch is sound** (with the derivation of `K` as a section variable; see
`logBranchC0K_holds`). -/
theorem logBranchC0K_sound (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C)
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hone : mc.one.length ≤ inp.C.n) (hg : C5c.genusC δ = 0)
    (hd : inp.den ≠ 0) (R : AlgRealK inp Ck L) : (logBranchC0K inp B mc Bi δ).Holds R := by
  unfold logBranchC0K
  split_ifs with hz hr
  · rcases hres : residueFreeC inp B mc δ with a | _ | why
    · exact residueFreeC_holdsK R hC hA hd a hres
    · exact notElem_of_rfK hC hA hd hres R (residueFree_of_resZeroCK R hC hA hd hz)
    · trivial
  · exact ratBranchC0K_sound inp hC hA hone hg hd hr R
  · have hB := checkMax_of_acceptK hA
    have hg' : (gC inp B mc).d ≠ 0 := hd
    obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg'
    exact rbBranchC0K_sound inp hC hA hone hg hd
      (hnl_of_resRatK hC.hn hC.hl hB hR hVm (by simpa using hr)) R

end Sound

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- **The genus-0 dispatch over `K` is sound** (internal, unsigned): on a curve that `absIrrDecide` accepts with these
certificates and `checkAccept` passes, of valid shape (`2 ≤ n`, `low.length = n`), genus `0` and a nonzero
denominator, every answer of `logBranchC0K` holds in every realization whose constants fix `K`. -/
theorem logBranchC0K_holds (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ)
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hg : C5c.genusC δ = 0) (hd : inp.den ≠ 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L] [Differential L]
    [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L) :
    (logBranchC0K inp B mc Bi δ).Holds R := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  exact logBranchC0K_sound inp (chyp_of_acceptK hA hn hl) hA (Risch.GC.C6c.absIrrDecide_one_length inp.C hacc)
    hg hd R

end Risch.GK.C6c
