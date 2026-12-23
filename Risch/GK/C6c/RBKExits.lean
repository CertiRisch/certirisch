import Risch.GK.C6c.MixedK
import Risch.GK.C6c.RatKExits
import Risch.GK.C6c.SemComp
import Risch.GK.M2.RB.PsiOfK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the exits of the root-block run at genus 0

Ports of the root-block half of `Risch/GC/C6c/RunARef.lean` over `K` (decisions 5–7), and the exit decomposition of
`rbCoreC0K` / `rbBranchC0K` (as group 5's `RatKExits` does for the rational branch):

* `resFactorsC_spec`: the residue factors over `K` are distinct, monic and irreducible (`ClassCBase.fs`'s spec);
* `rbCoreC0K_refused`, `rbCoreC0K_notElem`, `rbCoreC0K_blocks`: the core refuses only when `psiOf` has no answer or
  some factor answers `noOrder`; it answers `notElem` only when some factor answers `notPrin`; its blocks are
  `logBlocksC0K` of every factor's `ok`;
* `rbBranchC0K_refused` (only `outOfScope`, only from the core), `rbBranchC0K_notElementary` (a factor's `notPrin`, or
  the tail), `rbBranchC0K_integral` (the tail's answer with the blocks appended);
* totality: `resDivCK_isSome` (every reading at a place of the residue support succeeds: C4's `fin_reading_root`,
  `readInfC_isSome_fibre`), `rbAtC0K_ne_noOrder` (with `PresComplete K` every nonlinear factor's presentation passes),
  **`rbBranchC0K_ne_refused`**: on an accepted curve of valid shape with `den ≠ 0`, the root-block branch never
  refuses (`psiOf_spec` over `K`), and **`logBranchC0K_ne_refused`**: nor does the dispatch.

Internal, unsigned.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Polynomial
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-! ## The exits (run side) -/

/-- **The residue factors over `K`**: distinct, monic, irreducible. -/
theorem resFactorsC_spec (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) :
    (Risch.GK.C6a.resFactorsC C B mc R).Nodup ∧ ∀ Ri ∈ Risch.GK.C6a.resFactorsC C B mc R,
      (tp Ri).Monic ∧ Irreducible (tp Ri) := by
  unfold Risch.GK.C6a.resFactorsC
  rcases Risch.GK.C6a.resPolyC C B mc R with _ | g
  · simp
  dsimp only
  by_cases h0 : g = 0
  · simp [h0, Risch.GK.M4.P8.factorK]
  have hf : Risch.GK.M4.P8.factorK g = (ClassCBase.fs (K₀ := K)).factor g := by
    rw [Risch.GK.M4.P8.factorK, if_neg h0]
  obtain ⟨-, hnd, hfac⟩ := (ClassCBase.fs (K₀ := K)).spec g h0
  have heq : (Risch.GK.M4.P8.factorK g).map (fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1) =
      (Risch.GK.M4.P8.factorK g).map (·.1) := by
    refine List.map_congr_left fun fe hfe => ?_
    rw [hf] at hfe
    rw [(hfac fe hfe).1, inv_one]
    exact CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul])
  rw [heq, hf]
  refine ⟨hnd, fun Ri hRi => ?_⟩
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hRi
  obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
  exact ⟨by rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hlc], hirr⟩

section Core

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) (R : BElt K)

/-- The factors' outcomes. -/
abbrev outsK : List (Risch.GK.M2.RBOut K) :=
  (List.range (Risch.GK.C6a.resFactorsC inp.C B mc R).length).map (rbAtC0K inp B mc Bi δ R)

lemma any_noOrder_iff :
    (outsK inp B mc Bi δ R).any Risch.GK.M2.RBOut.isNoOrder = true ↔
      ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc R).length, rbAtC0K inp B mc Bi δ R i = .noOrder := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hoN⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    refine ⟨i, List.mem_range.1 hi, ?_⟩
    revert hoN
    cases rbAtC0K inp B mc Bi δ R i <;> simp [Risch.GK.M2.RBOut.isNoOrder]
  · rintro ⟨i, hi, h⟩
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, by rw [h]; rfl⟩

lemma any_notPrin_iff :
    (outsK inp B mc Bi δ R).any Risch.GK.M2.RBOut.isNotPrin = true ↔
      ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc R).length, rbAtC0K inp B mc Bi δ R i = .notPrin := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hoN⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
    refine ⟨i, List.mem_range.1 hi, ?_⟩
    revert hoN
    cases rbAtC0K inp B mc Bi δ R i <;> simp [Risch.GK.M2.RBOut.isNotPrin]
  · rintro ⟨i, hi, h⟩
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, by rw [h]; rfl⟩

/-- **The core refuses** only when `psiOf` has no answer or some factor answers `noOrder`. -/
theorem rbCoreC0K_refused (h : rbCoreC0K inp B mc Bi δ R = .refused) :
    Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc R) = none ∨
      ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc R).length, rbAtC0K inp B mc Bi δ R i = .noOrder := by
  unfold rbCoreC0K at h
  dsimp only at h
  rcases hp : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc R) with _ | cs
  · exact Or.inl rfl
  · rw [hp] at h
    dsimp only at h
    by_cases hno : (outsK inp B mc Bi δ R).any Risch.GK.M2.RBOut.isNoOrder = true
    · exact Or.inr ((any_noOrder_iff inp B mc Bi δ R).1 hno)
    · rw [if_neg hno] at h
      split_ifs at h

/-- **The core answers `notElem`** only when no factor answers `noOrder` and some factor answers `notPrin`. -/
theorem rbCoreC0K_notElem (h : rbCoreC0K inp B mc Bi δ R = .notElem) :
    ∃ i < (Risch.GK.C6a.resFactorsC inp.C B mc R).length, rbAtC0K inp B mc Bi δ R i = .notPrin := by
  unfold rbCoreC0K at h
  dsimp only at h
  rcases hp : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc R) with _ | cs
  · rw [hp] at h; cases h
  · rw [hp] at h
    dsimp only at h
    split_ifs at h with hno hnp
    exact (any_notPrin_iff inp B mc Bi δ R).1 hnp

/-- **The core's blocks**: `psiOf` answered, no factor is `noOrder` or `notPrin`, and the blocks are
`logBlocksC0K` of the factors' outcomes. -/
theorem rbCoreC0K_blocks (lb : List (Poly K × List (Poly K × AEltK K)))
    (h : rbCoreC0K inp B mc Bi δ R = .blocks lb) :
    ∃ cs, Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc R) = some cs ∧
      (∀ i < (Risch.GK.C6a.resFactorsC inp.C B mc R).length,
        rbAtC0K inp B mc Bi δ R i ≠ .noOrder ∧ rbAtC0K inp B mc Bi δ R i ≠ .notPrin) ∧
      lb = logBlocksC0K (Risch.GK.C6a.resFactorsC inp.C B mc R) cs
        ((outsK inp B mc Bi δ R).map Risch.GK.M2.RBOut.mOf) ((outsK inp B mc Bi δ R).map Risch.GK.M2.RBOut.NOf)
        ((outsK inp B mc Bi δ R).map Risch.GK.M2.RBOut.gsOf) ((outsK inp B mc Bi δ R).map Risch.GK.M2.RBOut.usOf) := by
  unfold rbCoreC0K at h
  dsimp only at h
  rcases hp : Risch.GK.M2.psiOf (Risch.GK.C6a.resFactorsC inp.C B mc R) with _ | cs
  · rw [hp] at h; cases h
  · rw [hp] at h
    dsimp only at h
    split_ifs at h with hno hnp
    cases h
    refine ⟨cs, rfl, fun i hi => ⟨fun h0 => hno ((any_noOrder_iff inp B mc Bi δ R).2 ⟨i, hi, h0⟩),
      fun h0 => hnp ((any_notPrin_iff inp B mc Bi δ R).2 ⟨i, hi, h0⟩)⟩, rfl⟩

end Core

section Branch

variable (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)

/-- **`rbBranchC0K` refuses** only with `outOfScope`, and only when its core refuses. -/
theorem rbBranchC0K_refused (why : Risch.AlgC.AlgRefuse) (h : rbBranchC0K inp B mc Bi δ = .refused why) :
    why = .outOfScope ∧ rbCoreC0K inp B mc Bi δ (remC inp B mc) = .refused := by
  unfold rbBranchC0K at h
  rcases hc : rbCoreC0K inp B mc Bi δ (remC inp B mc) with _ | _ | lb
  · rw [hc] at h; exact ⟨(AlgResult2K.refused.inj h).symm, rfl⟩
  · rw [hc] at h; cases h
  · rw [hc] at h; exact absurd h (finishC_ne_refused inp B mc δ lb why)

/-- **`rbBranchC0K` answers `notElementary`** only from a factor's `notPrin` or from the tail. -/
theorem rbBranchC0K_notElementary (h : rbBranchC0K inp B mc Bi δ = .notElementary) :
    rbCoreC0K inp B mc Bi δ (remC inp B mc) = .notElem ∨
      ∃ lb, rbCoreC0K inp B mc Bi δ (remC inp B mc) = .blocks lb ∧ finishC inp B mc δ lb = .notElementary := by
  unfold rbBranchC0K at h
  rcases hc : rbCoreC0K inp B mc Bi δ (remC inp B mc) with _ | _ | lb
  · rw [hc] at h; cases h
  · exact Or.inl rfl
  · rw [hc] at h; exact Or.inr ⟨lb, rfl, h⟩

/-- **`rbBranchC0K` answers `integral`** only as the tail does on the core's blocks. -/
theorem rbBranchC0K_integral (a : AlgAntider2K K) (h : rbBranchC0K inp B mc Bi δ = .integral a) :
    ∃ lb, rbCoreC0K inp B mc Bi δ (remC inp B mc) = .blocks lb ∧ finishC inp B mc δ lb = .integral a := by
  unfold rbBranchC0K at h
  rcases hc : rbCoreC0K inp B mc Bi δ (remC inp B mc) with _ | _ | lb
  · rw [hc] at h; cases h
  · rw [hc] at h; cases h
  · rw [hc] at h; exact ⟨lb, rfl, h⟩

end Branch

/-! ## Totality: the root-block branch never refuses on the run's path -/

section Total

variable [PresComplete K]

/-- **Every reading at a place of the residue support succeeds**, so `resDivCK` answers. -/
theorem resDivCK_isSome [Differential K] [Fact (∀ c : K, c′ = 0)] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (R : BElt K) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) (i : ℕ) (w : PresW)
    (hw : checkPres ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0) w = true) :
    (Risch.GK.C6a.resDivCK C B mc R i w hw).isSome := by
  classical
  have hd : R.d ≠ 0 := hVm.ne_zero ∘ fun h => by rw [h, CPolynomial.toPoly_zero]
  obtain ⟨Bi, mci, hfin, -⟩ := Risch.GK.C4.inf_setting (C := C) hn hl
  have hsupp : Risch.GK.C6a.suppK C B mc R = some (Bi, mci, Risch.GK.C4.resSuppK C B mc R Bi mci) := by
    rw [Risch.GK.C6a.suppK, hfin]; rfl
  have hfk : Risch.GK.M4.P8.factorK R.d = (Risch.GK.C4.Fk K).factor R.d := by
    rw [Risch.GK.M4.P8.factorK, if_neg hd]
  -- every finite reading succeeds
  have hF : ∀ z ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).fins, ∀ w' ∈ z.places,
      (Risch.GK.C4.readFinC C B R w').isSome := by
    intro z hz w' hw'
    simp only [Risch.GK.C4.resSuppK, hfk, List.mem_map] at hz
    obtain ⟨qe, hqe, rfl⟩ := hz
    obtain ⟨v, hv, -⟩ := Risch.GK.C4.fin_reading_root hB R hR hVm qe.1 (List.mem_map.2 ⟨qe, hqe, rfl⟩) w' hw'
    rw [hv]; rfl
  have hI : ∀ w' ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).inf.places, (Risch.GK.C4.readInfC C B R w').isSome := by
    intro w' hw'
    obtain ⟨v, hv⟩ := Risch.GK.C4.readInfC_isSome_fibre hn hl hB hd hfin hw'
    rw [hv]; rfl
  have hmapF : ∀ z ∈ (Risch.GK.C4.resSuppK C B mc R Bi mci).fins,
      ∃ rs, z.places.mapM (fun w' => Risch.GK.C4.readFinC C B R w') = some rs := fun z hz =>
    Risch.GC.C4.mapM_some_of _ _ fun w' hw' => hF z hz w' hw'
  obtain ⟨rsI, hrsI⟩ : ∃ rs, (Risch.GK.C4.resSuppK C B mc R Bi mci).inf.places.mapM
      (fun w' => Risch.GK.C4.readInfC C B R w') = some rs :=
    Risch.GC.C4.mapM_some_of _ _ fun w' hw' => hI w' hw'
  haveI := Risch.GK.M2.fact_presField _ w hw
  unfold Risch.GK.C6a.resDivCK
  dsimp only
  rw [hsupp]
  dsimp only
  obtain ⟨avg, havg⟩ := Risch.GC.C4.mapM_some_of (fun z =>
      List.mapM (fun πj => Risch.GK.C6a.avgFinC (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0) w hw)
        (Risch.GK.C4.FDk (presField w)) C B R z πj)
        (Risch.AlgC.M2.b2_facs (Risch.GK.C4.FDk (presField w))
          ((CM.pm (Risch.GK.M2.presHom ((Risch.GK.C6a.resFactorsC C B mc R).getD i 0) w hw)) z.π)))
      (Risch.GK.C4.resSuppK C B mc R Bi mci).fins fun z hz => by
    obtain ⟨rs, hrs⟩ := hmapF z hz
    apply Option.isSome_iff_exists.2
    apply Risch.GC.C4.mapM_some_of
    intro πj _
    simp only [Risch.GK.C6a.avgFinC, hrs, Option.map_some, Option.isSome_some]
  rw [havg]
  simp [Risch.GK.C6a.avgInfC, hrsI]

/-- **No factor answers `noOrder`** on an accepted curve of valid shape with `den ≠ 0`. -/
theorem rbAtC0K_ne_noOrder (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} (hB : checkMax inp.C B mc = true) (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n)
    (hd : inp.den ≠ 0) (Bi : OrderBasis K) (δ : List ℤ) (i : ℕ)
    (hi : i < (Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).length) :
    rbAtC0K inp B mc Bi δ (remC inp B mc) i ≠ .noOrder := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  set Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)
  have hmem : Rs.getD i 0 ∈ Rs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨hmon, hirr⟩ := (resFactorsC_spec inp.C B mc (remC inp B mc)).2 _ hmem
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  unfold rbAtC0K
  dsimp only
  by_cases h2 : 2 ≤ (Rs.getD i 0).natDegree
  · have hc : checkPres (Rs.getD i 0) (Risch.GK.C6a.resPresC inp.C B mc (remC inp B mc) i) = true :=
      PresComplete.complete _ (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr
        (le_trans h2 (Nat.le_mul_of_pos_right _ Risch.GK.M4.P6.d_pos))
    have hok : Risch.GK.C6a.resOkC inp.C B mc (remC inp B mc) i := ⟨h2, hc⟩
    rw [dif_pos hok]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (resDivCK_isSome inp.C B mc hB hn hl (remC inp B mc) hR hVm i _ hok.2)
    unfold rbFactorC0K
    dsimp only
    rw [hx]
    dsimp only
    split_ifs <;> simp
  · rw [dif_neg (fun h => h2 h.1), if_pos (Nat.le_of_lt_succ (Nat.lt_of_not_le h2))]
    simp

/-- **`rbBranchC0K` never refuses** on an accepted curve of valid shape with `den ≠ 0`. -/
theorem rbBranchC0K_ne_refused (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (why : Risch.AlgC.AlgRefuse) :
    rbBranchC0K inp B mc Bi δ ≠ .refused why := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  intro h
  obtain ⟨-, hcore⟩ := rbBranchC0K_refused inp B mc Bi δ why h
  have hB := checkMax_of_acceptK hA
  obtain ⟨hnd, hRs⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
  obtain ⟨cs, hcs, -⟩ := Risch.GK.M2.psiOf_spec _ hnd hRs
  rcases rbCoreC0K_refused inp B mc Bi δ (remC inp B mc) hcore with hn0 | ⟨i, hi, hno⟩
  · rw [hcs] at hn0; cases hn0
  · exact rbAtC0K_ne_noOrder inp hB hn hl hd Bi δ i hi hno

/-- **The log-part dispatch at genus 0 never refuses** on an accepted curve of valid shape with `den ≠ 0`
(C4b's branch never refuses; `ratBranchC0K_ne_refused`; `rbBranchC0K_ne_refused`). -/
theorem logBranchC0K_ne_refused (inp : AlgInputK K) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (why : Risch.AlgC.AlgRefuse) :
    logBranchC0K inp B mc Bi δ ≠ .refused why := by
  unfold logBranchC0K
  split_ifs with hz hr
  · exact residueFreeC_ne_refused inp B mc δ why
  · exact ratBranchC0K_ne_refused inp hA hn hl hd hr why
  · exact rbBranchC0K_ne_refused inp hA hn hl hd why

end Total

end Risch.GK.C6c
