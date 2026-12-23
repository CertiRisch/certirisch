import Risch.GK.C6c.SemGate

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the `integral` answers of the generalized rational branch hold

Ported from `Risch/GC/C6c/SoundIrr.lean` (`rf_holds`) and `Risch/GC/C6c/SoundRun.lean` (`tail_holds`,
`ratBlock_ne`, the rational part of `integrateMC0_holds`), over `K` (ADR 0065 §28.49–§28.52, route R). Internal,
unsigned.

* `rf_holdsK`: S2 transported to `L` (`residueFreeC_derivK` through `phiK`);
* `tail_holdsK`: `residueFreeC` on the remainder after any blocks meeting the block conditions in `R` gives a true
  answer for `g` with the blocks appended (`gVal_remBlocksPC`);
* `ratBlock_neK`: a coordinate's log argument `aeltOfB ⟨u, δ⟩` from a `prinOfC` certificate on the branch's support is
  nonzero at `z = 0`, with a nonzero denominator (`prinOfC_sound`);
* **`ratBranchC0K_holds_integral`**: an `integral` answer of `ratBranchC0K` holds in every realization.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC liftSuppC_spec prinOfC_sound)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSH (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section Holds

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- **S2 in a realization** over `K`. -/
theorem rf_holdsK [Fact (Irreducible inp.C.toPolyK)] (R : AlgRealK inp Ck L) (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0) (a : AlgAntider2K K)
    (h : residueFreeC inp B mc δ = .integral a) :
    a.blocks = [] ∧ R.kx 0 a.v.den ≠ 0 ∧ R.gVal = (R.eval 0 a.v)′ := by
  obtain ⟨hb, hden, hder⟩ := residueFreeC_derivK inp hA hd a h
  refine ⟨hb, ?_, ?_⟩
  · rw [← aeval_rowAt0K, ← phiK_alg R hC]
    exact (map_ne_zero_iff _ (phiK_injective R hC)).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial K) (FF inp.C))).2 hden)
  · rw [← phiK_gF R hC, ← hder, ← phiK_aeltVal0 R hC]
    exact phiK_deriv R hC _

/-- **The tail's `integral` answer holds** (any blocks meeting the block conditions in `R`). -/
theorem tail_holdsK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (bs : List (Poly K × List (Poly K × AEltK K)))
    (hmi : ∀ b ∈ bs, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1))
    (R : AlgRealK inp Ck L)
    (hblk : ∀ b ∈ bs, ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) (a : AlgAntider2K K)
    (ha : residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))) B mc δ =
      .integral a) :
    (AlgResult2K.integral ⟨a.v, a.blocks ++ bs⟩ : AlgResult2K K inp).Holds R := by
  obtain ⟨hd', hv⟩ := gVal_remBlocksPC hC hd bs R hblk hlen
  obtain ⟨hbd, hbv⟩ := eVal_bReduce_PC R hC _ hd'
  have hg : (R.toRem (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))).gVal =
      R.gVal - (bs.map (blockValK R)).sum := by
    rw [gVal_remIn_PC R hC, hbv, ← gVal_remIn_PC R hC, hv]
  haveI : Fact (Irreducible (Risch.GK.M1.remIn inp
    (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))).C.toPolyK) := ‹_›
  obtain ⟨hb0, hden, hval⟩ := rf_holdsK (R.toRem (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))) hC hA hbd a ha
  have hval' : R.gVal - (bs.map (blockValK R)).sum = (R.eval 0 a.v)′ := by rw [← hg]; exact hval
  refine ⟨fun b hb => ?_, hden, fun b hb ρ hρ cu hcu => ?_, ?_⟩
  · rw [hb0, List.nil_append] at hb; exact hmi b hb
  · rw [hb0, List.nil_append] at hb; exact hblk b hb ρ hρ cu hcu
  · rw [hb0, List.nil_append, ← hval']
    ring

/-- **A coordinate's log argument** (`prinOfC` on the branch's support, lifted): nonzero at `z = 0`, with a nonzero
denominator there. -/
theorem ratBlock_neK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {Bs : OrderBasis K} {mcs : MaxCert K} {δ : List ℤ} (hB : checkMax inp.C B mc = true)
    {s : Risch.GC.K.WSuppK K Unit} (hsF : Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) inp.C B mc Bs mcs s)
    (N : ℕ) (m₁ : Mults) (pc : PCert K)
    (hpc : prinOfC inp.C B mc Bi δ (liftSuppC inp.C s N) m₁ = some pc) (R : AlgRealK inp Ck L) :
    R.kx 0 (aeltOfB inp.C.n B ⟨pc.u, piPow ((liftSuppC inp.C s N).fins.map (·.π)) pc.aexp⟩).den ≠ 0 ∧
      R.eval 0 (aeltOfB inp.C.n B ⟨pc.u, piPow ((liftSuppC inp.C s N).fins.map (·.π)) pc.aexp⟩) ≠ 0 := by
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hs' := (liftSuppC_spec (Risch.GK.C4.Sk K) inp.C s hsF N).1
  obtain ⟨D, E, -, -, hP⟩ := prinOfC_sound (Risch.GK.C4.Sk K) inp.C B mc Bi Bs mcs δ _ hs' m₁ pc hpc
  have ha0 := hP.1
  set δp := piPow ((liftSuppC inp.C s N).fins.map (·.π)) pc.aexp with hδp
  have haE : Risch.GC.K.aElem inp.C B (liftSuppC inp.C s N) pc = BElt.val inp.C B ⟨pc.u, δp⟩ := by
    rw [Risch.GC.K.aElem, val_eq_vecLK, div_eq_mul_inv]
  have hδ : δp ≠ 0 := by
    intro h0
    apply ha0
    rw [Risch.GC.K.aElem, ← hδp, h0, CPolynomial.toPoly_zero, map_zero, div_zero]
  obtain ⟨hv, hden⟩ := aeltVal0_aeltOfBK hmax ⟨pc.u, δp⟩ hδ
  refine ⟨?_, ?_⟩
  · rw [← aeval_rowAt0K, ← phiK_alg R hC]
    exact (map_ne_zero_iff _ (phiK_injective R hC)).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial K) (FF inp.C))).2 hden)
  · rw [← phiK_aeltVal0 R hC, hv, ← haE]
    exact (map_ne_zero_iff _ (phiK_injective R hC)).2 ha0

omit [ClassCBase K] [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma rootsZK_pXK : rootsZK Ck (pXK : Poly K) = {0} := by
  classical
  simp [rootsZK, pXK, CPolynomial.X_toPoly, Polynomial.map_X, Polynomial.roots_X]

/-- The branch's support facts, from `resDivK` (the shared part's support passes `checkSuppK`). -/
lemma suppFacts_resDivK [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} (hB : checkMax inp.C B mc = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ} {s : Risch.GC.K.WSuppK K Unit}
    {Δs : List Mults} (hs : Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) = some (m, s, Δs)) :
    ∃ Bs mcs, Risch.GC.K.SuppFacts (Risch.GK.C4.Sk K) inp.C B mc Bs mcs s := by
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  obtain ⟨sh, hsh, -, rfl, -⟩ := Risch.GK.C4.resDivK_eq hs
  obtain ⟨sh', Bs, mcs, hres, -, -, -, -, -, hsupp, -⟩ :=
    Risch.GK.C4.resSharedK_spec hB hC.hn hC.hl (remC inp B mc) hR hVm hrat
  have hres' : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh' := hres
  rw [hsh, Option.some.injEq] at hres'
  subst hres'
  exact ⟨Bs, mcs, Risch.GC.K.checkSupp_facts inp.C hsupp⟩

/-- **`ratBranchC0K`'s `integral` answers hold** (with the run's facts: an accepted curve of valid shape, a nonzero
denominator, every residue in `K`). -/
theorem ratBranchC0K_holds_integral [Fact (Irreducible inp.C.toPolyK)] (hC : CHypK inp.C) {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) (R : AlgRealK inp Ck L) (a : AlgAntider2K K)
    (h : ratBranchC0K inp B mc Bi δ = .integral a) : (AlgResult2K.integral a : AlgResult2K K inp).Holds R := by
  obtain ⟨m, s, Δs, hs, -, hpc, a', ha', rfl⟩ := ratBranchC0K_integral inp B mc Bi δ a h
  have hB := checkMax_of_acceptK hA
  obtain ⟨Bs, mcs, hsF⟩ := suppFacts_resDivK hC hB hd hrat hs
  refine tail_holdsK hC hA hd _ (fun b hb => ?_) R (fun b hb ρ hρ cu hcu => ?_) (fun b hb cu hcu => ?_) a' ha'
  · rw [blockC0, List.mem_singleton] at hb
    subst hb
    rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
    exact ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
  · rw [blockC0, List.mem_singleton] at hb
    subst hb
    rw [rootsZK_pXK, Finset.mem_singleton] at hρ
    subst hρ
    obtain ⟨gu, hgu, rfl⟩ := List.mem_map.1 hcu
    obtain ⟨gd, hgd, u, hu, rfl⟩ : ∃ gd ∈ coordDivs (K := K) Δs, ∃ u, u = prinOfC inp.C B mc Bi δ
        (liftedC0 inp B Bi δ s Δs) gd.2.2 ∧ gu = (gd, u) := by
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hgu
      simp only [List.length_zip, List.length_map] at hk
      refine ⟨(coordDivs (K := K) Δs)[k]'(by omega), List.getElem_mem _, _, rfl, ?_⟩
      rw [← hkeq]
      simp
    obtain ⟨pc, hpcs, -⟩ := hpc gd hgd
    simp only [hu, hpcs, Option.getD_some]
    exact ratBlock_neK hC hB hsF _ _ pc hpcs R
  · rw [blockC0, List.mem_singleton] at hb
    subst hb
    obtain ⟨gu, -, rfl⟩ := List.mem_map.1 hcu
    show ((List.range inp.C.n).map _).length ≤ inp.C.n
    rw [List.length_map, List.length_range]

end Holds

end Risch.GK.C6c
