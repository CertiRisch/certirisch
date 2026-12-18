import Risch.GC.C6c.SemTail3

/-!
# ADR 0065 C6c-6, S12 `rbTail_residueFree` (draft v3, §28.20: with `hnl`)

`logBlocks_resC` with `psiOf_spec` (the run's `ψ` passes), `rbAt_hu` (each coordinate's order, from S2), the scales
`mOf ≠ 0`, `NOf = 1`, and `res_span_C`. Without `hnl` the statement is false (all residue factors linear: the blocks
are empty while the residues need not vanish; `Test/Adr65C6c6.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local instance instFactMonicST4 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Torsion

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- `NOf` of the run's outcome is never `0` (`N = 1` at genus 0). -/
lemma rbAtC0_NOf_ne (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) (i : ℕ) :
    (rbAtC0 inp B mc Bi δ i).NOf ≠ 0 := by
  unfold rbAtC0
  dsimp only
  split_ifs with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    unfold rbFactorC0
    dsimp only
    rcases C6a.resDivCK inp.C B mc (remC inp B mc) i with _ | ⟨m, s, mDs⟩
    · simp [RBOut.NOf]
    · dsimp only
      split_ifs <;> simp [RBOut.NOf]
  · simp [RBOut.NOf]
  · simp [RBOut.NOf]

/-- `mOf` of the run's outcome is never `0` (`resDivCK`'s scale is `≥ 1`). -/
lemma rbAtC0_mOf_ne [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length) :
    (rbAtC0 inp B mc Bi δ i).mOf ≠ 0 := by
  unfold rbAtC0
  dsimp only
  split_ifs with hc hlin
  · have := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    have : Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK) :=
      ⟨irreducible_bc_of_accept _ hA⟩
    have hB := checkMax_of_accept hA
    have hV := C4.hermC_V hB (gC inp B mc) hd
    obtain ⟨m', s0, mDs', Bi', mci', hsome, -, hm1, -⟩ :=
      C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hV.2 hV.1 i hi hc.1
    unfold rbFactorC0
    dsimp only
    rw [hsome]
    dsimp only
    split_ifs <;> simp [RBOut.mOf]; omega
  · simp [RBOut.mOf]
  · simp [RBOut.mOf]

/-- **C6c-6-S12 `rbTail_residueFree`** (the `Kᵢ` branch's remainder; P8's `logBlocks_resP` with `rb_hu_coreP` for
class C). In `rbBranchC0`'s final branch (`psiOf` answered; no factor `noOrder` or `notPrin`), `g` minus the log blocks
has zero residue at every `DPlace` (S2 at every conjugate `τ_ρ`, `DPlace.res_logDeriv`, `prinOfC_sound` over `Kᵢ`). -/
theorem rbTail_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) {cs : List (List PQ)}
    (hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)
    (hcs : psiOf C4.F (C6a.resFactorsC inp.C B mc (remC inp B mc)) = some cs)
    (hout : ∀ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length,
      (rbAtC0 inp B mc Bi δ i).isNoOrder = false ∧ (rbAtC0 inp B mc Bi δ i).isNotPrin = false)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - ((logBlocksC0 (C6a.resFactorsC inp.C B mc (remC inp B mc)) cs
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.mOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.NOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map RBOut.gsOf)
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map
        RBOut.usOf)).map (blockVal R)).sum) = 0 := by
  classical
  obtain ⟨hnd, hmi⟩ := resFactorsC_spec inp.C B mc (remC inp B mc)
  obtain ⟨cs', hcs', hchk⟩ := psiOf_spec C4.F _ hnd hmi
  rw [hcs] at hcs'
  cases hcs'
  have hget : ∀ {β : Type} (f : RBOut → β) (d : β) (i : ℕ),
      i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map f).getD i d
        = f (rbAtC0 inp B mc Bi δ i) := fun f d i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map, List.getElem_range]
  have hout' : ∀ {β : Type} (f : RBOut → β) (d : β) (i : ℕ),
      ¬ i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length →
      (((List.range (C6a.resFactorsC inp.C B mc (remC inp B mc)).length).map (rbAtC0 inp B mc Bi δ)).map f).getD i d
        = d := fun f d i hi => by
    rw [List.getD_eq_default _ _ (by simp; omega)]
  refine logBlocks_resC C4.F _ hmi cs hchk hnl _ _ _ _ (fun i => ?_) (fun i => ?_) R p
    (fun i hi h2 k hk ρ hρ => ?_) (res_span_C hC hA hd hnl R p)
  · by_cases hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC0_mOf_ne hC hA hd i hi
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · by_cases hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length
    · rw [hget _ _ i hi]
      exact rbAtC0_NOf_ne inp B mc Bi δ i
    · rw [hout' _ _ i hi]; exact one_ne_zero
  · rw [hget _ _ i hi, hget _ _ i hi, hget _ _ i hi, hget _ _ i hi]
    exact rbAt_hu hC hA hd i hi h2 (hout i hi).1 (hout i hi).2 k hk R ρ hρ p

end Torsion

end Risch.GC.C6c
