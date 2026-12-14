import Risch.GC.C2.FibreProd
import Risch.GC.R2Total
import Risch.GC.R2RefuseSound
import Risch.Fac.FactorQ

/-!
# ADR 0065 C2: the witnessed support (P5′, P6′)

**`supportC2`**: C1's global producer on `C` and on `C.atInf` (a globally maximal basis at infinity, §12.8 design note;
it passes `checkMaxAt`), the fibres over the monic irreducible factors of the discriminant (`fibreC2`), and the fibre
over `t` on `C.atInf` (`fibreC2` at `π = x`).
**`supportC2_total`**: for every valid curve with `F` irreducible over `ℚ(x)` it returns a support that passes
`checkSuppK`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial Risch.AlgC.M4.P6
open Risch.AlgC (IrrCertSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

variable {W : Type} [Inhabited W]

/-- **C2's support.** -/
def supportC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) :
    Option (OrderBasis ℚ × MaxCert ℚ × OrderBasis ℚ × MaxCert ℚ × Risch.GC.K.WSuppK ℚ W) :=
  match Risch.GC.R2.finite C, Risch.GC.R2.finite C.atInf with
  | some (B, mc), some (Bi, mci) =>
    let ps := (Risch.AlgC.factorQ (Risch.GC.R2.discOf C (Risch.GC.R2.powBasis C.n))).map (·.1)
    some (B, mc, Bi, mci, ⟨ps.map (fibreC2 F S C B mc), fibreC2 F S C.atInf Bi mci pX⟩)
  | _, _ => none

/-- The producer keeps `π`. -/
lemma fibreC2_π (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ)
    (π : PQ) : (fibreC2 F S C B mc π).π = π := by
  unfold fibreC2
  split
  · rfl
  · simp only [fibreTr, fibreP, fibreQP, fibreNFP]
    split_ifs <;> rfl

/-- **C2 (P5′, P6′): the support always passes `checkSuppK`.** For a valid curve over `ℚ` with `F` irreducible over
`ℚ(x)`, `supportC2` returns bases (C1's global producer on `C` and on `C.atInf`) and a witnessed support that
`checkSuppK` accepts. -/
theorem supportC2_total (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) [hC : Fact (Irreducible C.toPolyK)]
    (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :
    ∃ B mc Bi mci s, supportC2 F S C = some (B, mc, Bi, mci, s) ∧
      Risch.GC.K.checkSuppK S C B mc Bi mci s = true := by
  classical
  obtain ⟨B, mc, hfin, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C hC.out hn hl)
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl hC.out
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  have hnI : 2 ≤ C.atInf.n := hn
  have hlI : C.atInf.low.length = C.atInf.n := Risch.GC.R2.atInf_low_length C
  obtain ⟨Bi, mci, hfinI, hBi⟩ := Risch.GC.R2.round2_total hnI hlI
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hnI hlI)
  set ps := (Risch.AlgC.factorQ (Risch.GC.R2.discOf C (Risch.GC.R2.powBasis C.n))).map (·.1)
  refine ⟨B, mc, Bi, mci, ⟨ps.map (fibreC2 F S C B mc), fibreC2 F S C.atInf Bi mci pX⟩, ?_, ?_⟩
  · unfold supportC2; rw [hfin, hfinI]
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  have hD0 : Risch.GC.R2.discOf C (Risch.GC.R2.powBasis C.n) ≠ 0 :=
    Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C hC.out hn hl
  obtain ⟨-, hnd, hfac⟩ := Risch.AlgC.factorQ_spec _ hD0
  have hπs : (ps.map (fibreC2 F S C B mc)).map (·.π) = ps := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun π _ => fibreC2_π F S C B mc π
  simp only [Risch.GC.K.checkSuppK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.mem_range]
  refine ⟨⟨⟨⟨⟨hB, Risch.GC.K.checkMaxAt_of_checkMax hBi⟩, (fun fw hfw => ?_)⟩, ?_⟩, fibreC2_π F S _ _ _ _⟩, ?_⟩
  · obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hfw
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
    obtain ⟨hm, hirr, -⟩ := hfac qe hqe
    exact checkFibre_fibreC2 F S hB hmax hspan qe.1 hm hirr
  · exact checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX]) (by
      rw [show tp (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  · intro i hi j hj
    rw [hπs] at hi hj ⊢
    by_cases hij : i = j
    · left; simp [hij]
    · right
      simp only [lget, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      intro h
      exact hij ((List.Nodup.getElem_inj_iff hnd).1 h)

end Risch.GC.C2
