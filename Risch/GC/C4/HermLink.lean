import Risch.GC.C4.Root2

/-!
# ADR 0065 C4 meets C3: `hermC`'s remainder satisfies C4's hypotheses

* `hermC_V_monic`, `hermC_V_coprime`: `hermC`'s `V = monic(rad(g.d·E))` is monic and squarefree (`g.d ≠ 0`, C1's basis);
* **`readFin_root_hermC`**, **`root_readFin_hermC`**: C4-S1 and C4-S2 for `hermC`'s remainder, with no hypothesis on `V`
  left.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2 Risch.GC.C3 Risch.AlgC.M4.P3

local notation "tp" => CPolynomial.toPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- `hermC`'s `V` is monic and squarefree. -/
theorem hermC_V (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) :
    (tp (hermC C B g).r.d).Monic ∧
      IsCoprime (tp (hermC C B g).r.d) (derivative (tp (hermC C B g).r.d)) := by
  have hS1 := checkDeriv_derivC hB
  set w := derivC C B
  have hE0 : tp w.E ≠ 0 := tp_ne (checkDeriv_E hS1)
  have hF0 : tp g.d * tp w.E ≠ 0 := mul_ne_zero (tp_ne hg) hE0
  set R := radP (g.d * w.E)
  have hRt : tp R = Risch.AlgC.M1.SqfPart.sq (tp g.d * tp w.E) := by rw [toPoly_radP, CPolynomial.toPoly_mul]
  have hRsq : Squarefree (tp R) := hRt ▸ Risch.AlgC.M1.SqfPart.squarefree_sq hF0
  have hVt : tp (hermC C B g).r.d = Polynomial.C (tp R).leadingCoeff⁻¹ * tp R := by
    change tp (hermVw w.E g.d) = _
    rw [hermVw, tp_monicP]
  have hlc : (tp R).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hRsq.ne_zero
  have hVsq : Squarefree (tp (hermC C B g).r.d) := by
    rw [hVt, (associated_unit_mul_left _ _ (isUnit_C.2 (inv_ne_zero hlc).isUnit)).squarefree_iff]; exact hRsq
  exact ⟨hVt ▸ monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc),
    PerfectField.separable_iff_squarefree.2 hVsq⟩

/-- **C4-S1 on `hermC`'s remainder** (C3 → C4, no hypothesis on `V` left). -/
theorem readFin_root_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) (π : PQ)
    (hπ : π ∈ (Risch.AlgC.factorQ (hermC C B g).r.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) :
    ∃ v, readFinC C B (hermC C B g).r (ofK w) = some v ∧
      evalMod w.μ (resFinC C.n mc (hermC C B g).r) (nred w.μ (pC (1 / (w.e : ℚ)) * v)) = 0 :=
  readFin_root C B mc hB _ (hermC_V hB g hg).2 (hermC_V hB g hg).1 π hπ w hw

/-- **C4-S2 on `hermC`'s remainder** (C3 → C4, no hypothesis on `V` left). -/
theorem root_readFin_hermC (hB : checkMax C B mc = true) (g : BElt) (hg : g.d ≠ 0) (z : AlgebraicClosure ℚ)
    (hz : Polynomial.aeval z (tp (resFinC C.n mc (hermC C B g).r)) = 0) :
    ∃ π ∈ (Risch.AlgC.factorQ (hermC C B g).r.d).map (·.1), ∃ w ∈ (fibreC2 F S C B mc π).places, ∃ v,
      readFinC C B (hermC C B g).r (ofK w) = some v ∧
      ∃ σ : AdjoinRoot (tp w.μ) →+* AlgebraicClosure ℚ,
        σ (AdjoinRoot.mk _ (tp (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z :=
  root_readFin C B mc hB _ (hermC_V hB g hg).2 (hermC_V hB g hg).1 z hz

end Risch.GC.C4
