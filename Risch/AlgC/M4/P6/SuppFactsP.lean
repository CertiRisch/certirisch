import Risch.AlgC.M4.P6.FibNFFibreP
import Risch.AlgC.M4.P6.AtInf

/-!
# ADR 0062 P6-S1 for `supportP`: `SuppFacts` on the computed support

- `checkFibre_fibreNFP`, `checkFibre_fibreP`: every finite fibre `supportP` builds passes `checkFibreK`;
- the fibre at infinity is `checkFibre_fibreQP` on `C.atInf` (smooth, `smoothProjP_atInf`) over `π = t`;
- **`suppFacts_supportP`**: `supportP F S inp N` has `SuppFacts` on P's bases (`powBK`, `mcPowP`; at infinity the same
  on `C.atInf`), the span by `normal_main`, the fibres over the distinct factors of `V`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.NumField
open Risch.AlgC (IrrCertSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

variable {W : Type} [Inhabited W]

/-- **The fibre over `π` of degree `≥ 2` passes `checkFibreK`.** -/
theorem checkFibre_fibreNFP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (D : Curve ℚ)
    [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n)
    (hsm : SmoothProjP D.n (D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (h2 : 2 ≤ π.natDegree) (N : ℕ) :
    checkFibreK S D (powBK D.n) (fibreNFP F S D π N) = true := by
  have hchk : checkIrrZ π (zcertOf π) = true := Risch.AlgC.zcertOf_complete π hπm hπirr
  unfold fibreNFP
  rw [dif_pos ⟨h2, hchk⟩]
  haveI := fact_irreducible_of_checkIrrZ π h2 (zcertOf π) hchk
  exact checkFibre_NFP_core S D hn π (locSmooth_of_smooth D hsm π) hπm hπirr (nfParams_poly π h2 hπm) rfl (F (nfParams π h2)) N

/-- **Every finite fibre of `supportP` passes `checkFibreK`.** -/
theorem checkFibre_fibreP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (D : Curve ℚ)
    [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n)
    (hsm : SmoothProjP D.n (D.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (N : ℕ) :
    checkFibreK S D (powBK D.n) (fibreP F S D π N) = true := by
  unfold fibreP
  split_ifs with h1
  · exact checkFibre_fibreQP S D hn π (locSmooth_of_smooth D hsm π) hπm hπirr h1 N
  · exact checkFibre_fibreNFP F S D hn hsm π hπm hπirr (by omega) N

/-- **P6-S1 for `supportP`.** The computed support has `SuppFacts` on P. -/
theorem suppFacts_supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : Risch.AlgC.AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassPShape inp.C) (hsq : (topF inp.C.n inp.C.toPoly).Separable)
    (hsm : SmoothProjP inp.C.n (inp.C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) (N : ℕ) :
    SuppFacts S inp.C (powBK inp.C.n) (mcPowP inp.C) (powBK inp.C.atInf.n) (mcPowP inp.C.atInf)
      (supportP F S inp N) := by
  classical
  have hv := hC.2.1
  have hn : 2 ≤ inp.C.n := by have := hC.1; omega
  set V := (Risch.AlgC.M4.P3.hermP inp.C (Risch.AlgC.M4.P4.gP inp)).r.d with hV
  have hfac : ∀ πe ∈ factorQ V, πe.1.leadingCoeff = 1 ∧ Irreducible (tp πe.1) := by
    intro πe hπe
    have hV0 : V ≠ 0 := by
      rintro h; rw [h] at hπe; simp [factorQ] at hπe
    exact ⟨((factorQ_spec V hV0).2.2 πe hπe).1, ((factorQ_spec V hV0).2.2 πe hπe).2.1⟩
  have hXirr : Irreducible (tp (pX : PQ)) := by
    rw [show tp (pX : PQ) = X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X
  have hXm : (pX : PQ).leadingCoeff = 1 := by
    rw [CPolynomial.leadingCoeff_toPoly, show tp (pX : PQ) = X from CPolynomial.X_toPoly, leadingCoeff_X]
  refine ⟨basisFacts_powP inp.C hv hn, span_powP inp.C hv hn hsm,
    basisFacts_powP inp.C.atInf (Risch.AlgC.M4.atInf_low_length inp.C) hn, ?_, ?_, rfl, ?_⟩
  · intro fw hfw
    obtain ⟨πe, hπe, rfl⟩ := List.mem_map.1 hfw
    exact checkFibre_fibreP F S inp.C hn hsm πe.1 (hfac πe hπe).1 (hfac πe hπe).2 N
  · exact checkFibre_fibreQP S inp.C.atInf (by show 2 ≤ inp.C.n; exact hn) pX
      (locSmooth_of_smooth _ (smoothProjP_atInf inp.C hC hsq hsm) pX) hXm hXirr
      (by rw [CPolynomial.natDegree_toPoly, show tp (pX : PQ) = X from CPolynomial.X_toPoly, natDegree_X]) N
  · intro i j hi hj hij
    change i < ((factorQ V).map fun πe => fibreP F S inp.C πe.1 N).length at hi
    change j < ((factorQ V).map fun πe => fibreP F S inp.C πe.1 N).length at hj
    show ((((factorQ V).map fun πe => fibreP F S inp.C πe.1 N)[i]?).map (·.π)).getD 0 ≠
      ((((factorQ V).map fun πe => fibreP F S inp.C πe.1 N)[j]?).map (·.π)).getD 0
    have hπ : ∀ k (hk : k < ((factorQ V).map fun πe => fibreP F S inp.C πe.1 N).length),
        ((((factorQ V).map fun πe => fibreP F S inp.C πe.1 N)[k]?).map (·.π)).getD 0 =
          ((factorQ V).map (·.1))[k]'(by simpa using hk) := by
      intro k hk
      have hk' : k < (factorQ V).length := by simpa using hk
      rw [List.getElem?_map, List.getElem?_eq_getElem hk']
      simp only [Option.map_some, Option.getD_some, List.getElem_map]
      unfold fibreP fibreQP fibreNFP
      split_ifs <;> rfl
    have hV0 : V ≠ 0 := by
      rintro h
      have : (factorQ V).length = 0 := by rw [h]; simp [factorQ]
      simp [this] at hi
    rw [hπ i hi, hπ j hj]
    exact fun h => hij ((List.Nodup.getElem_inj_iff (factorQ_spec V hV0).2.1).1 h)

end Risch.AlgC.M4.P6
