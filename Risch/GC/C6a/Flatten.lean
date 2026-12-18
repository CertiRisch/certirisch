import Risch.AlgC.F2.Factor
import Risch.Fac.ZCertComplete
import Risch.AlgC.M2.RB.ChainK

/-!
# ADR 0065 C6a-1: `flattenNF` (§26.2, §26.7–§26.9; signed off 2026-12-17)

An absolute presentation `NF M` of `NF P[z]/(q)`, as a checked witness: the definitions (verbatim
from the signed draft) and the soundness of the check, `checkFlat_sound`. Completeness
(`checkFlat_flattenNF`) is in `Risch.GC.C6a.FlattenComplete`.
-/

set_option autoImplicit false

namespace Risch.GC.C6a

open CompPoly Risch Risch.NumField Polynomial
local notation "tp" => CPolynomial.toPoly

section Flatten

variable {P : CompPoly.Extension.ExtensionParams ℚ}

/-- `p(β)` for `p ∈ ℚ[w]`, at `β` in a number field. -/
def evalQ {Q : CompPoly.Extension.ExtensionParams ℚ} (p : PQ) (β : NF Q) : NF Q :=
  ((List.range (p.natDegree + 1)).map fun i => NF.ofRat (p.coeff i) * β ^ i).sum

/-- **C6a-1-D1. The embedding**, computed: `x = Σᵢ xᵢ·αⁱ ↦ Σᵢ xᵢ·βⁱ`. A ring hom when `P(β) = 0`
(`checkFlat_sound`). -/
def embNF {Q : CompPoly.Extension.ExtensionParams ℚ} (β : NF Q) (x : NF P) : NF Q :=
  evalQ x.toCPoly β

/-- `q` with coefficients mapped by `embNF β`. -/
def mapNF {Q : CompPoly.Extension.ExtensionParams ℚ} (β : NF Q) (q : Poly (NF P)) : Poly (NF Q) :=
  ((List.range (q.natDegree + 1)).map fun k => CPolynomial.C (embNF β (q.coeff k)) * (CPolynomial.X : Poly (NF Q)) ^ k).sum

/-- **C6a-1-D2. The witness**: the absolute modulus `M`, and `β` (the image of `P`'s generator) and `α` (a root of
`q`) in `NF M`, as polynomials mod `M`. -/
structure Flat where
  M : PQ
  β : PQ
  α : PQ

/-- The field `NF M` (a dummy `ℚ(i)` when `deg M < 2`, which `checkFlat` rejects; as `resFieldP`). -/
def flatField (f : Flat) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ f.M.natDegree then nfParams f.M h else nfParams (pX ^ 2 + 1) Risch.AlgC.M2.two_le_natDegree_sq_add_one

/-- **C6a-1-D3. The check** (rule 9c: the witness is checked, nothing is trusted):
`M` monic of degree `≥ 2` and irreducible (`checkIrrZ` with `zcertOf`), `P(β) = 0`, `q^ι(α) = 0`. -/
def checkFlat (q : Poly (NF P)) (f : Flat) : Bool :=
  decide (2 ≤ f.M.natDegree) && f.M.leadingCoeff == 1 && checkIrrZ f.M (Risch.AlgC.zcertOf f.M) &&
    evalQ (modulusC P) (NF.ofCPoly f.β : NF (flatField f)) == 0 &&
    (mapNF (NF.ofCPoly f.β : NF (flatField f)) q).eval (NF.ofCPoly f.α) == 0

/-- `evalQ` is Mathlib's `eval₂`. -/
lemma evalQ_eq {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] (p : PQ) (β : NF Q) :
    evalQ p β = (tp p).eval₂ (algebraMap ℚ (NF Q)) β := by
  rw [evalQ, Risch.GC.list_sum_range, Polynomial.eval₂_eq_sum_range' _ (n := p.natDegree + 1)
    (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Risch.AlgC.F2.ofRat_eq_algebraMap, CPolynomial.coeff_toPoly]

/-- `mapNF β` is `map σ` for any ring hom `σ` that agrees with `embNF β`. -/
lemma toPoly_mapNF {Q : CompPoly.Extension.ExtensionParams ℚ} (β : NF Q) (σ : NF P →+* NF Q)
    (hσ : ∀ x, σ x = embNF β x) (q : Poly (NF P)) : tp (mapNF β q) = (tp q).map σ := by
  rw [mapNF, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range]
  conv_rhs => rw [((tp q).map σ).as_sum_range' (q.natDegree + 1)
    (Polynomial.natDegree_map_le.trans_lt (by rw [← CPolynomial.natDegree_toPoly]; omega))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.toPoly_pow,
    CPolynomial.X_toPoly, Polynomial.coeff_map, CPolynomial.coeff_toPoly, hσ,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- The embedding along a root `β` of `P`: a ring hom agreeing with `embNF β`, sending the generator to `β`. -/
lemma exists_lift {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] (β : NF Q)
    (hroot : P.poly.eval₂ (algebraMap ℚ (NF Q)) β = 0) :
    ∃ ι : NF P →+* NF Q, (∀ x, ι x = embNF β x) ∧ ι NF.gen = β := by
  refine ⟨(AdjoinRoot.lift (algebraMap ℚ (NF Q)) β hroot).comp (NF.equivAdjoinRoot P).toRingHom,
    fun x => ?_, ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      equivAdjoinRoot_apply, AdjoinRoot.lift_mk, embNF, evalQ_eq]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      equivAdjoinRoot_gen, AdjoinRoot.lift_root]

/-- **C6a-1 soundness.** A passing witness gives a field `NF M` (`M` irreducible), a ring hom `ι : NF P →+* NF M`
computed by `embNF`, sending the generator to `β`, and a root `α` of `q^ι`. -/
theorem checkFlat_sound [Fact (Irreducible P.poly)] (q : Poly (NF P)) (f : Flat) (h : checkFlat q f = true) :
    Fact (Irreducible (flatField f).poly) ∧
      ∃ ι : NF P →+* NF (flatField f), (∀ x, ι x = embNF (NF.ofCPoly f.β) x) ∧
        ι NF.gen = NF.ofCPoly f.β ∧ ((tp q).map ι).eval (NF.ofCPoly f.α) = 0 := by
  simp only [checkFlat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd, hlc⟩, hirr⟩, hP⟩, hq⟩ := h
  have hF : Fact (Irreducible (flatField f).poly) := by
    simp only [flatField, hd, ↓reduceDIte]; exact fact_irreducible_of_checkIrrZ _ hd _ hirr
  refine ⟨hF, ?_⟩
  set β : NF (flatField f) := NF.ofCPoly f.β
  have hroot : P.poly.eval₂ (algebraMap ℚ (NF (flatField f))) β = 0 := by
    rw [← toPoly_modulusC, ← evalQ_eq]; exact hP
  obtain ⟨ι, hι, hgen⟩ := exists_lift β hroot
  refine ⟨ι, hι, hgen, ?_⟩
  rw [← toPoly_mapNF β ι hι, CPolynomial.toPoly_eval]; exact hq

/-- **C6a-1-D4. The producer** (untrusted; its output is checked): Trager's shift `s` (F2's `findShift`), the norm
`M = Norm(q(z − s·α))`; in `NF M`, `β` is the root of the linear `gcd(P(w), q̃(γ − s·w))` (`γ` the generator, `q̃`
`q` with coefficients as polynomials in `w`), and `α = γ − s·β`. -/
def flattenNF [Fact (Irreducible P.poly)] (q : Poly (NF P)) : Flat :=
  let s : ℕ := Risch.AlgC.F2.findShift q (Risch.AlgC.F2.shiftBound q)
  let M := Risch.AlgC.F2.normQ (Risch.AlgC.F2.shiftNF (s : ℚ) q)
  if hM : 2 ≤ M.natDegree ∧ checkIrrZ M (Risch.AlgC.zcertOf M) = true then
    haveI : Fact (Irreducible (nfParams M hM.1).poly) := fact_irreducible_of_checkIrrZ M hM.1 _ hM.2
    let γ : NF (nfParams M hM.1) := NF.gen
    let liftW : PQ → Poly (NF (nfParams M hM.1)) := fun p =>
      ((List.range (p.natDegree + 1)).map fun i => CPolynomial.C (NF.ofRat (p.coeff i) : NF (nfParams M hM.1)) * (CPolynomial.X : Poly (NF (nfParams M hM.1))) ^ i).sum
    let lin : Poly (NF (nfParams M hM.1)) := CPolynomial.C γ - CPolynomial.C (NF.ofRat (s : ℚ) : NF (nfParams M hM.1)) * (CPolynomial.X : Poly (NF (nfParams M hM.1)))
    let qW := ((List.range (q.natDegree + 1)).map fun k => liftW (q.coeff k).toCPoly * lin ^ k).sum
    let g := (CPolynomial.normXgcd (liftW (modulusC P)) qW).1
    let β : NF (nfParams M hM.1) := -(g.coeff 0) / g.coeff 1
    ⟨M, β.toCPoly, (γ - NF.ofRat (s : ℚ) * β).toCPoly⟩
  else ⟨M, 0, 0⟩

end Flatten

end Risch.GC.C6a
