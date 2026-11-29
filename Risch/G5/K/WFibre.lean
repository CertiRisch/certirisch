import Risch.GC.K.PlaceInv
import Risch.GC.K.RepExt
import Risch.GC.K.SepRead
import Risch.G5.K.Defs
import Risch.G5.K.GoodPrime

/-!
# Milestone W (W3, ADR 0038 amendment G): G-S3b `checkFibre_rep`

**G-S3b (signed off, 2026-11-19; statement verbatim from the ADR's Appendix A, v2).** Re-witnessing a
checked fibre place by place, at any precision, keeps it checked with its old separators: each new
witness names the old witness's place, so `e` and `deg μ` agree (`placeIs_e_deg`), and every separator
reads the same way at both (`sepI_transfer`, `sepJ_transfer`; review L-1).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Witnesses

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
  (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true)

/-- Every checked witness names some prime. -/
lemma placeIs_of_check (hmax : Risch.GC.K.BasisFacts C B mc) {π : (Poly K)} {w : (PlaceWK K W)}
    (h : checkPlaceK S C B π w = true) : ∃ Q : Ideal (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C w Q := by
  obtain ⟨ε, P, hε, hv, -⟩ := Risch.GC.K.place_ideal_of_basis B mc hmax π w h
  exact ⟨P, ε, hε, hv⟩

include hf gw hgw in
/-- **G-S3b (W3).** Re-witnessing a checked fibre place by place, at any precision, keeps it checked
with its old separators (v2, review L-1: no precision condition). -/
theorem checkFibre_rep_of (hB : Risch.GC.K.BasisFacts C B mc) (fw : (FibreWK K W)) (hfw : checkFibreK S C B fw = true) (ws : List (PlaceWK K W))
    (hlen : ws.length = fw.places.length)
    (hws : ∀ (i : ℕ) (h : i < ws.length), checkPlaceK S C B fw.π ws[i] = true ∧
      ∀ Q : Ideal (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (fw.places[i]'(by omega)) Q → Risch.GC.K.PlaceIs C ws[i] Q) :
    checkFibreK S C B ⟨fw.π, ws, fw.sep⟩ = true := by
  have hmax := hB
  obtain ⟨hpl, hsum, hplen, hsep⟩ := Risch.GC.K.checkFibre_spec hfw
  have hdeg : ∀ w ∈ fw.places, w.μ.natDegree % fw.π.natDegree = 0 := by
    simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hfw
    exact fun w hw => (hfw.1.1.1 w hw).2
  -- position by position: the same place, so the same `e` and `deg μ`
  have hinv : ∀ (i : ℕ) (hi : i < ws.length),
      (∃ Q : Ideal (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (fw.places[i]'(by omega)) Q ∧ Risch.GC.K.PlaceIs C ws[i] Q) ∧
      ws[i].e = (fw.places[i]'(by omega)).e ∧
      ws[i].μ.natDegree = (fw.places[i]'(by omega)).μ.natDegree := by
    intro i hi
    have hold := hpl _ (List.getElem_mem (show i < fw.places.length by omega))
    obtain ⟨Q, hQ⟩ := placeIs_of_check C B mc hmax hold
    have hQ' := (hws i hi).2 Q hQ
    obtain ⟨he, hd⟩ := placeIs_e_deg hmax hold (hws i hi).1 hQ hQ'
    exact ⟨⟨Q, hQ, hQ'⟩, he.symm, hd.symm⟩
  simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    gt_iff_lt]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨(hws i hi).1, ?_⟩
    rw [(hinv i hi).2.2]
    exact hdeg _ (List.getElem_mem _)
  · rw [← hsum]
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    have hi : i < ws.length := by simpa using h1
    rw [(hinv i hi).2.1, (hinv i hi).2.2]
  · rw [hlen]; exact hplen
  · intro x hx
    rw [hlen] at hx
    have hx' := hsep x hx
    obtain ⟨hij, hjr⟩ := Risch.GC.K.mem_fibrePairs (List.of_mem_zip hx).1
    have hir : x.1.1 < fw.places.length := by omega
    have gi : ws.getD x.1.1 default = ws[x.1.1]'(by omega) := by
      rw [List.getD_eq_getElem]
    have gj : ws.getD x.1.2 default = ws[x.1.2]'(by omega) := by
      rw [List.getD_eq_getElem]
    have oi : fw.places.getD x.1.1 default = fw.places[x.1.1] := by rw [List.getD_eq_getElem]
    have oj : fw.places.getD x.1.2 default = fw.places[x.1.2] := by rw [List.getD_eq_getElem]
    rw [oi, oj] at hx'
    rw [gi, gj]
    obtain ⟨⟨⟨hi1, hi2⟩, hj1⟩, hj2⟩ := hx'
    obtain ⟨⟨Qi, hQi, hQi'⟩, -⟩ := hinv x.1.1 (by omega)
    obtain ⟨⟨Qj, hQj, hQj'⟩, -⟩ := hinv x.1.2 (by omega)
    obtain ⟨n1, n2⟩ := sepI_transfer hmax (hpl _ (List.getElem_mem hir)) (hws x.1.1 (by omega)).1
      hQi hQi' x.2 hi2
    obtain ⟨m1, m2⟩ := sepJ_transfer hmax (hpl _ (List.getElem_mem hjr)) (hws x.1.2 (by omega)).1
      hQj hQj' x.2 hj2
    exact ⟨⟨⟨n1, n2⟩, m1⟩, m2⟩

end Witnesses

end Risch.G5.K
