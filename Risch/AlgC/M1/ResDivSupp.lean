import Risch.AlgC.M1.ResDivEval
import Risch.Fac.FactorQ

/-!
# ADR 0054 stage M1e: `resDivOf`'s support and multiplicities pass the checks (M1-S19)

`1 ≤ m`, `checkSuppP inp.C s` (`fibreOf` over `factorQ`'s monic irreducible distinct factors, the
fibre at infinity), `checkMults s mD` (one multiplicity per listed place), and the Hermite facts
`r.d ≠ 0`, `s·D + t·D′ = 1`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial

local notation "tp" => CPolynomial.toPoly

lemma herm_facts {C : Curve} {B : OrderBasis} {w : DerivW} {g : BElt} {hw : HermW}
    (h : checkHerm C B w g hw = true) :
    hw.r.d ≠ 0 ∧ tp hw.s * tp hw.r.d + tp hw.t * derivative (tp hw.r.d) = 1 := by
  simp only [checkHerm, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hR0⟩, hbez⟩, -⟩ := h
  refine ⟨hR0, ?_⟩
  have := congrArg CPolynomial.toPoly hbez
  rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this

lemma denLcmL_pos (qs : List ℚ) : 1 ≤ denLcmL qs := by
  unfold denLcmL
  suffices ∀ (l : List ℚ) (a : ℕ), 0 < a → 0 < l.foldl (fun a q => Nat.lcm a q.den) a from this qs 1 one_pos
  intro l
  induction l with
  | nil => intro a ha; exact ha
  | cons q l ih => intro a ha; exact ih _ (Nat.lcm_pos ha q.den_pos)

lemma resDivOf_m (F : FactorDeliverable) (inp : AlgInput) : 1 ≤ (resDivOf F inp).1 := denLcmL_pos _

lemma resDivOf_s (F : FactorDeliverable) (inp : AlgInput) : (resDivOf F inp).2.1 =
    ⟨(factorQ (hermOf inp.C (gOf inp)).r.d).map fun pe => fibreOf F inp.C pe.1, fibreInfOf inp.C⟩ := rfl

theorem checkSuppP_resDivOf (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) : checkSuppP inp.C (resDivOf F inp).2.1 = true := by
  have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
  obtain ⟨hR0, -⟩ := herm_facts hh
  obtain ⟨-, hnd, hfac⟩ := factorQ_spec _ hR0
  rw [resDivOf_s]
  unfold checkSuppP
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.mem_range, List.length_map]
  refine ⟨⟨⟨⟨⟨⟨hS, checkC01_mcPow _ hS⟩, checkC01_mcInf _ hS⟩, ?_⟩, checkFibre_fibreInfOf _ hS⟩, rfl⟩, ?_⟩
  · intro fw hfw
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 hfw
    exact checkFibre_fibreOf F _ hS _ (hfac pe hpe).1 (hfac pe hpe).2.1
  · intro i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hπ : ∀ k (hk : k < (factorQ (hermOf inp.C (gOf inp)).r.d).length),
          lget (((factorQ (hermOf inp.C (gOf inp)).r.d).map fun pe => fibreOf F inp.C pe.1).map (·.π)) k =
            ((factorQ (hermOf inp.C (gOf inp)).r.d).map (·.1))[k]'(by simpa using hk) := by
        intro k hk
        simp [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, fibreOf_π]
      rw [hπ i hi, hπ j hj]
      intro heq
      exact hij ((hnd.getElem_inj_iff).1 heq)

theorem checkMults_resDivOf (F : FactorDeliverable) (inp : AlgInput) :
    checkMults (resDivOf F inp).2.1 (resDivOf F inp).2.2 = true := by
  simp only [resDivOf, checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map,
    and_true, true_and]
  intro fm hfm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp [List.getElem_zip]

end Risch.AlgC.M1
