import Risch.AlgC.M4.P7.RemP
import Risch.AlgC.M4.P7.ResDivP
import Risch.AlgC.M4.P7.ResDivPG
import Risch.AlgC.M4.P7.PrecNP
import Risch.AlgC.M4.P7.PrimeExtP
import Risch.AlgC.M4.P6.PrinOfP
import Risch.AlgC.M4.P6.PrinColP
import Risch.AlgC.M4.P6.OrdRedP
import Risch.AlgC.M4.P7.BasePtP
import Risch.AlgC.M4.P5.Run

/-!
# ADR 0062 P7-D6/D7: `ratTailP` and `ratBranchP` (signed §2.28.22, amended §2.28.25 and §2.28.27)

`ratBranchP` (§2.28.2 steps 1–5): `resDivP`, scaled by its gcd; if `degWK s m₁ ≠ 0`, `notElementary`; the prime
(`primeP` at `basePtP`'s point, else at `xAP`'s: over `ℚ` when its factor `φ` is linear, else `primeExtP` over
`NF(φ)`, whose prime `p` is used over `ℚ` as `Rp p`); `ordRedP … (ordFuelP p n)` (`none` ↦ `.refused .outOfScope`);
`supportP` at `precNP` of `N·m₁`; `prinOfP` (`none` ↦ `notElementary`, `some pc` ↦ `ratTailP` with
`c = scale/(m·N)`).

The primes carry their termination proofs (P7-D5), so `ratBranchP` takes the class P proof, as milestone 3's
`ratBranch3` takes `kumSqf`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2
  Risch.NumField Risch.AlgC.M4.P6

/-! ## The base point's facts -/

lemma nonWeier_lin (C : Curve ℚ) (x₀ : ℚ) (h : nonWeierP C x₀ = true) (h1 : (baseFactorP C x₀).natDegree = 1) :
    ptTestQ C x₀ (-(baseFactorP C x₀).coeff 0) = true := by
  simp only [nonWeierP, h1, if_true, Bool.and_eq_true] at h
  exact h.2

lemma nonWeier_ext (C : Curve ℚ) (x₀ : ℚ) (h : nonWeierP C x₀ = true) (h1 : ¬(baseFactorP C x₀).natDegree = 1) :
    fibSepQ C x₀ = true ∧ extTestP C x₀ (baseFactorP C x₀) = true := by
  simp only [nonWeierP, h1, if_false, Bool.and_eq_true] at h
  exact h

lemma extTestP_cond (C : Curve ℚ) (x₀ : ℚ) (φ : PQ) (h : extTestP C x₀ φ = true) :
    2 ≤ φ.natDegree ∧ checkIrrZ φ (zcertOf φ) = true := by
  unfold extTestP at h
  split_ifs at h with hc
  · exact hc

/-- The abscissa of `xAP`. -/
def xAPx (C : Curve ℚ) (hC : ClassP C) : ℚ := ((xAP C (xAP_exists C hC)).1 : ℚ)

lemma xAP_nonWeier (C : Curve ℚ) (hC : ClassP C) : nonWeierP C (xAPx C hC) = true :=
  Nat.find_spec (xAP_exists C hC)

lemma xAP_snd (C : Curve ℚ) (hC : ClassP C) : (xAP C (xAP_exists C hC)).2 = baseFactorP C (xAPx C hC) := rfl

/-- The extension branch's facts: `2 ≤ deg φ` and its irreducibility certificate. -/
lemma xAP_ext_cond (C : Curve ℚ) (hC : ClassP C) (h1 : ¬(baseFactorP C (xAPx C hC)).natDegree = 1) :
    2 ≤ (baseFactorP C (xAPx C hC)).natDegree ∧
      checkIrrZ (baseFactorP C (xAPx C hC)) (zcertOf (baseFactorP C (xAPx C hC))) = true :=
  extTestP_cond C _ _ (nonWeier_ext C _ (xAP_nonWeier C hC) h1).2

section Prime

variable {W : Type} [Inhabited W]

/-- `primeP`'s existence at a rational point passing `ptTestQ`. -/
theorem primeRat_exists (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C)
    (x₀ y₀ : ℚ) (hpt : ptTestQ inp.C x₀ y₀ = true) :
    ∃ B, primeTestsP (degOnePrimeQ.find B 1) inp.C (supportP F S inp 0) x₀ y₀ = true := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  obtain ⟨hA, hsep, -, hW⟩ := ptTestQ_sound inp.C x₀ y₀ hpt
  obtain ⟨hCs, hsq, hsm⟩ := hC
  exact primeP_exists degOnePrimeQ inp.C hCs hsm hsq _ _ _ _ _ (suppFacts_supportP F S inp hCs hsq hsm 0) x₀ y₀ hA
    hsep hW

/-- `primeExtP`'s existence over `NF(φ)`. -/
theorem primeExt_exists (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C)
    (h1 : ¬(baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1) :
    haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
    ∃ B, primeTestsExtP ((degOnePrimeNF (nfParams _ (xAP_ext_cond inp.C hC h1).1)).find B 1) inp.C
      (supportP F S inp 0) (xAPx inp.C hC) = true := by
  haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  obtain ⟨hfm, hfd⟩ := fibre_monic_deg inp.C (xAPx inp.C hC)
  have hn3 : 3 ≤ inp.C.n := hC.1.1
  have hfib0 : fibK inp.C (xAPx inp.C hC) ≠ 0 := fun h => hfm.ne_zero (by rw [← toPoly_fibK, h, CPolynomial.toPoly_zero])
  have hne := factorQ_ne_nil _ hfib0 (by rw [toPoly_fibK, hfd]; omega)
  have hmem := baseFactorP_mem inp.C _ hne
  have hx := nonWeier_ext inp.C _ (xAP_nonWeier inp.C hC) h1
  obtain ⟨hA, hsep, -, hW⟩ := extTestP_sound inp.C _ _ hfib0 hmem (fibSepQ_sound _ _ hx.1)
    (xAP_ext_cond inp.C hC h1).1 (xAP_ext_cond inp.C hC h1).2 hx.2
  obtain ⟨hCs, hsq, hsm⟩ := hC
  exact primeExtP_exists inp.C ⟨hCs, hsq, hsm⟩ _ _ _ _ _ (suppFacts_supportP F S inp hCs hsq hsm 0) _ hA hsep hW

/-- **The prime over `ℚ`** used for `ordRedP` (P7-D5's three cases). -/
def primeRatP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C) : DegOnePrime ℚ :=
  match hA : basePtP inp.C with
  | some (x₀, y₀) =>
    primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀
      (primeRat_exists F S inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA))
  | none =>
    if h1 : (baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1 then
      primeP degOnePrimeQ inp.C (supportP F S inp 0) (xAPx inp.C hC) (-(baseFactorP inp.C (xAPx inp.C hC)).coeff 0)
        (primeRat_exists F S inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1))
    else
      haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
      Risch.K0.G5C.Rp (primeExtP inp.C (supportP F S inp 0) (xAPx inp.C hC) (primeExt_exists F S inp hC h1)).p

/-- `primeRatP` with `primeP` by the jump search (§2.29.23 (f)). -/
def primeRatPF (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C) : DegOnePrime ℚ :=
  match hA : basePtP inp.C with
  | some (x₀, y₀) =>
    primePJ degOnePrimeQ (stepwise_Q 1) inp.C (supportP F S inp 0) x₀ y₀
      (primeRat_exists F S inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA))
  | none =>
    if h1 : (baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1 then
      primePJ degOnePrimeQ (stepwise_Q 1) inp.C (supportP F S inp 0) (xAPx inp.C hC)
        (-(baseFactorP inp.C (xAPx inp.C hC)).coeff 0)
        (primeRat_exists F S inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1))
    else
      haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
      Risch.K0.G5C.Rp (primeExtP inp.C (supportP F S inp 0) (xAPx inp.C hC) (primeExt_exists F S inp hC h1)).p

/-- **`primeRatP = primeRatPF`** (ADR 0062 §2.29.23 (f); compiled code only). -/
@[csimp] theorem primeRatP_eq_F : @primeRatP = @primeRatPF := by
  funext W _ F S inp hC
  unfold primeRatP primeRatPF
  split
  · rw [primeP_eq_J _ (stepwise_Q 1)]
  · split
    · rw [primeP_eq_J _ (stepwise_Q 1)]
    · rfl

end Prime

/-! ## The tail and the branch -/

/-- **P7-D6 `ratTailP` (amended §2.28.27).** The log block `(x, [(c, u/δ)])` and the remainder `remP`, reduced, sent
to `residueFreeP`: its `integral` gets the block added, its `notElementary` stays. -/
def ratTailP {W : Type} (inp : AlgInput) (s : WSuppK ℚ W) (pc : PCert) (c : ℚ) : AlgResult2 inp :=
  let bs : List (PQ × List (PQ × AElt)) :=
    [(pX, [(pC c, M1.bAElt inp.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩)])]
  match P5.residueFreeP (M1.remIn inp (bReduce (remP inp s pc c))) with
  | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
  | .notElementary => .notElementary
  | .refused why => .refused why

/-- **The degree test** (§2.28.25): the scaled residue divisor has nonzero degree. By the residue theorem it never holds
on a real input; it is a separate definition so that a test can force it. -/
def degGateP {W : Type} (rd : ℕ × WSuppK ℚ W × Mults) : Bool :=
  M2.degWK rd.2.1 (divMults (scaleOf rd.2.2) rd.2.2) != 0

/-- **P7-D7 `ratBranchP` (amended §2.28.25).** -/
def ratBranchP {W : Type} [Inhabited W] (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    (hC : ClassP inp.C) : AlgResult2 inp :=
  let rd := resDivP F S inp 0
  let g := scaleOf rd.2.2
  let m₁ := divMults g rd.2.2
  if degGateP rd then .notElementary
  else
    let R := primeRatP F S inp hC
    match ordRedP R inp.C rd.2.1 m₁ (ordFuelP R.p inp.C.n) with
    | none => .refused .outOfScope
    | some N =>
      let mN := M1.Mults.smul (N : ℤ) m₁
      let s' := supportP F S inp (precNP F S inp mN)
      match prinOfP inp.C s' mN with
      | none => .notElementary
      | some pc => ratTailP inp s' pc ((g : ℚ) / ((rd.1 : ℚ) * N))

end Risch.AlgC.M4.P7
