import Risch.AlgC.M4.P8.ShareP
import Risch.AlgC.M4.P8.TaylorMapP
import Risch.AlgC.M4.P8.ResResInfPK
import Risch.AlgC.M4.P7.RunP
import Risch.NumField.Schur

/-!
# ADR 0062 P8-D5 `primeRBP` (signed §2.29.11–§2.29.12) and its termination

The prime of `Kᵢ = NF P` for the R-B path:
- **(A)** at a rational base point `(x₀, y₀)` (`basePtP`, or `xAP` with a linear factor): P7's `primeP` over `Kᵢ`, at
  `C_K` and `supportPK … 0`;
- **(B)** otherwise, at `xAP`'s `(x_A, φ)`, `deg φ ≥ 2`: the least `R = (degOnePrimeNF P).find B 1` passing
  `primeTestsRBP`, which is `suppTestsP R C_K s` (`primeTestsP`'s support rows), `isDegOnePrime P_φ 1 R.p` (a simple root
  of `φ` mod `p`), and P7's E2 base rows at `nfAt P_φ R.p` (the degree-one prime of `NF(φ)` at that root).

**Termination (B)** (§2.29.12 (2)): the primes `p` at which both `P` and `φ` have a root mod `p` form an infinite set
(Schur for two polynomials, `exists_prime_gt_root2_mod_one`: the degree-one primes of the compositum); past the
denominators and discriminants such a root is simple, so `p` is a service prime of both `NF P` and `NF(φ)`
(`degOne_of_root`), and `find (p − 1) 1` is `nfAt _ p` for both (`find_pred_NF`). That set meets the cofinite sets of
primes passing `Kᵢ`'s support rows (`suppTests_cofinite`) and `NF(φ)`'s base rows (`baseTest_cofinite`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M2 Risch.AlgC.M4.P7
  Risch.NumField Risch.AlgC.M4.P2

variable {W : Type} [Inhabited W]

/-- **P8-D5 (B)'s tests** (signed §2.29.11; `suppTestsP` is `primeTestsP`'s support rows, verbatim). -/
def primeTestsRBP {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
    (R : DegOnePrime (NF P)) (C : Curve ℚ) (s : WSuppK (NF P) W) (Pφ : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible Pφ.poly)] (xA : ℚ) : Bool :=
  suppTestsP R (C.baseChange (NF P)) s && isDegOnePrime Pφ 1 R.p &&
    baseTestP (nfAt Pφ R.p) (curveK Pφ C) (xA : NF Pφ) NF.gen

/-- `find (p − 1) 1` at a service prime `p` is `nfAt P p`. -/
lemma find_pred_NF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (p : ℕ)
    (hp : isDegOnePrime P 1 p = true) (hp1 : 1 ≤ p) : (degOnePrimeNF P).find (p - 1) 1 = nfAt P p := by
  show nfAt P (Nat.find (exists_degOnePrimeNF P (p - 1) 1)) = nfAt P p
  congr 1
  rw [Nat.find_eq_iff]
  exact ⟨⟨by omega, hp⟩, fun m hm h => by have := h.1; omega⟩

section Exists

variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)

lemma fact_irr_bc (hC : ClassP inp.C) : Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK) :=
  ⟨by rw [baseChange_eq_curveMap]; exact irreducible_curveMap _ inp.C hC⟩

lemma smoothProjP_bc (hC : ClassP inp.C) :
    SmoothProjP (inp.C.baseChange (NF P)).n ((inp.C.baseChange (NF P)).toPoly.map
      (mapRingHom (algebraMap (NF P) (AlgebraicClosure (NF P))))) := by
  have h := smoothProjP_curveMap (algebraMap ℚ (NF P)) inp.C hC
  rwa [← baseChange_eq_curveMap] at h

/-- A ℚ point passing `ptTestQ` gives the `Kᵢ` point's facts. -/
lemma ptTest_bc (x₀ y₀ : ℚ) (hpt : ptTestQ inp.C x₀ y₀ = true) :
    evalAt (inp.C.baseChange (NF P)).toPoly (x₀ : NF P) (y₀ : NF P) = 0 ∧
      (fibre (inp.C.baseChange (NF P)) (x₀ : NF P)).Separable ∧
      detK (taylorP (inp.C.baseChange (NF P)) (x₀ : NF P) (y₀ : NF P)
        (((inp.C.baseChange (NF P)).n - 1) * ((inp.C.baseChange (NF P)).n - 2) / 2)) ≠ 0 := by
  obtain ⟨hA, hsep, hfy, hW⟩ := ptTestQ_sound inp.C x₀ y₀ hpt
  rw [← eq_ratCast (algebraMap ℚ (NF P)) x₀, ← eq_ratCast (algebraMap ℚ (NF P)) y₀, baseChange_eq_curveMap]
  refine ⟨?_, ?_, ?_⟩
  · rw [toPoly_curveMap, evalAt_map, hA, map_zero]
  · rw [fibre_map]; exact hsep.map
  · rw [taylorP_map _ _ _ _ hA hfy, detK_map]; exact (_root_.map_ne_zero _).2 hW

/-- **(A)'s existence.** -/
theorem primeRBA_exists (hC : ClassP inp.C) (x₀ y₀ : ℚ) (hpt : ptTestQ inp.C x₀ y₀ = true) :
    ∃ B, primeTestsP ((degOnePrimeNF P).find B 1) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0)
      (x₀ : NF P) (y₀ : NF P) = true := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  haveI := fact_irr_bc P inp hC
  obtain ⟨hA, hsep, hW⟩ := ptTest_bc P inp x₀ y₀ hpt
  exact primeP_exists (degOnePrimeNF P) _ (classPShape_bc (NF P) hC.1) (smoothProjP_bc P inp hC)
    (topSep_bc (NF P) hC.2.1) _ _ _ _ _ (suppFacts_supportPK F P S₀ inp hC 0) _ _ hA hsep hW

/-- **(B)'s existence** (termination, §2.29.12 (2)). -/
theorem primeRBB_exists (hC : ClassP inp.C) (h1 : ¬(baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1) :
    haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
    ∃ B, primeTestsRBP ((degOnePrimeNF P).find B 1) inp.C (supportPK F P S₀ inp 0)
      (nfParams _ (xAP_ext_cond inp.C hC h1).1) (xAPx inp.C hC) = true := by
  haveI hPφ := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  haveI := fact_irr_bc P inp hC
  haveI : Fact (Irreducible (curveK (nfParams _ (xAP_ext_cond inp.C hC h1).1) inp.C).toPolyK) :=
    ⟨irreducible_curveMap _ inp.C hC⟩
  -- the support rows over `Kᵢ`: cofinite
  obtain ⟨B₁, hB₁⟩ := suppTests_cofinite (degOnePrimeNF P) _ (classPShape_bc (NF P) hC.1) (smoothProjP_bc P inp hC)
    (topSep_bc (NF P) hC.2.1) _ _ _ _ _ (suppFacts_supportPK F P S₀ inp hC 0)
  -- the base rows over `NF(φ)`: cofinite
  obtain ⟨hfm, hfd⟩ := fibre_monic_deg inp.C (xAPx inp.C hC)
  have hn3 : 3 ≤ inp.C.n := hC.1.1
  have hfib0 : fibK inp.C (xAPx inp.C hC) ≠ 0 := fun h =>
    hfm.ne_zero (by rw [← toPoly_fibK, h, CPolynomial.toPoly_zero])
  have hne := factorQ_ne_nil _ hfib0 (by rw [toPoly_fibK, hfd]; omega)
  have hmem := baseFactorP_mem inp.C _ hne
  have hx := nonWeier_ext inp.C _ (xAP_nonWeier inp.C hC) h1
  obtain ⟨hA, hsep, -, hW⟩ := extTestP_sound inp.C _ _ hfib0 hmem (fibSepQ_sound _ _ hx.1)
    (xAP_ext_cond inp.C hC h1).1 (xAP_ext_cond inp.C hC h1).2 hx.2
  obtain ⟨B₂, hB₂⟩ := baseTest_cofinite (degOnePrimeNF (nfParams _ (xAP_ext_cond inp.C hC h1).1)) _ _ _ hA hsep hW
  -- Schur: a prime where both `P` and `φ` have a root mod `p`
  obtain ⟨M₁, N₁, hM₁, hdeg₁⟩ := degOne_of_root P 1
  obtain ⟨M₂, N₂, hM₂, hdeg₂⟩ := degOne_of_root (nfParams _ (xAP_ext_cond inp.C hC h1).1) 1
  obtain ⟨p, hpB, hpr, -, hr₁, hr₂⟩ :=
    Risch.NumField.Schur.exists_prime_gt_root2_mod_one M₁ M₂ hM₁ hM₂ 1 one_pos (B₁ + B₂ + N₁ + N₂ + 1)
  have hd₁ := hdeg₁ p (by omega) hpr (by simp [Nat.mod_one]) hr₁
  have hd₂ := hdeg₂ p (by omega) hpr (by simp [Nat.mod_one]) hr₂
  refine ⟨p - 1, ?_⟩
  rw [find_pred_NF P p hd₁ (by omega)]
  unfold primeTestsRBP
  have hs := hB₁ (p - 1) (by omega)
  rw [find_pred_NF P p hd₁ (by omega)] at hs
  have hb := hB₂ (p - 1) (by omega)
  rw [find_pred_NF _ p hd₂ (by omega)] at hb
  simp only [hs, show (nfAt P p).p = p from rfl, hd₂, hb, Bool.and_self]

end Exists

/-- **P8-D5 `primeRBP`** (signed §2.29.11). -/
def primeRBP (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (hC : ClassP inp.C) :
    DegOnePrime (NF P) :=
  match hA : basePtP inp.C with
  | some (x₀, y₀) =>
    primeP (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) (x₀ : NF P) (y₀ : NF P)
      (primeRBA_exists F P S₀ inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA))
  | none =>
    if h1 : (baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1 then
      primeP (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) (xAPx inp.C hC : NF P)
        ((-(baseFactorP inp.C (xAPx inp.C hC)).coeff 0 : ℚ) : NF P)
        (primeRBA_exists F P S₀ inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1))
    else
      haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
      (degOnePrimeNF P).find (Nat.find (primeRBB_exists F P S₀ inp hC h1)) 1

/-- `primeRBP` by the jump search (§2.29.23 (f)): each candidate prime is tested once. -/
def primeRBPF (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (hC : ClassP inp.C) :
    DegOnePrime (NF P) :=
  match hA : basePtP inp.C with
  | some (x₀, y₀) =>
    primePJ (degOnePrimeNF P) (stepwise_NF P 1) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) (x₀ : NF P)
      (y₀ : NF P) (primeRBA_exists F P S₀ inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA))
  | none =>
    if h1 : (baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1 then
      primePJ (degOnePrimeNF P) (stepwise_NF P 1) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0)
        (xAPx inp.C hC : NF P) ((-(baseFactorP inp.C (xAPx inp.C hC)).coeff 0 : ℚ) : NF P)
        (primeRBA_exists F P S₀ inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1))
    else
      haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
      (degOnePrimeNF P).find (jumpFind (degOnePrimeNF P) 1
        (fun R => primeTestsRBP R inp.C (supportPK F P S₀ inp 0) (nfParams _ (xAP_ext_cond inp.C hC h1).1)
          (xAPx inp.C hC)) (primeRBB_exists F P S₀ inp hC h1) (stepwise_NF P 1)) 1

/-- **`primeRBP = primeRBPF`** (ADR 0062 §2.29.23 (f); compiled code only). -/
@[csimp] theorem primeRBP_eq_F : @primeRBP = @primeRBPF := by
  funext F P _ W₀ _ S₀ inp hC
  unfold primeRBP primeRBPF
  split
  · rw [primeP_eq_J _ (stepwise_NF P 1)]
  · split
    · rw [primeP_eq_J _ (stepwise_NF P 1)]
    · rw [jumpFind_eq]

end Risch.AlgC.M4.P8
