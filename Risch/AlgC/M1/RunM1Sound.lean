import Risch.AlgC.M1.RunM1

/-!
# ADR 0054 stage M1g-a: the `integral` answers of `integrateM1` hold

* `solveRest_holds`: an `integral` from `solveRest J extra` has `μ = X`, and at `ρ = 0` its
  rational part and the rational logs have nonzero denominators, and `g_J = (v)′ + Σ` over the
  answer's logs other than `extra` (`g0Val_ratCert`, `upper_sol_deriv`).
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly
open scoped Differential

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- The term of a log `(c, u)` in a realization at `z = ρ`. -/
noncomputable def logTerm {J : AlgInput} (R : AlgReal J Ck L) (ρ : Ck) (cu : PQ × AElt) : L :=
  algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2

/-- **M1g-a. `solveRest`'s `integral` answers.** -/
theorem solveRest_holds {inp J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (extra : List (PQ × AElt)) (a : AlgAntider) (h : solveRest inp J extra = .integral a)
    (R : AlgReal J Ck L) :
    a.μ = pX ∧ R.kx 0 a.v.den ≠ 0 ∧ ∃ l : List (PQ × AElt), a.logs = l ++ extra ∧
      (∀ cu ∈ l, R.kx 0 cu.2.den ≠ 0 ∧ R.eval 0 cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (l.map (logTerm R 0)).sum := by
  unfold solveRest at h
  split at h
  · cases h
  rename_i rc hrc
  split at h
  · rename_i cs hcs
    cases h
    obtain ⟨hrd, hrl, hg0⟩ := g0Val_ratCert hS R rc hrc 0
    have hup := upper_sol_deriv hS hd R cs hcs 0
    have hDd := vx_ne_zero hS R (antiDd_ne_zero hS hd)
    have hDr := vx_ne_zero hS R rc.v.den_ne_zero
    have hlen : 1 ≤ (gcertOf J).B.num.length := by
      rw [gcertOf_B]; simp [powB]; have := (infData_facts hS).choose_spec.2.1; omega
    refine ⟨rfl, ?_, ratLogs rc, rfl, hrl, ?_⟩
    · show R.kx 0 (aeltPoly _) ≠ 0
      rw [kx_aeltPoly, ← vxHom_apply, map_mul]
      exact mul_ne_zero hDd hDr
    · rw [eval_addAnti R 0 hlen _ _ _ _ hDd hDr, map_add]
      have hA : R.eval 0 ⟨(List.range (gcertOf J).B.num.length).map fun k => aeltPoly (antiNs (gcertOf J) cs k),
          aeltPoly (antiDd (gcertOf J))⟩ = R.eval 0 (antiderOf (gcertOf J) cs) := rfl
      have hV : R.eval 0 ⟨[aeltPoly rc.v.num], aeltPoly rc.v.den⟩ = R.eval 0 (ratV rc) := rfl
      rw [hA, hV, hup]
      have : (ratLogs rc).map (logTerm R 0) = (ratLogs rc).map fun cu =>
          algebraMap Ck L (cval 0 cu.1) * (R.eval 0 cu.2)′ / R.eval 0 cu.2 := rfl
      rw [this]
      linear_combination hg0
  · cases h

/-- `μ = X` is monic, irreducible, and vanishes at `0`. -/
lemma holds_of_pX {inp : AlgInput} (R : AlgReal inp Ck L) (a : AlgAntider) (hμ : a.μ = pX)
    (hden : R.kx 0 a.v.den ≠ 0) (hlogs : ∀ cu ∈ a.logs, R.kx 0 cu.2.den ≠ 0 ∧ R.eval 0 cu.2 ≠ 0)
    (hval : R.gVal = (R.eval 0 a.v)′ + (a.logs.map (logTerm R 0)).sum) :
    (AlgResult.integral a : AlgResult inp).Holds R := by
  refine ⟨by rw [hμ, toPoly_pX]; exact monic_X, by rw [hμ, toPoly_pX]; exact irreducible_X, 0,
    by simp [hμ, cval, toPoly_pX], hden, hlogs, ?_⟩
  rw [hval]; rfl

/-- **M1g-a. The residue branch's `integral` answers hold** (over the computed support `s`,
multiplicities `mD`, order `N`, certificate `pc`, coefficient `a′` and the rational part's certificate
`rc₀`; the remainder subtracts `rc₀`'s logs too). -/
theorem residue_integral_holds (F : FactorDeliverable) {inp : AlgInput} (hS : superM1 inp.C = true)
    (hd : inp.den ≠ 0) (s : WSupp) (hs : checkSuppP (red inp).C s = true)
    (hfib : ∀ fw ∈ s.fins, fw = fibreOf F (red inp).C fw.π) (hinf : s.inf = fibreInfOf (red inp).C)
    (mD : Mults) (hmD : checkMults s mD = true) (N : ℕ) (pc : PCert)
    (hpc : prinOf (red inp).C (supportN F (red inp).C s (precN (red inp).C.n (Mults.smul (N : ℤ) mD)))
      (Mults.smul (N : ℤ) mD) = some pc)
    (rc₀ : IntegralCert ℚ) (hrc₀ : ratCert (red inp) = some rc₀)
    (a' : ℚ) (a : AlgAntider)
    (h : solveRest inp (remIn (red inp) (remB2 (red inp)
        (supportN F (red inp).C s (precN (red inp).C.n (Mults.smul (N : ℤ) mD))) pc a' rc₀.logs))
      (ratLogs rc₀ ++ [(pC a', bAElt (red inp).C.n ⟨pc.u, piPow ((supportN F (red inp).C s
        (precN (red inp).C.n (Mults.smul (N : ℤ) mD))).fins.map (·.π)) pc.aexp⟩)]) = .integral a)
    (R : AlgReal inp Ck L) : (AlgResult.integral a : AlgResult inp).Holds R := by
  have hS' : superM1 (red inp).C = true := hS
  have hd' : (red inp).den ≠ 0 := hd
  haveI hirr : Fact (Irreducible (red inp).C.toPolyK) :=
    ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS')⟩
  set mN := Mults.smul (N : ℤ) mD with hmN
  set s' := supportN F (red inp).C s (precN (red inp).C.n mN) with hs'def
  set e := remB2 (red inp) s' pc a' rc₀.logs with he
  obtain ⟨hs', hm', -⟩ := wdivFun_fibreOfN F (red inp).C hS' s hs hfib
    (precN (red inp).C.n mN) (by unfold precN; nlinarith) mN
  have hmN' : checkMults s' mN = true := by
    rw [hs'def, supportN, hm']; exact checkMults_smul _ hmD
  have hp' : precP (red inp).C s' mN = true := precP_supportN F (red inp).C hS' s hinf mN
  have hpcP := (prinOf_spec (red inp).C hS' s' hs' mN hmN' hp').1 pc hpc
  -- the rational part's logs are nonzero
  have hrcl : ∀ cv ∈ rc₀.logs, cv.2 ≠ 0 := by
    have hres : integrateRational (g0Fn (red inp) hd') = .integral rc₀ := by
      unfold ratCert at hrc₀; rw [dif_neg hd'] at hrc₀
      split at hrc₀
      · rename_i c' hc'; cases hrc₀; exact hc'
      · cases hrc₀
    have hsound := integrateRational_sound (g0Fn (red inp) hd')
    rw [hres] at hsound
    exact hsound.2
  obtain ⟨hu0, hed, hrem⟩ := gVal_rem2 hS' hd' (length_red inp) R.toRed s' hs' mN _ pc hpcP a'
    rc₀.logs hrcl
  have hSr : superM1 (remIn (red inp) e).C = true := hS
  obtain ⟨hμ, hden, l, hl, hlogs, hval⟩ := solveRest_holds hSr hed _ a h (R.toRed.toRem e)
  obtain ⟨-, hrl, -⟩ := g0Val_ratCert hS' R.toRed rc₀ hrc₀ 0
  have hδ : CPolynomial.toPoly (piPow (s'.fins.map (·.π)) pc.aexp) ≠ 0 :=
    toPoly_piPow_ne_zero (checkC01_basis (checkC01_mcPow (red inp).C hS')) s'.fins
      (checkSuppP_facts hs').fibs pc.aexp
  have hU : R.eval 0 (bAElt (red inp).C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩) =
      (R.toRed.toG hS').eVal (powB (red inp).C.n) ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩ :=
    eval_bAElt (inp := red inp) hS' R.toRed 0 _
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  refine holds_of_pX R a hμ hden ?_ ?_
  · intro cu hcu
    rw [hl, List.mem_append, List.mem_append] at hcu
    rcases hcu with hcu | hcu | hcu
    · exact hlogs cu hcu
    · exact hrl cu hcu
    · rw [List.mem_singleton] at hcu
      subst hcu
      refine ⟨?_, by rw [hU]; exact hu0⟩
      show R.kx 0 (aeltPoly _) ≠ 0
      rw [kx_aeltPoly]
      exact vx_ne_zero hS R (fun h0 => hδ (by
        have h1 : piPow (s'.fins.map (·.π)) pc.aexp = 0 := h0
        rw [h1, CPolynomial.toPoly_zero]))
  · rw [hl, List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← gVal_red hS R]
    have hval' : (R.toRed.toRem e).gVal = (R.eval 0 a.v)′ + (l.map (logTerm R 0)).sum := hval
    have hlt : logTerm R 0 (pC a', bAElt (red inp).C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩) =
        algebraMap ℚ L a' * Differential.logDeriv
          ((R.toRed.toG hS').eVal (powB (red inp).C.n) ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩) := by
      rw [logTerm, hU, cval_pC, ← RingHom.comp_apply, hcomp, Differential.logDeriv, mul_div_assoc]
    have hrat : ((ratLogs rc₀).map (logTerm R 0)).sum =
        (rc₀.logs.map fun cv => algebraMap ℚ L cv.1 * ((R.toRed.vx cv.2)′ / R.toRed.vx cv.2)).sum := by
      rw [ratLogs, List.map_map]
      congr 1
      refine List.map_congr_left fun cv _ => ?_
      simp only [Function.comp_apply, logTerm]
      rw [eval_single, vx_one, div_one, cval_pC, ← RingHom.comp_apply, hcomp, mul_div_assoc]
      rfl
    rw [hlt, hrat]
    have : R.toRed.gVal = (R.toRed.toRem e).gVal + algebraMap ℚ L a' * Differential.logDeriv
        ((R.toRed.toG hS').eVal (powB (red inp).C.n) ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩) +
        (rc₀.logs.map fun cv => algebraMap ℚ L cv.1 * ((R.toRed.vx cv.2)′ / R.toRed.vx cv.2)).sum := by
      rw [hrem]; ring
    rw [this, hval']
    ring

/-- **M1g-a. Every `integral` answer of `integrateM1` holds** (in every realization). -/
theorem integrateM1_integral (inp : AlgInput) (a : AlgAntider) (h : integrateM1 inp = .integral a)
    (R : AlgReal inp Ck L) : (AlgResult.integral a : AlgResult inp).Holds R := by
  unfold integrateM1 at h
  split_ifs at h with hS hd hrat hmono
  · have hS' : superM1 (red inp).C = true := hS
    obtain ⟨hμ, hden, l, hl, hlogs, hval⟩ := solveRest_holds hS' hd [] a h R.toRed
    rw [List.append_nil] at hl
    subst hl
    refine holds_of_pX R a hμ hden hlogs ?_
    rw [← gVal_red hS R]
    exact hval
  · have hS' : superM1 (red inp).C = true := hS
    have hd' : (red inp).den ≠ 0 := hd
    unfold resBranch at h
    split at h
    · rename_i T x₀ y₀ hT hA
      simp only at h
      split at h
      · cases h
      rename_i N hN
      split at h
      · cases h
      rename_i pc hpc
      split at h
      · cases h
      rename_i rc₀ hrc₀
      exact residue_integral_holds _ hS hd _ (checkSuppP_resDivOf _ hS' hd') (resDivOf_fib _ _)
        (resDivOf_inf _ _) _ (checkMults_resDivOf _ _) N pc hpc rc₀ hrc₀ _ a h R
    · cases h

end Risch.AlgC.M1
