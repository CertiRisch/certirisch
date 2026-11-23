import Risch.AlgC.M1.RunLog

/-!
# ADR 0054 stage M1g-a, G4a: the remainder and its integral (soundness)

* `upper_sol_deriv`: M1-S24s's `y^{≥1}` half without `ResidueFree` (the residue-free hypothesis of
  `lin_sol_derivP` is used only for `g₀`). On G5's curves with `den ≠ 0`, a solution of the run's
  linear system gives `(antiderOf)′ = g − g₀`; the certificate checks are derived as in
  `completeOn_M10`.
* `gFull`, `remB`, `remIn`: `g` on `powB` (all `n` coordinates), the remainder `g − a·u′/u` (GI5's
  `bsub`, `ldElt` on `gcLog`), and the remainder as an input on the same curve.
* `gVal_remIn`: in every realization, the remainder's integrand is `g − a·u′/u`.
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **G4a. The `y^{≥1}` part's integral from a solution** (M1-S24s without `ResidueFree`). -/
theorem upper_sol_deriv {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (R : AlgReal J Ck L) (cs : List ℚ) (hcs : (gcertOf J).lin = .sol cs) (ρ : Ck) :
    (R.eval ρ (antiderOf (gcertOf J) cs))′ = R.gVal - g0Val R := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ‹_›
  set G := R.toG hS
  obtain ⟨-, hh, hlin⟩ := gcertOf_checks J hS hd
  have hhd : R.vx (gcertOf J).hw.h.d ≠ 0 := by
    obtain ⟨T, hT, -⟩ := infData_facts hS
    have : (gcertOf J).hw.h.d = J.den := by
      simp [gcertOf_hw, hermOf, hermDen, hT, gOf]
    rw [this]; exact vx_ne_zero hS R hd
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin J).C) hh
  have hHL : G.eVal (gcertOf J).B (gcertOf J).g =
      (G.eVal (gcertOf J).B (gcertOf J).hw.h)′ + G.eVal (gcertOf J).B (gcertOf J).hw.r := by
    have := congrArg G.toFF hHval
    rwa [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val] at this
  have hsrc : G.eVal (gcertOf J).B (gcertOf J).g = R.gVal - g0Val R := by
    rw [show (gcertOf J).B = powB J.C.n from rfl, show (gcertOf J).g = gOf J from rfl,
      eVal_gOf (low_length_of_superM1 hS) G, AlgReal.gVal, g0Val]
    rfl
  have hδ : tp (piPow (((gcertOf J).s.fins).map (·.π)) (gcertOf J).lc.dexp) ≠ 0 := by
    rw [show (gcertOf J).s.fins = [] from rfl]
    simp [piPow, CPolynomial.toPoly_one]
  have hsol := G.lin_sol_deriv_of (gcertOf J) hδ hh cs hcs hlin
  rw [eval_antiderOf hS R ρ cs hhd, map_add]
  erw [hsol]
  rw [← hHL, hsrc]

/-! ### The remainder -/

/-- **G4a.** `g` on `powB`: all `n` coordinates `numₖ` over `den`. -/
def gFull (J : AlgInput) : BElt := ⟨(List.range J.C.n).map fun k => J.num.getD k 0, J.den⟩

/-- **G4a. The remainder** `g − a·u′/u` on `powB` (GI5's `bsub`, `ldElt` on `gcLog`). -/
def remB (J : AlgInput) (s : WSupp) (pc : PCert) (a : ℚ) : BElt :=
  bsub J.C.n (gFull J) (ldElt J.C.n (gcLog J.C s) pc) a

/-- **G4a. A basis element as an input** on the same curve. -/
def remIn (J : AlgInput) (e : BElt) : AlgInput :=
  { J with num := (List.range J.C.n).map fun k => lget e.c k, den := e.d }

/-- A realization of `J` is one of `remIn J e` (same curve). -/
def _root_.Risch.AlgC.AlgReal.toRem {J : AlgInput} (R : AlgReal J Ck L) (e : BElt) :
    AlgReal (remIn J e) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩

/-- `remIn`'s integrand is the element's value. -/
lemma gVal_remIn {J : AlgInput} (hS : superM1 J.C = true) (R : AlgReal J Ck L) (e : BElt) :
    (R.toRem e).gVal = (R.toG hS).eVal (powB J.C.n) e := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  rw [GReal.eVal, AlgReal.gVal]
  simp only [remIn, List.length_map, List.length_range]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [getD_map_range (fun k => lget e.c k) 0 (show k < J.C.n from Finset.mem_range.1 hk)]
  erw [G.bL_powB k (Finset.mem_range.1 hk)]
  rfl

/-- `gFull`'s value is the integrand (the numerator has at most `n` coordinates). -/
lemma eVal_gFull {J : AlgInput} (hS : superM1 J.C = true) (hlen : J.num.length ≤ J.C.n)
    (R : AlgReal J Ck L) : (R.toG hS).eVal (powB J.C.n) (gFull J) = R.gVal := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  rw [GReal.eVal, AlgReal.gVal]
  congr 1
  have h1 : ∀ k ∈ Finset.range (gin J).C.n, G.vx (lget (gFull J).c k) * G.bL (powB J.C.n) k =
      R.vx (J.num.getD k 0) * R.y ^ k := fun k hk => by
    have hk' : k < J.C.n := Finset.mem_range.1 hk
    rw [gFull, lget, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
      List.getElem_range]
    erw [G.bL_powB k hk']
    rfl
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ k ∈ Finset.range J.C.n, k ∉ Finset.range J.num.length →
      R.vx (J.num.getD k 0) * R.y ^ k = 0 := fun k _ hk => by
    rw [List.getD_eq_default _ _ (by simpa using hk)]
    simp [AlgReal.vx]
  exact (Finset.sum_subset (Finset.range_subset_range.2 hlen) h2).symm

/-- `ldElt`'s denominator is nonzero (GI5's `ldElt_d_ne`, with the fibres' facts in place of
`checkInv`'s `checkSupp`). -/
lemma ldElt_d_ne_of {C : Curve} [Fact (Irreducible C.toPolyK)] {c : GCert}
    (hmax : BasisFacts C c.B c.mc) (hd : checkDeriv C c.B c.dw = true)
    (hfib : ∀ fw ∈ c.s.fins, checkFibre C c.B fw = true) (pc : PCert) : (ldElt C.n c pc).d ≠ 0 := by
  have hδ := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp
  have hδ' := toPoly_piPow_ne_zero hmax c.s.fins hfib pc.aexp'
  have hE := checkDeriv_E hd
  have hE' : tp c.dw.E ≠ 0 := fun h0 =>
    hE (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  intro h0
  have h1 := congrArg CPolynomial.toPoly h0
  simp only [ldElt, CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hδ hδ) hE') hδ' h1

/-- **G4a. The remainder's integrand:** with `checkPrinP` passing, the remainder input's
integrand is `g − a·u′/u`, and `u ≠ 0`. -/
theorem gVal_rem {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) (R : AlgReal J Ck L) (s : WSupp) (hs : checkSuppP J.C s = true)
    (mD mE : Mults) (pc : PCert) (hpc : checkPrinP J.C s mD mE pc = true) (a : ℚ) :
    (R.toG hS).eVal (powB J.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩ ≠ 0 ∧
      (R.toRem (remB J s pc a)).gVal = R.gVal - algebraMap ℚ L a *
        Differential.logDeriv ((R.toG hS).eVal (powB J.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) := by
  haveI hirr : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  haveI : Fact (Irreducible (gin J).C.toPolyK) := hirr
  obtain ⟨hu0, hld⟩ := logTerm_eval hS R s hs mD mE pc hpc
  refine ⟨hu0, ?_⟩
  have hed : (ldElt J.C.n (gcLog J.C s) pc).d ≠ 0 :=
    ldElt_d_ne_of (C := J.C) (c := gcLog J.C s) (checkC01_basis (checkC01_mcPow J.C hS))
      (checkDeriv_derivOf J.C hS) (checkSuppP_facts hs).fibs pc
  rw [gVal_remIn hS R, remB]
  have hb := GReal.eVal_bsub (R.toG hS) (powB J.C.n) (gFull J) (ldElt J.C.n (gcLog J.C s) pc) a hd hed
  rw [show (gin J).C.n = J.C.n from rfl] at hb
  rw [hb, eVal_gFull hS hlen R, hld]

end Risch.AlgC.M1
