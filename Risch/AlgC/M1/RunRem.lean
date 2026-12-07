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
lemma gVal_remIn_E {J : AlgInput} (hS : checkEis J.C (eisOf J.C) = true) (R : AlgReal J Ck L) (e : BElt) :
    (R.toRem e).gVal = (R.toGE hS).eVal (powB J.C.n) e := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (hS)⟩
  set G := R.toGE hS
  rw [GReal.eVal, AlgReal.gVal]
  simp only [remIn, List.length_map, List.length_range]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [getD_map_range (fun k => lget e.c k) 0 (show k < J.C.n from Finset.mem_range.1 hk)]
  erw [G.bL_powB k (Finset.mem_range.1 hk)]
  rfl

lemma gVal_remIn {J : AlgInput} (hS : superM1 J.C = true) (R : AlgReal J Ck L) (e : BElt) :
    (R.toRem e).gVal = (R.toG hS).eVal (powB J.C.n) e :=
  gVal_remIn_E (checkEis_eisOf _ hS) R e

/-- `gFull`'s value is the integrand (the numerator has at most `n` coordinates). -/
lemma eVal_gFull_E {J : AlgInput} (hS : checkEis J.C (eisOf J.C) = true) (hlen : J.num.length ≤ J.C.n)
    (R : AlgReal J Ck L) : (R.toGE hS).eVal (powB J.C.n) (gFull J) = R.gVal := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (hS)⟩
  set G := R.toGE hS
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

lemma eVal_gFull {J : AlgInput} (hS : superM1 J.C = true) (hlen : J.num.length ≤ J.C.n)
    (R : AlgReal J Ck L) : (R.toG hS).eVal (powB J.C.n) (gFull J) = R.gVal :=
  eVal_gFull_E (checkEis_eisOf _ hS) hlen R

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

/-! ### The remainder with the rational part's logs subtracted (the lead's decision, M1g-b) -/

/-- `v′/v` on `powB` (`y⁰` coordinate only). -/
def rlogB (n : ℕ) (v : PQ) : BElt :=
  ⟨(List.range n).map fun k => if k = 0 then CPolynomial.derivative v else 0, v⟩

/-- **The full remainder** `g − a·u′/u − Σ cᵢ·vᵢ′/vᵢ`, the rational part's logs `(cᵢ, vᵢ)` subtracted
too, so that it has no residues (M1g-b). -/
def remB2 (J : AlgInput) (s : WSupp) (pc : PCert) (a : ℚ) (logs : List (ℚ × PQ)) : BElt :=
  logs.foldl (fun g cv => bsub J.C.n g (rlogB J.C.n cv.2) cv.1) (remB J s pc a)

/-- `(v(x))′ = v′(x)` in a realization. -/
lemma vx_derivative_E {J : AlgInput} (hS : checkEis J.C (eisOf J.C) = true) (R : AlgReal J Ck L) (v : PQ) :
    (R.vx v)′ = R.vx (CPolynomial.derivative v) := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (hS)⟩
  set G := R.toGE hS
  have hΦ : ∀ q : PQ, G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp q)) = R.vx q := fun q => by
    rw [G.Φ₀_algebraMap]; rfl
  rw [← hΦ, ← hΦ, ← G.Φ₀_deriv]
  congr 1
  refine (Risch.ratDeriv_algebraMap _).trans ?_
  rw [CPolynomial.derivative_toPoly]

lemma vx_derivative {J : AlgInput} (hS : superM1 J.C = true) (R : AlgReal J Ck L) (v : PQ) :
    (R.vx v)′ = R.vx (CPolynomial.derivative v) :=
  vx_derivative_E (checkEis_eisOf _ hS) R v

/-- `rlogB` evaluates to `v′/v`. -/
lemma eVal_rlogB {J : AlgInput} (hS : superM1 J.C = true) (R : AlgReal J Ck L) (v : PQ) :
    (R.toG hS).eVal (powB J.C.n) (rlogB J.C.n v) = (R.vx v)′ / R.vx v := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  have hn : 0 < J.C.n := by have := two_le_n_of_superF (infData_facts hS).choose_spec.1; omega
  rw [GReal.eVal, vx_derivative hS R]
  congr 1
  rw [Finset.sum_eq_single 0]
  · rw [rlogB, lget_map_range _ (show 0 < J.C.n from hn), if_pos rfl]
    erw [G.bL_powB 0 hn]
    rw [pow_zero, mul_one]; rfl
  · intro k hk hk0
    simp only [rlogB]
    rw [lget_map_range (fun k => if k = 0 then CPolynomial.derivative v else 0)
      (show k < J.C.n from Finset.mem_range.1 hk), if_neg hk0]
    simp [GReal.vx, CPolynomial.toPoly_zero]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

/-- The fold of rational log terms: its denominator stays nonzero, and its value is the start's
minus `Σ c·v′/v`. -/
lemma eVal_foldl_rlogB {J : AlgInput} (hS : superM1 J.C = true) (R : AlgReal J Ck L)
    (logs : List (ℚ × PQ)) (hl : ∀ cv ∈ logs, cv.2 ≠ 0) (g : BElt) (hg : g.d ≠ 0) :
    (logs.foldl (fun g cv => bsub J.C.n g (rlogB J.C.n cv.2) cv.1) g).d ≠ 0 ∧
    (R.toG hS).eVal (powB J.C.n) (logs.foldl (fun g cv => bsub J.C.n g (rlogB J.C.n cv.2) cv.1) g) =
      (R.toG hS).eVal (powB J.C.n) g -
        (logs.map fun cv => algebraMap ℚ L cv.1 * ((R.vx cv.2)′ / R.vx cv.2)).sum := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  induction logs generalizing g with
  | nil => simp [hg]
  | cons cv logs ih =>
    have hv := hl cv List.mem_cons_self
    have hg' : (bsub J.C.n g (rlogB J.C.n cv.2) cv.1).d ≠ 0 := by
      show g.d * cv.2 ≠ 0
      exact pq_mul_ne hg hv
    obtain ⟨h1, h2⟩ := ih (fun cv' h => hl cv' (List.mem_cons_of_mem _ h)) _ hg'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2]
    have hb := GReal.eVal_bsub (R.toG hS) (powB J.C.n) g (rlogB J.C.n cv.2) cv.1 hg hv
    rw [show (gin J).C.n = J.C.n from rfl] at hb
    rw [hb, eVal_rlogB hS R, List.map_cons, List.sum_cons]
    ring

/-- **The full remainder's integrand** `g − a·u′/u − Σ c·v′/v` (with `checkPrinP` passing). -/
theorem gVal_rem2 {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) (R : AlgReal J Ck L) (s : WSupp) (hs : checkSuppP J.C s = true)
    (mD mE : Mults) (pc : PCert) (hpc : checkPrinP J.C s mD mE pc = true) (a : ℚ)
    (logs : List (ℚ × PQ)) (hl : ∀ cv ∈ logs, cv.2 ≠ 0) :
    (R.toG hS).eVal (powB J.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩ ≠ 0 ∧
      (remB2 J s pc a logs).d ≠ 0 ∧
      (R.toRem (remB2 J s pc a logs)).gVal = R.gVal - algebraMap ℚ L a *
        Differential.logDeriv ((R.toG hS).eVal (powB J.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) -
        (logs.map fun cv => algebraMap ℚ L cv.1 * ((R.vx cv.2)′ / R.vx cv.2)).sum := by
  haveI hirr : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨hu0, hrem⟩ := gVal_rem hS hd hlen R s hs mD mE pc hpc a
  have hed : (remB J s pc a).d ≠ 0 := by
    have h1 := ldElt_d_ne_of (C := J.C) (c := gcLog J.C s) (checkC01_basis (checkC01_mcPow J.C hS))
      (checkDeriv_derivOf J.C hS) (checkSuppP_facts hs).fibs pc
    intro h0
    have h2 := congrArg CPolynomial.toPoly h0
    simp only [remB, bsub, gFull, CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hd (CPolynomial.toPoly_injective (by rw [h3, CPolynomial.toPoly_zero]))
    · exact h1 (CPolynomial.toPoly_injective (by rw [h3, CPolynomial.toPoly_zero]))
  obtain ⟨hd2, hv2⟩ := eVal_foldl_rlogB hS R logs hl (remB J s pc a) hed
  refine ⟨hu0, hd2, ?_⟩
  rw [gVal_remIn hS R, remB2, hv2, ← gVal_remIn hS R, hrem]

end Risch.AlgC.M1
