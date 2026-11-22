import Risch.GCInt5b.Trace

/-!
# GI5b-S2b (ADR 0043): the remainder's value

`remGB` subtracts each root term's trace from GI5a's remainder with `bsub` (coefficient `1`), so its
value is `g − Σ a·u′/u − Σ rootPart` (GI5a's `GReal.eVal_remG`, then GI5b-S2 per root term).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

local notation "tp" => CPolynomial.toPoly

/-- The denominator of `ldTrace` (that of `ldZ`) is nonzero once the root term and the derivative
matrix check. -/
lemma ldTrace_d_ne {C : Curve} [Fact (Irreducible C.toPolyK)] {c : GCert} (hmax : BasisFacts C c.B c.mc)
    (hd : checkDeriv C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot C c rt = true) :
    (ldTrace C.n c rt).d ≠ 0 := by
  unfold checkRoot at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hp
  obtain ⟨-, -, hfib, -⟩ := checkSupp_spec C hs
  have hδ := toPoly_piPow_ne_zero hmax c.s.fins hfib rt.aexp
  have hδ' := toPoly_piPow_ne_zero hmax c.s.fins hfib rt.aexp'
  have hE := checkDeriv_E hd
  have hE' : tp c.dw.E ≠ 0 := fun h0 =>
    hE (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  intro h0
  have h1 := congrArg CPolynomial.toPoly h0
  simp only [ldTrace, ldZ, CPolynomial.toPoly_mul, CPolynomial.toPoly_zero] at h1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hδ hδ) hE') hδ' h1

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma GReal.eVal_foldl_bsub_root (R : GReal inp Ck L) (c : GCert) (rts : List RootTerm)
    (hrts : ∀ rt ∈ rts, (ldTrace inp.C.n c rt).d ≠ 0) (g : BElt) (hg : g.d ≠ 0) :
    R.eVal c.B (rts.foldl (fun g rt => bsub inp.C.n g (ldTrace inp.C.n c rt) 1) g) =
      R.eVal c.B g - (rts.map fun rt => R.eVal c.B (ldTrace inp.C.n c rt)).sum := by
  induction rts generalizing g with
  | nil => simp
  | cons rt rts ih =>
    have ht := hrts rt List.mem_cons_self
    have hg' : (bsub inp.C.n g (ldTrace inp.C.n c rt) 1).d ≠ 0 := by
      show g.d * (ldTrace inp.C.n c rt).d ≠ 0
      exact pq_mul_ne hg ht
    rw [List.foldl_cons, ih (fun t' ht' => hrts t' (List.mem_cons_of_mem _ ht')) _ hg',
      R.eVal_bsub c.B _ _ _ hg ht, List.map_cons, List.sum_cons, map_one, one_mul]
    ring

/-- **GI5b-S2b. The remainder's value** (cf. `GReal.eVal_remG`). -/
theorem GReal.eVal_remGB (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (ts : List LogTerm) (rts : List RootTerm)
    (hinv : (ts.all fun t => checkInv inp.C c t.pc) = true)
    (hroot : (rts.all fun rt => checkRoot inp.C c rt) = true) :
    (∀ t ∈ ts, R.uVal c.B c.s t.pc ≠ 0) ∧
      (∀ rt ∈ rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B c.s rt α ≠ 0) ∧
      R.eVal c.B (remGB inp.C.n c ts rts) =
        R.gVal - R.logPart c (ts.map LogTerm.out) - (rts.map (R.rootPart c)).sum := by
  have hd := checkDeriv_of_checkHerm hh
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  obtain ⟨hu, hrem⟩ := R.eVal_remG c hc hs hh ts hinv
  rw [List.all_eq_true] at hroot hinv
  refine ⟨hu, fun rt hrt α hα => (R.ldZ_eval c hc hd (hroot rt hrt) hα).1, ?_⟩
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hd0 : (remG inp.C.n c ts).d ≠ 0 :=
    (R.eVal_foldl_bsub c ts (fun t ht => ldElt_d_ne hmax hd (hinv t ht)) c.g (checkSrcG_gd hs)).1
  rw [remGB, R.eVal_foldl_bsub_root c rts (fun rt hrt => ldTrace_d_ne hmax hd (hroot rt hrt)) _ hd0,
    hrem]
  congr 1
  congr 1
  refine List.map_congr_left fun rt hrt => ?_
  exact R.ldTrace_eval c hc hd (hroot rt hrt)

end Risch.GCInt
