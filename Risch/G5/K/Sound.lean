import Risch.G5.K.Kprime5
import Risch.G5.K.RiemReduced
import Risch.G5.K.Run
import Risch.G5.K.RouteBDefs
import Risch.G5.Base.Kprime5
import Risch.G5.Rep
import Risch.G5.RouteBDefs

/-!
# K0-3 step 5: ADR 0038 G5-S3, S5, S6 over `K`: soundness (K0-G3, G5, G6)

Appendix D's K0-G3 `checkK5_soundK`, K0-G5 `checkK5_checkTor5K`, K0-G6 `rischG5_soundK`, the signed
texts, proved by `main`'s route: S3 from `prin_sound_of` and S1 (`kprime5_ofK`), S5 from S3 and S4
(`checkTor5_soundK`), S6 from S7 (`rischG5_srcK`), S3 and S4. No map: the embedding is in S1's proof.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Risch.GCInt CompPoly IsDedekindDomain Polynomial
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

section Vals

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

lemma placeVal_powK (P : Risch.GC.K.Place C) (a : FF C) (k : ℕ) :
    Risch.GC.K.Place.val C P (a ^ k) = Risch.GC.K.Place.val C P a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Risch.G5.K.Place.val_one'K]
  | succ k ih => rw [pow_succ, Risch.G5.K.Place.val_mul'K, ih, pow_succ]

end Vals

/-- **G5-S3 (soundness of the non-torsion certificate)**, route (b). -/
theorem checkK5_sound_ofK {S : IrrCertSystem K W} (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    [Fact (Irreducible inp.C.toPolyK)] (c : KCert5K K W)
    (hs' : Risch.GC.K.SuppFacts S inp.C inp.B inp.mc inp.Bi inp.mci
      (extSK (Risch.GC.K.repS inp.s c.rep) c.ext))
    (h : checkK5RestK S D inp c = true) : PessTorsionK inp.C inp.s inp.D := by
  classical
  have hdr := checkK5RestK_discRankK D inp c h
  unfold checkK5RestK at h
  rcases hfC : Risch.GC.K.superF inp.C with _ | f
  · rw [hfC] at h; exact absurd h (by simp)
  rcases hRc : D.atPrime c.p inp.C.n with _ | R
  · rw [hfC, hRc] at h; exact absurd h (by simp)
  rw [hfC, hRc] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hold, hm⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hprin⟩, -⟩ := h
  simp only [extSK_eqK, extDK_eqK, scaleM_eqK] at hprin
  set s' := extSK (Risch.GC.K.repS inp.s c.rep) c.ext
  set X := G5.xMults c.E c.A (degEK s' c.E)
  have hsupp' := hs'
  have hs := Risch.GC.K.checkSupp_of_repOld_of inp.C inp.B inp.mc inp.Bi inp.mci inp.s c.rep c.ext
    hold hsupp'
  have hrs := Risch.GC.K.checkSupp_of_extS_of inp.C inp.B inp.mc inp.Bi inp.mci _ c.ext hsupp'
  have hlen : inp.D.fin.length = (Risch.GC.K.repS inp.s c.rep).fins.length := by
    have hm' := hprin
    simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true] at hm'
    exact len_of_checkMults_extK (Risch.GC.K.repS inp.s c.rep) c.ext inp.D c.m hm'.1.1.1.1.1.1.1.1
  obtain ⟨D', E', hD', hE', hrel⟩ :=
    Risch.GC.K.prin_sound_of inp.C inp.B inp.mc inp.Bi inp.mci _ _ _ _ hsupp' hprin
  rintro ⟨k, hk, Ek, bb, hEk, hb⟩
  refine kprime5_ofK D inp c hsupp' hdr k hk
    ⟨k • E', bb ^ c.m * (Risch.GC.K.aElem inp.C inp.B s' c.pc ^ k)⁻¹, ?_, ?_, ?_⟩
  · funext P; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, hE']; rfl
  · exact mul_ne_zero (pow_ne_zero _ hb.1) (inv_ne_zero (pow_ne_zero _ hrel.1))
  · intro P
    rw [Risch.G5.K.Place.val_mul'K, placeVal_powK, Risch.G5.K.Place.val_inv'K _ _ (pow_ne_zero _ hrel.1), placeVal_powK,
      hb.2 P, hrel.2 P]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul,
      hEk, zero_sub]
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    congr 1
    have hDP : D' P = (c.m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P := by
      rw [hD', Risch.GC.K.wdivFun_scaleM,
        show s' = Risch.GC.K.extS (Risch.GC.K.repS inp.s c.rep) c.ext from rfl, Risch.GC.K.wdivFun_extD inp.C (Risch.GC.K.repS inp.s c.rep)
        c.ext inp.D hlen,
        Risch.GC.K.wdivFun_repS_of inp.B inp.mc inp.Bi inp.mci inp.s c.rep inp.D hs hrs]
    rw [hDP, hE']
    simp only [nsmul_eq_mul]
    ring

section Statements

variable (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)
variable (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)]

/-- **K0-G3 (G5-S3).** -/
theorem checkK5_soundK (c : KCert5K K W) (h : checkK5K S D inp c = true) :
    PessTorsionK inp.C inp.s inp.D := by
  have h' := h
  rw [checkK5K_eq_restK, Bool.and_eq_true] at h'
  exact checkK5_sound_ofK D inp c (Risch.GC.K.checkSupp_facts _ h'.1) h'.2

/-- **K0-G5 (G5-S5).** -/
theorem checkK5_checkTor5K (c : KCert5K K W) (t : TCert5K K W) :
    ¬ (checkK5K S D inp c = true ∧ checkTor5K S inp t = true) := by
  rintro ⟨hc, ht⟩
  have hm : 1 ≤ t.m := by
    unfold checkTor5K at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.2
  exact checkK5_soundK S D inp c hc ⟨t.m, hm, checkTor5_soundK S inp t ht⟩

/-- **K0-G6 (G5-S6).** -/
theorem rischG5_soundK (prod : Prod5K K W) (b : G5.Bounds5) :
    (rischG5K S D prod inp b).Holds inp := by
  obtain ⟨hnt, ht, -, -⟩ := rischG5_srcK S D inp prod b
  cases hr : rischG5K S D prod inp b with
  | nonTorsion c =>
    obtain ⟨-, p, -, -, -, hc, -⟩ := hnt c hr
    exact checkK5_soundK S D inp c hc
  | torsion t =>
    obtain ⟨-, p, -, -, htc, -⟩ := ht t hr
    exact checkTor5_soundK S inp t htc
  | refused r => trivial

end Statements

end Risch.G5.K
