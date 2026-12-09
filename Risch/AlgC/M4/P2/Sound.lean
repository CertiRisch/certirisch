import Risch.AlgC.M4.P2.Check
import Risch.AlgC.M4.Top
import Risch.G5.K.Sound
import Risch.G5.K.XMults

/-!
# ADR 0062 P2: `checkPK_sound` (§2.22, the top-level statement signed off by the lead, 2026-12-09)

A passing class P certificate gives `PessTorsionK`: the check's tests give T1's hypotheses (I1–I11), T1 (`pkPrime`)
says no positive multiple of `E − d·v_A` is principal, and `m·D ~ E − d·v_A` (milestone 3's principal certificate)
moves that to `D`, as in milestone 3's `checkK5_sound_ofK`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P2

open Polynomial Risch.GC.K Risch.G5.K CompPoly IsDedekindDomain
open Risch.GC (Curve OrderBasis MaxCert lget Mults pXK pCK)
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **P2-S1 (top-level; signed off with the design, 2026-12-09).** A passing class P certificate shows that `D` is
not torsion. -/
theorem checkPK_sound (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    [Fact (Irreducible inp.C.toPolyK)] (c : PKCertK K W) (h : checkPK S D inp c = true) :
    PessTorsionK inp.C inp.s inp.D := by
  unfold checkPK at h
  rcases hRc : D.atPrime c.p 1 with _ | R
  · rw [hRc] at h; exact absurd h (by simp)
  rw [hRc] at h
  obtain ⟨hpr, -, σ, hR⟩ := atPrime_realizesK D hRc
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hold, hm1⟩, hshape⟩, hint⟩, hsqb⟩, hp2⟩, haff⟩, hai⟩, hbi⟩, hci⟩, hinfK⟩, hui⟩, hvi⟩, hwi⟩, hbase⟩, hpx⟩, hpy⟩, hev⟩, hunit⟩, hsepb⟩, hmults⟩, hEfin⟩, hEinf⟩, hd1⟩, hcx⟩, hcy⟩, hH8⟩, hprin⟩, hleft⟩ := h
  set C := inp.C with hCdef
  set s' := extSK (repS inp.s c.rep) c.ext with hs'def
  set w := wAt s' c.A.1 c.A.2 with hwdef
  set xA := (ratPtK w).1 with hxAdef
  set yA := (ratPtK w).2 with hyAdef
  set d := degEK s' c.E with hddef
  -- the support
  rw [checkPrin_eq, Bool.and_eq_true] at hprin
  obtain ⟨hsupp, hrest⟩ := hprin
  have hs' : SuppFacts S C inp.B inp.mc inp.Bi inp.mci s' := checkSupp_facts C hsupp
  -- the base point
  simp only [basePK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbase
  obtain ⟨⟨⟨hk, hi'⟩, hμ1⟩, -⟩ := hbase
  have hi : c.A.2 < s'.fins[c.A.1].places.length := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hi'
  have hw := check_wAt hs' hk hi
  obtain ⟨vA, hvA⟩ := exists_place_wAt hs' hk hi
  obtain ⟨hIsA, hfin⟩ := base_facts hs'.fin hw hμ1 hvA
  -- `E`
  obtain ⟨E', hE'⟩ := wdiv_exists_of C inp.B inp.mc inp.Bi inp.mci s' c.E hs' hmults
  have hE0 : 0 ≤ E' := by
    rw [Finsupp.le_def]
    intro P
    rw [hE']
    refine wdivFun_nonneg C (fun l hl x hx => ?_) (fun x hx => ?_) P
    · have := List.all_eq_true.1 (List.all_eq_true.1 hEfin l hl) x hx
      simpa using this
    · have := List.all_eq_true.1 hEinf x hx
      simp at this; omega
  have hEaff : ∀ u, E' (.inr u) = 0 := by
    intro u
    rw [hE']
    simp only [wdivFun]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨⟨pw, m⟩, hmem, rfl⟩ := List.mem_map.1 hx
    have hm0 : m = 0 := by simpa using List.all_eq_true.1 hEinf m (List.of_mem_zip hmem).2
    simp [hm0]
  -- `d`
  have hd0 : (1 : ℤ) ≤ d := by simpa using hd1
  set dN := d.toNat with hdN
  have hdd : (dN : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hd : 1 ≤ dN := by omega
  -- check (i), H8
  have hxI : R.isInt xA = true := hpx
  have hyI : R.isInt yA = true := hpy
  have hNX := toPoly_normXK hs' hmults E' hE'
  have hNY := toPoly_normYK hs' hmults E' hE'
  have hix : CheckI R (M4.normCoord C E' (M4.xOC C)) xA dN := by
    rw [← hNX]; exact (checkIK_iff R hR _ hxI dN).1 hcx
  have hiy : CheckI R (M4.normCoord C E' (yOC C)) yA dN := by
    rw [← hNY]; exact (checkIK_iff R hR _ hyI dN).1 hcy
  have hDA := ne_dA_of_norms hIsA hfin E' dN _ _ hNX hNY hH8
  -- the point, the chart, the fibre, H9
  have hA : evalAt C.toPoly xA yA = 0 := by
    rw [beq_iff_eq, evalK_eq, bivL_csC] at hev; exact hev
  have hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA) = true := by
    rw [evalK_eq, bivL_csD, bivL_csC] at hunit; exact hunit
  have hfy : evalAt (derivative C.toPoly) xA yA ≠ 0 := by
    intro h0
    rw [h0, pUnitK, Bool.and_eq_true, bne_iff_ne] at hchart
    exact hchart.2 (isInt_zero_res_zeroσ R hR).2
  have hL : leftInvPK R c.L (taylorP C xA yA dN) dN = true := by
    rw [← taylorPK_eq C xA yA hA hfy]; exact hleft
  have hsep : (fibre C xA).Separable := by rw [← toPoly_fibK]; exact separable_of_bezK hsepb
  have hsq : (topF C.n C.toPoly).Separable := by rw [← toPoly_topK]; exact separable_of_bezK hsqb
  have hgood := smoothProjP_of R hR C hint haff hai hbi hci hinfK hui hvi hwi
  have hC := (shapeK_iff C).1 hshape
  have hp2' : R.p ≠ 2 := by simpa using hp2
  -- T1
  have hT1 := fun N hN => pkPrime C hC hsq R σ hR hp2' (bivIntK_of R hR C hint) hgood xA yA hA hpx hpy hsep
    hchart vA hIsA E' hE0 hEaff dN hd hix hiy hDA c.L hL N hN
  -- `m·D ~ E − d·v_A`
  obtain ⟨D'', E'', hD'', hE'', hrel⟩ := prin_sound_of C inp.B inp.mc inp.Bi inp.mci _ _ _ _ hs' hrest
  have hvA' : PlaceIs C s'.fins[c.A.1].places[c.A.2] vA.asIdeal := by rw [← wAt_eq hk hi]; exact hvA
  have hEE : E'' = E' - dN • Finsupp.single (.inl vA : Place C) 1 := by
    ext P
    rw [hE'', wdivFun_xMults_ofK C hs' hmults c.A hk hi d vA hvA' P, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.coe_smul, Pi.smul_apply, show E' P = _ from congrFun hE' P, nsmul_eq_mul, hdd]
  have hold' := hold
  have hrs := checkSupp_of_extS_of C inp.B inp.mc inp.Bi inp.mci _ c.ext hs'
  have hs := checkSupp_of_repOld_of C inp.B inp.mc inp.Bi inp.mci inp.s c.rep c.ext hold' hs'
  have hlen : inp.D.fin.length = (repS inp.s c.rep).fins.length := by
    have hm' := hrest
    simp only [checkPrinRest, Bool.and_eq_true] at hm'
    exact len_of_checkMults_extK (repS inp.s c.rep) c.ext inp.D c.m hm'.1.1.1.1.1.1.1.1
  rintro ⟨k, hk1, Ek, bb, hEk, hb⟩
  refine hT1 k hk1 ⟨bb ^ c.m * (aElem C inp.B s' c.pc ^ k)⁻¹, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ hb.1) (inv_ne_zero (pow_ne_zero _ hrel.1))
  · intro P
    rw [← hEE, Place.val_mul'K, placeVal_powK, Place.val_inv'K _ _ (pow_ne_zero _ hrel.1), placeVal_powK,
      hb.2 P, hrel.2 P]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, hEk, zero_sub]
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    have hDP : D'' P = (c.m : ℤ) * wdivFun C inp.s inp.D P := by
      rw [hD'', scaleM_eqK, wdivFun_scaleM, hs'def, extSK_eqK, extDK_eqK, wdivFun_extD C (repS inp.s c.rep) c.ext inp.D hlen,
        wdivFun_repS_of inp.B inp.mc inp.Bi inp.mci inp.s c.rep inp.D hs hrs]
    exact congrArg WithZero.exp (by rw [hDP]; simp only [nsmul_eq_mul]; ring)

end Risch.AlgC.M4.P2
