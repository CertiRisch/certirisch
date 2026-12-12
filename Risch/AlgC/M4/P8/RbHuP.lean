import Risch.AlgC.M4.P8.RbNotPrinP
import Risch.AlgC.M4.P8.LogBlocksP
import Risch.AlgC.M4.P8.ResDivPKSpec
import Risch.AlgC.M3.PathRBFinal3

/-!
# ADR 0062 P8-S4 (part): a certificate's log argument (M3's `rb_block_ne3`, `rb_hu_core3` on P)

For a `prinOfP` certificate `pc` on `supportPK` at any precision:

* `rb_block_neP`: its log argument `aeltOfK pc.u δ` has a nonzero denominator and a nonzero value at every root `ρ`
  of `Kᵢ`'s modulus (`prinOfP_sound`: the certificate's function is nonzero; `eval_aeltOfK`);
* `rb_hu_coreP`: when it certifies `N·Δₖ/gₖ`, its order at every place is `(m·N/gₖ)·coord_k(avg res g)`: at a place
  over a `Kᵢ`-place `Q` (`dplace_overK`) it is `e·(N·Δₖ/gₖ)(Q)` (the certificate, `supportPK_prec`), which P8-S1
  (`resDivPK_spec`) reads as the residue's coordinate; at a place over none, both sides are `0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField
open scoped Differential

lemma resFieldP_eq (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree) :
    resFieldP inp i = nfParams ((resFactorsP inp).getD i 0) h2 := by
  unfold resFieldP; rw [dite_eq_left_of_eq_true (eq_true h2)]

lemma resFieldP_d (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree) :
    (resFieldP inp i).d = ((resFactorsP inp).getD i 0).natDegree := by
  rw [resFieldP_eq inp i h2]; rfl

lemma resFieldP_poly (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree)
    (hm : (CPolynomial.toPoly ((resFactorsP inp).getD i 0)).Monic) :
    (resFieldP inp i).poly = CPolynomial.toPoly ((resFactorsP inp).getD i 0) := by
  rw [resFieldP_eq inp i h2]
  refine nfParams_poly _ h2 ?_
  rw [CPolynomial.leadingCoeff_toPoly]; exact hm

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

/-- **The block conditions** for a certificate's log argument. -/
theorem rb_block_neP (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) [Fact (Irreducible (resFieldP inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)]
    (m₀ : Mults) (prec : ℕ) (pc : PCert (NF (resFieldP inp i)))
    (hpc : prinOfP (inp.C.baseChange (NF (resFieldP inp i)))
      (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec) m₀ = some pc)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (resFieldP inp i).poly = 0) :
    R.kx ρ (aeltOfK pc.u (piPow ((supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
        prec).fins.map (·.π)) pc.aexp)).den ≠ 0 ∧
    R.eval ρ (aeltOfK pc.u (piPow ((supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
        prec).fins.map (·.π)) pc.aexp)) ≠ 0 := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  have hCK : ClassPShape (inp.C.baseChange (NF (resFieldP inp i))) := classPShape_bc _ hC.1
  have hn2 : 2 ≤ (inp.C.baseChange (NF (resFieldP inp i))).n := by have := hCK.1; omega
  have hsF := suppFacts_supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC prec
  obtain ⟨hchk, -, -, -, -, ha0, -⟩ := prinOfP_sound _ _ _ _ _ _ hsF (basisFacts_powP _ hCK.2.1 hn2) m₀ pc hpc
  have hlenu : pc.u.length = inp.C.n := by
    simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true, beq_iff_eq] at hchk
    exact hchk.1.1.1.1.1.1.2
  unfold Risch.GC.K.aElem at ha0
  refine ⟨?_, ?_⟩
  · show R.kx ρ (nfRow _) ≠ 0
    rw [kx_nfRow _ ρ hρ]
    refine eval₂_x_ne_zero _ R _ fun h0 => ha0 ?_
    rw [h0, map_zero, div_zero]
  · rw [eval_aeltOfK _ ρ hρ R pc.u _ hlenu]
    exact (map_ne_zero_iff _ (embRK (NF (resFieldP inp i)) R (embAt (resFieldP inp i) ρ hρ)).injective).2 ha0

/-- **The order of a certificate's log argument** (M3's `rb_hu_core3` on P). -/
theorem rb_hu_coreP (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0) (i : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)]
    (k : ℕ) (hk : k < ((resFactorsP inp).getD i 0).natDegree) (N prec : ℕ) (pc : PCert (NF (resFieldP inp i)))
    (hpc : prinOfP (inp.C.baseChange (NF (resFieldP inp i)))
      (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec)
      (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
        ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))) = some pc)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (resFieldP inp i).poly = 0) (p : DPlace Ck L) :
    ((scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default) : ℕ) : ℚ) *
        ((p.φ (R.eval ρ (aeltOfK pc.u (piPow ((supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
          prec).fins.map (·.π)) pc.aexp)))).order : ℚ) =
      ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).1 : ℚ) * (N : ℚ) *
        coordAt (resFieldP inp i).d ρ (avgOver ρ (p.res R.gVal)) k := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨P4.irreducible_toPolyK inp.C hC⟩
  have hτg : (embAt (resFieldP inp i) ρ hρ) NF.gen = ρ := embAt_gen _ ρ hρ
  have hCK : ClassPShape (inp.C.baseChange (NF (resFieldP inp i))) := classPShape_bc _ hC.1
  have hn2 : 2 ≤ (inp.C.baseChange (NF (resFieldP inp i))).n := by have := hCK.1; omega
  have hsF := suppFacts_supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC prec
  set m' := Mults.smul (N : ℤ) (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
    ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) with hm'
  have hw : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
      (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec) m' =
      Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
        (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1 m' :=
    (supportPK_prec F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp hC prec m').1
  obtain ⟨hchk, D, E, hD, hE, ha0, hval⟩ := prinOfP_sound _ _ _ _ _ _ hsF (basisFacts_powP _ hCK.2.1 hn2) m' pc hpc
  have hlenu : pc.u.length = inp.C.n := by
    simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true, beq_iff_eq] at hchk
    exact hchk.1.1.1.1.1.1.2
  rw [eval_aeltOfK _ ρ hρ R pc.u _ hlenu]
  set a := Risch.GC.K.vecL (powBK (inp.C.baseChange (NF (resFieldP inp i))).n) (inp.C.baseChange (NF (resFieldP inp i))) pc.u /
    algebraMap (Polynomial (NF (resFieldP inp i))) (FF (inp.C.baseChange (NF (resFieldP inp i))))
      (CPolynomial.toPoly (piPow ((supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp
        prec).fins.map (·.π)) pc.aexp))
  have ha : Risch.GC.K.aElem (inp.C.baseChange (NF (resFieldP inp i))) (powBK (inp.C.baseChange (NF (resFieldP inp i))).n)
      (supportPK F2.factorSystemNF (resFieldP inp i) Risch.GC.K.irrQZ inp prec) pc = a := rfl
  rw [ha] at ha0 hval
  by_cases hsee : ∃ z : FF (inp.C.baseChange (NF (resFieldP inp i))), z ≠ 0 ∧
      (p.φ (embRK (NF (resFieldP inp i)) R (embAt (resFieldP inp i) ρ hρ) z)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dplace_overK (NF (resFieldP inp i)) R (embAt (resFieldP inp i) ρ hρ) p hsee
    have hvQ : Risch.GC.K.Place.val (inp.C.baseChange (NF (resFieldP inp i))) Q a =
        WithZero.exp (-(Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
          (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1 m' Q)) := by
      rw [hval Q, congrFun hD Q, congrFun hE Q, wdivFun_zeroOnK, hw]
      simp
    have hord := hQ.2 a _ ha0 hvQ
    obtain ⟨-, -, -, -, -, -, -, hks⟩ := resDivPK_spec F2.factorSystemNF Risch.GC.K.irrQZ inp hC hd 0 i
    obtain ⟨b, hb, hmb⟩ := (hks k hk).2 Ck L R (embAt (resFieldP inp i) ρ hρ) p Q e hQ
    rw [hτg] at hb
    rw [hord, ← hb, coordAt_embAt (resFieldP inp i) ρ hρ b k]
    have hscale : ((scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) : ℤ) *
        Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
          m' Q = N * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
          (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
          ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default) Q := by
      have h1 : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
          (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1 m' Q =
          N * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
            (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
            (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
              ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) Q :=
        Risch.GC.K.wdivFun_scaleM (inp.C.baseChange (NF (resFieldP inp i)))
          (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1 N _ Q
      have h2' : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
          ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default) Q =
          (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) *
          Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
            (divMults (scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default))
              ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) Q := by
        conv_lhs => rw [← scaleM_divMults ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)]
        exact Risch.GC.K.wdivFun_scaleM _ _ _ _ Q
      rw [h1, h2']; ring
    have hscaleQ : ((scaleOf ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default)) : ℚ) *
        (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
          m' Q : ℚ) = (N : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
          (resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.1
          ((resDivPK F2.factorSystemNF Risch.GC.K.irrQZ inp i 0).2.2.getD k default) Q : ℚ) := by exact_mod_cast hscale
    unfold coordK
    unfold crdK at hmb
    push_cast
    linear_combination (e : ℚ) * hscaleQ - (N : ℚ) * hmb
  · push Not at hsee
    have hq0 : ∀ z : FF inp.C, z ≠ 0 → (p.φ (embR R z)).order = 0 := fun z hz => by
      rw [← embRK_bcMap (NF (resFieldP inp i)) R (embAt (resFieldP inp i) ρ hρ) z]
      exact hsee _ ((_root_.map_ne_zero _).2 hz)
    rw [hsee a ha0, res_unseen_P hC R p hq0]
    have h0 : avgOver ρ (0 : Ck) = 0 := by
      have := avgOver_rat ρ 0; simpa using this
    rw [h0, coordAt_zero (resFieldP inp i) ρ hρ]
    simp

end Risch.AlgC.M4.P8
