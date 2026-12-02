import Risch.AlgC.M2.RB.EvalBridge
import Risch.AlgC.M2.RB.TorsionK
import Risch.AlgC.M2.RB.SupportNKSpec
import Risch.AlgC.M2.RB.PrinKSpec
import Risch.AlgC.M2.RB.PsiSem

/-!
# ADR 0058 part B, B5 (for M2-S1): one coordinate's log argument carries its residues

`rb_hu_core`: for `prinOfK`'s certificate `pc` on the rebuilt support at `N·(Δₖ/gₖ)` (§11i's scale
`gₖ = scaleOf Δₖ`), the run's log argument `u = aeltOfK pc.u δ` satisfies M2-S17's hypothesis `hu`:
`gₖ·ord_p u(ρ) = m·N·coord_k(π_ρ(res_p))` at every `DPlace`. At a place that sees `FF(C_K)`: the
bridge `eval_aeltOfK`, B3's explicit certificate function (`prin_sound_mixed`), `DOverK`
(`dplace_overK`), M2-S11Kb and M2-S19K; elsewhere both sides vanish (`res_unseen₀`).
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Risch.NumField

set_option linter.unusedSectionVars false

/-! ## §11i's scale divides exactly -/

lemma foldl_gcd_dvd (l : List ℤ) : ∀ g0 : ℕ, ((l.foldl (fun g a => Nat.gcd g a.natAbs) g0 : ℕ) : ℤ) ∣ g0 ∧
    ∀ a ∈ l, ((l.foldl (fun g a => Nat.gcd g a.natAbs) g0 : ℕ) : ℤ) ∣ a := by
  induction l with
  | nil => intro g0; simp
  | cons b l ih =>
    intro g0
    obtain ⟨h1, h2⟩ := ih (Nat.gcd g0 b.natAbs)
    refine ⟨h1.trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1.trans (Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _))
    · exact h2 a ha

lemma scaleOf_dvd (m : Mults) (a : ℤ) (ha : a ∈ m.fin.flatten ++ m.inf) : (scaleOf m : ℤ) ∣ a := by
  unfold scaleOf
  split_ifs with h0
  · exact one_dvd _
  · exact (foldl_gcd_dvd _ 0).2 a ha

lemma scaleM_divMults (m : Mults) : Risch.G5.scaleM (scaleOf m) (divMults (scaleOf m) m) = m := by
  have hd := scaleOf_dvd m
  rcases m with ⟨fin, inf⟩
  simp only [Risch.G5.scaleM, divMults, List.map_map, Mults.mk.injEq]
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← List.map_id fin]
    refine List.map_congr_left fun row hrow => ?_
    simp only [Function.comp_apply, List.map_map, id]
    conv_rhs => rw [← List.map_id row]
    refine List.map_congr_left fun a ha => ?_
    exact Int.mul_ediv_cancel' (hd a (List.mem_append_left _ (List.mem_flatten.2 ⟨row, hrow, ha⟩)))
  · conv_rhs => rw [← List.map_id inf]
    refine List.map_congr_left fun a ha => ?_
    exact Int.mul_ediv_cancel' (hd a (List.mem_append_right _ ha))

lemma scaleOf_pos (m : Mults) : 0 < scaleOf m := by
  unfold scaleOf; split_ifs with h <;> omega

/-! ## The core -/

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

lemma coordAt_zero (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (ρ : Ck)
    (hρ : aeval ρ P.poly = 0) (k : ℕ) : coordAt P.d ρ 0 k = 0 := by
  have hex : ∃ a : Fin P.d → ℚ, (0 : Ck) = ∑ j, (a j : Ck) * ρ ^ (j : ℕ) := ⟨0, by simp⟩
  have hint : IsIntegral ℚ ρ := ⟨P.poly, P.monic_poly, by rw [← aeval_def]; exact hρ⟩
  have hch : Classical.choose hex = 0 :=
    pow_coeffs_unique ρ P.d (by rw [natDegree_minpoly_root P ρ hρ]) hint _ _
      ((Classical.choose_spec hex).symm.trans (by simp))
  unfold coordAt
  rw [dite_cond_eq_true (eq_true hex)]
  split_ifs with hk
  · rw [hch]; rfl
  · rfl

/-- **One coordinate's `hu`.** -/
theorem rb_hu_core (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) (N prec : ℕ) (hprec : 2 ≤ prec)
    (pc : PCert (NF (resField inp i)))
    (hpc : prinOfK (inp.C.baseChange (NF (resField inp i)))
      (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i)))
        (resDivNF F Unit inp i).2.1 prec)
      (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default))
        ((resDivNF F Unit inp i).2.2.getD k default))) = some pc)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (resField inp i).poly = 0) (p : DPlace Ck L) :
    ((scaleOf ((resDivNF F Unit inp i).2.2.getD k default) : ℕ) : ℚ) *
        ((p.φ (R.eval ρ (aeltOfK pc.u (piPow ((supportNK F (resField inp i)
          (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec).fins.map (·.π))
          pc.aexp)))).order : ℚ) =
      ((resDivNF F Unit inp i).1 : ℚ) * (N : ℚ) *
        coordAt (resField inp i).d ρ (avgOver ρ (p.res (R.gVal - g0Val R))) k := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  have hτg : (embAt (resField inp i) ρ hρ) NF.gen = ρ := embAt_gen _ ρ hρ
  -- the certificate's function
  obtain ⟨⟨B, mc, Bi, mci, hsf⟩, -, hw⟩ := wdivFunK_fibreOfNK F inp hS hlen i hi h2 (F (resField inp i)).toIrrCert
    prec hprec (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default)))
  have hc := PowCtx.of_bc (K := NF (resField inp i)) inp.C hS.1
  have hchk := prinOfK_check (inp.C.baseChange (NF (resField inp i))) (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec) (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default))) pc hpc
  obtain ⟨D, E, hD, hE, ha0, hval⟩ := Risch.GC.K.prin_sound_mixed (inp.C.baseChange (NF (resField inp i))) B mc Bi mci (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec) (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default))) (zeroOnK (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec)) pc
    hsf (powBK (inp.C.baseChange (NF (resField inp i))).n) (mcPowK (inp.C.baseChange (NF (resField inp i)))) hc.hmax hchk
  have hlenu : pc.u.length = inp.C.n := by
    simp only [Risch.GC.K.checkPrinRest, Bool.and_eq_true, beq_iff_eq] at hchk
    exact hchk.1.1.1.1.1.1.2
  rw [eval_aeltOfK (resField inp i) ρ hρ R pc.u _ hlenu]
  set a := Risch.GC.K.vecL (powBK (inp.C.baseChange (NF (resField inp i))).n) (inp.C.baseChange (NF (resField inp i))) pc.u /
    algebraMap (Polynomial (NF (resField inp i))) (FF (inp.C.baseChange (NF (resField inp i)))) (CPolynomial.toPoly (piPow ((supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec).fins.map (·.π)) pc.aexp))
  have ha : Risch.GC.K.aElem (inp.C.baseChange (NF (resField inp i))) (powBK (inp.C.baseChange (NF (resField inp i))).n) (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec) pc = a := rfl
  rw [ha] at ha0 hval
  by_cases hsee : ∃ z : FF (inp.C.baseChange (NF (resField inp i))), z ≠ 0 ∧ (p.φ (embRK (NF (resField inp i)) R (embAt (resField inp i) ρ hρ) z)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dplace_overK (NF (resField inp i)) R (embAt (resField inp i) ρ hρ) p hsee
    -- the order of `a` at `p`
    have hvQ : Risch.GC.K.Place.val (inp.C.baseChange (NF (resField inp i))) Q a = WithZero.exp (-(Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default))) Q)) := by
      rw [hval Q, congrFun hD Q, congrFun hE Q, wdivFun_zeroOnK, hw]
      simp
    have hord := hQ.2 a _ ha0 hvQ
    -- M2-S19K
    obtain ⟨-, -, -, -, -, -, -, hk19⟩ := resDivNF_spec F inp hS hlen i hi h2 (F (resField inp i)).toIrrCert
    obtain ⟨b, hb, hmb⟩ := (hk19 k hk).2.2 Ck L R (embAt (resField inp i) ρ hρ) p Q e hQ
    rw [hτg] at hb
    rw [hord, ← hb, coordAt_embAt (resField inp i) ρ hρ b k]
    -- `wdivFun` at `N·((resDivNF F Unit inp i).2.2.getD k default)/(scaleOf ((resDivNF F Unit inp i).2.2.getD k default))`, times `(scaleOf ((resDivNF F Unit inp i).2.2.getD k default))`, is `N·wdivFun ((resDivNF F Unit inp i).2.2.getD k default)`
    have hscale : ((scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) : ℤ) * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default))) Q = N * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) Q := by
      have h1 : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default))) Q = N * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default)) Q :=
        Risch.GC.K.wdivFun_scaleM (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 N _ Q
      have h2' : Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) Q = (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) * Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default)) Q := by
        conv_lhs => rw [← scaleM_divMults ((resDivNF F Unit inp i).2.2.getD k default)]
        exact Risch.GC.K.wdivFun_scaleM (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) _ Q
      rw [h1, h2']; ring
    have hscaleQ : ((scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 (Mults.smul (N : ℤ) (divMults (scaleOf ((resDivNF F Unit inp i).2.2.getD k default)) ((resDivNF F Unit inp i).2.2.getD k default))) Q : ℚ) =
        (N : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) Q : ℚ) := by exact_mod_cast hscale
    unfold coordK
    push_cast
    linear_combination (e : ℚ) * hscaleQ - (N : ℚ) * hmb
  · push Not at hsee
    have hq0 : ∀ z : FF inp.C, z ≠ 0 → (p.φ (embR R z)).order = 0 := fun z hz => by
      rw [← embRK_bcMap (NF (resField inp i)) R (embAt (resField inp i) ρ hρ) z]
      exact hsee _ ((_root_.map_ne_zero _).2 hz)
    rw [hsee a ha0, res_unseen₀ R p hq0]
    have h0 : avgOver ρ (0 : Ck) = 0 := by
      have := avgOver_rat ρ 0; simpa using this
    rw [h0, coordAt_zero (resField inp i) ρ hρ]
    simp

end Risch.AlgC.M2

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Risch.NumField

/-- **The block conditions** for one coordinate's log argument: its denominator is nonzero at `x`, and
it is a nonzero function (B3's certificate function is nonzero). -/
theorem rb_block_ne (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    (m₀ : Mults) (prec : ℕ) (hprec : 2 ≤ prec) (pc : PCert (NF (resField inp i)))
    (hpc : prinOfK (inp.C.baseChange (NF (resField inp i)))
      (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i)))
        (resDivNF F Unit inp i).2.1 prec) m₀ = some pc)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L]
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (resField inp i).poly = 0) :
    R.kx ρ (aeltOfK pc.u (piPow ((supportNK F (resField inp i)
        (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec).fins.map (·.π))
        pc.aexp)).den ≠ 0 ∧
    R.eval ρ (aeltOfK pc.u (piPow ((supportNK F (resField inp i)
        (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 prec).fins.map (·.π))
        pc.aexp)) ≠ 0 := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  obtain ⟨⟨B, mc, Bi, mci, hsf⟩, -, -⟩ := wdivFunK_fibreOfNK F inp hS hlen i hi h2
    (F (resField inp i)).toIrrCert prec hprec m₀
  have hc := PowCtx.of_bc (K := NF (resField inp i)) inp.C hS.1
  have hchk := prinOfK_check _ _ m₀ pc hpc
  obtain ⟨-, -, -, -, ha0, -⟩ := Risch.GC.K.prin_sound_mixed _ B mc Bi mci _ m₀ (zeroOnK _) pc
    hsf (powBK (inp.C.baseChange (NF (resField inp i))).n) (mcPowK _) hc.hmax hchk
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
    exact (map_ne_zero_iff _ (embRK (NF (resField inp i)) R (embAt (resField inp i) ρ hρ)).injective).2 ha0

end Risch.AlgC.M2
