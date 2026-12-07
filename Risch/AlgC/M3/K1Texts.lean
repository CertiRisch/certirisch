import Risch.AlgC.M3.ResRoot3
import Risch.AlgC.M3.NonWeier3
import Risch.AlgC.M1.P1
import Risch.AlgC.M1.ResFree
import Risch.AlgC.M2.Bases
import Risch.AlgC.M2.RB.BoundNF
import Risch.AlgC.M2.RB.RatPart
import Risch.AlgC.M2.RB.RemBlocks
import Risch.AlgC.M3.K1Texts3

/-!
# ADR 0060 S6a: the unbuilt K1 texts (part 2's generated texts, statements verbatim from Appendix A)

M1-S1 and M1-S3 on K1 (`checkEis_eisOf3`, `valid_of_superM13`): the proofs of milestone 1's with `kumSqf`'s
squarefreeness and `kumSqf_shape`'s `2 ≤ deg T` in place of `superM1`'s scope.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M3
open scoped Differential

/-- **M3-K1-checkEis_eisOf (`checkEis_eisOf`; source: M1-S1 [P1 complete]).** Generated K1 text (ADR 0060 part 2). -/
theorem checkEis_eisOf3 (C : Curve) (h : kumSqf C = true) : checkEis C (eisOf C) = true := by
  have h' := h
  unfold kumSqf at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true] at h
    obtain ⟨hsq, -⟩ := h
    have hd : 2 ≤ T.natDegree := (M2.kumSqf_shape h' hT).2.2
    unfold superF at hT
    split_ifs at hT with hV
    obtain ⟨hValid, hdrop⟩ := Bool.and_eq_true_iff.1 hV
    cases hT
    have hb := CPolynomial.normXgcd_bezout (-(C.low.getD 0 0))
      (CPolynomial.derivative (-(C.low.getD 0 0))) 0
    simp only [CPolynomial.Bezout] at hb
    unfold sqfreeQ at hsq
    rw [beq_iff_eq] at hsq
    unfold eisOf
    rw [superF, if_pos hV]
    simp only [checkEis, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨by omega, hValid⟩, ?_⟩, ?_⟩, ?_⟩, by ring⟩
    · show C.low.getD 0 0 = _; ring
    · intro i hi
      by_cases h0 : i = 0
      · exact Or.inl h0
      · right
        have hz : C.low.getD i 0 = 0 := by
          rw [List.all_eq_true] at hdrop
          rcases Nat.lt_or_ge i C.low.length with hl | hl
          · have hm : C.low.getD i 0 ∈ C.low.drop 1 := by
              rw [List.getD_eq_getElem _ _ hl, List.mem_iff_getElem]
              exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
            simpa using hdrop _ hm
          · exact List.getD_eq_default _ _ hl
        show C.low.getD i 0 = _
        rw [hz]; simp [lget]
    · rw [← hb, hsq]

/-- **M3-K1-valid_of_superM1 (`valid_of_superM1`; source: M1-S3 [validity is decided on the scope]).** Generated K1 text (ADR 0060 part 2). -/
theorem valid_of_superM13 (inp : AlgInput) (h : kumSqf inp.C = true) (hd : inp.den ≠ 0) :
    inp.Valid := by
  refine ⟨?_, irreducible_of_checkEis' inp.C _ (checkEis_eisOf3 inp.C h), hd⟩
  unfold kumSqf at h
  cases hT : superF inp.C with
  | none => simp [hT] at h
  | some T =>
    unfold superF at hT
    split_ifs at hT with hV
    exact (Bool.and_eq_true_iff.1 hV).1

/-! ## M1-S21 and M1-S8 on K1 -/

/-- **M3-K1-elementary_iff_upper (`elementary_iff_upper`; source: M1-S21 [the split; Trager p. 74]).** Generated K1 text (ADR 0060 part 2). -/
theorem elementary_iff_upper3 {inp : AlgInput} (hS : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔
      Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R) := by
  have hK := Risch.GCInt.constantsAlgClosed_of R.const R.constants
  have h0 := hasElemAny_g0 Ck L R
  constructor
  · intro h
    have := Risch.NLM.hasElementaryIntegralAnyConstants_lincomb hK R.const (1 : Ck) (-1) h h0
    simpa [sub_eq_add_neg] using this
  · intro h
    have := Risch.NLM.hasElementaryIntegralAnyConstants_lincomb hK R.const (1 : Ck) 1 h h0
    simpa using this

section S8

open Risch.GCRoute CompPoly Risch Risch.Hyp Risch.Super Polynomial Laurent

/-- K1's curves: `T`, a Bézout pair for `T, T′`, and the degree bounds (`superM1_data` on `kumSqf`; for `n = 2`,
genus `≥ 1` forces `deg T ≥ 3`). -/
lemma kumSqf_data {C : Risch.GC.Curve} (h : kumSqf C = true) :
    ∃ T s t : Risch.GC.PQ, Risch.G5.superF C = some T ∧ s * T + t * CPolynomial.derivative T = 1 ∧
      2 ≤ C.n ∧ 2 ≤ T.natDegree ∧ (C.n = 2 → 3 ≤ T.natDegree) := by
  have h' := h
  unfold kumSqf at h
  cases hT : Risch.G5.superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsq, hg⟩ := h
    obtain ⟨hn2, -, hd2⟩ := M2.kumSqf_shape h' hT
    have hb := CPolynomial.normXgcd_bezout T (CPolynomial.derivative T) 0
    simp only [CPolynomial.Bezout] at hb
    unfold sqfreeQ at hsq; rw [beq_iff_eq] at hsq
    refine ⟨T, _, _, rfl, (hb.symm.trans hsq :), hn2, hd2, fun h2 => ?_⟩
    rw [h2] at hg
    by_contra hlt
    have : T.natDegree = 2 := by omega
    rw [this] at hg; simp [kumGenus] at hg

/-- **M3-K1-elementary_iff_of_residueFree (`elementary_iff_of_residueFree`; source: M1-S8 [the residue-free decision, semantic]).** Generated K1 text (ADR 0060 part 2). -/
theorem elementary_iff_of_residueFree3 {inp : AlgInput} (hS : kumSqf inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  constructor
  · intro he
    obtain ⟨T, s, t, hT, hst, hn2, hd2, hd3⟩ := kumSqf_data hS
    obtain ⟨ev, hx, hrad⟩ := algReal_base R hT
    have hgen := algReal_gen R ev hx
    have hxd : (ev (Lvl.x 0))′ = 1 := by rw [hx]; exact R.x_deriv
    have hcomplete : ∀ w : L, w ≠ 0 → (∀ p : DPlace Ck L, True → (p.φ w).order = 0) → w′ = 0 := by
      intro w hw hord
      by_cases hn3 : 3 ≤ inp.C.n
      · let SI : SupInput := ⟨inp.C.n, lofP T, .x, []⟩
        let SC : SupCert := ⟨lofP s, lofP t, []⟩
        have hc : Super.checkCurve SI SC = true := by
          simp only [Super.checkCurve, SI, SC, isPoly_lofP, pdeg_lofP, lofP_bezout hst, Bool.and_eq_true,
            decide_eq_true_eq, and_true, true_and]
          exact ⟨hn3, decide_eq_true hd2⟩
        let SR : SupRealization SI Ck L := ⟨ev, R.y, hxd, hrad, R.const, R.constants, hgen⟩
        exact sup_complete hc SR hw (fun p => hord p trivial)
      · have h2 : inp.C.n = 2 := by omega
        let HI : HypInput := ⟨lofP T, .x, 0, 0⟩
        let HC : HypCert := ⟨lofP s, lofP t, 0, .sol 0⟩
        have hc : Risch.Hyp.checkCurve HI HC = true := by
          simp only [Risch.Hyp.checkCurve, HI, HC, isPoly_lofP, pdeg_lofP, lofP_bezout hst, Bool.and_eq_true,
            decide_eq_true_eq, and_true, true_and]
          exact decide_eq_true (hd3 h2)
        let HR : HypRealization HI Ck L := ⟨ev, R.y, hxd, by rw [← h2]; exact hrad, R.const, R.constants, hgen⟩
        exact hyp_complete hc HR hw (fun p => hord p trivial)
    exact residueFree_of_family (fun _ => True) R.const R.constants hcomplete (fun p _ => h0 p) he
  · rintro ⟨v, hv⟩
    exact (hasElementaryIntegral_of_eq_deriv hv).anyConstants

end S8

end Risch.AlgC.M1

section
namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.AlgC

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (K)
variable (C : Curve) [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- **M3-K1-cb_powB_span (`cb_powB_span`; source: M1-S4 over 'K').** Generated K1 text (ADR 0060 part 2). -/
theorem cb_powB_span3 (h : M3.kumSqf C = true) :
    (OrderBasis.bc (K := K) (powB C.n)).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule := by
  obtain ⟨f0, hf0, hsq0⟩ := M3.squarefree_of_kumSqf h
  exact cb_powB_span_of K C hf0 hsq0

end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Risch.NumField
open Risch.AlgC.M3

/-- `hint_sepRed_of_checkNF3`'s proof over any field `K` (§11au: the rational path uses it at `K = ℚ`). -/
theorem hint_sepRed_of_checkNF_K {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {W : Type} [Inhabited W] (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K)
    (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hck : checkNF R s f = true) :
    HintK R s ∧ SepRedK R σ s f := by
  classical
  set Pp := piProdK s with hPp
  set bz := CPolynomial.normXgcd Pp (CPolynomial.derivative Pp) 0 with hbz
  set polys : List (Poly K) := polysNF s f with hpolys
  have hpoly : ∀ a ∈ polys, polyIntK R a = true := List.all_eq_true.1 hck
  have hmemF : ∀ fw ∈ s.fins, ∀ a ∈ [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1,
      (CPolynomial.normXgcd fw.π f 0).2.2], a ∈ polys := fun fw hfw a ha =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨fw, hfw, List.mem_append_left _ ha⟩)
  have hmemW : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ∀ a ∈ [w.μ, w.α, lget w.ys 0], a ∈ polys :=
    fun fw hfw w hw a ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨fw, hfw,
      List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, ha⟩)⟩)
  refine ⟨fun fw hfw w hw => ⟨hpoly _ (hmemW fw hfw w hw _ (by simp)),
    hpoly _ (hmemW fw hfw w hw _ (by simp)), hpoly _ (hmemW fw hfw w hw _ (by simp))⟩, ?_⟩
  -- `SepRedK`
  obtain ⟨-, hfp, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hfq := qInt_toPolyσ R hR f hfp
  have hq : ∀ a ∈ polys, QIntσ σ (CPolynomial.toPoly a) := fun a ha => qInt_toPolyσ R hR a (hpoly a ha)
  have hn2 := two_le_n_of_superFK hf
  have hpi : ∀ fw ∈ s.fins, (CPolynomial.toPoly fw.π).Monic ∧ Irreducible (CPolynomial.toPoly fw.π) :=
    fun fw hfw => pi_monic_irrK C (by omega) s hs fw hfw
  have hprod : ∀ l : List (Poly K), CPolynomial.toPoly l.prod = (l.map CPolynomial.toPoly).prod := by
    intro l
    induction l with
    | nil => simp [CPolynomial.toPoly_one]
    | cons a l ih => simp [List.prod_cons, CPolynomial.toPoly_mul, ih]
  have hPpoly : CPolynomial.toPoly Pp = ∏ i : Fin s.fins.length, CPolynomial.toPoly (s.fins[i]).π := by
    rw [hPp, piProdK, hprod, List.map_map, ← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have hcop : ∀ (j k : Fin s.fins.length), j ≠ k →
      IsCoprime (CPolynomial.toPoly (s.fins[j]).π) (CPolynomial.toPoly (s.fins[k]).π) := by
    intro j k hjk
    have hj := hpi _ (List.getElem_mem j.2)
    have hk := hpi _ (List.getElem_mem k.2)
    refine (hj.2.coprime_iff_not_dvd).2 fun hd => ?_
    have heq := Polynomial.eq_of_monic_of_associated hj.1 hk.1 (hj.2.associated_of_dvd hk.2 hd)
    apply hs.dist j k j.2 k.2 (fun e => hjk (Fin.ext e))
    simp only [List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem k.2, Option.map_some,
      Option.getD_some]
    exact CPolynomial.toPoly_injective heq
  have hPsep : (CPolynomial.toPoly Pp).Separable := by
    rw [hPpoly]
    exact Polynomial.separable_prod (fun j k hjk => hcop j k hjk)
      (fun j => (hpi _ (List.getElem_mem j.2)).2.separable)
  have hbzP := normXgcd_bezout_oneK Pp (CPolynomial.derivative Pp) (by
    rw [CPolynomial.derivative_toPoly]; exact hPsep)
  have hbz' := congrArg CPolynomial.toPoly hbzP
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at hbz'
  have hm0 : ∀ a ∈ [Pp, bz.2.1, bz.2.2], a ∈ polys := fun a ha => List.mem_append_left _ ha
  have hPq : QIntσ σ (CPolynomial.toPoly Pp) := hq Pp (hm0 _ (by simp))
  refine ⟨fun fw hfw => hpoly _ (hmemF fw hfw _ (by simp)), ?_, fun fw hfw => ?_⟩
  · have hm1 : bz.2.1 ∈ polys := hm0 _ (by simp)
    have hm2 : bz.2.2 ∈ polys := hm0 _ (by simp)
    have hc := redPoly_isCoprime_of_bezoutσ (hq _ hm1) hPq (hq _ hm2) (qInt_derivativeσ hPq) hbz'
    rw [redPoly_derivativeσ hPq] at hc
    exact hc
  · obtain ⟨hπm, hπi⟩ := hpi fw hfw
    have hπq : QIntσ σ (CPolynomial.toPoly fw.π) := hq _ (hmemF fw hfw _ (by simp))
    by_cases hd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f
    · exact Or.inl hd
    · right
      have hcop' : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f) :=
        (hπi.coprime_iff_not_dvd).2 hd
      have hb := congrArg CPolynomial.toPoly (normXgcd_bezout_oneK fw.π f hcop')
      rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
        CPolynomial.toPoly_one] at hb
      exact redPoly_isCoprime_of_bezoutσ (hq _ (hmemF fw hfw _ (by simp))) hπq
        (hq _ (hmemF fw hfw _ (by simp))) hfq hb


/-- **M3-K1-hint_sepRed_of_checkNF (`hint_sepRed_of_checkNF`; source: M2-S23 [amended, §11j]: 'HintK' and 'SepRedK' from the direct check).** Generated K1 text (ADR 0060 part 2). -/
theorem hint_sepRed_of_checkNF3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W) (C : Curve (NF P))
    [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : kumSqf C₀ = true) (hC : C = C₀.baseChange (NF P))
    (f : Poly (NF P)) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK (NF P)) (B : Risch.GC.OrderBasis (NF P)) (mc : Risch.GC.MaxCert (NF P))
    (Bi : Risch.GC.OrderBasis (NF P)) (mci : Risch.GC.MaxCert (NF P))
    (s : Risch.GC.K.WSuppK (NF P) W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hck : checkNF R s f = true) :
    HintK R s ∧ SepRedK R σ s f :=
  hint_sepRed_of_checkNF_K S C f hf gw B mc Bi mci s hs R σ hR hp5 hck
end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.AlgC Risch.G5 Risch.AlgC.M3

/-- **K1's curves have `SupBase`** (the Eisenstein witness `checkEis_eisOf3`, the maximality certificate
`checkC01_mcPow3`, `T` squarefree of degree `≥ 2`). -/
theorem supBase_of_kumSqf {C : Curve} (h : kumSqf C = true) : SupBase C := by
  refine ⟨checkEis_eisOf3 C h, checkC01_mcPow3 C h, ?_⟩
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf h
  exact ⟨T, hT, hsq, (M2.kumSqf_shape h hT).2.2⟩

end Risch.AlgC.M1
end

section
namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential
open Risch.AlgC.M3

/-- **M3-K1-ratPart2_sound (`ratPart2_sound`; source: M2-S15 [new; H-1, 'ratPart2' is sound]).** Generated K1 text (ADR 0060 part 2). -/
theorem ratPart2_sound3 {J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    (∀ b ∈ (ratPart2 J).2, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
    R.kx 0 (ratV2 J).den ≠ 0 ∧
    (∀ b ∈ (ratPart2 J).2, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2,
      R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    g0Val R = (R.eval 0 (ratV2 J))′ + ((ratPart2 J).2.map (blockVal R)).sum :=
  ratPart2_sound_E (checkEis_eisOf3 J.C hS) hd R

/-- **M3-K1-ratLd2_val (`ratLd2_val`; source: M2-S15b [new; H-1]).** Generated K1 text (ADR 0060 part 2). -/
theorem ratLd2_val3 {J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) :
    R.vx (ratLd2 J).2 ≠ 0 ∧
    R.vx (ratLd2 J).1 / R.vx (ratLd2 J).2 = g0Val R - (R.eval 0 (ratV2 J))′ :=
  ratLd2_val_E (checkEis_eisOf3 J.C hS) hd R

/-- **M3-K1-gVal_remBlocks (`gVal_remBlocks`; source: M2-S18 [new]).** Generated K1 text (ADR 0060 part 2). -/
theorem gVal_remBlocks3 {J : AlgInput} (hS : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) (bs : List (PQ × List (PQ × AElt)))
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (R.toRem (remBlocks J bs)).gVal =
      R.gVal - (bs.map (blockVal R)).sum - (g0Val R - (R.eval 0 (ratV2 J))′) :=
  gVal_remBlocks_B (supBase_of_kumSqf hS) hd hlen bs R hb

end Risch.AlgC.M2
end
