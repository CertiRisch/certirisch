import Risch.GC.C6c5.Holds

/-!
# ADR 0065 C6c-5 (part 3): toward S2, the tails and the torsion exit with general `N`

* `prinOfC_mul_isSome`: a torsion divisor `D = wdiv s m` and `ordAtC = some N₀`, `N₀ ∣ N`, make `prinOfC` answer on
  `N·m` over the lifted support (S9 `torsion_step`, then C6c-2's `prinOfC_complete`, `precC_liftSuppC`).
* `ratTail1_residueFree` (C6c-6's `ratTail_residueFree` with `N`): the block `(x, [(g/(m·N), a)])`, `a` certified for
  `N·m₁`, carries the residues.
* `hu_coreC1` (C6c-6's `hu_coreC` with `N`): a `Kᵢ` coordinate's log argument, certified for `N·m_k`, has order
  `(m·N/g_k)·coord_k`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem degOnePrimeNF)
open Risch.GC.C6c.Ord Risch.GC.C6c.Srch
open scoped Differential Risch

local instance instFactMonicD5T (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-- `M1.Mults.smul` is `GC.K`'s `scaleM`. -/
lemma smul_eq_scaleM (k : ℤ) (m : Mults) : Risch.AlgC.M1.Mults.smul k m = Risch.GC.K.scaleM k m := rfl

/-- **The torsion exit's completeness, generic over `K ⊆ K′`.** -/
theorem prinOfC_mul_isSome {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (D' : DegOnePrimeSystem K') (ι : K →+* K') (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC ι C).toPolyK)] (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (hone : mc.one.length ≤ C.n) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (xA yA : K') (a : List K')
    (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true)
    (htor : ∃ D : Risch.GC.K.Divisor C, ⇑D = Risch.GC.K.wdivFun C s m ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ)
    (N₀ N : ℕ) (h : ordAtC D' ι S C hA s hs xA yA a hbase m = some N₀) (hdvd : N₀ ∣ N) (Nl : ℕ)
    (hNl : precNC C B Bi δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) m) ≤ Nl) :
    (prinOfC C B mc Bi δ (liftSuppC C s Nl) (Risch.AlgC.M1.Mults.smul (N : ℤ) m)).isSome := by
  obtain ⟨D, hD, htor⟩ := htor
  obtain ⟨φ, hφ⟩ := torsion_step hK D' ι S C hn hl hA s hs xA yA a hbase m D hD htor N₀ N h hdvd
  obtain ⟨hs', hcm, hw, -⟩ := liftSuppC_spec S C s hs Nl
  have hmN : Risch.GC.K.checkMults s (Risch.AlgC.M1.Mults.smul (N : ℤ) m) = true :=
    Risch.GC.K.checkMults_scaleM _ hm
  refine prinOfC_complete S C hA hone _ hs' _ (by rw [hcm]; exact hmN)
    (precC_liftSuppC S C hA s hs _ hmN _ hNl) ⟨N • D, φ, ?_, hφ⟩
  rw [hw]
  funext Q
  rw [Finsupp.smul_apply, nsmul_eq_mul, congrFun hD Q, smul_eq_scaleM, Risch.GC.K.wdivFun_scaleM]

/-- A principal multiple of `g•D₁` is a principal multiple of `D₁`. -/
lemma tor_of_scale {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]
    (D₁ : Risch.GC.K.Divisor C) (g : ℕ) (hg : 0 < g)
    (h : ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel C (N • (g • D₁)) 0 a) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D₁) 0 φ := by
  obtain ⟨N, hN, a, ha⟩ := h
  refine ⟨N * g, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), a, ?_⟩
  rwa [mul_nsmul']

section Tail

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **`ratTail_residueFree` with `N`**: in `ratBranchC1`'s final branch the remainder is residue-free. -/
theorem ratTail1_residueFree [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (hrat : C4.resRatC inp.C B mc (remC inp B mc) = true) {m : ℕ}
    {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (hs : C4.resDivC inp.C B mc (remC inp B mc) = some (m, s, Δ)) {N : ℕ} (hN : N ≠ 0) (Nl : ℕ) {pc : PCert ℚ}
    (hpc : prinOfC inp.C B mc Bi δ (liftSuppC inp.C s Nl)
      (Risch.AlgC.M1.Mults.smul (N : ℤ) (divMults (scaleOf Δ) Δ)) = some pc)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    p.res (R.gVal - (([(pX, [(pC ((scaleOf Δ : ℚ) / ((m : ℚ) * N)), aeltOfB inp.C.n B ⟨pc.u,
      piPow ((liftSuppC inp.C s Nl).fins.map (·.π)) pc.aexp⟩)])] :
        List (PQ × List (PQ × AElt))).map (blockVal R)).sum) = 0 := by
  classical
  set m₁ := divMults (scaleOf Δ) Δ with hm₁
  have hB := checkMax_of_accept hA
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨m', s0, mD, Bi', mci', hsome, -, -, -, hm1, hchk, -⟩ :=
    C4.resDivC_spec_hermC hB hC.hn hC.hl (gC inp B mc) hd hrat
  have h' : C4.resDivC inp.C B mc (remC inp B mc) = some (m', s0, mD) := hsome
  rw [h'] at hs
  cases hs
  have hsF : Risch.GC.K.SuppFacts C4.S inp.C B mc Bi' mci' s := Risch.GC.K.checkSupp_facts inp.C hchk
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec C4.S inp.C s hsF Nl
  obtain ⟨D, E, hD, hE, hP⟩ := prinOfC_sound C4.S inp.C B mc Bi Bi' mci' δ _ hs' _ pc hpc
  have ha0 := hP.1
  set δp := piPow ((liftSuppC inp.C s Nl).fins.map (·.π)) pc.aexp with hδp
  set aE := Risch.GC.K.aElem inp.C B (liftSuppC inp.C s Nl) pc with haEdef
  have haE : aE = BElt.val inp.C B ⟨pc.u, δp⟩ := by
    rw [haEdef, Risch.GC.K.aElem, val_eq_vecL, div_eq_mul_inv]
  have hδ : δp ≠ 0 := by
    intro h0
    apply ha0
    rw [haEdef, Risch.GC.K.aElem, ← hδp, h0, CPolynomial.toPoly_zero, map_zero, div_zero]
  obtain ⟨hv, -⟩ := aeltVal0_aeltOfB hmax ⟨pc.u, δp⟩ hδ
  have heval : R.eval 0 (aeltOfB inp.C.n B ⟨pc.u, δp⟩) = M1.embR R aE := by
    rw [← phiC_aeltVal0 R hC, hv, ← haE, embR_eq_phiC R hC]
  have hne : M1.embR R aE ≠ 0 := (map_ne_zero_iff _ (M1.embR R).injective).2 ha0
  -- the block's value
  have hblk : (([(pX, [(pC ((scaleOf Δ : ℚ) / ((m : ℚ) * N)), aeltOfB inp.C.n B ⟨pc.u, δp⟩)])] :
      List (PQ × List (PQ × AElt))).map (blockVal R)).sum =
      algebraMap Ck L (algebraMap ℚ Ck ((scaleOf Δ : ℚ) / ((m : ℚ) * N))) *
        ((M1.embR R aE)′ / M1.embR R aE) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, blockVal, rootsZ_pX,
      Finset.sum_singleton, M1.cval_pC, heval]
    ring
  rw [hblk, res_sub, DPlace.res_const_mul, DPlace.res_logDeriv p hne]
  have hm0 : (m : Ck) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hN0 : (N : Ck) ≠ 0 := by exact_mod_cast hN
  by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (M1.embR R a)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dover_gen (M1.embR R) (algebraMap ℚ Ck) (embR_C R) p hseen
    have hQ' : DOverC R p Q e := hQ
    have hval : Risch.GC.K.Place.val inp.C Q aE =
        WithZero.exp (-(Risch.GC.K.wdivFun inp.C s (Risch.AlgC.M1.Mults.smul (N : ℤ) m₁) Q)) := by
      rw [hP.2 Q, congrFun hE Q, wdivFun_zeroOnK, congrFun hD Q, hw]
      simp
    have hord := hQ'.2 aE _ ha0 hval
    have h1 := resDivC_res hC hA hd hrat h' R p Q e hQ'
    rw [wdivFun_scale_divMults inp.C s Δ Q, ← hm₁] at h1
    rw [hord, smul_eq_scaleM, Risch.GC.K.wdivFun_scaleM]
    push_cast at h1 ⊢
    field_simp
    linear_combination h1
  · push Not at hseen
    rw [res_unseen_C R p hseen, hseen aE ha0]
    simp

/-- **`hu_coreC` with `N`**: a log argument certified for `N·m_k` has order `(m·N/g_k)·coord_k`. -/
theorem hu_coreC1 [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (i : ℕ) (hi : i < (C6a.resFactorsC inp.C B mc (remC inp B mc)).length)
    (h2 : 2 ≤ ((C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))).toPolyK)] {m : ℕ}
    {s : Risch.GC.K.WSuppK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) Unit} {mDs : List Mults}
    (hs : C6a.resDivCK inp.C B mc (remC inp B mc) i = some (m, s, mDs)) (k : ℕ) (hk : k < mDs.length)
    (Nl N : ℕ) (Bi' : OrderBasis (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (δ' : List ℤ)
    (pc : PCert (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
    (hpc : prinOfC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) (OrderBasis.bc B)
      (MaxCert.bc mc) Bi' δ' (liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s Nl)
      (Risch.AlgC.M1.Mults.smul (N : ℤ) (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default))) = some pc)
    (R : AlgReal inp Ck L) (ρ : Ck) (hρ : aeval ρ (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly = 0)
    (p : DPlace Ck L) :
    ((scaleOf (mDs.getD k default) : ℕ) : ℚ) *
        ((p.φ (R.eval ρ (aeltOfBK inp.C.n (OrderBasis.bc B) pc.u
          (piPow ((liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s Nl).fins.map
            (·.π)) pc.aexp)))).order : ℚ) =
      (m : ℚ) * (N : ℕ) * coordAt (C6a.resFieldC inp.C B mc (remC inp B mc) i).d ρ (avgOver ρ (p.res R.gVal)) k := by
  classical
  have hτg := embAt_gen (C6a.resFieldC inp.C B mc (remC inp B mc) i) ρ hρ
  have hB := checkMax_of_accept hA
  have hV := C4.hermC_V hB (gC inp B mc) hd
  obtain ⟨m', s0, mDs', Bi'', mci'', hsome, -, -, hsF, -, -⟩ :=
    C6a.resDivCK_spec inp.C B mc hB hC.hn hC.hl (remC inp B mc) hV.2 hV.1 i hi h2
  rw [hsome] at hs
  cases hs
  obtain ⟨hs', -, hw, -⟩ := liftSuppC_spec _ _ s hsF Nl
  obtain ⟨D, E, hD, hE, hPr⟩ := prinOfC_sound _ _ _ _ Bi' _ _ δ' _ hs' _ pc hpc
  have ha0 := hPr.1
  rw [eval_aeltOfBK_aElem _ _ hs' pc R ρ hρ]
  generalize hτ : embAt (C6a.resFieldC inp.C B mc (remC inp B mc) i) ρ hρ = τ at hτg ⊢
  generalize Risch.GC.K.aElem (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)))
    (OrderBasis.bc B) (liftSuppC (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s Nl) pc = a
    at ha0 hPr ⊢
  by_cases hsee : ∃ z : FF (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))), z ≠ 0 ∧
      (p.φ (embRK (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i)) R τ z)).order ≠ 0
  · obtain ⟨Q, e, hQ⟩ := dplace_overK _ R τ p hsee
    have hvQ : Risch.GC.K.Place.val _ Q a = WithZero.exp (-(Risch.GC.K.wdivFun
        (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
        (Risch.AlgC.M1.Mults.smul (N : ℤ) (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default))) Q)) := by
      rw [hPr.2 Q, congrFun hE Q, wdivFun_zeroOnK, congrFun hD Q, hw]
      simp
    have hord := hQ.2 a _ ha0 hvQ
    obtain ⟨b, hb, hmb⟩ := resDivCK_res hC hA hd i hi h2 hsome k hk R τ p Q e hQ
    rw [hτg] at hb
    rw [hord, smul_eq_scaleM, Risch.GC.K.wdivFun_scaleM, ← hb, ← hτ, coordAt_embAt _ ρ hρ b k]
    have hsc : Risch.GC.K.wdivFun (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
        (mDs.getD k default) Q = (scaleOf (mDs.getD k default) : ℤ) * Risch.GC.K.wdivFun
          (inp.C.baseChange (NF (C6a.resFieldC inp.C B mc (remC inp B mc) i))) s
          (divMults (scaleOf (mDs.getD k default)) (mDs.getD k default)) Q := by
      conv_lhs => rw [← scaleM_divMults (mDs.getD k default)]
      exact Risch.GC.K.wdivFun_scaleM _ _ _ _ Q
    unfold Risch.AlgC.M2.coordK
    unfold crdK at hmb
    rw [hsc] at hmb
    push_cast at hmb ⊢
    linear_combination (-(N : ℚ)) * hmb
  · push Not at hsee
    have hq0 : ∀ z : FF inp.C, z ≠ 0 → (p.φ (M1.embR R z)).order = 0 := fun z hz => by
      rw [← embRK_bcMap _ R τ z]
      exact hsee _ ((_root_.map_ne_zero _).2 hz)
    rw [hsee a ha0, res_unseen_C R p hq0]
    have h0 : avgOver ρ (0 : Ck) = 0 := by
      have := avgOver_rat ρ 0; simpa using this
    rw [h0, coordAt_zero _ ρ hρ]
    simp

end Tail

end Risch.GC.C6c.D5
