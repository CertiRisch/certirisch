import Risch.AlgC.M2.RB.OrdKMain

/-!
# ADR 0058 part B, B3: `ordRedK`'s soundness, the order bounds and the assembly

Milestone 1's `hge_inf`, `hge_off`, `lift_witness`, `hroots_unram`, `hge_fib` and `ordRed_sound` over
`K`, on the lifted support (`OrdKMain.lean`): the system is milestone 1's on `liftS R s`, and the
reduced data are read through `σ₀`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

section Sound

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgSK : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- The lifted `f` keeps its degree (its leading coefficient is an `R`-unit). -/
lemma natDegree_liftP_f (f : Poly K) (hlc : pUnitK R (f.coeff f.natDegree) = true) :
    (liftP R f).natDegree = f.natDegree := by
  apply natDegree_liftP R (res_zero_of_realizes R hR)
  simp only [pUnitK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hlc
  exact hlc.2

/-- **At `∞`.** -/
theorem hge_infK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (v : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length → ZMod R.p) (hv0 : v ≠ 0) :
    ordK C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N)) none +
        (((N • redDivσ σ₀ C f D) none : ℤ) : WithTop ℤ) ≤
      ordK C.n (redPolyσ σ₀ (CPolynomial.toPoly f))
        (Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v) none := by
  classical
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hdF : (liftP R f).natDegree = f.natDegree := natDegree_liftP_f R hR f hlc
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hFdeg : (redPolyσ σ₀ (CPolynomial.toPoly f)).natDegree = f.natDegree := by
    rw [natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : redPolyσ σ₀ (CPolynomial.toPoly f) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hFdeg
    rw [← hFdeg, Nat.gcd_zero_right] at hgcd
    omega
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k.2)).1
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv0
  have hmem₀ := (Risch.AlgC.M1.mem_ordUnknowns C.n (liftP R f).natDegree hn (liftS R s) m N _ _).1
    (show (((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j₀).1, ((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j₀).2) ∈ (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) from List.get_mem _ _)
  have htop : 0 ≤ topW C.n (liftS R s) m N := by
    obtain ⟨-, h0, -⟩ := hmem₀
    have : (0 : ℤ) ≤ ((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j₀).1 * (liftP R f).natDegree := by positivity
    linarith
  set M := (topW C.n (liftS R s) m N).toNat with hM
  have hMeq : (M : ℤ) = topW C.n (liftS R s) m N := Int.toNat_of_nonneg htop
  have hw : ∀ k : Fin C.n, Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v k ≠ 0 →
      C.n * (Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v k).natDegree + (k : ℕ) * (redPolyσ σ₀ (CPolynomial.toPoly f)).natDegree ≤ M := by
    intro k hk
    rw [Risch.AlgC.M1.natDegree_bK, hFdeg]
    have hb0 : bVec C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v k ≠ 0 := fun h0 => hk (by simp [Risch.AlgC.M1.bK, h0])
    have hmem := Risch.AlgC.M1.mem_of_coeff_bVec_ne C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v k _ (by
      rw [Ne, ← leadingCoeff_eq_zero] at hb0; exact hb0)
    obtain ⟨-, -, hle⟩ := (Risch.AlgC.M1.mem_ordUnknowns C.n (liftP R f).natDegree hn (liftS R s) m N _ _).1 hmem
    have hdFz : (((liftP R f).natDegree : ℕ) : ℤ) = (f.natDegree : ℤ) := by exact_mod_cast hdF
    rw [hdFz] at hle
    have : ((C.n * (bVec C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v k).natDegree + (k : ℕ) * f.natDegree : ℕ) : ℤ) ≤ M := by
      push_cast; rw [hMeq]; linarith
    exact_mod_cast this
  have hge := ordK_inf_ge_of_weight C.n hnK _ hF0 (by rw [hFdeg]; exact hgcd) (Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v) M hw
  set S' : ℕ := ((List.range (liftS R s).fins.length).map fun i =>
      ((denExp (liftS R s) m N).getD i 0 * (((liftS R s).fins.getD i default).π.natDegree) : ℕ)).sum with hS
  have hSz : (S' : ℤ) = ((List.range (liftS R s).fins.length).map fun i =>
      (((denExp (liftS R s) m N).getD i 0 * (((liftS R s).fins.getD i default).π.natDegree) : ℕ) : ℤ)).sum := by
    rw [hS, Nat.cast_list_sum, List.map_map]; rfl
  have htopW : topW C.n (liftS R s) m N = (C.n : ℤ) * S' - N * m.inf.getD 0 0 := by
    rw [topW, hSz]
  have key : -((C.n * S' : ℕ) : ℤ) + (N : ℤ) * m.inf.getD 0 0 = -(M : ℤ) := by
    rw [hMeq, htopW]; push_cast; ring
  rw [ordK_cstK_inf _ _ _ (qBarK_monic R hR s f hsep hπm m N).ne_zero,
    natDegree_qBarK R hR s f hsep hπm m N,
    Finsupp.smul_apply, redDiv_noneK R hR C f hf hgcd gw hp5 B mc Bi mci s hsF m hm hsep D hD,
    nsmul_eq_mul, ← hS]
  refine le_trans (le_of_eq ?_) hge
  rw [← WithTop.coe_add]
  exact congrArg _ (by push_cast at key ⊢; linarith)

/-- **Off the fibres.** -/
theorem hge_offK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hsep : SepRedK R σ₀ s f)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ)
    (v : Fin (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).length → ZMod R.p) (x y : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    ordK C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (cstK C.n (qBarK R (σ₀ := σ₀) s m N))
        (some (x, y)) + (((N • redDivσ σ₀ C f D) (some (x, y)) : ℤ) : WithTop ℤ) ≤
      ordK C.n (redPolyσ σ₀ (CPolynomial.toPoly f))
        (Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v) (some (x, y)) := by
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k.2)).1
  rw [Finsupp.smul_apply, redDiv_offK R hR C f hf gw hp5 B mc Bi mci s hsF m hsep D hD x y hx, smul_zero,
    ordK_cstK_aff _ hn _ _ (qBarK_monic R hR s f hsep hπm m N).ne_zero, oqZ,
    rootMult_qBarK_off R s m N x hx]
  simp only [mul_zero, ite_self, Nat.cast_zero, Int.cast_zero, WithTop.coe_zero, add_zero]
  exact ordK_aff_nonneg _ _ _ _ _

/-- **The witness at a lifted point.** -/
theorem lift_witnessK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : HintK R s)
    (fw : FibreWK K W) (hfw : fw ∈ s.fins) (j : Fin fw.places.length)
    (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : Risch.GC.K.PlaceIs C (fw.places.get j) v.asIdeal) (ξ η : 𝕂)
    (hP : OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η))) :
    ∃ θ : 𝓀[𝕂], oEv θ (oRedP R.p (liftP R (fw.places.get j).μ)) = 0 ∧
      oEv θ ((oRedP R.p (liftP R (fw.places.get j).α)).modByMonic (oRedP R.p (liftP R (fw.places.get j).μ))) =
        Risch.JacK.rd ξ ∧
      oEv θ (oRedP R.p (liftP R (lget (fw.places.get j).ys 0))) = Risch.JacK.rd η := by
  have hfib := hsF.fibs fw hfw
  set w := fw.places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w (List.get_mem _ _)
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨θ, hθ, he⟩ := (overPl_iff_root_ofσ (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF fw hfw w
    (List.get_mem _ _) v hv _).1 hP
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hθ1 : ‖θ‖ ≤ 1 := norm_le_one_of_rootσ R hR _ hμm hμi θ hθ
  have hφ : oEv (Risch.JacK.rd θ) (oRedP R.p (liftP R w.μ)) = 0 := by
    rw [oEv_oRedPK R hR _ hμi, ← rd_aevalσ R hR _ hμi θ hθ1, hθ, rd_zero]
  refine ⟨Risch.JacK.rd θ, hφ, ?_, ?_⟩
  · rw [Risch.AlgC.M1.φ_modByMonic _ _ _ (oRedP_liftP_monic R hR _ hμm).1 hφ, oEv_oRedPK R hR _ hαi,
      ← rd_aevalσ R hR _ hαi θ hθ1]
  · rw [oEv_oRedPK R hR _ hyi, ← rd_aevalσ R hR _ hyi θ hθ1]

/-- **On an unramified fibre, `ȳ₀` vanishes at no root of `μ̄`.** -/
theorem hroots_unramK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hint : HintK R s)
    (hsep : SepRedK R σ₀ s f) (fw : FibreWK K W) (hfw : fw ∈ s.fins)
    (hcop : IsCoprime (redPolyσ σ₀ (CPolynomial.toPoly fw.π)) (redPolyσ σ₀ (CPolynomial.toPoly f)))
    (j : Fin fw.places.length) (t : 𝓀[𝕂]) (ht : oEv t (oRedP R.p (liftP R (fw.places.get j).μ)) = 0) :
    oEv t (oRedP R.p (liftP R (lget (fw.places.get j).ys 0))) ≠ 0 := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hfib := hsF.fibs fw hfw
  set w := fw.places.get j with hw
  obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w (List.get_mem _ _)
  have pc := Risch.GC.K.placeCheck_of ((checkFibre_spec hfib).1 w (List.get_mem _ _))
  have hμm : (CPolynomial.toPoly w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  set G := toKKσ (embσ σ₀) (CPolynomial.toPoly w.μ) with hG
  have hGm : G.Monic := hμm.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKKσ σ₀ _ (qInt_toPolyσ R hR _ hμi)
  have hGr : ∀ θ ∈ G.roots, ‖θ‖ ≤ 1 := fun θ hθ => by
    rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hθ
    exact norm_le_one_of_rootσ R hR _ hμm hμi θ hθ
  have htr : t ∈ (Risch.JacK.redP G).roots := by
    have hne : Risch.JacK.redP G ≠ 0 := by
      rw [Risch.AlgC.M1.redP_prod G hGm hGi hGr]
      exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
    rw [mem_roots hne, IsRoot]
    rw [oEv_oRedPK R hR _ hμi] at ht
    exact ht
  rw [Risch.AlgC.M1.roots_redP G hGm hGi hGr] at htr
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 htr
  have hθ0 : (CPolynomial.toPoly w.μ).eval₂ (embσ σ₀) θ = 0 := by
    rw [mem_roots hGm.ne_zero, IsRoot, hG, toKKσ, eval_map] at hθ; exact hθ
  have hθ1 := hGr θ hθ
  obtain ⟨v, hv⟩ := exists_place_listedK C _ _ hsF.fin fw hfib
    (pi_monic_irrK C (by omega) s hsF fw hfw).2.ne_zero j
  have hov : OverPlσ (embσ σ₀) C f (.inl v) (some ((CPolynomial.toPoly w.α).eval₂ (embσ σ₀) θ,
      (CPolynomial.toPoly (lget w.ys 0)).eval₂ (embσ σ₀) θ)) :=
    (overPl_iff_root_ofσ (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF fw hfw w (List.get_mem _ _) v hv _).2
      ⟨θ, hθ0, rfl⟩
  obtain ⟨ξ', η', he, hπ', hη'⟩ := pt_of_overPlK (embσ σ₀) C f hf gw hgw _ _ _ _ s hsF fw hfw j v hv _ hov
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨hξe, hηe⟩ := he
  obtain ⟨hξ1', -, hroot, hred⟩ := red_pt_factsσ R hR C.n hn f hfi _
    (pi_monic_irrK C (by omega) s hsF fw hfw).1 (hsep.1 _ hfw) ξ' η' hπ' hη'
  rw [oEv_oRedPK R hR _ hyi, ← rd_aevalσ R hR _ hyi θ hθ1, hηe]
  intro h0
  rw [h0, zero_pow (by omega)] at hred
  obtain ⟨u, v', huv⟩ := hcop
  have := congrArg (eval (Risch.JacK.rd ξ')) huv
  rw [eval_add, eval_mul, eval_mul, hroot, ← hred, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

end Sound

end Risch.AlgC.M2
