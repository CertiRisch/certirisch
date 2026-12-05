import Risch.AlgC.M3.OrdInf3
import Risch.AlgC.M3.OrdFib3
import Risch.AlgC.M3.PrinGe3
import Risch.AlgC.M3.NonTors3b
import Risch.AlgC.M2.RB.OrdKThm

/-!
# ADR 0060 stage S5a: `ordRedK_sound3`'s core

`ordRedK_sound3_core`: an answer `N` of `ordRedK3` makes `N·D̄` principal on the reduced K1 curve (`PtK3`): the
search's kernel vector `v` gives `b̄ = bK v` and `q̄`; `prinK3_of_ge` with the bounds at affine points over the
fibres (`hge_fib3`), off them (`hge_off3`) and at the points at infinity (`hge_inf3`). The precision at infinity
`r' < #ys` is a hypothesis here (§11r, for the lead).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued Risch.AlgC.M2
open Risch.AlgC.M1 (oEv oRedP rowsAll denExp)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : Risch.AlgC.IrrCertSystem K W}

/-- On the base change of a `kumSqf` curve, `deg f ≥ 1` (genus `≥ 1`). -/
lemma one_le_deg_of_kumSqf (C₀ : Curve) (hS : kumSqf C₀ = true) (C : Curve K) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) : 1 ≤ f.natDegree := by
  subst hC
  unfold kumSqf at hS
  split at hS
  · rename_i T hT
    have hfK := cb_superF_bc K C₀ hT
    have hff : f = mapP (K := K) T := Option.some.inj (hf.symm.trans hfK)
    have hdeg : f.natDegree = T.natDegree := by
      rw [hff, CPolynomial.natDegree_toPoly (mapP T), ebc_toPoly_mapP, Polynomial.natDegree_map,
        ← CPolynomial.natDegree_toPoly]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
    rw [hdeg]
    by_contra h0
    push Not at h0
    have : T.natDegree = 0 := by omega
    rw [this, kumGenus, Nat.gcd_zero_right] at hS
    have : (C₀.n - 1) * (0 - 1) + 1 - C₀.n = 0 := by simp; omega
    omega
  · exact absurd hS (by simp)

omit [CharZero K] in
lemma degK3_nsmul {L : Type*} (N : ℕ) (D : PtK3 L →₀ ℤ) : degK3 (N • D) = N * degK3 D := by
  induction N with
  | zero => simp [degK3]
  | succ k ih => rw [succ_nsmul, degK3_add, ih]; push_cast; ring

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

noncomputable local instance zmodAlgOS3 : Algebra (ZMod R.p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

include hR

/-- **`ordRedK_sound3`'s core** (with `r' < #ys` at every place at infinity). -/
theorem ordRedK_sound3_core (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hdeg1 : 1 ≤ f.natDegree) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hdeg : Risch.AlgC.M2.degWK s m = 0) (hint : HintK R s) (hinf : HintInfK R C s) (hsep : SepRedK R σ₀ s f)
    (hlen : ∀ w ∈ s.inf.places, (infArith C.n f.natDegree).2.2.2 < w.ys.length)
    (fuel N : ℕ) (hN : ordRedK3 R C s m fuel = some N)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    1 ≤ N ∧ LinEqK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (N • redDivσ3 σ₀ C f D) 0 := by
  classical
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irrK C (by omega) s hsF _ (List.getElem_mem k.2)).1
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hFdeg : (redPolyσ σ₀ (CPolynomial.toPoly f)).natDegree = f.natDegree := by
    rw [natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : redPolyσ σ₀ (CPolynomial.toPoly f) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hFdeg; omega
  -- the search's answer
  have hpr : R.p.Prime := Fact.out
  simp only [ordRedK3, dif_pos hpr, hf] at hN
  obtain ⟨hN1, -, hsolv⟩ := ordSearch3_some R.p _ (liftP R f) (liftS3 R s) m fuel 1 N hN
  refine ⟨hN1, ?_⟩
  unfold solvableN3 at hsolv
  dsimp only at hsolv
  obtain ⟨v, hv0, hrows⟩ := Risch.AlgC.M1.exists_kernel_rows _ _ hsolv
  have hUmem : ∀ kl ∈ ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N, kl.1 < C.n :=
    fun kl hkl => (mem_ordUnknowns3 C.n _ _ m N _ _ hkl).1
  have hnd := ordUnknowns3_nodup C.n (liftP R f).natDegree (liftS3 R s) m N
  have hinfP := fun (u : 𝓀[𝕂]) (hu : onCurveK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) (.inr u)) =>
    hge_inf3 R hR C f hf gw hp5 B mc Bi mci s hsF m hm hsep D hD hinf hlen N v
      (fun ρ hρ => hrows ρ (List.mem_append_right _ hρ)) u hu
  generalize hUdef : ordUnknowns3 C.n (liftP R f).natDegree (liftS3 R s) m N = U
    at v hv0 hrows hUmem hnd hinfP
  have hrowsF : ∀ ρ ∈ rowsAll R.p C.n (oRedP R.p (liftP R f)) (liftS R s) m N U,
      ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0 := fun ρ hρ => hrows ρ (List.mem_append_left _ hρ)
  have hrowsI : ∀ ρ ∈ rowsInf3 R.p C.n (oRedP R.p (liftP R f)) (liftS3 R s) m N
      ((List.range (liftS3 R s).fins.length).map fun i =>
        ((denExp (liftS3 R s) m N).getD i 0 * (((liftS3 R s).fins.getD i default).π.natDegree) : ℕ)).sum U,
      ∑ j : Fin U.length, ρ.getD j.1 0 * v j = 0 := fun ρ hρ => hrows ρ (List.mem_append_right _ hρ)
  refine ⟨Risch.AlgC.M1.bK C.n U v, qBarK R (σ₀ := σ₀) s m N, ?_⟩
  rw [sub_zero]
  have hUn : ∀ j : Fin U.length, (U.get j).1 < C.n := fun j => hUmem _ (List.get_mem _ _)
  have hbK : Risch.AlgC.M1.bK C.n U v ≠ 0 := by
    intro h0
    apply Risch.AlgC.M1.bVec_ne_zero C.n U hnd hUn v hv0
    funext k
    have := congrFun h0 k
    simp only [Risch.AlgC.M1.bK, Pi.zero_apply] at this
    exact (Polynomial.map_eq_zero_iff (algebraMap (ZMod R.p) 𝓀[𝕂]).injective).1 this
  obtain ⟨a, ha, ha2⟩ := exists_simple_root_redσ3 R hR hp5 hdeg1
  apply prinK3_of_ge C.n hn2 hnK _ hF0 _ _ _ (qBarK_monic R hR s f hsep hπm m N).ne_zero
    (nrmK_ne_zero C.n (by omega) _ a ha ha2 _ hbK)
  · intro P hP
    have hP' : redDivσ3 σ₀ C f D P ≠ 0 := by
      intro h0; apply hP; rw [Finsupp.smul_apply, h0, smul_zero]
    obtain ⟨u, -, hne⟩ := Risch.G5.K.exists_ptsRed_neσ3 σ₀ C f D P hP'
    exact Risch.G5.K.ptsRed_onCurveσ3 σ₀ C f hf gw hgw (qInt_toPolyσ R hR f hfi) (norm_lc_toKKσ R hR C f gw hp5) u P hne
  · rw [degK3_nsmul, redDiv_deg_of3 σ₀ C f hf gw hgw _ _ _ _ s m hsF hm D (fun u => congrFun hD u)]
    simp only [Risch.AlgC.M2.degWK] at hdeg
    rw [hdeg, mul_zero]
  · intro P hP
    rcases P with ⟨x, y⟩ | u
    · by_cases hk : ∃ k : Fin s.fins.length,
          (redPolyσ σ₀ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0
      · obtain ⟨k, hk⟩ := hk
        exact hge_fib3 R hR C f hf gw hp5 B mc Bi mci s hsF m hm hint hsep D hD N U hUmem v hrowsF x y hP k hk
      · push Not at hk
        exact hge_off3 R hR C f hf gw hp5 B mc Bi mci s hsF m hsep D hD N U v x y hk
    · exact hinfP u hP

end

end Risch.AlgC.M3
