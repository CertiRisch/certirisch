import Risch.AlgC.M2.RB.OrdKFib
import Risch.AlgC.M2.Bases
import Risch.AlgC.M2.ExpBC

/-!
# ADR 0058 part B, B3: M2-S10sK `ordRedK_sound`

The order search over `K` is sound: an answer `N` has `N·D̄` principal on the reduced curve.
Milestone 1's `ordRed_sound` (`OrdRedFib.lean`) over `K`, on the lifted support (`OrdKMain.lean`,
`OrdKSound.lean`, `OrdKFib.lean`). The base-change hypothesis gives `gcd(n, deg f) = 1`
(`gcd_of_baseChange`), which is what milestone 1's proof reads from `superM1 C`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain
open Risch.AlgC.M1 (oRedP oRedQ oEv oEv_apply oInv rowsAll rowsUnram rowsRam ordUnknowns denExp
  ordSearch solvableN bVec topW ceilPos superM1)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- On the base change of a `superM1` curve, `gcd(n, deg f) = 1`. -/
lemma gcd_of_baseChange (C₀ : Curve) (hS : superM1 C₀ = true) (C : Curve K) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) : Nat.gcd C.n f.natDegree = 1 := by
  subst hC
  obtain ⟨f0, hf0, -⟩ := Risch.AlgC.M1.squarefree_of_superM1 hS
  have hfK := cb_superF_bc K C₀ hf0
  have hff : f = mapP (K := K) f0 := Option.some.inj (hf.symm.trans hfK)
  have hdeg : f.natDegree = f0.natDegree := by
    rw [hff, CPolynomial.natDegree_toPoly (mapP f0), ebc_toPoly_mapP, Polynomial.natDegree_map,
      ← CPolynomial.natDegree_toPoly]
  have h' := hS
  simp only [superM1, inScope5, hf0, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  rw [hdeg]
  exact h'.1.1

/-- **The core** (milestone 1's `ordRed_sound` over `K`, with `gcd(n, deg f) = 1` for `superM1`). -/
theorem ordRedK_sound_core {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : GoodWK K) (R : DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : goodRed5K R C.n f gw = true)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hsep : SepRedK R σ s f)
    (fuel N : ℕ) (hN : ordRedK R C s m fuel = some N)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    1 ≤ N ∧ LinEqK C.n (redPolyσ σ (CPolynomial.toPoly f)) (N • redDivσ σ C f D) 0 := by
  classical
  let _ : Algebra (ZMod R.p) 𝓀[PadicAlgCl R.p] := Risch.JacK.zmodK.toAlgebra
  have hgw := bezout_of_goodRed5K hp5
  obtain ⟨hmod, hfi, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hn2 := two_le_n_of_superFK hf
  have hn : 0 < C.n := by omega
  have hnK : ((C.n : ℕ) : 𝓀[PadicAlgCl R.p]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hπm : ∀ k : Fin s.fins.length, (CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic :=
    fun k => (pi_monic_irrK C (by omega) s hs _ (List.getElem_mem k.2)).1
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hFdeg : (redPolyσ σ (CPolynomial.toPoly f)).natDegree = f.natDegree := by
    rw [natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : redPolyσ σ (CPolynomial.toPoly f) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hFdeg
    rw [← hFdeg, Nat.gcd_zero_right] at hgcd
    omega
  -- the search's answer
  have hpr : R.p.Prime := Fact.out
  simp only [ordRedK, dif_pos hpr, hf] at hN
  obtain ⟨hN1, -, hsolv⟩ := Risch.AlgC.M1.ordSearch_some R.p _ (liftP R f) (liftS R s) m fuel 1 N hN
  refine ⟨hN1, ?_⟩
  unfold solvableN at hsolv
  obtain ⟨v, hv0, hrows⟩ := Risch.AlgC.M1.exists_kernel_rows _ _ hsolv
  refine ⟨Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v,
    qBarK R (σ₀ := σ) s m N, ?_⟩
  rw [sub_zero]
  have hbK : Risch.AlgC.M1.bK C.n (ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N) v ≠ 0 := by
    intro h0
    apply Risch.AlgC.M1.bVec_ne_zero C.n _ (Risch.AlgC.M1.ordUnknowns_nodup _ _ _ _ _) (fun j =>
      ((Risch.AlgC.M1.mem_ordUnknowns C.n (liftP R f).natDegree hn (liftS R s) m N _ _).1
        (show (((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).1,
          ((ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N).get j).2) ∈
            ordUnknowns C.n (liftP R f).natDegree (liftS R s) m N from List.get_mem _ _)).1) v hv0
    funext k
    have := congrFun h0 k
    simp only [Risch.AlgC.M1.bK, Pi.zero_apply] at this
    exact (Polynomial.map_eq_zero_iff (algebraMap (ZMod R.p) 𝓀[PadicAlgCl R.p]).injective).1 this
  apply Risch.AlgC.M1.prinK_of_ge C.n hn hnK _ _ _ _ (qBarK_monic R hR s f hsep hπm m N).ne_zero
    (nrmK_ne_zero_of_ne C.n hnK _ hF0 (by rw [hFdeg]; exact hgcd) _ hbK)
  · intro P hP
    have hP' : redDivσ σ C f D P ≠ 0 := by
      intro h0; apply hP; rw [Finsupp.smul_apply, h0, smul_zero]
    obtain ⟨u, -, hne⟩ := exists_ptsRed_neσ σ C f D P hP'
    exact ptsRed_onCurveσ σ C f hf gw hgw (qInt_toPolyσ R hR f hfi) u P hne
  · rw [degK_nsmul, redDiv_deg_of σ C f hf gw hgw hgcd _ _ _ _ s m hs hm D (fun u => congrFun hD u)]
    simp only [degWK] at hdeg
    rw [hdeg, mul_zero]
  · intro P hP
    rcases P with _ | ⟨x, y⟩
    · exact hge_infK R hR C f hf hgcd gw hp5 B mc Bi mci s hs m hm hsep D hD N v hv0
    · by_cases hk : ∃ k : Fin s.fins.length,
          (redPolyσ σ (CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0
      · obtain ⟨k, hk⟩ := hk
        exact hge_fibK R hR C f hf hgcd gw hp5 B mc Bi mci s hs m hm hint hsep D hD N v hrows x y hP k hk
      · push Not at hk
        exact hge_offK R hR C f hf gw hp5 B mc Bi mci s hs m hsep D hD N v x y hk

/-- **M2-S10sK (new; H-2, `ordRed_sound` over `K`).** The order search over `K` is sound: an answer `N`
has `N·D̄` principal on the reduced curve (`σ`'s reduction). Hypotheses: M1-S10s's, over `K`, with
part A's `hK` (A1) and `SuppFacts` (A2); `C` the base change of a `superM1` curve (review 2's M-1:
`checkSuppP` implies `superM1`, which `SuppFacts` does not carry). -/
theorem ordRedK_sound {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
    (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange K)
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (hint : HintK R s) (hsep : SepRedK R σ s f)
    (fuel N : ℕ) (hN : ordRedK R C s m fuel = some N)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) :
    1 ≤ N ∧ LinEqK C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.G5.K.redDivσ σ C f D) 0 :=
  ordRedK_sound_core S C f hf (gcd_of_baseChange C₀ hS C hC f hf) gw R σ hR hp5 B mc Bi mci s hs m hm
    hdeg hint hsep fuel N hN D hD

end Risch.AlgC.M2
