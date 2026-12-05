import Risch.AlgC.M3.TorK3b
import Risch.AlgC.M3.Prod3
import Risch.AlgC.M3.NonTorsTexts3
import Risch.AlgC.M2.TorBK

/-!
# ADR 0060 stage S4: TD-S on K1 over `K` (`torsion_iff_red_bK3`), verbatim

Milestone 2's `torsion_iff_red_bK` with no `gcd`, and no certificate checker: F-S2 on K1
(`nontorsion_redσ3_core`), the support extension and place producers without their unused `gcd` binder
(`witnessExt_holds_Fσ3`, `exists_placeW_disc_of_ofK3`), the certificate data's facts (`exists_cert3`) and the
non-torsion conclusion (`checkK5_sound3`, through Theorem K′ with M3-S7). `deg f ≥ 1` from `1 ≤ kumGenus`.
-/

section
namespace Risch.AlgC.M2
open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5.K IsDedekindDomain
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
/-- **M3-K1-torsion_iff_red_bK (`torsion_iff_red_bK`; source: M1-S12ᵇK [new; the lemma step a3 applies]).** Generated K1 text (ADR 0060 part 2). -/
theorem torsion_iff_red_bK3 (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hg : 1 ≤ kumGenus C.n f.natDegree) (gw : Risch.GC.K.GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (xA yA : K) (hA : yA ^ C.n = f.eval xA)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hx : Risch.GC.K.pIntK R xA = true)
    (hy : Risch.GC.K.pUnitK R yA = true)
    (hL : ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
      ∃ L, Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK C.n f xA yA d) d = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : Risch.AlgC.M3.LinEqK3 C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDivσ3 σ C f D) 0) :
    (∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨N, hN, a, ha⟩
  · rintro ⟨k, hk, a, hka⟩
    by_contra hNo
    push Not at hNo
    have hn2 : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
    have hdeg1 : 1 ≤ f.natDegree := by
      rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
      · rw [h0] at hg
        have : kumGenus C.n 0 = 0 := by
          simp only [kumGenus, Nat.gcd_zero_right]; omega
        omega
      · exact h0
    have hon : yA ^ C.n = (CPolynomial.toPoly f).eval xA := by rw [hA, CPolynomial.eval_toPoly]
    have hyA : yA ≠ 0 := by
      intro h0
      have := norm_sigma_eq_one R hR hy
      rw [h0, map_zero, norm_zero] at this
      exact zero_ne_one this
    set mc' := mcTake C.n mc
    have hsF : Risch.GC.K.SuppFacts S C B mc' Bi mci s := suppFacts_mcTake hs
    have hdeg₀ : Risch.AlgC.M3.degK3 (Risch.AlgC.M3.redDivσ3 σ C f D) = 0 := by
      rw [Risch.G5.K.redDiv_deg_of3 σ C f hf gw hgw B mc' Bi mci s m hsF hm D (fun v => congrFun hD v)]
      simpa [degWK] using hdeg
    obtain ⟨vA, E, d, a', hd1, hdg, hvA, hE0, hEA, hEinf, hprin, hredE⟩ :=
      Risch.G5.K.nontorsion_redσ3_core R hR hK C f hf gw hdeg1 hgw hp5 xA yA hon hx hy hL D hdeg₀ N hred hNo
    have hvA' : OverPlσ (embσ σ) C f (.inl vA) (some (embσ σ xA, embσ σ yA)) :=
      (Risch.AlgC.M3.overPlσ3_inl_iff (embσ σ) C f (.inl vA) _).1 hvA
    have hx' : ‖embσ σ xA‖ ≤ 1 := by rw [norm_embσ]; exact (hR.isInt_iff _).1 hx
    set V : Finset (HeightOneSpectrum (Risch.GC.K.OC C)) :=
      insert vA (E.support.preimage Sum.inl Sum.inl_injective.injOn) with hVdef
    have hV : ∀ v ∈ V, ∀ P, OverPlσ (embσ σ) C f (.inl v) P → G5.redPt P = ptBarσ σ xA yA := by
      intro v hv P hP
      rcases P with _ | ⟨ξ, η⟩
      · exact absurd hP (by simp [OverPlσ])
      have hP3 : Risch.AlgC.M3.OverPlσ3 (embσ σ) C f (.inl v) (.inl (ξ, η)) :=
        (Risch.AlgC.M3.overPlσ3_inl_iff (embσ σ) C f (.inl v) (ξ, η)).2 hP
      have h3 : Risch.AlgC.M3.redPt3 C.n f.natDegree (.inl (ξ, η)) = Risch.AlgC.M3.ptBarσ3 σ xA yA := by
        rcases Finset.mem_insert.1 hv with rfl | hv'
        · rw [Risch.G5.K.overPl_rat_eqσ3 C hf gw hgw (embσ σ) v xA yA hvA _ hP3]
          simp only [Risch.AlgC.M3.redPt3, hx', if_true, Risch.AlgC.M3.ptBarσ3]
          rfl
        · have hE : E (.inl v) ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_preimage.1 hv')
          exact Risch.G5.K.redPt3_eq_of_redDiv σ C hf gw hgw E hE0 d _ hredE (.inl v) hE _ hP3
      simp only [Risch.AlgC.M3.redPt3, Risch.AlgC.M3.ptBarσ3] at h3
      split_ifs at h3 with hξ
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at h3
        simp only [G5.redPt, hξ, if_true, ptBarσ, h3.1, h3.2]
    have hZ : ∀ m' : Poly K, (CPolynomial.toPoly m').Monic → Irreducible (CPolynomial.toPoly m') →
        ∃ c : W, S.check m' c = true := fun m' hmon hirr =>
      ⟨S.produce m', S.complete m' (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr⟩
    obtain ⟨r₁, ext, hS, hlist, hAw⟩ :=
      witnessExt_holds_Fσ3 C f hf gw hgw B mc' Bi mci xA yA hyA hon
        (fun hB hspan π hπm hπ hπf v hv N₀ =>
          exists_placeW_of_ofK C f hf gw hgw hB hspan π hπm hπ hπf v hv hZ N₀)
        (fun hB hspan R' _ σ' hR' gw' hp5' xA' yA' hA' hx' hy' v hV' π hπm hπ hv N₀ =>
          exists_placeW_disc_of_ofK3 R' hR' C f hf gw' (bezout_of_goodRed5K hp5') hB hspan hp5'
            xA' yA' hA' hx' hy' v hV' π hπm hπ hv hZ N₀)
        R σ hR gw hp5 hx hy s hsF V hV
    obtain ⟨iA, jA, hiA, hjA, hPlA, hμA, heA, hratA⟩ := hAw vA (Finset.mem_insert_self _ _) hvA'
    obtain ⟨L, hL'⟩ := hL d hd1 hdg
    have hone : mc'.one.length ≤ C.n := by simp [mc', mcTake]
    obtain ⟨c, ⟨hold, -, hpc, hAc, hEc, hdisc, hdc, hDA, hprinc, hLc⟩, hc'⟩ :=
      exists_cert3 S R hR (⟨C, B, mc', Bi, mci, s, m⟩ : Risch.GC.K.TorInput5K K W)
        f hf gw hp5 hsF hone hm xA yA hyA hx hy d hd1 L hL' N hN D hD vA E a' hE0 hEA hEinf hprin
        hredE r₁ ext hS
        (fun v hv => hlist v (Finset.mem_insert_of_mem (Finset.mem_preimage.2
          (Finsupp.mem_support_iff.2 hv))))
        iA jA hiA hjA hPlA hμA heA hratA
    exact checkK5_sound3 R σ hR _ c hc' f hf hdeg1 hold hpc hAc hEc hdisc hdc hDA hprinc hLc ⟨k, hk, k • D, a,
      by funext P; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, hD], hka⟩
end Risch.AlgC.M2
end
