import Risch.AlgC.M3.TorK3b
import Risch.AlgC.M3.NonTorsTexts3
import Risch.AlgC.M2.TorBK
import Risch.AlgC.M3.ResDivSupp3
import Risch.AlgC.M3.PrimeB3
import Risch.AlgC.M3.NonWeier3
import Risch.AlgC.M3.RedDegQ3

/-!
# ADR 0060 stage S4: TD-S on K1 over `K` (`torsion_iff_red_bK3`), verbatim

Milestone 2's `torsion_iff_red_bK` with no `gcd`, and no certificate checker: F-S2 on K1
(`nontorsion_redσ3_core`), milestone 2's support extension and place producers
(`witnessExt_holds_Fσ`, `exists_placeW_disc_of_ofK`; their unused `gcd` binders dropped, §11o), the certificate data's facts (`exists_cert3`) and the
non-torsion conclusion (`checkK5_sound3`, through Theorem K′ with M3-S7). `deg f ≥ 1` from `1 ≤ kumGenus`.
`torsion_iff_red_b3` is its `K = ℚ` case (milestone 2's `tora_Q` mapping; `checkSuppP3_facts`, `basePt3_sound`).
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
      witnessExt_holds_Fσ C f hf gw hgw B mc' Bi mci xA yA hyA hon
        (fun hB hspan π hπm hπ hπf v hv N₀ =>
          exists_placeW_of_ofK C f hf gw hgw hB hspan π hπm hπ hπf v hv hZ N₀)
        (fun hB hspan R' _ σ' hR' gw' hp5' xA' yA' hA' hx' hy' v hV' π hπm hπ hv N₀ =>
          exists_placeW_disc_of_ofK R' hR' C f hf gw' (bezout_of_goodRed5K hp5') hB hspan hp5'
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

section
namespace Risch.AlgC.M1
open CompPoly Risch.GC Risch.G5 Risch.GCInt IsDedekindDomain
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl
/-- **M3-K1-torsion_iff_red_b (`torsion_iff_red_b`; source: M1-S12ᵇ [TD-S on 'S1b']).** Generated K1 text (ADR 0060 part 2). -/
theorem torsion_iff_red_b3 (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (x₀ y₀ : ℚ) (hA : Risch.AlgC.M3.basePt3 C = some (x₀, y₀)) (p : ℕ) [Fact p.Prime]
    (hp5 : goodRed5 p C.n f gw = true) (hx : pInt p x₀ = true) (hy : pUnit p y₀ = true)
    (hL : ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true)
    (s : WSupp) (hs : checkSuppP3 C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : Risch.AlgC.M3.LinEqK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (N • Risch.AlgC.M3.redDiv3 (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨N, hN, a, ha⟩
  · rintro ⟨k, hk, a, hka⟩
    obtain ⟨hn2, hg, -⟩ := Risch.AlgC.M2.kumSqf_shape h hf
    obtain ⟨hon', -, -⟩ := Risch.AlgC.M3.basePt3_sound C f hf x₀ y₀ hA
    have hσ := Risch.K0.G5C.realizes_alg (p := p)
    have hp5Q : Risch.GC.K.goodRed5K (Risch.K0.G5C.Rp p) C.n f ⟨gw.s, gw.t⟩ = true :=
      (Risch.K0.G5C.goodRed5K_eq C.n f gw).trans hp5
    have hxQ : Risch.GC.K.pIntK (Risch.K0.G5C.Rp p) x₀ = true := (Risch.K0.G5C.pIntK_eq _).trans hx
    have hyQ : Risch.GC.K.pUnitK (Risch.K0.G5C.Rp p) y₀ = true := (Risch.K0.G5C.pUnitK_eq _).trans hy
    have hLQ : ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
        ∃ L, Risch.GC.K.leftInvPK (Risch.K0.G5C.Rp p) L (Risch.GC.K.taylorMK C.n f x₀ y₀ d) d = true := by
      intro d hd1 hdg
      obtain ⟨L, hL'⟩ := hL d hd1 hdg
      exact ⟨L, by rw [Risch.K0.G5C.leftInvPK_eq, Risch.K0.G5C.taylorMK_eq]; exact hL'⟩
    have hsQ := Risch.GC.suppFacts_toK C (Risch.AlgC.M3.checkSuppP3_facts hs)
    have hmQ : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK s) m = true :=
      (Risch.GC.K.checkMults_toK s m).trans hm
    have hdegQ : Risch.AlgC.M2.degWK (Risch.GC.K.WSupp.toK s) m = 0 := by
      rw [← hdeg]
      simp only [Risch.AlgC.M2.degWK, Risch.GC.K.degEK, degW, degE, Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK,
        List.zip_map_left, List.flatMap_map, List.map_map, Function.comp_def, Risch.GC.K.PlaceW.toK]
      congr 2
      · refine List.flatMap_congr fun fm _ => ?_
        simp only [Prod.map_fst, Prod.map_snd, id, Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map,
          Function.comp_def, Prod.map, Risch.GC.K.PlaceW.toK]
    have hDQ : ⇑D = Risch.GC.K.wdivFun C (Risch.GC.K.WSupp.toK s) m := by
      rw [Risch.K0.Wrap.wdivFun_eq]; exact hD
    have hredQ : Risch.AlgC.M3.LinEqK3 C.n (Risch.G5.K.redPolyσ (algebraMap ℚ ℚ_[p]) (CPolynomial.toPoly f))
        (N • Risch.AlgC.M3.redDivσ3 (algebraMap ℚ ℚ_[p]) C f D) 0 := by
      erw [Risch.K0.G5C.redPolyσ_eq (p := p), Risch.AlgC.M3.redDivσ3_eq (p := p)]; exact hred
    have bK := Risch.AlgC.M2.torsion_iff_red_bK3 (Algebra.IsAlgebraic.of_finite ℚ ℚ) Risch.GC.K.irrQZ C f hf hg
      ⟨gw.s, gw.t⟩ hgw x₀ y₀ hon' (Risch.K0.G5C.Rp p) (algebraMap ℚ ℚ_[p]) hσ hp5Q hxQ hyQ hLQ _ _ _ _ _ hsQ m
      hmQ hdegQ D hDQ N hN hredQ
    obtain ⟨b, hb⟩ := bK.2 ⟨k, hk, a, (Risch.K0.Wrap.PrincipalRel_iff C _ _ _).2 hka⟩
    exact ⟨b, (Risch.K0.Wrap.PrincipalRel_iff C _ _ _).1 hb⟩
end Risch.AlgC.M1
end
