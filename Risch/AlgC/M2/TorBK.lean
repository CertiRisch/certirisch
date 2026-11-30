import Risch.AlgC.M2.Defs
import Risch.AlgC.M2.CertR
import Risch.AlgC.M2.Scale
import Risch.G5.K.WAssembly
import Risch.G5.K.PlaceWit
import Risch.G5.K.PlaceWitDisc
import Risch.G5.K.CompMath
import Risch.G5.K.CompPlace
import Risch.G5.K.CompDeg
import Risch.G5.K.RedDeg
import Risch.G5.K.PsiReg

/-!
# ADR 0058 part A, S3: M1-S12ᵇK, TD-S over `K` at a degree-1 prime (A.6, amendment A1)

`torsion_iff_red_bK`: M1-S12ᵇ's proof (`Risch/AlgC/M1/TorB.lean`) over `K`, through S2's ports:
`nontorsion_redσ` (F-S2's reduction steps; `hK`, amendment A1), the witness extension
`witnessExt_holds_Fσ` with the place producers `exists_placeW_of_ofK`, `exists_placeW_disc_of_ofK`
(the certificate system's completeness, `S.complete`), a passing certificate `exists_checkK5RestR` and its
soundness `checkK5_sound_ofR` at the given `R`, `σ` (`CertR`).

The support's `MaxCert` is used through `mcTake`, its coordinates of `1` cut to `n` entries: `OrderFacts`
reads only those (`suppFacts_mcTake`), and the certificate's completeness needs no more
(`checkPrin_complete_of`'s `hone`); the conclusion does not mention the `MaxCert`.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5.K IsDedekindDomain

section TDSK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- The `MaxCert` with the coordinates of `1` cut to `n` entries. -/
def mcTake (n : ℕ) (mc : Risch.GC.MaxCert K) : Risch.GC.MaxCert K := { mc with one := mc.one.take n }

lemma suppFacts_mcTake {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
    {B : Risch.GC.OrderBasis K} {mc : Risch.GC.MaxCert K} {Bi : Risch.GC.OrderBasis K}
    {mci : Risch.GC.MaxCert K} {s : Risch.GC.K.WSuppK K W}
    (h : Risch.GC.K.SuppFacts S C B mc Bi mci s) :
    Risch.GC.K.SuppFacts S C B (mcTake C.n mc) Bi mci s := by
  obtain ⟨⟨⟨hv, hl, hd, hmul, hone⟩, hdet⟩, hspan, hinf, hfibs, hfi, hpi, hdist⟩ := h
  refine ⟨⟨⟨hv, hl, hd, hmul, ?_⟩, hdet⟩, hspan, hinf, hfibs, hfi, hpi, hdist⟩
  rw [hone]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 3
  simp only [mcTake, lget, List.getD_eq_getElem?_getD, List.getElem?_take, hj, if_true]

/-- **M1-S12ᵇK (new; the lemma step a3 applies).** M1-S12ᵇ `torsion_iff_red_b` over `K`, at a
degree-1 prime `R` realized by `σ`, with a `K`-rational point `A = (x_A, y_A)` (route (a):
`(x₀, α)`): its text with ℚ's checks replaced by the generic ones (`goodRed5K`, `pIntK`/`pUnitK`,
`leftInvPK`, `checkSuppK`, `redPolyσ`/`redDivσ`). `superM1`'s shape conditions are `hgcd`, `hg`. -/
theorem torsion_iff_red_bK (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (hg : 1 ≤ supGenus C.n f.natDegree) (gw : Risch.GC.K.GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (xA yA : K) (hA : yA ^ C.n = f.eval xA)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hx : Risch.GC.K.pIntK R xA = true)
    (hy : Risch.GC.K.pUnitK R yA = true)
    (hL : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, Risch.GC.K.leftInvPK R L (Risch.GC.K.taylorMK C.n f xA yA d) d = true)
    (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K)
    (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.checkSuppK S C B mc Bi mci s = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.G5.K.redDivσ σ C f D) 0) :
    (∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨N, hN, a, ha⟩
  · rintro ⟨k, hk, a, hka⟩
    by_contra hNo
    push Not at hNo
    have hon : yA ^ C.n = (CPolynomial.toPoly f).eval xA := by rw [hA, CPolynomial.eval_toPoly]
    have hyA : yA ≠ 0 := by
      intro h0
      have := norm_sigma_eq_one R hR hy
      rw [h0, map_zero, norm_zero] at this
      exact zero_ne_one this
    set mc' := mcTake C.n mc
    have hsF : Risch.GC.K.SuppFacts S C B mc' Bi mci s :=
      suppFacts_mcTake (Risch.GC.K.checkSupp_facts (S := S) (C := C) hs)
    have hdeg₀ : degK (Risch.G5.K.redDivσ σ C f D) = 0 := by
      rw [redDiv_deg_of σ C f hf gw hgw hgcd B mc' Bi mci s m hsF hm D (fun v => congrFun hD v)]
      simpa [degWK] using hdeg
    obtain ⟨vA, E, d, a', hd1, hdg, hvA, hE0, hEA, hEinf, hprin, hredE⟩ :=
      nontorsion_redσ R hR hK C f hf gw hgw hp5 hgcd xA yA hon hx hy hL D hdeg₀ N hred hNo
    set V : Finset (HeightOneSpectrum (Risch.GC.K.OC C)) :=
      insert vA (E.support.preimage Sum.inl Sum.inl_injective.injOn) with hVdef
    have hV : ∀ v ∈ V, ∀ P, OverPlσ (embσ σ) C f (.inl v) P → redPt P = ptBarσ σ xA yA := by
      intro v hv P hP
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · rw [overPl_rat_eqσ C hf gw hgw (embσ σ) v xA yA hvA P hP]
        exact redPt_ptBarσ σ xA yA (norm_le_one_of_pIntσ R hR xA hx)
      · have hE : E (.inl v) ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_preimage.1 hv')
        exact redPt_eq_of_redDiv σ C hf gw hgw E hE0 d _ hredE (.inl v) hE P hP
    have hZ : ∀ m' : Poly K, (CPolynomial.toPoly m').Monic → Irreducible (CPolynomial.toPoly m') →
        ∃ c : W, S.check m' c = true := fun m' hmon hirr =>
      ⟨S.produce m', S.complete m' (by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon) hirr⟩
    obtain ⟨r₁, ext, hS, hlist, hAw⟩ :=
      witnessExt_holds_Fσ C f hf gw hgw B mc' hgcd Bi mci xA yA hyA hon
        (fun hB hspan π hπm hπ hπf v hv N₀ =>
          exists_placeW_of_ofK C f hf gw hgw hB hspan π hπm hπ hπf v hv hZ N₀)
        (fun hB hspan R' _ σ' hR' gw' hp5' xA' yA' hA' hx' hy' v hV' π hπm hπ hv N₀ =>
          exists_placeW_disc_of_ofK R' hR' C f hf gw' (bezout_of_goodRed5K hp5') hB hspan hp5' hgcd
            xA' yA' hA' hx' hy' v hV' π hπm hπ hv hZ N₀)
        R σ hR gw hp5 hx hy s hsF V hV
    obtain ⟨iA, jA, hiA, hjA, hPlA, hμA, heA, hratA⟩ := hAw vA (Finset.mem_insert_self _ _) hvA
    obtain ⟨L, hL'⟩ := hL d hd1 hdg
    have hone : mc'.one.length ≤ C.n := by simp [mc', mcTake]
    obtain ⟨c, hc, hc'⟩ := exists_checkK5RestR S R hR (⟨C, B, mc', Bi, mci, s, m⟩ : Risch.GC.K.TorInput5K K W)
      f hf gw hp5 hgcd hsF hone hm xA yA hyA hx hy d hd1 L hL' N hN D hD vA E a' hE0 hEA hEinf hprin
      hredE r₁ ext hS
      (fun v hv => hlist v (Finset.mem_insert_of_mem (Finset.mem_preimage.2
        (Finsupp.mem_support_iff.2 hv))))
      iA jA hiA hjA hPlA hμA heA hratA
    exact checkK5_sound_ofR R σ hR _ c hc' hc ⟨k, hk, k • D, a,
      by funext P; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, hD], hka⟩

end TDSK

end Risch.AlgC.M2
