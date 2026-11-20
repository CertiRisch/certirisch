import Risch.G5.CompCertK
import Risch.G5.RunEnum
import Risch.G5.GoodPrime

/-!
# G5c milestone 4 (C5a, ADR 0038 amendment F): F-S2 `rischG5_total_enum_of_W`

**F-S2 (signed off, 2026-11-19; statement verbatim from the ADR's Appendix A, v2).** C5-S1 under
W's statement: the run on the enumeration producer answers.
* If some `m·D` is principal, C4-S2 gives a torsion certificate.
* Otherwise: a prime from G5-S10 past the support's denominators (`exists_hint_bound`); E-S5's
  `N·D̄ ∼ 0`; F-S2's steps 2–4 (`nontorsion_red`, with F-S1); W at that prime for the places of `E`
  and `A`'s place; the certificate (`exists_checkK5_of`).
* A passing certificate with a code makes the run answer (`rischG5_ne_refused_of_cert`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

/-- **F-S2 (C5), C5-S1 under W's statement.** C5-S1's hypotheses, `f` squarefree (a Bézout pair;
v1 finding: without it no prime is good), and W's statement at every good prime with `x_A`
`p`-integral and `y_A` a `p`-unit ⇒ the run on the enumeration producer answers. -/
theorem rischG5_total_enum_of_W (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5)
    [Fact (Irreducible inp.C.toPolyK)] (f : PQ) (hf : superF inp.C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hscope : inScope5 inp.C = true)
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true)
    (hdeg : degW inp.s inp.D = 0)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CompPoly.CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5 inp.C.n f xA yA = true)
    (hWit : ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p inp.C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExt (p := p) inp.C f inp.B inp.mc inp.Bi inp.mci xA yA) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  classical
  refine rischG5_ne_refused_of_cert dec hdec inp hscope ?_
  have hgcd : Nat.gcd inp.C.n f.natDegree = 1 := by
    have h := hscope
    simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h.1.1
  obtain ⟨D₀, hD₀⟩ := wdiv_exists inp.C inp.B inp.mc inp.Bi inp.mci inp.s inp.D hs hD
  by_cases htor : ∃ (m : ℕ) (a : FF inp.C), 1 ≤ m ∧ PrincipalRel inp.C (m • D₀) 0 a
  · -- the torsion route (C4-S2)
    right
    obtain ⟨m, a, hm, ha⟩ := htor
    obtain ⟨t, -, ht⟩ := checkTor5_complete inp hs hone hD m hm (m • D₀) a
      (by funext P; rw [Finsupp.smul_apply, nsmul_eq_mul, hD₀]) ha
    exact ⟨t, ht⟩
  · -- the non-torsion route
    left
    push Not at htor
    obtain ⟨B₀, hB₀⟩ := exists_hint_bound inp.s
    have hA' : yA ^ inp.C.n = f.eval xA := by rw [hon, CPolynomial.eval_toPoly]
    obtain ⟨p, hBp, hp5, hx, hy, hLs⟩ :=
      exists_good_prime5 inp.C f hf hscope xA yA hA' hyA gw hgw hW B₀
    have hpr : p.Prime := by
      have h := hp5
      simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1
    have : Fact p.Prime := ⟨hpr⟩
    have hint := hB₀ p hBp
    obtain ⟨N, hN1, hNlin⟩ := redDiv_torsion inp.C f hf gw hp5 hgcd inp.B inp.mc inp.Bi inp.mci
      inp.s inp.D hs hD hint (by simpa [degW] using hdeg) D₀ (fun v => congrFun hD₀ v)
    have hdeg₀ : degK (redDiv (p := p) inp.C f D₀) = 0 := by
      rw [redDiv_deg inp.C f hf gw hgw hgcd inp.B inp.mc inp.Bi inp.mci inp.s inp.D hs hD D₀
        (fun v => congrFun hD₀ v)]
      simpa [degW] using hdeg
    obtain ⟨vA, E, d, a, hd1, hdg, hvA, hE0, hEA, hEinf, hprin, hredE⟩ :=
      nontorsion_red inp.C f hf gw hgw hp5 hgcd xA yA hon hx hy hLs D₀ hdeg₀ N hNlin
        (fun a => htor N a hN1)
    -- `V`: the places of `E` and `A`'s place
    set V : Finset (HeightOneSpectrum (OC inp.C)) :=
      insert vA (E.support.preimage Sum.inl Sum.inl_injective.injOn) with hVdef
    have hV : ∀ v ∈ V, ∀ P, OverPl (p := p) inp.C f (.inl v) P → redPt P = ptBar (p := p) xA yA := by
      intro v hv P hP
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · rw [overPl_rat_eq inp.C hf gw hgw v xA yA hvA P hP]
        exact redPt_ptBar xA yA (norm_le_one_of_pInt xA hx)
      · have hE : E (.inl v) ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_preimage.1 hv')
        exact redPt_eq_of_redDiv inp.C hf gw hgw E hE0 d _ hredE (.inl v) hE P hP
    -- W at `p`
    obtain ⟨r₁, ext, hS, hlist, hAw⟩ := hWit p gw hp5 hx hy inp.s hs V hV
    obtain ⟨iA, jA, hiA, hjA, hPlA, hμA, heA, hratA⟩ := hAw vA (Finset.mem_insert_self _ _) hvA
    obtain ⟨L, hL⟩ := hLs d hd1 hdg
    exact exists_checkK5_of inp f hf gw hp5 hgcd hs hone hD xA yA hyA hx hy d hd1 L hL N hN1 D₀ hD₀
      vA E a hE0 hEA hEinf hprin hredE r₁ ext hS
      (fun v hv => hlist v (Finset.mem_insert_of_mem (Finset.mem_preimage.2
        (Finsupp.mem_support_iff.2 hv))))
      iA jA hiA hjA hPlA hμA heA hratA

end Risch.G5
