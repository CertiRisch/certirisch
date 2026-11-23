import Risch.AlgC.M1.P2
import Risch.AlgC.M1.BasePt
import Risch.AlgC.M1.PrinAux
import Risch.G5.CompCertK
import Risch.G5.Sound
import Risch.G5.WAssembly
import Risch.G5.WFinal
import Risch.G5.CompPlace
import Risch.G5.CompDeg
import Risch.NumField.Complete

/-!
# ADR 0054 M1-S12ᵇ: the torsion decision on `S1b` (route (b))

`torsion_iff_red_b` (amendment E, signed off) by G5's F-S2 argument on M1's support, through the
route-(b) versions of G5's lemmas: `checkSuppP_facts` gives `SuppFacts` on the closed-form bases,
`witnessExt_holds_F` (with the `_of` place producers) extends the support, `exists_checkK5Rest` gives a
passing certificate and `checkK5_sound_of` makes `D` non-torsion.

* `WitnessExtP`: G5's `WitnessExt` restated with `checkSuppP` (route (b); for the targeted review).
* `checkSuppP_of_facts`: on a `superM1` curve, `SuppFacts` on the closed-form bases gives `checkSuppP`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.G5 Risch.GCInt IsDedekindDomain

local notation "𝕂" => PadicAlgCl

/-- **Route (b), restated.** G5's `WitnessExt` with `checkSuppP` in place of `checkSupp` (on the
closed-form bases), for the given support and the extended one; the listing clauses are verbatim. -/
def WitnessExtP {p : ℕ} [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (xA yA : ℚ) : Prop :=
  ∀ s : WSupp, checkSuppP C s = true →
  ∀ V : Finset (HeightOneSpectrum (OC C)),
    (∀ v ∈ V, ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →
  ∃ (r : SRep) (ext : List FibreW),
    checkSuppP C (extS (repS s r) ext) = true ∧
    (∀ v ∈ V, ∃ i j,
      PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
      inDisc p xA yA (((extS (repS s r) ext).fins.getD i default).places.getD j default) = true) ∧
    (∀ v ∈ V, OverPl (p := p) C f (.inl v) (some (algebraMap ℚ (𝕂 p) xA, algebraMap ℚ (𝕂 p) yA)) →
      ∃ i j, i < (extS (repS s r) ext).fins.length ∧
        j < (((extS (repS s r) ext).fins.getD i default).places).length ∧
        PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).μ.natDegree = 1 ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).e = 1 ∧
        ratPt (((extS (repS s r) ext).fins.getD i default).places.getD j default) = (xA, yA))

/-- On a `superM1` curve, support facts on the closed-form bases give `checkSuppP`. -/
lemma checkSuppP_of_facts {C : Curve} [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    {s : WSupp} (hs : SuppFacts C (powB C.n) (mcPow C) (biInf C) (mcInf C) s) :
    checkSuppP C s = true := by
  obtain ⟨-, -, -, hfins, hinf, hπ, hnd⟩ := (suppFacts_iff C _ _ _ _ s).1 hs
  simp only [checkSuppP, h, checkC01_mcPow C h, checkC01_mcInf C h, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨hfins, hinf⟩, hπ⟩, fun i hi j hj => ?_⟩
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    simp only [lget, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact fun e => hij ((hnd.getElem_inj_iff).1 e)

/-- G-S5 on M1's support (route (b)): the witness extension, with `checkSuppP`. -/
theorem witnessExtP_holds (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (xA yA : ℚ) (hyA : yA ≠ 0)
    (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true → WitnessExtP (p := p) C f xA yA := by
  intro p _ gw' hp5 hx hy s hs V hV
  obtain ⟨r, ext, hS, h2, h3⟩ := witnessExt_holds_F C f hf gw hgw (powB C.n) (mcPow C) hgcd
    (biInf C) (mcInf C) xA yA hyA hA
    (fun hB hspan π hπm hπ hπf v hv N₀ =>
      exists_placeW_of_of C f hf gw hgw (powB C.n) (mcPow C) hB hspan π hπm hπ hπf v hv
        (fun m hm hirr => checkIrrQZ_complete m hm hirr) N₀)
    (fun hB hspan p _ gw' hp5 xA yA hA hx hy v hV π hπm hπ hv N₀ =>
      exists_placeW_disc_of_of C f hf gw' (bezout_of_goodRed5 hp5) (powB C.n) (mcPow C) hB hspan hp5
        hgcd xA yA hA hx hy v hV π hπm hπ hv (fun m hm hirr => checkIrrQZ_complete m hm hirr) N₀)
    p gw' hp5 hx hy s (checkSuppP_facts hs) V hV
  exact ⟨r, ext, checkSuppP_of_facts h hS, h2, h3⟩

/-- **M1-S12ᵇ (TD-S on `S1b`).** At a D5 prime for the fixed-rule base point, for a checked
degree-0 support and `N ≥ 1` with `N·D̄` principal on the reduced curve: `N·D` is principal over
`ℚ` iff `D` is torsion. -/
theorem torsion_iff_red_b (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (x₀ y₀ : ℚ) (hA : basePt C = some (x₀, y₀)) (p : ℕ) [Fact p.Prime]
    (hp5 : goodRed5 p C.n f gw = true) (hx : pInt p x₀ = true) (hy : pUnit p y₀ = true)
    (hL : ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f x₀ y₀ d) d = true)
    (s : WSupp) (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hdeg : degW s m = 0) (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨N, hN, a, ha⟩
  · rintro ⟨k, hk, a, hka⟩
    by_contra hNo
    push Not at hNo
    have hsc : inScope5 C = true := by
      have h' := h
      simp only [superM1, Bool.and_eq_true] at h'
      exact h'.1
    have hgcd : Nat.gcd C.n f.natDegree = 1 := by
      have h' := hsc
      simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
      exact h'.1.1
    obtain ⟨hon', hyA, -⟩ := basePt_sound C f hf x₀ y₀ hA
    have hon : y₀ ^ C.n = (CPolynomial.toPoly f).eval x₀ := by rw [hon', CPolynomial.eval_toPoly]
    have hsF := checkSuppP_facts hs
    have hdeg₀ : degK (redDiv (p := p) C f D) = 0 := by
      rw [redDiv_deg_of C f hf gw hgw hgcd (powB C.n) (mcPow C) (biInf C) (mcInf C) s m hsF hm D
        (fun v => congrFun hD v)]
      simpa [degW] using hdeg
    obtain ⟨vA, E, d, a', hd1, hdg, hvA, hE0, hEA, hEinf, hprin, hredE⟩ :=
      nontorsion_red C f hf gw hgw hp5 hgcd x₀ y₀ hon hx hy hL D hdeg₀ N hred hNo
    set V : Finset (HeightOneSpectrum (OC C)) :=
      insert vA (E.support.preimage Sum.inl Sum.inl_injective.injOn) with hVdef
    have hV : ∀ v ∈ V, ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) x₀ y₀ := by
      intro v hv P hP
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · rw [overPl_rat_eq C hf gw hgw v x₀ y₀ hvA P hP]
        exact redPt_ptBar x₀ y₀ (norm_le_one_of_pInt x₀ hx)
      · have hE : E (.inl v) ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_preimage.1 hv')
        exact redPt_eq_of_redDiv C hf gw hgw E hE0 d _ hredE (.inl v) hE P hP
    obtain ⟨r₁, ext, hS, hlist, hAw⟩ :=
      witnessExtP_holds C h f hf gw hgw hgcd x₀ y₀ hyA hon p gw hp5 hx hy s hs V hV
    obtain ⟨iA, jA, hiA, hjA, hPlA, hμA, heA, hratA⟩ := hAw vA (Finset.mem_insert_self _ _) hvA
    obtain ⟨L, hL'⟩ := hL d hd1 hdg
    have hone : (mcPow C).one.length ≤ C.n := by
      rw [mcPow_one C h]; have := two_le_n_of_superF hf; simp; omega
    obtain ⟨c, hc, hc'⟩ := exists_checkK5Rest (⟨C, powB C.n, mcPow C, biInf C, mcInf C, s, m⟩ : TorInput5)
      f hf gw hp5 hgcd hsF hone hm x₀ y₀ hyA hx hy d hd1 L hL' N hN D hD vA E a' hE0 hEA hEinf hprin
      hredE r₁ ext (checkSuppP_facts hS)
      (fun v hv => hlist v (Finset.mem_insert_of_mem (Finset.mem_preimage.2
        (Finsupp.mem_support_iff.2 hv))))
      iA jA hiA hjA hPlA hμA heA hratA
    exact checkK5_sound_of _ c hc' hc ⟨k, hk, k • D, a,
      by funext P; simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, hD], hka⟩

end Risch.AlgC.M1
