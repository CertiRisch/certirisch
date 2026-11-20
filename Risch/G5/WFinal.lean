import Risch.G5.WAssembly
import Risch.G5.PlaceWit
import Risch.G5.PlaceWitDisc
import Risch.NumField.Complete

/-!
# Milestone W (ADR 0038 amendment G): G-S2, G-S4, G-S5 and G-S6 (= C5-S1)

The signed-off statements (amendment G, Appendix A v2, verbatim), from the pieces built against
G-S1's statement in parallel (the lead, 2026-11-19): G-S2 `exists_placeW_of` and G-S4
`exists_placeW_disc_of` with `checkIrrQZ_complete` (W1) for their `hZ`; G-S5 `witnessExt_holds_of`
with G-S2 and G-S4; G-S6, C5-S1 with the Bézout pair, from F-S2 and G-S5 (the draft's proof).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section Witnesses

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)

include hf gw hgw hB in
/-- **G-S2 (W2).** Every place over a monic irreducible `π` coprime to `f` has a checked unramified
witness, at any precision. -/
theorem exists_placeW (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f))
    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length := by
  exact exists_placeW_of C f hf gw hgw B mc hB π hπm hπ hπf v hv (fun m hm hirr => checkIrrQZ_complete m hm hirr) N₀

section Disc

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

include hf hgw hB in
/-- **G-S4 (W4).** At a good prime, a place all of whose points reduce to `Ā` has a checked
unramified witness passing `inDisc`, at any precision; rational at `(x_A, y_A)` when the place
carries that point. -/
theorem exists_placeW_disc (hp5 : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (xA yA : ℚ) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA)
    (π : PQ) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ inDisc p xA yA w = true ∧
      (OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) →
        w.μ.natDegree = 1 ∧ ratPt w = (xA, yA)) := by
  exact exists_placeW_disc_of C f hf gw hgw B mc hB hp5 hgcd xA yA hA hx hy v hV π hπm hπ hv
    (fun m hm hirr => checkIrrQZ_complete m hm hirr) N₀

end Disc

include hf gw hgw in
/-- **G-S5 (W5).** W's statement holds at every good prime with `x_A` integral and `y_A` a unit
(amendment F's `hWit`, verbatim). -/
theorem witnessExt_holds (hgcd : Nat.gcd C.n f.natDegree = 1) (Bi : OrderBasis) (mci : MaxCert)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExt (p := p) C f B mc Bi mci xA yA := by
  exact witnessExt_holds_of C f hf gw hgw B mc hgcd Bi mci xA yA hyA hA
    (fun hB π hπm hπ hπf v hv N₀ =>
      exists_placeW_of C f hf gw hgw B mc hB π hπm hπ hπf v hv (fun m hm hirr => checkIrrQZ_complete m hm hirr) N₀)
    (fun hB p _ gw' hp5 xA yA hA hx hy v hV π hπm hπ hv N₀ =>
      exists_placeW_disc_of C f hf gw' (bezout_of_goodRed5 hp5) B mc hB hp5 hgcd xA yA hA hx hy v hV
        π hπm hπ hv (fun m hm hirr => checkIrrQZ_complete m hm hirr) N₀)

end Witnesses

/-- **G-S6 = C5-S1.** C5-S1 (amendment C, v2's text, with the Bézout pair added by the lead,
2026-11-19): on a checked support, for a `D` of degree `0`, with a rational affine non-branch base
point that is not a Weierstrass point, some code bound `K` and prime bound make the run answer. -/
theorem rischG5_total_enum (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5)
    [Fact (Irreducible inp.C.toPolyK)] (f : PQ) (hf : superF inp.C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hscope : inScope5 inp.C = true)
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (hdeg : degW inp.s inp.D = 0)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5 inp.C.n f xA yA = true) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  have hgcd : Nat.gcd inp.C.n f.natDegree = 1 := by
    have h := hscope
    simp only [inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h.1.1
  exact rischG5_total_enum_of_W dec hdec inp f hf gw hgw hscope hs hone hD hdeg xA yA hyA hon hW
    (witnessExt_holds inp.C f hf gw hgw inp.B inp.mc hgcd inp.Bi inp.mci xA yA hyA hon)

end Risch.G5
