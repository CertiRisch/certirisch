import Risch.AlgC.M3.NonTors3b
import Risch.AlgC.M3.RedPrinTexts3
import Risch.AlgC.M3.BridgeQ3

/-!
# ADR 0060 stage S4: F-S2's reduction steps on the K1 model, the signed texts (verbatim)

`nontorsion_redσ3` is its core (`NonTors3b.lean`); `nontorsion_red3` is the `K = ℚ` case at `R = Rp p`
through K0's bridges (`goodRed5K_eq`, `pIntK_eq`, `pUnitK_eq`, `leftInvPK_eq`, `taylorMK_eq`, `redPolyσ_eq`,
`PrincipalRel_iff`, `embσ_alg`) and M3's (`redDivσ3_eq`, `overPlσ3_iff`, `ptBarσ3_eq`).
-/

namespace Risch.AlgC.M3

variable {p : ℕ} [Fact p.Prime]

/-- `ptBarσ3` at `ℚ → ℚ_[p]` is `ptBar3`. -/
lemma ptBarσ3_eq (xA yA : ℚ) : ptBarσ3 (algebraMap ℚ ℚ_[p]) xA yA = ptBar3 (p := p) xA yA := by
  have h : ∀ x : ℚ, algebraMap ℚ_[p] (PadicAlgCl p) (algebraMap ℚ ℚ_[p] x) = algebraMap ℚ (PadicAlgCl p) x :=
    fun x => by rw [← IsScalarTower.algebraMap_apply]
  simp only [ptBarσ3, ptBar3, h]

end Risch.AlgC.M3

section
namespace Risch.G5.K
open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl R.p
/-- **M3-K1-nontorsion_redσ (`nontorsion_redσ`; source: F-S2, steps 2–4, over 'K').** Generated K1 text (ADR 0060 part 2). -/
theorem nontorsion_redσ3 (hR : R.Realizes σ₀) (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hdeg : 1 ≤ f.natDegree) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hp5 : goodRed5K R C.n f gw = true)
    (xA yA : K)
    (hon : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true) (hy : pUnitK R yA = true)
    (hLs : ∀ d, 1 ≤ d → d ≤ Risch.AlgC.M3.kumGenus C.n f.natDegree →
      ∃ L, leftInvPK R L (taylorMK C.n f xA yA d) d = true)
    (D₀ : Risch.GC.K.Divisor C) (hdeg₀ : Risch.AlgC.M3.degK3 (Risch.AlgC.M3.redDivσ3 σ₀ C f D₀) = 0) (N : ℕ)
    (hNlin : Risch.AlgC.M3.LinEqK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDivσ3 σ₀ C f D₀) 0)
    (hnt : ∀ a : FF C, ¬ Risch.GC.K.PrincipalRel C (N • D₀) 0 a) :
    ∃ (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Risch.GC.K.Divisor C) (d : ℕ) (a : FF C),
      1 ≤ d ∧ d ≤ Risch.AlgC.M3.kumGenus C.n f.natDegree ∧
      Risch.AlgC.M3.OverPlσ3 (embσ σ₀) C f (.inl vA) (.inl (embσ σ₀ xA, embσ σ₀ yA)) ∧
      0 ≤ E ∧ E (.inl vA) = 0 ∧ (∀ w, E (.inr w) = 0) ∧
      Risch.GC.K.PrincipalRel C (N • D₀) (E - (d : ℤ) • Finsupp.single (.inl vA : Risch.GC.K.Place C) 1) a ∧
      Risch.AlgC.M3.redDivσ3 σ₀ C f E = (d : ℤ) • Finsupp.single (Risch.AlgC.M3.ptBarσ3 σ₀ xA yA) 1 := by
  exact nontorsion_redσ3_core R hR hK C f hf gw hdeg hgw hp5 xA yA hon hx hy hLs D₀ hdeg₀ N hNlin hnt
end Risch.G5.K
end

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
variable (C : Curve) [Fact (Irreducible C.toPolyK)]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-nontorsion_red (`nontorsion_red`; source: F-S2, steps 2–4).** Generated K1 text (ADR 0060 part 2). -/
theorem nontorsion_red3 (f : PQ) (hf : superF C = some f) (hdeg : 1 ≤ f.natDegree) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hp5 : goodRed5 p C.n f gw = true)
    (xA yA : ℚ)
    (hon : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true) (hy : pUnit p yA = true)
    (hLs : ∀ d, 1 ≤ d → d ≤ kumGenus C.n f.natDegree →
      ∃ L, leftInvP p L (taylorM C.n f xA yA d) d = true)
    (D₀ : Divisor C) (hdeg₀ : Risch.AlgC.M3.degK3 (Risch.AlgC.M3.redDiv3 (p := p) C f D₀) = 0) (N : ℕ)
    (hNlin : Risch.AlgC.M3.LinEqK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • Risch.AlgC.M3.redDiv3 (p := p) C f D₀) 0)
    (hnt : ∀ a : FF C, ¬ PrincipalRel C (N • D₀) 0 a) :
    ∃ (vA : HeightOneSpectrum (OC C)) (E : Divisor C) (d : ℕ) (a : FF C),
      1 ≤ d ∧ d ≤ kumGenus C.n f.natDegree ∧
      Risch.AlgC.M3.OverPl3 (p := p) C f (.inl vA) (.inl (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) ∧
      0 ≤ E ∧ E (.inl vA) = 0 ∧ (∀ w, E (.inr w) = 0) ∧
      PrincipalRel C (N • D₀) (E - (d : ℤ) • Finsupp.single (.inl vA : Place C) 1) a ∧
      Risch.AlgC.M3.redDiv3 (p := p) C f E = (d : ℤ) • Finsupp.single (Risch.AlgC.M3.ptBar3 (p := p) xA yA) 1 := by
  obtain ⟨vA, E, d, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Risch.G5.K.nontorsion_redσ3_core
    (Risch.K0.G5C.Rp p) Risch.K0.G5C.realizes_alg (Algebra.IsAlgebraic.of_finite ℚ ℚ) C f hf ⟨gw.s, gw.t⟩ hdeg
    hgw (by rw [Risch.K0.G5C.goodRed5K_eq]; exact hp5) xA yA hon (by rw [Risch.K0.G5C.pIntK_eq]; exact hx)
    (by rw [Risch.K0.G5C.pUnitK_eq]; exact hy)
    (fun d hd1 hd2 => by
      obtain ⟨L, hL⟩ := hLs d hd1 hd2
      exact ⟨L, by rw [Risch.K0.G5C.leftInvPK_eq, Risch.K0.G5C.taylorMK_eq]; exact hL⟩)
    D₀ (by erw [Risch.AlgC.M3.redDivσ3_eq (p := p)]; exact hdeg₀) N
    (by erw [Risch.K0.G5C.redPolyσ_eq (p := p), Risch.AlgC.M3.redDivσ3_eq (p := p)]; exact hNlin)
    (fun a h => hnt a ((Risch.K0.Wrap.PrincipalRel_iff C _ _ a).1 h))
  refine ⟨vA, E, d, a, h1, h2, ?_, h4, h5, h6, (Risch.K0.Wrap.PrincipalRel_iff C _ _ a).1 h7, ?_⟩
  · have := (Risch.AlgC.M3.overPlσ3_iff (p := p) C f (.inl vA) _).1 h3
    have he : ∀ x : ℚ, Risch.G5.K.embσ (algebraMap ℚ ℚ_[p]) x = algebraMap ℚ (PadicAlgCl p) x :=
      fun x => RingHom.congr_fun (Risch.K0.G5C.embσ_alg (p := p)) x
    rw [← he, ← he]
    exact this
  · erw [Risch.AlgC.M3.redDivσ3_eq (p := p)] at h8
    rw [h8]
    congr 2
end Risch.G5
end
