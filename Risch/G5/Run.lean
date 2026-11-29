import Risch.G5.Rep
import Risch.K0.G5Compat

/-!
# ADR 0038: the checks' projections, the torsion certificate, the run's provenance

* **G5-S2** `checkK5_discRank`: `checkK5` contains `discRank5`.
* **G5-S4** `checkTor5_sound`: a passing torsion certificate makes `m·D` principal (ADR 0029's
  `prin_sound` on the extended support, padding and scaling by `Risch.G5.Pad`).
* **G5-S7** `rischG5_src`: where every answer of the run comes from (unconditional).

Debt 21 S5: each is proved from its generic version (`Risch.G5.K`) at `K = ℚ`, `S = irrQZ`,
`D = degOnePrimeQ`, through `Risch.K0.G5Compat`'s conversions (the run's step by step).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

set_option linter.unusedSectionVars false in
open Risch.K0.G5C in
/-- **G5-S2.** `checkK5` contains `discRank5` (projection). -/
theorem checkK5_discRank (c : KCert5) (h : checkK5 inp c = true) : discRank5 inp c = true := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  obtain ⟨hpr, hn⟩ := prime_of_checkK5 inp c h
  have : Fact c.p.Prime := ⟨hpr⟩
  rw [← discRank5K_toK' inp c (atPrime_eq hpr hn)]
  exact Risch.G5.K.checkK5_discRankK Risch.GC.K.irrQZ Risch.GC.K.degOnePrimeQ (TorInput5.toK inp)
    (KCert5.toK c) (checkK5_toK inp c h)

open Risch.K0.G5C in
/-- **G5-S4 (soundness of the torsion certificate).** -/
theorem checkTor5_sound (c : TCert5) (h : checkTor5 inp c = true) :
    ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  exact (torsionClaim_iff inp c.m).1
    (Risch.G5.K.checkTor5_soundK Risch.GC.K.irrQZ (TorInput5.toK inp) (TCert5.toK c)
      ((checkTor5K_toK inp c).trans h))

end Statements

section Src

variable (prod : Prod5) (inp : TorInput5)

open Risch.K0.G5C in
lemma stepG5_ne_refused (p : ℕ) (r : G5Refuse) : stepG5 prod inp p ≠ some (.refused r) := by
  intro h
  have hK := Risch.G5.K.stepG5_ne_refusedK Risch.GC.K.irrQZ Risch.GC.K.degOnePrimeQ
    (prodToK prod inp) (TorInput5.toK inp) p r
  rw [stepG5K_toK, h] at hK
  exact hK rfl

end Src

section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

set_option linter.unusedSectionVars false in
open Risch.K0.G5C in
/-- **G5-S7 (where every answer comes from).** Unconditional. -/
theorem rischG5_src (prod : Prod5) (b : Bounds5) :
    (∀ c, rischG5 prod inp b = .nonTorsion c →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5 inp c = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (∀ t, rischG5 prod inp b = .torsion t →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5 inp t = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧
    (rischG5 prod inp b = .refused (.noCertificate b) ↔
      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by
  have : Fact (Irreducible (TorInput5.toK inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  obtain ⟨h1, h2, h3, h4⟩ := Risch.G5.K.rischG5_srcK Risch.GC.K.irrQZ Risch.GC.K.degOnePrimeQ
    (TorInput5.toK inp) (prodToK prod inp) b
  simp only [rischG5K_toK, show (TorInput5.toK inp).C = inp.C from rfl, inScope5K_eq,
    toK_eq_refused, stepG5K_none] at h1 h2 h3 h4
  refine ⟨fun c hc => ?_, fun t ht => ?_, h3, h4⟩
  · obtain ⟨hs, p, hp, hpr, hcp, hck, hq⟩ := h1 (KCert5.toK c) (by rw [hc]; rfl)
    exact ⟨hs, p, hp, (prodToK_inl prod inp p c).1 hpr, hcp, (checkK5K_eq inp c).symm.trans hck, hq⟩
  · obtain ⟨hs, p, hp, hpr, htk, hq⟩ := h2 (TCert5.toK t) (by rw [ht]; rfl)
    exact ⟨hs, p, hp, (prodToK_inr prod inp p t).1 hpr, (checkTor5K_toK inp t).symm.trans htk, hq⟩

end Statements

end Risch.G5
