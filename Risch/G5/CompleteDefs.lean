import Risch.G5.Run
import Risch.G5.RedDefs

/-!
# G5c milestone 4 (C4 + C5): the definitions of ADR 0038 amendment F (signed off, 2026-11-19)

**Signed-off definitions; the text below is verbatim from the ADR's Appendix A (v2).** Do not change
them without the lead's sign-off (CLAUDE.md, "Definitions need human sign-off").

* **F-D1** `enumProd`, **F-D2** `degW`: amendment C's C5-D1 and C5-D2 (signed off with amendment F).
* **F-D3** `ptBar`, `WitnessExt`: W's statement (milestone W, amendment G): at a good prime, a
  checked support extends (replacement `r`, new fibres `ext`) so that every place of a given finite
  set `V` of places reducing into `Ā` is listed with a witness passing `inDisc`, and the base
  point's place is listed with a rational witness at `(x_A, y_A)`. (`checkRepOld` and the meaning of
  old divisors follow: `checkRepOld_of_checkSupp`, `oldDiv_of_checkSupp`; review L-1.)

The sanity lemmas are in `Risch/G5/CompleteBasic.lean` and `Test/Adr38FTests.lean`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

/-! ## F-D1, F-D2 (amendment C's C5-D1, C5-D2, verbatim) -/

/-- **C5-D1 (v2, review L-1).** The enumeration producer over a decoder: at prime `p`, the first
code `k < K` whose certificate passes its check (a non-torsion one only with `c.p = p`). Every
surjective decoder (`∀ c, ∃ k, dec k = some c`) serves C5-S1. -/
def enumProd (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) : Prod5 := fun inp p =>
  (List.range K).findSome? fun k =>
    match dec k with
    | some (.inl c) => if c.p == p && checkK5 inp c then some (.inl c) else none
    | some (.inr t) => if checkTor5 inp t then some (.inr t) else none
    | none => none

/-- **C5-D2.** `Σ_w D(w)·deg μ_w` over the listed places, finite and at infinity (`deg μ_w` is the
place's degree `[κ(w) : ℚ]`). -/
def degW (s : WSupp) (D : Mults) : ℤ :=
  degE s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-! ## F-D3: W's statement -/

section W

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **F-D3.** `Ā`: the reduction of the rational point `(x_A, y_A)`. -/
noncomputable def ptBar (xA yA : ℚ) : PtK 𝓀[𝕂] :=
  some (Risch.JacK.rd (algebraMap ℚ 𝕂 xA), Risch.JacK.rd (algebraMap ℚ 𝕂 yA))

/-- **F-D3 (W's statement; proved at milestone W, amendment G).** For a checked support `s` and a
finite set `V` of finite places all of whose `𝕂`-points reduce to `Ā`, there are a replacement `r`
and new fibres `ext` such that, on `s′ = extS (repS s r) ext`:
* `checkSupp` passes;
* every place of `V` is listed with a witness that names it and passes `inDisc` (`A`'s disc);
* a place of `V` carrying the point `(x_A, y_A)` is listed with a rational witness (`deg μ = 1`,
  `e = 1`) whose point is `(x_A, y_A)`.

`checkRepOld` and the meaning of old divisors on `s′` follow (`checkRepOld_of_checkSupp`,
`oldDiv_of_checkSupp`; v2, review L-1). -/
def WitnessExt (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (xA yA : ℚ) : Prop :=
  ∀ s : WSupp, checkSupp C B mc Bi mci s = true →
  ∀ V : Finset (HeightOneSpectrum (OC C)),
    (∀ v ∈ V, ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →
  ∃ (r : SRep) (ext : List FibreW),
    checkSupp C B mc Bi mci (extS (repS s r) ext) = true ∧
    (∀ v ∈ V, ∃ i j,
      PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
      inDisc p xA yA (((extS (repS s r) ext).fins.getD i default).places.getD j default) = true) ∧
    (∀ v ∈ V, OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) →
      ∃ i j, i < (extS (repS s r) ext).fins.length ∧
        j < (((extS (repS s r) ext).fins.getD i default).places).length ∧
        PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).μ.natDegree = 1 ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).e = 1 ∧
        ratPt (((extS (repS s r) ext).fins.getD i default).places.getD j default) = (xA, yA))

end W

end Risch.G5
