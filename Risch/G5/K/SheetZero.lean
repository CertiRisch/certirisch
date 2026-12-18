import Risch.G5.K.DiscUnique
import Risch.G5.Base.SheetZero

/-!
# K0-3: ADR 0038 P4, part 13 (step 3) over `K`: sheet `0`

`shift_coprimeσ`: distinct monic irreducible `π, π′ ∈ K[x]` stay coprime after `x ↦ σ₀ x_A + s` over
`ℚ_p`, coefficients through `σ₀ : K →+* ℚ_p` (class σ (kind 1): `main`'s text with
`algebraMap ℚ ℚ_p` replaced by `σ₀`, for every `σ₀`). The listed places of a support over `K`
(`LPlaceK`, `multAtK`, `degE_eq_sumK`). `main`'s `IsCoprime.comp'` (any commutative ring) is reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

open Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

/-- **Distinct monic irreducible `π`s give coprime shifts over `ℚ_p`.** -/
lemma shift_coprimeσ (σ₀ : K →+* ℚ_[p]) (π π' : Poly K) (hi : Irreducible (CPolynomial.toPoly π))
    (hi' : Irreducible (CPolynomial.toPoly π')) (hm : (CPolynomial.toPoly π).Monic)
    (hm' : (CPolynomial.toPoly π').Monic) (hne : π ≠ π') (xA : K) :
    IsCoprime ((qpPolyσ σ₀ π).comp (X + Polynomial.C (σ₀ xA)))
      ((qpPolyσ σ₀ π').comp (X + Polynomial.C (σ₀ xA))) := by
  have hcop : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly π') := by
    rw [hi.coprime_iff_not_dvd]
    intro hd
    exact hne (CPolynomial.toPoly_injective
      (Polynomial.eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hd)))
  exact G5.IsCoprime.comp' (hcop.map (Polynomial.mapRingHom σ₀)) _

/-- The listed finite places of a support, as a finite type. -/
abbrev LPlaceK (s : WSuppK K W) : Type := (k : Fin s.fins.length) × Fin (s.fins[k].places.length)

/-- `E`'s multiplicity at a listed place. -/
def multAtK (s : WSuppK K W) (E : Mults) (x : LPlaceK s) : ℤ := (E.fin.getD x.1 []).getD x.2 0

omit [CharZero K] in
variable [PerfectField K] in
/-- **`deg E = Σ E(w)·deg μ_w`** over the listed places. -/
lemma degE_eq_sumK (s : WSuppK K W) (E : Mults) (hE : Risch.GC.K.checkMults s E = true) :
    degEK s E = ∑ x : LPlaceK s, multAtK s E x * ((s.fins[x.1].places[x.2]).μ.natDegree : ℤ) := by
  obtain ⟨hl1, hl2, -⟩ := Risch.GC.K.checkMults_spec hE
  unfold degEK
  rw [Risch.GC.K.list_sum_flatMap', G5.sum_zip_fin _ _ _ hl1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < E.fin.length := by omega
  have hlk : (E.fin[(k : ℕ)]'hk).length = s.fins[k].places.length := by
    have := hl2 k k.2
    rwa [List.getD_eq_getElem _ _ hk] at this
  dsimp only
  simp only [Fin.getElem_fin] at hlk ⊢
  rw [G5.sum_zip_fin _ _ _ hlk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [multAtK, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by rw [hlk]; exact i.2)]
  rfl

end Risch.G5.K
