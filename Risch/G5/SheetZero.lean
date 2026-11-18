import Risch.G5.DiscUnique
import Risch.G5.NormWdiv

/-!
# ADR 0038 P4, part 13: sheet `0`

`shift_coprime`: distinct monic irreducible `π, π′ ∈ ℚ[x]` stay coprime after `x ↦ x_A + s` over
`ℚ_p`. (The sheet-`0` divisibility `W^N ∣ ψ₀` combines P3c over `E`'s places with these.)
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

/-- Coprimality survives composition. -/
lemma IsCoprime.comp' {R : Type*} [CommRing R] {a b : R[X]} (h : IsCoprime a b) (g : R[X]) :
    IsCoprime (a.comp g) (b.comp g) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u.comp g, v.comp g, ?_⟩
  rw [← mul_comp, ← mul_comp, ← add_comp, huv, one_comp]

/-- **Distinct monic irreducible `π`s give coprime shifts over `ℚ_p`.** -/
lemma shift_coprime (π π' : PQ) (hi : Irreducible (CPolynomial.toPoly π))
    (hi' : Irreducible (CPolynomial.toPoly π')) (hm : (CPolynomial.toPoly π).Monic)
    (hm' : (CPolynomial.toPoly π').Monic) (hne : π ≠ π') (xA : ℚ) :
    IsCoprime ((qpPoly p π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p])))
      ((qpPoly p π').comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))) := by
  have hcop : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly π') := by
    rw [hi.coprime_iff_not_dvd]
    intro hd
    exact hne (CPolynomial.toPoly_injective
      (Polynomial.eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hd)))
  exact IsCoprime.comp' (hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))) _

/-- The listed finite places of a support, as a finite type. -/
abbrev LPlace (s : WSupp) : Type := (k : Fin s.fins.length) × Fin (s.fins[k].places.length)

/-- `E`'s multiplicity at a listed place. -/
def multAt (s : WSupp) (E : Mults) (x : LPlace s) : ℤ := (E.fin.getD x.1 []).getD x.2 0

/-- **`deg E = Σ E(w)·deg μ_w`** over the listed places. -/
lemma degE_eq_sum (s : WSupp) (E : Mults) (hE : checkMults s E = true) :
    degE s E = ∑ x : LPlace s, multAt s E x * ((s.fins[x.1].places[x.2]).μ.natDegree : ℤ) := by
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hE
  unfold degE
  rw [list_sum_flatMap', sum_zip_fin _ _ _ hl1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < E.fin.length := by omega
  have hlk : (E.fin[(k : ℕ)]'hk).length = s.fins[k].places.length := by
    have := hl2 k k.2
    rwa [List.getD_eq_getElem _ _ hk] at this
  dsimp only
  simp only [Fin.getElem_fin] at hlk ⊢
  rw [sum_zip_fin _ _ _ hlk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [multAt, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by rw [hlk]; exact i.2)]
  rfl

end Risch.G5
