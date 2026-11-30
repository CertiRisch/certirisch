import Risch.GC.K.G3a
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# ADR 0058 part A, S3: a nonzero function has finitely many zeros and poles (for `divBC`)

`finite_val_ne_one`: over any field `K`, a nonzero `a ∈ FF C` has valuation `≠ 1` at finitely many
places: at finite places `a = n/d` with `n, d ∈ OC C`, and `val ≠ 1` forces `n` or `d` into the prime
(`finite_setOf_mem`); at infinite places the same for `phiInf C a` over `OC C.atInf`.
-/

/-!
# Finitely many places where a nonzero function has nonzero order (ADR 0058 A, S3 helper)
-/

namespace Risch.AlgC.M2

open IsDedekindDomain

/-- In a Dedekind domain with fraction field `L`, a nonzero `a : L` has valuation `1` at all but
finitely many height-one primes. -/
theorem fs_finite_valuation_ne_one {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] {a : L} (ha : a ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation L a ≠ 1}.Finite := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) a
  have hn : n ≠ 0 := by
    rintro rfl; simp at ha
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  refine ((Risch.GC.K.finite_setOf_mem hn).union (Risch.GC.K.finite_setOf_mem hd0)).subset ?_
  intro v hv
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h hv
  apply hv
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 h.1,
    HeightOneSpectrum.intValuation_eq_one_iff.2 h.2, div_one]

/-- A set of `α ⊕ β` with finite `inl`- and `inr`-preimages is finite. -/
theorem fs_finite_sum {α β : Type*} {s : Set (α ⊕ β)} (h1 : (Sum.inl ⁻¹' s).Finite)
    (h2 : (Sum.inr ⁻¹' s).Finite) : s.Finite := by
  refine ((h1.image Sum.inl).union (h2.image Sum.inr)).subset ?_
  rintro (x | x) hx
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩

open IsDedekindDomain in
theorem finite_val_ne_one {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Risch.GC.Curve K) [Fact (Irreducible C.toPolyK)] {a : Risch.GC.FF C} (ha : a ≠ 0) :
    {Q : Risch.GC.K.Place C | Risch.GC.K.Place.val C Q a ≠ 1}.Finite := by
  apply fs_finite_sum
  · exact fs_finite_valuation_ne_one (R := Risch.GC.K.OC C) ha
  · have ha' : Risch.GC.K.phiInf C a ≠ 0 := (map_ne_zero _).2 ha
    have := fs_finite_valuation_ne_one (R := Risch.GC.K.OC C.atInf) ha'
    refine (this.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    intro w hw
    exact hw

end Risch.AlgC.M2
