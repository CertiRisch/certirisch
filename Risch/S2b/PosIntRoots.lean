import Risch.S2b.Ops
import Risch.Exp.Spec.WeakNormTotal

/-!
# ADR 0051 (S2b), stage S2b-E: the B-D10 amendment's lawfulness proofs

`ExpOps.posIntRoots` (the weak normalizer's exponents over `K₀`; B-D10 amended, the lead
2026-12-01) is lawful (`ExpOps.PosIntRootsLawful`) for both instances:
- `ExpOps.ofQ_lawful`: today's finder (`posIntRootsQ`, which is `nsOf`): sound by the root finders'
  soundness and the deflation's divisibility, complete by `mem_nsOf`;
- `ExpOps.span_lawful`: the `ConstSpan` finder (`posIntRootsK`), by A-S3's argument
  (`noPosIntRootK_iff`): a positive integer is a root iff every coordinate polynomial vanishes there
  (`coordPolys_root_iff`), and a root lies below the Cauchy bound of a nonzero coordinate polynomial.
-/

namespace Risch.S2b

open Risch Risch.S2 Polynomial

local notation "τ" => CompPoly.CPolynomial.toPoly

section Span

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

/-- **(A-S3's argument, stated)** a natural number is a root of `g` iff of every executable
coordinate polynomial. -/
theorem coordPolys_root_iff (g : Poly K₀) (n : ℕ) :
    (τ g).eval (n : K₀) = 0 ↔ ∀ c ∈ coordPolys g, c.eval (n : ℚ) = 0 := by
  have hmap := coordPolys_toPoly g
  have hmem : ∀ c ∈ coordPolys g, ∃ j, τ c = coordPoly (τ g) j := by
    intro c hc
    have : τ c ∈ (coordPolys g).map CompPoly.CPolynomial.toPoly := List.mem_map_of_mem hc
    rw [hmap] at this
    obtain ⟨j, -, hj⟩ := List.mem_map.mp this
    exact ⟨j, hj.symm⟩
  have hmem' : ∀ j, ∃ c ∈ coordPolys g, τ c = coordPoly (τ g) j := by
    intro j
    have : coordPoly (τ g) j ∈ (coordPolys g).map CompPoly.CPolynomial.toPoly := by
      rw [hmap]; exact List.mem_map_of_mem (List.mem_finRange j)
    obtain ⟨c, hc, he⟩ := List.mem_map.mp this
    exact ⟨c, hc, he⟩
  have e := eval_eq_zero_iff (τ g) (n : ℚ)
  push_cast at e
  rw [e]
  constructor
  · intro h c hc
    obtain ⟨j, hj⟩ := hmem c hc
    rw [CompPoly.CPolynomial.eval_toPoly, hj]
    exact h j
  · intro h j
    obtain ⟨c, hc, he⟩ := hmem' j
    rw [← he, ← CompPoly.CPolynomial.eval_toPoly]
    exact h c hc

/-- **(A-S3's argument, stated)** `g ≠ 0` iff some executable coordinate polynomial is nonzero. -/
theorem coordPolys_ne_zero_iff (g : Poly K₀) : τ g ≠ 0 ↔ ∃ c ∈ coordPolys g, c ≠ 0 := by
  have hmap := coordPolys_toPoly g
  rw [ne_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    have : coordPoly (τ g) j ∈ (coordPolys g).map CompPoly.CPolynomial.toPoly := by
      rw [hmap]; exact List.mem_map_of_mem (List.mem_finRange j)
    obtain ⟨c, hc, he⟩ := List.mem_map.mp this
    refine ⟨c, hc, fun h0 => hj ?_⟩
    rw [← he, h0, CompPoly.CPolynomial.toPoly_zero]
  · rintro ⟨c, hc, h0⟩
    have : τ c ∈ (coordPolys g).map CompPoly.CPolynomial.toPoly := List.mem_map_of_mem hc
    rw [hmap] at this
    obtain ⟨j, -, hj⟩ := List.mem_map.mp this
    refine ⟨j, fun h => h0 ?_⟩
    rw [← CompPoly.CPolynomial.toPoly_eq_zero_iff, ← hj, h]

theorem posIntRootsK_sound (g : Poly K₀) (q : ℚ) (h : q ∈ posIntRootsK g) :
    0 < q ∧ q.den = 1 ∧ (τ g).eval (q : K₀) = 0 := by
  unfold posIntRootsK at h
  split at h
  · simp at h
  · obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
    split_ifs at hi with hall
    cases hi
    refine ⟨by positivity, by simp, ?_⟩
    have := (coordPolys_root_iff g (i + 1)).mpr (by simpa [List.all_eq_true] using hall)
    simpa only [Rat.cast_natCast] using this

theorem posIntRootsK_complete (g : Poly K₀) (h0 : (τ g).eval 0 ≠ 0) (n : ℕ) (hn : 0 < n)
    (hr : (τ g).eval (n : K₀) = 0) : (n : ℚ) ∈ posIntRootsK g := by
  have hg : τ g ≠ 0 := fun h => h0 (by rw [h, eval_zero])
  have hall := (coordPolys_root_iff g n).mp hr
  unfold posIntRootsK
  cases hf : (coordPolys g).find? (· ≠ 0) with
  | none =>
    exfalso
    obtain ⟨c, hc, hc0⟩ := (coordPolys_ne_zero_iff g).mp hg
    have := List.find?_eq_none.mp hf c hc
    simp [hc0] at this
  | some g₀ =>
    have hg₀ : g₀ ∈ coordPolys g := List.mem_of_find?_eq_some hf
    have hg₀0 : g₀ ≠ 0 := by simpa using List.find?_some hf
    have hb : Risch.Exp.cauchyBoundX g₀ = Risch.Rde.cauchyBound (τ g₀) := by
      simp only [Risch.Exp.cauchyBoundX, Risch.Rde.cauchyBound,
        ← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly,
        ← CompPoly.CPolynomial.coeff_toPoly]
    have hle : n ≤ Risch.Exp.cauchyBoundX g₀ := by
      rw [hb]
      refine natRoot_le_cauchyBound _ ?_ n ?_
      · rwa [Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]
      · rw [← CompPoly.CPolynomial.eval_toPoly]; exact hall g₀ hg₀
    have hn1 : n - 1 + 1 = n := by omega
    rw [List.mem_filterMap]
    refine ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [hn1]
    split_ifs with hc
    · rfl
    · exact absurd (by simpa [List.all_eq_true] using hall) hc

/-- **(proved; B-D10 amendment)** the `ConstSpan` instance's root finder is lawful. -/
theorem ExpOps.span_lawful (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ToConst K₀ K]
    (ι : K₀ →+* K) : (ExpOps.span K₀ K ι).PosIntRootsLawful where
  sound g q h := posIntRootsK_sound g q h
  complete g h0 n hn hr := posIntRootsK_complete g h0 n hn hr

end Span

/-- Today's finder is the weak normalizer's `nsOf` (the same text). -/
theorem posIntRootsQ_eq_nsOf (r₀ : Poly ℚ) : posIntRootsQ r₀ = Risch.Exp.WN.nsOf r₀ := rfl

/-- **(proved; B-D10 amendment)** today's root finder is lawful: sound (`mem_fastRationalRoots`,
`mem_rationalRoots` and the deflation divides `r₀`), complete when `r₀(0) ≠ 0` (`mem_nsOf`). -/
theorem ExpOps.ofQ_lawful (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.Run.ToRat K] :
    (ExpOps.ofQ K).PosIntRootsLawful where
  sound g q h := by
    change q ∈ posIntRootsQ g at h
    unfold posIntRootsQ at h
    simp only [List.mem_filter, List.mem_dedup, List.mem_append, decide_eq_true_eq] at h
    obtain ⟨hm, hp⟩ := h
    refine ⟨hp.1, hp.2, ?_⟩
    rw [Rat.cast_id]
    rcases hm with hf | hs
    · exact Poly.mem_fastRationalRoots hf
    · split_ifs at hs with hc
      · simp at hs
      · by_cases hr : τ g = 0
        · rw [hr, eval_zero]
        · obtain ⟨⟨c, hc'⟩, -, -⟩ := deflateRoots_spec _ g hr
          rw [hc', eval_mul, Poly.mem_rationalRoots hs, zero_mul]
  complete g h0 n hn hr := by
    change (n : ℚ) ∈ posIntRootsQ g
    exact Risch.Exp.WN.mem_nsOf (by simpa using h0) n hn (by simpa using hr)

end Risch.S2b
