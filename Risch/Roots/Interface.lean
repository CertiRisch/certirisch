import Risch.Rational.HenselRoots

/-!
# ADR 0059 Parts R and Q: the root-finder interface, and `ℚ`'s root system

`RootFinder K` (R-D1: sound for every input, duplicate-free), `RootFinder.Complete` (R-D2) and
`RootSystem K` (R-D3: a complete finder), as signed off (2026-12-02, v2). The run's producer takes a
finder; totality statements take completeness. `rootSystemQ` (R-D4) is today's
`fastRationalRoots`, complete (R-S1). R-S17: two complete finders agree up to order (M-2). R-S20:
`Complete` is not trivial.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly

/-! ## Part R: the interface -/

/-- **R-D1. A root finder over `K`:** a list of roots of `g` in `K`, each a root (`sound`, for
every `g`, including `0`), without duplicates. The run's producer takes a finder: soundness is all
a run's soundness needs. -/
structure RootFinder (K : Type) [Field K] [DecidableEq K] where
  roots : Poly K → List K
  sound : ∀ g r, r ∈ roots g → (CPolynomial.toPoly g).eval r = 0
  nodup : ∀ g, (roots g).Nodup

/-- **R-D2. Completeness:** every root in `K` of a nonzero `g` is listed. -/
def RootFinder.Complete {K : Type} [Field K] [DecidableEq K] (F : RootFinder K) : Prop :=
  ∀ g r, g ≠ 0 → (CPolynomial.toPoly g).eval r = 0 → r ∈ F.roots g

/-- **R-D3. A root system over `K`:** a complete root finder (an interface, as ADR 0052's
decision 5: Risch code depends on this contract; implementations are instances). -/
structure RootSystem (K : Type) [Field K] [DecidableEq K] extends RootFinder K where
  complete : toRootFinder.Complete

/-- The finder proposing nothing (`dyn`'s roots today, ADR 0039 Q4). Sound; complete only on
polynomials without roots in `K`. -/
def RootFinder.empty (K : Type) [Field K] [DecidableEq K] : RootFinder K :=
  ⟨fun _ => [], fun _ _ h => absurd h List.not_mem_nil, fun _ => List.nodup_nil⟩

/-- **R-S20 (proved; the sanity test for R-D2, L-4).** `Complete` is not trivial: the empty finder
is not complete over `ℚ` (`z` has the root `0`). -/
theorem RootFinder.empty_not_complete : ¬ (RootFinder.empty ℚ).Complete := fun h =>
  absurd (h CPolynomial.X 0 (fun hX => by
      have := congrArg CPolynomial.toPoly hX
      rw [CPolynomial.X_toPoly, CPolynomial.toPoly_zero] at this
      exact Polynomial.X_ne_zero this)
    (by rw [CPolynomial.X_toPoly, Polynomial.eval_X])) List.not_mem_nil

theorem toPoly_ne_zero' {K : Type} [Field K] [DecidableEq K] {g : Poly K} (hg : g ≠ 0) :
    CPolynomial.toPoly g ≠ 0 := fun h =>
  hg (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))

/-! ## Part Q: `ℚ` -/

/-- **R-D4. `ℚ`'s finder: today's** `fastRationalRoots` (the root `0` included; ADR 0007 O2). -/
def rootFinderQ : RootFinder ℚ :=
  ⟨Poly.fastRationalRoots, fun _ _ h => Poly.mem_fastRationalRoots h, Poly.nodup_fastRationalRoots⟩

/-- **R-S1 (proved). `ℚ`'s finder is complete** (`mem_fastRationalRoots_of_eval_eq_zero`). -/
theorem rootFinderQ_complete : rootFinderQ.Complete := fun _ _ hg hr =>
  Poly.mem_fastRationalRoots_of_eval_eq_zero (toPoly_ne_zero' hg) hr

/-- **R-D4. `ℚ`'s root system.** -/
def rootSystemQ : RootSystem ℚ := ⟨rootFinderQ, rootFinderQ_complete⟩

/-- **R-S17 (proved; M-2). Two complete finders give the same roots, up to order** (from `sound`,
`complete` and `nodup`). -/
theorem RootFinder.perm_of_complete {K : Type} [Field K] [DecidableEq K] (F G : RootFinder K)
    (hF : F.Complete) (hG : G.Complete) (g : Poly K) (hg : g ≠ 0) :
    (F.roots g).Perm (G.roots g) :=
  (List.perm_ext_iff_of_nodup (F.nodup g) (G.nodup g)).2 fun r =>
    ⟨fun h => hG g r hg (F.sound g r h), fun h => hF g r hg (G.sound g r h)⟩

end Risch.Roots
