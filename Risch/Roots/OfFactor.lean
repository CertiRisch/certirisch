import Risch.Roots.Interface
import Risch.AlgC.F2.Deliver

/-!
# ADR 0059 Part N: the root system of a factorization system (number fields from F2)

`FactorSystem.linRoots` (R-D5): the roots of the monic linear factors, each re-checked by
evaluation. Sound for every system (R-S2), complete (R-S3: a root `r` gives the monic irreducible
`X − C r`, which divides some factor, hence equals it). `rootSystemNF` (R-D6) from F2's
`factorSystemNF`.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly

/-! ## Part N: from a factorization system (number fields from F2) -/

section OfFactor
variable {K : Type} [Field K] [DecidableEq K]

/-- **R-D5. The roots read off a factorization:** the roots `−q₀` of its monic linear factors
`z + q₀`, each re-checked by evaluation (so soundness holds for every `g` and every factorization
system), without duplicates; none for `g = 0`. -/
def _root_.Risch.AlgC.FactorSystem.linRoots (F : Risch.AlgC.FactorSystem K) (g : Poly K) : List K :=
  if g = 0 then [] else
  (((F.factor g).filterMap fun qe =>
      if qe.1.natDegree = 1 then some (-(qe.1.coeff 0)) else none).filter
    fun r => decide (g.eval r = 0)).dedup

/-- **R-S2 (proved).** Every listed number is a root. -/
theorem _root_.Risch.AlgC.FactorSystem.linRoots_sound (F : Risch.AlgC.FactorSystem K) (g : Poly K) (r : K)
    (h : r ∈ F.linRoots g) : (CPolynomial.toPoly g).eval r = 0 := by
  unfold Risch.AlgC.FactorSystem.linRoots at h
  split at h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff, CPolynomial.eval_toPoly] at h
    exact h.2

/-- **R-D5. The finder of a factorization system.** -/
def _root_.Risch.AlgC.FactorSystem.toRootFinder (F : Risch.AlgC.FactorSystem K) : RootFinder K :=
  ⟨F.linRoots, F.linRoots_sound, fun g => by
    unfold Risch.AlgC.FactorSystem.linRoots; split
    · exact List.nodup_nil
    · exact List.nodup_dedup _⟩

/-- **R-S3 (completeness from unique factorization: `r` a root of `g ≠ 0` gives the monic
irreducible `X − C r ∣ g = lc · Π qᵉ`; an irreducible dividing a product of monic irreducibles is
associated to one of them (`Irreducible.dvd_prod`-style, `Prime` in the UFD `K[X]`), and two monic
associates are equal, so some factor `q = X − C r`, of degree 1, with `−q₀ = r`; it passes the
evaluation check). -/
theorem _root_.Risch.AlgC.FactorSystem.toRootFinder_complete (F : Risch.AlgC.FactorSystem K) :
    F.toRootFinder.Complete := by
  intro g r hg hr
  show r ∈ F.linRoots g
  obtain ⟨hprod, -, hfac⟩ := F.spec g hg
  have hp : Polynomial.C g.leadingCoeff *
      ((F.factor g).map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod = CPolynomial.toPoly g := by
    have := congrArg CPolynomial.toPolyRingHom hprod
    rw [map_mul, map_list_prod, List.map_map] at this
    simpa [Function.comp_def, map_pow, CPolynomial.C_toPoly] using this
  have hlc : g.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.2 (toPoly_ne_zero' hg)
  have hprime := Polynomial.prime_X_sub_C r
  have hdvd : Polynomial.X - Polynomial.C r ∣ CPolynomial.toPoly g := Polynomial.dvd_iff_isRoot.2 hr
  rw [← hp] at hdvd
  have hdvd2 : Polynomial.X - Polynomial.C r ∣
      ((F.factor g).map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod := by
    rcases hprime.dvd_or_dvd hdvd with h | h
    · exact absurd (isUnit_of_dvd_unit h (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hlc)))
        hprime.not_isUnit
    · exact h
  obtain ⟨a, ha, had⟩ := hprime.dvd_prod_iff.1 hdvd2
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 ha
  have hq := hprime.dvd_of_dvd_pow had
  obtain ⟨hmon, hirr, -⟩ := hfac qe hqe
  have hmon' : (CPolynomial.toPoly qe.1).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hmon]
  have heq : Polynomial.X - Polynomial.C r = CPolynomial.toPoly qe.1 :=
    Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C r) hmon'
      (associated_of_dvd_dvd hq ((Polynomial.irreducible_X_sub_C r).dvd_symm hirr hq))
  have hdeg : qe.1.natDegree = 1 := by
    rw [CPolynomial.natDegree_toPoly, ← heq, Polynomial.natDegree_X_sub_C]
  have hc0 : -(qe.1.coeff 0) = r := by
    rw [CPolynomial.coeff_toPoly, ← heq]; simp
  unfold Risch.AlgC.FactorSystem.linRoots
  rw [if_neg hg, List.mem_dedup, List.mem_filter, List.mem_filterMap]
  refine ⟨⟨qe, hqe, by rw [if_pos hdeg, hc0]⟩, decide_eq_true ?_⟩
  rw [CPolynomial.eval_toPoly]; exact hr

/-- **R-D5. The root system of a factorization system.** -/
def _root_.Risch.AlgC.FactorSystem.toRootSystem (F : Risch.AlgC.FactorSystem K) : RootSystem K :=
  ⟨F.toRootFinder, F.toRootFinder_complete⟩

end OfFactor

/-- **R-D6. Number fields: from F2's deliverable** (ADR 0056 F2-D7). -/
def rootSystemNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] :
    RootSystem (Risch.NumField.NF P) :=
  (Risch.AlgC.F2.factorSystemNF P).toRootSystem

end Risch.Roots
