import Risch.G5.K.RedDS2
import Risch.G5.RedOverPl

/-!
# K0-3 step 4: G5c milestone 2 (C2g) over `K`: the points over a place

The four declarations of `main`'s `RedOverPl` that scope (a) reaches, with `OverPl` → `OverPlσ (embσ σ₀)`
and `toKK` → `toKKσ σ₀` (class σ (kind 1), for every `σ₀`):
* `overPl_inl_eqσ`: a point over a finite place `v` has `v` as its evaluation kernel.
* `overPl_finiteσ`: the points over any place form a finite set (the `x`-values are roots of a nonzero
  element of `v ∩ K[x]`, through `σ₀`).
* `overPl_atMostOneσ`: a point lies over at most one place.
`main`'s `ptsOver`, `mem_ptsOver` (any field) are reused; `redDiv_single` and its helpers are not
reached by scope (a) and are not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Helpers

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma overPl_inl_iffσ (σ₀ : K →+* ℚ_[p]) {f : Poly K} (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (ξ η : 𝕂) :
    OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η)) ↔
      (η ^ C.n = (toKKσ σ₀ (CPolynomial.toPoly f)).eval ξ ∧
        ∀ (z : FF C) (b : Fin C.n → K[X]), InRK C z b → Risch.GC.K.Place.val C (.inl v) z < 1 →
          evKσ (embσ σ₀) b ξ η = 0) := by
  simp only [OverPlσ, toKKσ, eval_map]

end Helpers

section Points

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

lemma overPl_inl_eqσ (σ₀ : K →+* ℚ_[p]) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (ξ η : 𝕂)
    (hP : OverPlσ (embσ σ₀) C f (.inl v) (some (ξ, η)))
    (hon : η ^ C.n = (toKKσ σ₀ (CPolynomial.toPoly f)).eval ξ :=
      ((overPl_inl_iffσ C σ₀ v ξ η).1 hP).1) :
    v.asIdeal = evIdealσ C hf gw hgw σ₀ ξ η hon :=
  v.isMaximal.eq_of_le (evIdeal_ne_topσ C hf gw hgw σ₀ ξ η hon)
    (le_evIdealσ C hf gw hgw σ₀ ξ η hon v hP)

include hf gw hgw in
/-- **The points over any place are finitely many** (re-review L-2). -/
theorem overPl_finiteσ (σ₀ : K →+* ℚ_[p]) (v : Risch.GC.K.Place C) :
    {P : G5.PtK 𝕂 | OverPlσ (embσ σ₀) C f v P}.Finite := by
  classical
  rcases v with v | w
  · have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
    obtain ⟨u, huv, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    obtain ⟨q, hqv, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.under_ne_bot_of_integral_mem hu0 huv (integralClosure.isIntegral u))
    have hqK : toKKσ σ₀ q ≠ 0 := (Polynomial.map_ne_zero_iff (embσ σ₀).injective).2 hq0
    set F := toKKσ σ₀ (CPolynomial.toPoly f)
    refine (Finset.finite_toSet (G5.ptsOver C.n F (toKKσ σ₀ q).roots.toFinset)).subset ?_
    rintro (_ | ⟨ξ, η⟩) hP
    · exact absurd hP (by simp [OverPlσ])
    · have hon := ((overPl_inl_iffσ C σ₀ v ξ η).1 hP).1
      have hev := (mem_evIdealσ C hf gw hgw σ₀ ξ η hon _).1
        ((overPl_inl_eqσ C hf gw hgw σ₀ v ξ η hP hon) ▸
          (show algebraMap K[X] (Risch.GC.K.OC C) q ∈ v.asIdeal from hqv))
      rw [coOC_polyK, evKσ_polyB σ₀ hn] at hev
      exact G5.mem_ptsOver C.n hn F _ ξ η (Multiset.mem_toFinset.2 ((mem_roots hqK).2 hev)) hon
  · refine (Set.finite_singleton (none : G5.PtK 𝕂)).subset ?_
    rintro (_ | ⟨ξ, η⟩) hP
    · rfl
    · exact absurd hP (by simp [OverPlσ])

include hf gw hgw in
/-- **A point lies over at most one place.** -/
theorem overPl_atMostOneσ (σ₀ : K →+* ℚ_[p]) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v₁ v₂ : Risch.GC.K.Place C) (P : G5.PtK 𝕂)
    (h₁ : OverPlσ (embσ σ₀) C f v₁ P) (h₂ : OverPlσ (embσ σ₀) C f v₂ P) : v₁ = v₂ := by
  cases P with
  | none =>
    rcases v₁ with v₁ | w₁
    · exact (show False from h₁).elim
    rcases v₂ with v₂ | w₂
    · exact (show False from h₂).elim
    rw [infPlace_uniqueK C f hf hgcd gw hgw w₁ w₂]
  | some pt =>
    obtain ⟨ξ, η⟩ := pt
    rcases v₁ with v₁ | w₁
    swap
    · exact (show False from h₁).elim
    rcases v₂ with v₂ | w₂
    swap
    · exact (show False from h₂).elim
    congr 1
    apply HeightOneSpectrum.ext
    rw [overPl_inl_eqσ C hf gw hgw σ₀ v₁ ξ η h₁, overPl_inl_eqσ C hf gw hgw σ₀ v₂ ξ η h₂]

end Points

end Risch.G5.K
