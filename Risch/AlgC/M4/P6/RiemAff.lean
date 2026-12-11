import Risch.AlgC.M4.P6.Model

/-!
# ADR 0062 P6: Riemann's inequality on P, the affine bookkeeping

Over an algebraically closed `K`, for `F` monic in `y` of degree `n` and smooth at its affine points:
- `ordP_cst_inl`: `ord_{(ξ, η)} q(x) = mult_ξ(q)·mult_η F(ξ, ·)`;
- `fibrePts`: the points over the roots of `q`; `sum_oq_fibre`: `Σ` of those orders is `n·deg q`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.G5

section Aff

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (n : ℕ) (F : K[X][X])

/-- The integer order of `q(x)` at `(ξ, η)`. -/
noncomputable def oqP (q : K[X]) (ξ η : K) : ℤ :=
  (q.rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ)

theorem ordP_cst_inl (hn : 1 ≤ n) (q : K[X]) (hq : q ≠ 0) (ξ η : K) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) (hf : F.map (evalRingHom ξ) ≠ 0) :
    ordP n F (cstK n q) (.inl (ξ, η)) = ((oqP F q ξ η : ℤ) : WithTop ℤ) := by
  rw [ordP, bivOfVec_cstK n hn, ordAff_C F q ξ η h0 hsm hf hq, oqP]
  rfl

/-- The points over the roots of `q`. -/
noncomputable def fibrePts (q : K[X]) : Finset (PtK K) :=
  q.roots.toFinset.biUnion fun ξ => (F.map (evalRingHom ξ)).roots.toFinset.image fun η => some (ξ, η)

lemma mem_fibrePts (q : K[X]) (hq : q ≠ 0) (hF : ∀ ξ : K, F.map (evalRingHom ξ) ≠ 0) (P : PtK K) :
    P ∈ fibrePts F q ↔ ∃ ξ η, P = some (ξ, η) ∧ q.IsRoot ξ ∧ evalAt F ξ η = 0 := by
  simp only [fibrePts, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset, mem_roots hq,
    mem_roots (hF _)]
  constructor
  · rintro ⟨ξ, hξ, η, hη, rfl⟩; exact ⟨ξ, η, rfl, hξ, hη⟩
  · rintro ⟨ξ, η, rfl, hξ, hη⟩; exact ⟨ξ, hξ, η, hη, rfl⟩

/-- **The fibre sum**: `Σ_{P over the roots of q} ord_P q = n·deg q`. -/
theorem sum_oq_fibre (hshape : ∀ i, n < i → F.coeff i = 0) (hmon : F.coeff n = 1) (q : K[X]) :
    ∑ P ∈ fibrePts F q, oqP F q (ptx P).1 (ptx P).2 = ((n * q.natDegree : ℕ) : ℤ) := by
  rw [fibrePts, Finset.sum_biUnion]
  · have hinner : ∀ ξ ∈ q.roots.toFinset,
        ∑ P ∈ (F.map (evalRingHom ξ)).roots.toFinset.image (fun η => some (ξ, η)), oqP F q (ptx P).1 (ptx P).2 =
          ((q.rootMultiplicity ξ * n : ℕ) : ℤ) := by
      intro ξ _
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      simp only [ptx, Option.getD_some, oqP]
      rw [← Nat.cast_sum, ← Finset.mul_sum, sum_rootMultiplicity, (natDegree_fib n F hshape hmon ξ).1]
    rw [Finset.sum_congr rfl hinner, ← Nat.cast_sum, ← Finset.sum_mul, sum_rootMultiplicity, mul_comm]
  · intro ξ₁ _ ξ₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨η₁, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨η₂, -, h⟩ := Finset.mem_image.1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

end Aff

end Risch.AlgC.M4.P6
