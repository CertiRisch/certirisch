import Risch.AlgC.M4.P6.FibreSum
import Risch.AlgC.M4.P6.InfSum

/-!
# ADR 0062 P6 (C, item (d)): a function's divisor has degree 0 on P, in any characteristic

`sum_ordP_zero` (the plane `sum_ordK3_zero`): over an algebraically closed `E`, for `F` of class P's shape, monic of
degree `n` in `y`, smooth (`SmoothProjP`) with `F_n(1, ·)` separable, and `b` with `R = Res_y(F, Σ bₖyᵏ) ≠ 0`, the
orders of `b` over any finite set of points containing its support sum to `0`. The affine points give `deg R`
(`fibre_sum`, through `sum_rootMultiplicity`) and the points at infinity `−deg R` (`inf_sum`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

variable {E : Type} [Field E]

open Classical in
/-- **Degree zero.** -/
theorem sum_ordP_zero [IsAlgClosed E] [DecidableEq E] (n : ℕ) (F : E[X][X])
    (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hmon : F.Monic) (hdeg : F.natDegree = n)
    (hsm : SmoothProjP n F) (hsep : (topF n F).Separable) (b : Fin n → E[X])
    (hR : resultant F (bivOfVec b) ≠ 0) (T : Finset (PtK3 E))
    (hA : ∀ ξ η, evalAt F ξ η = 0 → (resultant F (bivOfVec b)).IsRoot ξ → (.inl (ξ, η) : PtK3 E) ∈ T)
    (hI : ∀ u, (topF n F).IsRoot u → (.inr u : PtK3 E) ∈ T) :
    ∑ P ∈ T, (if onCurveP n F P then (ordP n F b P).untopD 0 else 0) = 0 := by
  classical
  set B := bivOfVec b with hBdef
  set R := resultant F B with hRdef
  set val : PtK3 E → ℤ := fun P => if onCurveP n F P then (ordP n F b P).untopD 0 else 0 with hval
  have hF0 : ∀ ξ : E, F.map (evalRingHom ξ) ≠ 0 := fun ξ => (hmon.map _).ne_zero
  set Sf : E → Finset E := fun ξ => (F.map (evalRingHom ξ)).roots.toFinset with hSf
  have hmemSf : ∀ ξ η, η ∈ Sf ξ ↔ evalAt F ξ η = 0 := fun ξ η => by
    rw [hSf, Multiset.mem_toFinset, mem_roots (hF0 ξ)]; rfl
  have hfib := fun ξ => fibre_sum F hmon hsm.1 B hR ξ
  have hfin : ∀ ξ, ∀ η ∈ Sf ξ, ordAff F B ξ η ≠ ⊤ := fun ξ η hη h => by
    have h1 : ∑ η ∈ Sf ξ, ordAff F B ξ η = ⊤ := WithTop.sum_eq_top.2 ⟨η, hη, h⟩
    rw [hfib ξ] at h1
    exact ENat.coe_ne_top _ h1
  have hvalA : ∀ ξ, ∀ η ∈ Sf ξ, val (.inl (ξ, η)) = ((ordAff F B ξ η).toNat : ℤ) := fun ξ η hη => by
    have h0 := (hmemSf ξ η).1 hη
    have hon : onCurveP n F (.inl (ξ, η)) := h0
    simp only [hval, if_pos hon, ordP]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ordAff F B ξ η = m := ⟨_, (ENat.coe_toNat (hfin ξ η hη)).symm⟩
    rw [hm, ENat.toNat_coe]
    rfl
  have hfibZ : ∀ ξ, ∑ η ∈ Sf ξ, val (.inl (ξ, η)) = (R.rootMultiplicity ξ : ℤ) := fun ξ => by
    rw [Finset.sum_congr rfl (hvalA ξ), ← Nat.cast_sum]
    congr 1
    have h := hfib ξ
    rw [← Finset.sum_congr rfl fun η hη => ENat.coe_toNat (hfin ξ η hη), ← Nat.cast_sum] at h
    exact_mod_cast h
  have hzero : ∀ ξ η, evalAt F ξ η = 0 → ¬ R.IsRoot ξ → val (.inl (ξ, η)) = 0 := fun ξ η h0 hξ => by
    have hη := (hmemSf ξ η).2 h0
    have h := hfib ξ
    rw [rootMultiplicity_eq_zero hξ, Nat.cast_zero, Finset.sum_eq_zero_iff] at h
    rw [hvalA ξ η hη, h η hη]; rfl
  -- the support
  set SA : Finset (PtK3 E) := R.roots.toFinset.biUnion fun ξ => (Sf ξ).image fun η => .inl (ξ, η)
  set SI : Finset (PtK3 E) := (topF n F).roots.toFinset.image Sum.inr
  have hsub : SA ∪ SI ⊆ T := by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · obtain ⟨ξ, hξ, hP'⟩ := Finset.mem_biUnion.1 h
      obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hP'
      exact hA ξ η ((hmemSf ξ η).1 hη) ((mem_roots hR).1 (Multiset.mem_toFinset.1 hξ))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      exact hI u ((mem_roots hsep.ne_zero).1 (Multiset.mem_toFinset.1 hu))
  rw [← Finset.sum_subset hsub fun P _ hP => ?_]
  swap
  · rcases P with ⟨ξ, η⟩ | u
    · by_cases hon : onCurveP n F (.inl (ξ, η))
      · have h0 : evalAt F ξ η = 0 := hon
        refine hzero ξ η h0 fun hξ => hP (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨ξ,
          Multiset.mem_toFinset.2 ((mem_roots hR).2 hξ), Finset.mem_image.2 ⟨η, (hmemSf ξ η).2 h0, rfl⟩⟩))
      · simp only [hval, if_neg hon]
    · by_cases hon : onCurveP n F (.inr u)
      · exact absurd (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u,
          Multiset.mem_toFinset.2 ((mem_roots hsep.ne_zero).2 hon), rfl⟩)) hP
      · simp only [hval, if_neg hon]
  have hdisj : Disjoint SA SI := by
    rw [Finset.disjoint_left]
    intro P hA' hI'
    obtain ⟨ξ, -, hP'⟩ := Finset.mem_biUnion.1 hA'
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hI'
    exact Sum.inr_ne_inl hu
  rw [Finset.sum_union hdisj]
  -- the affine part is `deg R`
  have hSA : ∑ P ∈ SA, val P = (R.natDegree : ℤ) := by
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_congr rfl fun ξ _ => by
        rw [Finset.sum_image fun η _ η' _ h => (Prod.mk.inj (Sum.inl_injective h)).2, hfibZ ξ],
        ← Nat.cast_sum, sum_rootMultiplicity]
    · intro ξ _ ξ' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P h1 h2
      obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨η', -, h⟩ := Finset.mem_image.1 h2
      exact hne (Prod.mk.inj (Sum.inl_injective h)).1.symm
  -- the part at infinity is `−deg R`
  have hinf := inf_sum n F hsh hmon hdeg hsep b hR
  have hSI : ∑ P ∈ SI, val P = -(R.natDegree : ℤ) := by
    rw [Finset.sum_image fun u _ v _ h => Sum.inr_injective h]
    have hfinI : ∀ u ∈ (topF n F).roots.toFinset, ordInfDatum (infDatumP n F) b u ≠ ⊤ := fun u hu h => by
      have h1 := WithTop.sum_eq_top.2 ⟨u, hu, h⟩
      rw [hinf] at h1
      exact WithTop.coe_ne_top h1
    have hcoe : ∀ u ∈ (topF n F).roots.toFinset,
        ((val (.inr u) : ℤ) : WithTop ℤ) = ordInfDatum (infDatumP n F) b u := fun u hu => by
      have hon : onCurveP n F (.inr u) := (mem_roots hsep.ne_zero).1 (Multiset.mem_toFinset.1 hu)
      simp only [hval, if_pos hon, ordP]
      obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (hfinI u hu)
      rw [← hz, WithTop.untopD_coe]
    have h := hinf
    rw [← Finset.sum_congr rfl hcoe, ← WithTop.coe_sum] at h
    exact WithTop.coe_injective h
  rw [hSA, hSI, add_neg_cancel]

end Risch.AlgC.M4.P6
