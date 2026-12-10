import Risch.AlgC.M4.P6.RiemConj

/-!
# ADR 0062 P6 (§2.27): **Riemann's inequality on P** (`riemann_P`)

For a smooth plane curve `F = 0` over `k` (monic in `y` of degree `n`, smooth at its affine points over `K`, and
`F_n(1, ·)` separable over `K`, so the `n` points at infinity have `e = 1`), a `k`-rational divisor `D` on `PtK3 K`
and `q₀ ∈ k[X]` whose zeros bound `D`'s affine part: `ℓ(D) ≥ deg D + 1 − g`, `g = (n − 1)(n − 2)/2`, as `r`
`k`-independent vectors of `LKqP` (`b/q₀ ∈ L(D)`). Any field `K` algebraically closed and algebraic over a perfect
`k`: in particular `k = 𝔽_p`, `K = 𝔽̄_p` (the reduced curve, for `ordRedP_complete`).

The count (milestone 3's `riemann_core3`, on P's model):
- the monomials `xⁱyʲ`, `i + j ≤ M = deg q₀ + m` (`m = max(n, max_u D(∞_u))`): `n(M + 1) − n(n − 1)/2` of them;
- affine conditions (`exists_condP`) at the points where `c = ord q₀ − D > 0`: `Σ c = n·deg q₀ − deg_aff D`;
- conditions at infinity (`exists_condInf`): `Σ_u (m − D(∞_u)) = n·m − deg_∞ D`;
- one class representative each, costed by `class_cost`;
- `n(M + 1) − n(n − 1)/2 − (n·deg q₀ − deg_aff D) − (n·m − deg_∞ D) = deg D + 1 − g`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial IntermediateField Risch.GC Risch.AlgC.M3 Risch.G5

lemma le_ofENat (c : ℕ) (o : ℕ∞) (h : (c : ℕ∞) ≤ o) : ((c : ℤ) : WithTop ℤ) ≤ ofENat o := by
  cases o using ENat.recTopCoe with
  | top => exact le_top
  | coe o => exact WithTop.coe_le_coe.2 (Int.ofNat_le.2 (ENat.coe_le_coe.1 h))

lemma genus_cast (n : ℕ) (hn : 1 ≤ n) : (((n - 1) * (n - 2) : ℕ) : ℤ) = (n : ℤ) * n - 3 * n + 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    norm_num
  · push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub h]
    ring

/-- `PtK3`'s affine points as `PtK` (`none` at infinity). -/
def toPtK {K : Type} : PtK3 K → PtK K
  | .inl x => some x
  | .inr _ => none

section Setup

variable {K k : Type} [Field K] [DecidableEq K] [Field k] [Algebra k K]

/-- The affine excess `ord q − D` at an affine point. -/
noncomputable def cAff (F : K[X][X]) (q : K[X]) (D : PtK3 K →₀ ℤ) (P : PtK K) : ℤ :=
  oqP F q (ptx P).1 (ptx P).2 - D (.inl (ptx P))

/-- The affine degree. -/
noncomputable def degAff (D : PtK3 K →₀ ℤ) : ℤ := ∑ P ∈ D.support.filter (fun P => P.isLeft), D P

lemma onCurve_conjK (F : k[X][X]) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η')
    (h0 : evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0) :
    evalAt (F.map (mapRingHom (algebraMap k K))) ξ' η' = 0 := by
  obtain ⟨σ, hξ, hη⟩ := h
  have e : ∀ τ : k⟮ξ, η⟯ →ₐ[k] K, evalAt (F.map (mapRingHom (algebraMap k K))) (τ ⟨ξ, mem_adj_left k ξ η⟩)
      (τ ⟨η, mem_adj_right k ξ η⟩) =
      τ (evalAt (F.map (mapRingHom (algebraMap k k⟮ξ, η⟯))) ⟨ξ, mem_adj_left k ξ η⟩ ⟨η, mem_adj_right k ξ η⟩) := by
    intro τ
    rw [← map_algHom_biv τ F]
    exact evalAt_mapP (τ : k⟮ξ, η⟯ →+* K) _ _ _
  have h1 := e (k⟮ξ, η⟯).val
  have h2 := e σ
  rw [hξ, hη] at h2
  rw [h2]
  have : evalAt (F.map (mapRingHom (algebraMap k k⟮ξ, η⟯))) ⟨ξ, mem_adj_left k ξ η⟩ ⟨η, mem_adj_right k ξ η⟩ = 0 := by
    apply (k⟮ξ, η⟯).val.toRingHom.injective
    rw [map_zero]
    exact h1.symm.trans h0
  rw [this, map_zero]

lemma root_conjK (q : k[X]) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η') (h0 : (q.map (algebraMap k K)).IsRoot ξ) :
    (q.map (algebraMap k K)).IsRoot ξ' := by
  obtain ⟨σ, hξ, -⟩ := h
  have e : ∀ τ : k⟮ξ, η⟯ →ₐ[k] K, (q.map (algebraMap k K)).eval (τ ⟨ξ, mem_adj_left k ξ η⟩) =
      τ ((q.map (algebraMap k k⟮ξ, η⟯)).eval ⟨ξ, mem_adj_left k ξ η⟩) := by
    intro τ
    rw [← map_algHom_poly τ q, eval_map]
    exact Polynomial.eval₂_at_apply (τ : k⟮ξ, η⟯ →+* K) _
  have h1 := e (k⟮ξ, η⟯).val
  have h2 := e σ
  rw [hξ] at h2
  rw [IsRoot, h2]
  have : (q.map (algebraMap k k⟮ξ, η⟯)).eval ⟨ξ, mem_adj_left k ξ η⟩ = 0 := by
    apply (k⟮ξ, η⟯).val.toRingHom.injective
    rw [map_zero]
    exact h1.symm.trans h0
  rw [this, map_zero]

lemma D_conjK {D : PtK3 K →₀ ℤ} (hD : RatK3 k D) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η') :
    D (.inl (ξ', η')) = D (.inl (ξ, η)) := by
  obtain ⟨σ, hξ, hη⟩ := h
  have := hD.1 ξ η σ
  rw [← hξ, ← hη]
  exact this

lemma cAff_conjK (F : k[X][X]) (q : k[X]) {D : PtK3 K →₀ ℤ} (hD : RatK3 k D) {ξ η ξ' η' : K}
    (h : ConjK k ξ η ξ' η') :
    cAff (F.map (mapRingHom (algebraMap k K))) (q.map (algebraMap k K)) D (some (ξ', η')) =
      cAff (F.map (mapRingHom (algebraMap k K))) (q.map (algebraMap k K)) D (some (ξ, η)) := by
  simp only [cAff, ptx, Option.getD_some]
  rw [oqP_conj F q h, D_conjK hD h]

end Setup

section AffSetup

variable {K k : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [Field k] [Algebra k K]

/-- **Stage 1 (affine).** The conditioned affine points `S`: on the curve, conjugation-closed, `cAff > 0` on `S`,
`cAff ≤ 0` elsewhere on the curve, and `Σ_S cAff = n·deg q₀ − deg_aff D`. -/
theorem aff_setup (n : ℕ) (hn : 1 ≤ n) (F : k[X][X]) (hshape : ∀ i, n < i → F.coeff i = 0) (hmon : F.coeff n = 1)
    (hsm : ∀ ξ η : K, evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0 →
      evalAt (dXL (F.map (mapRingHom (algebraMap k K)))) ξ η ≠ 0 ∨
        evalAt (derivative (F.map (mapRingHom (algebraMap k K)))) ξ η ≠ 0)
    (D : PtK3 K →₀ ℤ) (hD : RatK3 k D) (hDc : ∀ P, D P ≠ 0 → onCurveP n (F.map (mapRingHom (algebraMap k K))) P)
    (q₀ : k[X]) (hq₀ : q₀ ≠ 0)
    (hpole : ∀ ξ η : K, evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0 →
      ((D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordP n (F.map (mapRingHom (algebraMap k K))) (cstK n (q₀.map (algebraMap k K))) (.inl (ξ, η))) :
    ∃ S : Finset (PtK K),
      (∀ P ∈ S, ∃ ξ η, P = some (ξ, η) ∧ evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0) ∧
      (∀ P ∈ S, 0 < cAff (F.map (mapRingHom (algebraMap k K))) (q₀.map (algebraMap k K)) D P) ∧
      (∀ ξ η, evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0 → some (ξ, η) ∉ S →
        cAff (F.map (mapRingHom (algebraMap k K))) (q₀.map (algebraMap k K)) D (some (ξ, η)) ≤ 0) ∧
      (∀ ξ η ξ' η', some (ξ, η) ∈ S → ConjK k ξ η ξ' η' → some (ξ', η') ∈ S) ∧
      ∑ P ∈ S, cAff (F.map (mapRingHom (algebraMap k K))) (q₀.map (algebraMap k K)) D P =
        ((n * q₀.natDegree : ℕ) : ℤ) - degAff D := by
  classical
  set FK := F.map (mapRingHom (algebraMap k K)) with hFK
  set qK := q₀.map (algebraMap k K) with hqK
  have hqK0 : qK ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hq₀
  have hshK : ∀ i, n < i → FK.coeff i = 0 := fun i hi => by rw [hFK, coeff_map, hshape i hi, map_zero]
  have hmonK : FK.coeff n = 1 := by rw [hFK, coeff_map, hmon, map_one]
  have hfib : ∀ ξ : K, FK.map (evalRingHom ξ) ≠ 0 := fun ξ => (natDegree_fib n FK hshK hmonK ξ).2
  set c := cAff FK qK D with hcdef
  -- `c ≥ 0` on the curve, from `hpole`
  have hc0 : ∀ ξ η, evalAt FK ξ η = 0 → 0 ≤ c (some (ξ, η)) := by
    intro ξ η hP
    have h := hpole ξ η hP
    rw [ordP_cst_inl n FK hn qK hqK0 ξ η hP (hsm ξ η hP) (hfib ξ)] at h
    have h' := WithTop.coe_le_coe.1 h
    simp only [hcdef, cAff, ptx, Option.getD_some]
    omega
  -- the candidate points
  set Zf := fibrePts FK qK with hZf
  set Zd : Finset (PtK K) := (D.support.filter fun P => P.isLeft).image toPtK with hZd
  have hZdmem : ∀ P, P ∈ Zd ↔ ∃ ξ η, P = some (ξ, η) ∧ D (.inl (ξ, η)) ≠ 0 := by
    intro P
    simp only [hZd, Finset.mem_image, Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨Q, ⟨hQ, hL⟩, rfl⟩
      rcases Q with ⟨ξ, η⟩ | u
      · exact ⟨ξ, η, rfl, hQ⟩
      · simp at hL
    · rintro ⟨ξ, η, rfl, h⟩
      exact ⟨.inl (ξ, η), ⟨h, rfl⟩, rfl⟩
  set Z := Zf ∪ Zd with hZ
  have hZaff : ∀ P ∈ Z, ∃ ξ η, P = some (ξ, η) ∧ evalAt FK ξ η = 0 := by
    intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · obtain ⟨ξ, η, rfl, -, h0⟩ := (mem_fibrePts FK qK hqK0 hfib P).1 h
      exact ⟨ξ, η, rfl, h0⟩
    · obtain ⟨ξ, η, rfl, h0⟩ := (hZdmem P).1 h
      exact ⟨ξ, η, rfl, hDc _ h0⟩
  have hoff : ∀ ξ η, some (ξ, η) ∉ Z → c (some (ξ, η)) = 0 := by
    intro ξ η hnot
    have hD0 : D (.inl (ξ, η)) = 0 := by
      by_contra h0; exact hnot (Finset.mem_union_right _ ((hZdmem _).2 ⟨ξ, η, rfl, h0⟩))
    have hoq : oqP FK qK ξ η = 0 := by
      by_cases hr : qK.IsRoot ξ
      · have h0 : ¬ (FK.map (evalRingHom ξ)).IsRoot η := fun h0 =>
          hnot (Finset.mem_union_left _ ((mem_fibrePts FK qK hqK0 hfib _).2 ⟨ξ, η, rfl, hr, h0⟩))
        simp only [oqP, rootMultiplicity_eq_zero h0, mul_zero, Nat.cast_zero]
      · simp only [oqP, rootMultiplicity_eq_zero hr, zero_mul, Nat.cast_zero]
    simp only [hcdef, cAff, ptx, Option.getD_some, hoq, hD0, sub_zero]
  set S := Z.filter fun P => 0 < c P with hS
  refine ⟨S, fun P hP => hZaff P (Finset.mem_filter.1 hP).1, fun P hP => (Finset.mem_filter.1 hP).2, ?_, ?_, ?_⟩
  · intro ξ η _ hnS
    by_cases hZm : some (ξ, η) ∈ Z
    · by_contra h; push Not at h; exact hnS (Finset.mem_filter.2 ⟨hZm, h⟩)
    · rw [hoff ξ η hZm]
  · intro ξ η ξ' η' hSm hc
    obtain ⟨hZm, hpos⟩ := Finset.mem_filter.1 hSm
    refine Finset.mem_filter.2 ⟨?_, by rw [hcdef, cAff_conjK F q₀ hD hc]; exact hpos⟩
    rcases Finset.mem_union.1 hZm with h | h
    · obtain ⟨ξ0, η0, he, hr, h0⟩ := (mem_fibrePts FK qK hqK0 hfib _).1 h
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Finset.mem_union_left _ ((mem_fibrePts FK qK hqK0 hfib _).2
        ⟨ξ', η', rfl, root_conjK q₀ hc hr, onCurve_conjK F hc h0⟩)
    · obtain ⟨ξ0, η0, he, h0⟩ := (hZdmem _).1 h
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Finset.mem_union_right _ ((hZdmem _).2 ⟨ξ', η', rfl, by rw [D_conjK hD hc]; exact h0⟩)
  · -- the sum
    have hZnn : ∀ P ∈ Z, 0 ≤ c P := fun P hP => by
      obtain ⟨ξ, η, rfl, h0⟩ := hZaff P hP; exact hc0 ξ η h0
    rw [Finset.sum_filter_of_ne fun P hP hne => lt_of_le_of_ne (hZnn P hP) (Ne.symm hne)]
    simp only [hcdef, cAff]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ Z, oqP FK qK (ptx P).1 (ptx P).2 = ((n * q₀.natDegree : ℕ) : ℤ) := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := Zd)) ?_, sum_oq_fibre n FK hshK hmonK qK,
        natDegree_map]
      intro P hPZ hPf
      obtain ⟨ξ, η, rfl, h0⟩ := hZaff P hPZ
      simp only [ptx, Option.getD_some]
      by_cases hr : qK.IsRoot ξ
      · exact absurd ((mem_fibrePts FK qK hqK0 hfib _).2 ⟨ξ, η, rfl, hr, h0⟩) hPf
      · simp only [oqP, rootMultiplicity_eq_zero hr, zero_mul, Nat.cast_zero]
    have h2 : ∑ P ∈ Z, D (.inl (ptx P)) = degAff D := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := Zf)) ?_]
      · rw [hZd, Finset.sum_image]
        · refine Finset.sum_congr rfl fun P hP => ?_
          rcases P with ⟨ξ, η⟩ | u
          · rfl
          · simp at hP
        · intro P hP Q hQ he
          rcases P with ⟨ξ, η⟩ | u
          · rcases Q with ⟨ξ', η'⟩ | u'
            · simp only [toPtK, Option.some.injEq] at he; rw [he]
            · simp at hQ
          · simp at hP
      · intro P hPZ hPd
        obtain ⟨ξ, η, rfl, -⟩ := hZaff P hPZ
        by_contra h0
        exact hPd ((hZdmem _).2 ⟨ξ, η, rfl, h0⟩)
    rw [h1, h2]

end AffSetup

end Risch.AlgC.M4.P6
