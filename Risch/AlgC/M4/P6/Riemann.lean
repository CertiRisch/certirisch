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

lemma root_conjK' (q : k[X]) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η') (h0 : (q.map (algebraMap k K)).IsRoot η) :
    (q.map (algebraMap k K)).IsRoot η' := by
  obtain ⟨σ, -, hη⟩ := h
  have e : ∀ τ : k⟮ξ, η⟯ →ₐ[k] K, (q.map (algebraMap k K)).eval (τ ⟨η, mem_adj_right k ξ η⟩) =
      τ ((q.map (algebraMap k k⟮ξ, η⟯)).eval ⟨η, mem_adj_right k ξ η⟩) := by
    intro τ
    rw [← map_algHom_poly τ q, eval_map]
    exact Polynomial.eval₂_at_apply (τ : k⟮ξ, η⟯ →+* K) _
  have h1 := e (k⟮ξ, η⟯).val
  have h2 := e σ
  rw [hη] at h2
  rw [IsRoot, h2]
  have : (q.map (algebraMap k k⟮ξ, η⟯)).eval ⟨η, mem_adj_right k ξ η⟩ = 0 := by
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

section InfSetup

variable {K k : Type} [Field K] [DecidableEq K] [Field k] [Algebra k K]

/-- `D` at infinity is invariant under conjugation of `u` (through any `(ξ, u)`). -/
lemma Dinf_conjK {D : PtK3 K →₀ ℤ} (hD : RatK3 k D) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η') :
    D (.inr η') = D (.inr η) := by
  obtain ⟨σ, -, hη⟩ := h
  have hle : k⟮η⟯ ≤ k⟮ξ, η⟯ := adjoin_simple_le_iff.2 (mem_adj_right k ξ η)
  have := hD.2 η (σ.comp (IntermediateField.inclusion hle))
  rw [← hη]
  exact this

/-- **The degree splits** into the affine part and the points at infinity (`D` supported on the curve). -/
lemma degK3_split (D : PtK3 K →₀ ℤ) (Rts : Finset K) (hR : ∀ u, D (.inr u) ≠ 0 → u ∈ Rts) :
    degK3 D = degAff D + ∑ u ∈ Rts, D (.inr u) := by
  rw [degK3, Finsupp.sum, degAff, ← Finset.sum_filter_add_sum_filter_not D.support (fun P => P.isLeft)]
  congr 1
  rw [show ∑ u ∈ Rts, D (Sum.inr u) = ∑ P ∈ Rts.map Function.Embedding.inr, D P from
    (Finset.sum_map Rts Function.Embedding.inr D).symm]
  refine Finset.sum_subset (fun P hP => ?_) (fun P hP hnot => ?_)
  · simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hP
    rcases P with x | u
    · simp at hP
    · exact Finset.mem_map_of_mem _ (hR u hP.1)
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hP
    by_contra h0
    exact hnot (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, by simp⟩)

end InfSetup

section Main

/-- **Riemann's inequality on P** (P6, riskiest first). -/
theorem riemann_P {K k : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [Field k] [PerfectField k]
    [Algebra k K] [Algebra.IsAlgebraic k K]
    (n : ℕ) (hn : 1 ≤ n) (F : k[X][X]) (hshape : ∀ i, n < i → F.coeff i = 0) (hmon : F.coeff n = 1)
    (hsm : ∀ ξ η : K, evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0 →
      evalAt (dXL (F.map (mapRingHom (algebraMap k K)))) ξ η ≠ 0 ∨
        evalAt (derivative (F.map (mapRingHom (algebraMap k K)))) ξ η ≠ 0)
    (hsep : (topF n (F.map (mapRingHom (algebraMap k K)))).Separable)
    (D : PtK3 K →₀ ℤ) (hD : RatK3 k D) (hDc : ∀ P, D P ≠ 0 → onCurveP n (F.map (mapRingHom (algebraMap k K))) P)
    (q₀ : k[X]) (hq₀ : q₀ ≠ 0)
    (hpole : ∀ ξ η : K, evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0 →
      ((D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordP n (F.map (mapRingHom (algebraMap k K))) (cstK n (q₀.map (algebraMap k K))) (.inl (ξ, η))) :
    ∃ (r : ℕ) (v : Fin r → (Fin n → k[X])), LinearIndependent k v ∧ (∀ j, v j ∈ LKqP k n F q₀ D) ∧
      degK3 D - (genusP n : ℤ) + 1 ≤ r := by
  classical
  set FK := F.map (mapRingHom (algebraMap k K)) with hFK
  set qK := q₀.map (algebraMap k K) with hqK
  have hqK0 : qK ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hq₀
  have hshK : ∀ i, n < i → FK.coeff i = 0 := fun i hi => by rw [hFK, coeff_map, hshape i hi, map_zero]
  have hmonK : FK.coeff n = 1 := by rw [hFK, coeff_map, hmon, map_one]
  have hfib : ∀ ξ : K, FK.map (evalRingHom ξ) ≠ 0 := fun ξ => (natDegree_fib n FK hshK hmonK ξ).2
  have hint : ∀ x : K, IsIntegral k x := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  -- stage 1: affine
  obtain ⟨S, hSaff, hSpos, hSle, hSconj, hSsum⟩ := aff_setup n hn F hshape hmon hsm D hD hDc q₀ hq₀ hpole
  set c := cAff FK qK D with hcdef
  -- stage 2: infinity
  set Rts := (topF n FK).roots.toFinset with hRts
  have htop0 : topF n FK ≠ 0 := hsep.ne_zero
  have hmemR : ∀ u, u ∈ Rts ↔ (topF n FK).IsRoot u := fun u => by
    rw [hRts, Multiset.mem_toFinset, mem_roots htop0]
  have hcardR : Rts.card = n := card_rts n FK hmonK hsep
  have hRne : Rts.Nonempty := Finset.card_pos.1 (by omega)
  set m : ℤ := max (n : ℤ) (Rts.sup' hRne fun u => D (.inr u)) with hm
  have hmle : ∀ u ∈ Rts, D (.inr u) ≤ m := fun u hu =>
    (Finset.le_sup' (fun u => D (.inr u)) hu).trans (le_max_right _ _)
  have hnm : (n : ℤ) ≤ m := le_max_left _ _
  set M : ℕ := q₀.natDegree + m.toNat with hMdef
  have hM : (M : ℤ) = q₀.natDegree + m := by rw [hMdef]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hnM : n ≤ M + 1 := by omega
  set ci : K → ℤ := fun u => m - D (.inr u) with hci
  set ciP : PtK K → ℤ := fun P => ci (ptx P).2 with hciP
  set Si : Finset (PtK K) := (Rts.filter fun u => 0 < ci u).image fun u => some (0, u) with hSi
  have hSimem : ∀ P, P ∈ Si ↔ ∃ u, P = some (0, u) ∧ u ∈ Rts ∧ 0 < ci u := by
    intro P
    simp only [hSi, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hc⟩, rfl⟩; exact ⟨u, rfl, hu, hc⟩
    · rintro ⟨u, rfl, hu, hc⟩; exact ⟨u, ⟨hu, hc⟩, rfl⟩
  have hciconj : ∀ ξ η ξ' η', ConjK k ξ η ξ' η' → ciP (some (ξ', η')) = ciP (some (ξ, η)) := by
    intro ξ η ξ' η' h
    simp only [hciP, hci, ptx, Option.getD_some]
    rw [Dinf_conjK hD h]
  have hSiconj : ∀ ξ η ξ' η', some (ξ, η) ∈ Si → ConjK k ξ η ξ' η' → some (ξ', η') ∈ Si := by
    intro ξ η ξ' η' hP h
    obtain ⟨u, he, hu, hcu⟩ := (hSimem _).1 hP
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨hξ0, hηu⟩ := he
    subst hξ0
    subst hηu
    have hc' := hciconj 0 η ξ' η' h
    have hroot := root_conjK' (topF n F) h (by rw [← topF_mapP, ← hFK, ← hmemR]; exact hu)
    obtain ⟨σ, h1, -⟩ := h
    have hξ' : ξ' = 0 := by
      rw [← h1]
      exact (map_eq_zero_iff σ σ.injective).2 rfl
    subst hξ'
    refine (hSimem _).2 ⟨η', rfl, ?_, ?_⟩
    · rw [hmemR, hFK, topF_mapP]; exact hroot
    · simp only [hciP, ptx, Option.getD_some] at hc'
      rw [hc']; exact hcu
  letI : Setoid (PtK K) := conjSetoid k
  -- affine classes
  set T : Finset (Quotient (conjSetoid (K := K) k)) := S.image fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k))
    with hT
  have hout : ∀ q ∈ T, q.out ∈ S := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
    have hr : ConjPt k (⟦P⟧ : Quotient (conjSetoid (K := K) k)).out P := Quotient.mk_out P
    obtain ⟨ξ, η, rfl, -⟩ := hSaff P hP
    rcases hq' : (⟦some (ξ, η)⟧ : Quotient (conjSetoid (K := K) k)).out with _ | ⟨ξ', η'⟩
    · rw [hq'] at hr; exact hr.elim
    · rw [hq'] at hr; exact hSconj ξ η ξ' η' hP (conjK_symm hr)
  have hTaff : ∀ q ∈ T, q.out = some (ptx q.out) := by
    intro q hq
    obtain ⟨ξ, η, he, -⟩ := hSaff _ (hout q hq)
    rw [he]; rfl
  set L : T → IntermediateField k K := fun q => k⟮(ptx q.1.out).1, (ptx q.1.out).2⟯ with hL
  set cq : T → ℕ := fun q => (c q.1.out).toNat with hcq
  have hfd : ∀ q : T, FiniteDimensional k (L q) := fun q =>
    finiteDimensional_adjoin (fun x _ => hint x)
  have hΦex : ∀ q : T, ∃ Φ : (Fin n → k[X]) →ₗ[k] (Fin (cq q) → L q), ∀ b, Φ b = 0 →
      (cq q : ℕ∞) ≤ ordAff (F.map (mapRingHom (algebraMap k (L q))))
        ((bivOfVec b).map (mapRingHom (algebraMap k (L q))))
        ⟨(ptx q.1.out).1, mem_adj_left k _ _⟩ ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩ := by
    intro q
    obtain ⟨Φ0, h⟩ := exists_condP (L := L q) F ⟨(ptx q.1.out).1, mem_adj_left k _ _⟩
      ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩ (cq q)
    exact ⟨Φ0.comp (bivLin n), fun b hb => h _ hb⟩
  choose Φ hΦ using hΦex
  -- classes at infinity
  set Ti : Finset (Quotient (conjSetoid (K := K) k)) :=
    Si.image fun P => (⟦P⟧ : Quotient (conjSetoid (K := K) k)) with hTi
  have hSiaff : ∀ P ∈ Si, ∃ ξ η, P = some (ξ, η) := fun P hP => by
    obtain ⟨u, rfl, -⟩ := (hSimem P).1 hP; exact ⟨0, u, rfl⟩
  have houti : ∀ q ∈ Ti, q.out ∈ Si := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
    have hr : ConjPt k (⟦P⟧ : Quotient (conjSetoid (K := K) k)).out P := Quotient.mk_out P
    obtain ⟨ξ, η, rfl⟩ := hSiaff P hP
    rcases hq' : (⟦some (ξ, η)⟧ : Quotient (conjSetoid (K := K) k)).out with _ | ⟨ξ', η'⟩
    · rw [hq'] at hr; exact hr.elim
    · rw [hq'] at hr; exact hSiconj ξ η ξ' η' hP (conjK_symm hr)
  have hTiaff : ∀ q ∈ Ti, q.out = some (ptx q.out) := by
    intro q hq
    obtain ⟨ξ, η, he⟩ := hSiaff _ (houti q hq)
    rw [he]; rfl
  set Li : Ti → IntermediateField k K := fun q => k⟮(ptx q.1.out).1, (ptx q.1.out).2⟯ with hLi
  set cqi : Ti → ℕ := fun q => (ciP q.1.out).toNat with hcqi
  have hfdi : ∀ q : Ti, FiniteDimensional k (Li q) := fun q =>
    finiteDimensional_adjoin (fun x _ => hint x)
  have hΨex : ∀ q : Ti, ∃ Ψ : (Fin n → k[X]) →ₗ[k] (Fin (cqi q) → Li q), ∀ b, Ψ b = 0 →
      (cqi q : ℕ∞) ≤ (vStar M (fun i => (b i).map (algebraMap k (Li q)))
        (brInf n (F.map (mapRingHom (algebraMap k (Li q)))) ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩)).order :=
    fun q => exists_condInf M _ (cqi q)
  choose Ψ hΨ using hΨex
  -- the monomials and the kernel
  haveI : ∀ q : T, FiniteDimensional k (L q) := hfd
  haveI : ∀ q : Ti, FiniteDimensional k (Li q) := hfdi
  obtain ⟨r, v, hv, hspan, hker, hcard⟩ := exists_indep_ker (fun x : idxP n M => monoP (k := k) n x.1)
    (monoP_linIndep n M) ((LinearMap.pi Φ).prod (LinearMap.pi Ψ))
  have hwt : ∀ j (i : Fin n), (v j i).natDegree + i ≤ M := fun j i => weight_of_span n M hnM (v j) (hspan j) i
  refine ⟨r, v, hv, fun j => ?_, ?_⟩
  · intro P hP
    rcases P with ⟨ξ, η⟩ | w
    · -- affine points
      have hP0 : evalAt FK ξ η = 0 := hP
      change ordP n FK (cstK n qK) (.inl (ξ, η)) + ((-D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordP n FK (fun i => (v j i).map (algebraMap k K)) (.inl (ξ, η))
      rw [ordP_cst_inl n FK hn qK hqK0 ξ η hP0 (hsm ξ η hP0) (hfib ξ), ← WithTop.coe_add]
      have hval : ordP n FK (fun i => (v j i).map (algebraMap k K)) (.inl (ξ, η)) =
          ofENat (ordAff FK ((bivOfVec (v j)).map (mapRingHom (algebraMap k K))) ξ η) := by
        simp only [ordP]; rw [bivOfVec_map]
      rw [hval]
      have hcP : c (some (ξ, η)) = oqP FK qK ξ η + -D (.inl (ξ, η)) := by
        simp only [hcdef, cAff, ptx, Option.getD_some]; ring
      by_cases hPS : some (ξ, η) ∈ S
      · let q : T := ⟨⟦some (ξ, η)⟧, Finset.mem_image_of_mem _ hPS⟩
        have hb0 : Φ q (v j) = 0 := congrFun (congrArg Prod.fst (hker j)) q
        have h1 := hΦ q (v j) hb0
        have hr : ConjPt k q.1.out (some (ξ, η)) := Quotient.mk_out (some (ξ, η))
        have hT' : q.1.out = some (ptx q.1.out) := hTaff q.1 q.2
        have hr' : ConjK k (ptx q.1.out).1 (ptx q.1.out).2 ξ η := by
          have := hr; rw [hT'] at this; exact this
        have hcc : c (some (ptx q.1.out)) = c (some (ξ, η)) := (cAff_conjK F q₀ hD hr').symm
        have e1 : c q.1.out = c (some (ptx q.1.out)) := congrArg c hT'
        have hcqq : (cq q : ℤ) = c (some (ξ, η)) := by
          simp only [hcq]
          rw [e1, hcc, Int.toNat_of_nonneg (hSpos _ hPS).le]
        obtain ⟨σ, hσ1, hσ2⟩ := hr'
        have h2 := ordAff_transfer σ F (bivOfVec (v j)) ⟨(ptx q.1.out).1, mem_adj_left k _ _⟩
          ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩ (by rw [hσ1, hσ2]; exact hP0)
          (by rw [hσ1, hσ2]; exact hsm ξ η hP0)
        rw [hσ1, hσ2] at h2
        rw [h2] at h1
        rw [← hcP, ← hcqq]
        exact le_ofENat _ _ h1
      · have hle := hSle ξ η hP0 hPS
        rw [← hcP]
        exact le_trans (WithTop.coe_le_coe.2 hle) (ofENat_nonneg _)
    · -- points at infinity
      have hwR : w ∈ Rts := (hmemR w).2 hP
      change ordP n FK (cstK n qK) (.inr w) + ((-D (.inr w) : ℤ) : WithTop ℤ) ≤
        ordP n FK (fun i => (v j i).map (algebraMap k K)) (.inr w)
      simp only [ordP]
      rw [ordInf_cstK n FK w hn qK hqK0, natDegree_map,
        ordInf_eq n FK w M _ (fun i => by rw [natDegree_map]; exact hwt j i), ← WithTop.coe_add]
      have key : ((ci w).toNat : ℕ∞) ≤
          (vStar M (fun i => (v j i).map (algebraMap k K)) (brInf n FK w)).order := by
        by_cases hcw : 0 < ci w
        · have hPSi : some (0, w) ∈ Si := (hSimem _).2 ⟨w, rfl, hwR, hcw⟩
          let q : Ti := ⟨⟦some (0, w)⟧, Finset.mem_image_of_mem _ hPSi⟩
          have hb0 : Ψ q (v j) = 0 := congrFun (congrArg Prod.snd (hker j)) q
          have h1 := hΨ q (v j) hb0
          have hr : ConjPt k q.1.out (some (0, w)) := Quotient.mk_out (s := conjSetoid k) (some (0, w))
          have hT' : q.1.out = some (ptx q.1.out) := hTiaff q.1 q.2
          have hr' : ConjK k (ptx q.1.out).1 (ptx q.1.out).2 0 w := by
            have := hr; rw [hT'] at this; exact this
          have hcqq : cqi q = (ci w).toNat := by
            simp only [hcqi]
            rw [hT']
            exact congrArg Int.toNat (hciconj _ _ _ _ hr').symm
          obtain ⟨σ, -, hσu⟩ := hr'
          have h2 := vStar_order_transfer σ n F ⟨(ptx q.1.out).2, mem_adj_right k _ _⟩
            (by rw [hσu, ← hFK]; exact (hmemR w).1 hwR) (by rw [← hFK]; exact hsep) M (v j)
          rw [hσu] at h2
          rw [← hcqq]
          exact h1.trans_eq h2
        · have : (ci w).toNat = 0 := Int.toNat_eq_zero.2 (by omega)
          rw [this]; simp
      have hciw : 0 ≤ ci w := sub_nonneg.2 (hmle w hwR)
      cases ho : (vStar M (fun i => (v j i).map (algebraMap k K)) (brInf n FK w)).order using ENat.recTopCoe with
      | top => exact le_top
      | coe o =>
        rw [ho] at key
        have hko : (ci w).toNat ≤ o := ENat.coe_le_coe.1 key
        show ((-(q₀.natDegree : ℤ) + -D (.inr w) : ℤ) : WithTop ℤ) ≤ ((o : ℤ) : WithTop ℤ) - ((M : ℤ) : WithTop ℤ)
        rw [show ((o : ℤ) : WithTop ℤ) - ((M : ℤ) : WithTop ℤ) = (((o : ℤ) - M : ℤ) : WithTop ℤ) from rfl]
        refine WithTop.coe_le_coe.2 ?_
        have : ((ci w).toNat : ℤ) = ci w := Int.toNat_of_nonneg hciw
        have hko' : ci w ≤ (o : ℤ) := by rw [← this]; exact_mod_cast hko
        simp only [hci] at hko'
        omega
  · -- the count
    have hfin1 : Module.finrank k ((q : T) → (Fin (cq q) → L q)) = ∑ q : T, cq q * Module.finrank k (L q) := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hfin2 : Module.finrank k ((q : Ti) → (Fin (cqi q) → Li q)) = ∑ q : Ti, cqi q * Module.finrank k (Li q) := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Module.finrank_prod, hfin1, hfin2] at hcard
    have hcost1 : ((∑ q : T, cq q * Module.finrank k (L q) : ℕ) : ℤ) ≤ ∑ P ∈ S, c P :=
      class_cost S (fun P hP => by obtain ⟨ξ, η, h, -⟩ := hSaff P hP; exact ⟨ξ, η, h⟩)
        (fun ξ η _ => ⟨hint ξ, hint η⟩) hSconj c hSpos (fun ξ η ξ' η' h => cAff_conjK F q₀ hD h)
    have hcost2 : ((∑ q : Ti, cqi q * Module.finrank k (Li q) : ℕ) : ℤ) ≤ ∑ P ∈ Si, ciP P :=
      class_cost Si hSiaff (fun ξ η _ => ⟨hint ξ, hint η⟩) hSiconj ciP
        (fun P hP => by obtain ⟨u, rfl, -, hcu⟩ := (hSimem P).1 hP; exact hcu) hciconj
    have hSisum : ∑ P ∈ Si, ciP P = (n : ℤ) * m - ∑ u ∈ Rts, D (.inr u) := by
      rw [hSi, Finset.sum_image (fun u₁ _ u₂ _ h => by simpa using h)]
      show ∑ u ∈ Rts.filter (fun u => 0 < ci u), ci u = _
      rw [Finset.sum_filter_of_ne fun u hu hne => lt_of_le_of_ne (sub_nonneg.2 (hmle u hu)) (Ne.symm hne)]
      show ∑ u ∈ Rts, (m - D (.inr u)) = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcardR, nsmul_eq_mul]
    have hdeg := degK3_split D Rts (fun u hu => (hmemR u).2 (hDc _ hu))
    have hcardI := card_idxP n M hnM
    have hg := genusP_two n
    rw [genus_cast n hn] at hg
    have hcard' : ((idxP n M).card : ℤ) ≤ r + ((∑ q : T, cq q * Module.finrank k (L q) +
        ∑ q : Ti, cqi q * Module.finrank k (Li q) : ℕ) : ℤ) := by
      rw [Fintype.card_coe] at hcard
      exact_mod_cast hcard
    push_cast at hcard' hcost1 hcost2 hSsum
    rw [hSisum] at hcost2
    rw [hM] at hcardI
    nlinarith [hcardI, hcard', hcost1, hcost2, hSsum, hdeg, hg]

end Main

end Risch.AlgC.M4.P6
