import Risch.AlgC.M4.P7.LiftLSpaceP

/-!
# ADR 0062 P7 (A2): reduced representatives on P over `K` (`exists_reducedP`)

Milestone 3's `exists_reducedK3_core` (Hess's construction: the largest `r` with `L(D − r·A) ≠ 0`, `z ≠ 0` in it,
`E = D − r·A + (z)`) on class P, with its two inputs from P7:
* bounded above: `z ∈ L(X)`, `z ≠ 0` gives `deg X_𝕂 ≥ 0` (`degK3_liftDivP_nonneg`), and `deg(pts A) ≥ 1`;
* nonempty: `L(X) ≠ 0` once `deg X ≥ g` (`exists_mem_LSpace`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3 degK3_add degK3_zsmul)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The places at infinity are finitely many (P). -/
theorem infPlace_finiteP (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) :
    Finite (InfPlace C) := by
  classical
  set τ := algebraMap K (AlgebraicClosure K)
  have hne : topF C.n (C.toPoly.map (mapRingHom τ)) ≠ 0 := by
    rw [topF_mapP]; exact ((topF_monic C hC).map _).ne_zero
  have hu : ∀ w : InfPlace C, ∃ u, OverPlσP τ C (.inr w) (.inr u) := fun w => by
    have hnc : {P : PtK3 (AlgebraicClosure K) | OverPlσP τ C (.inr w) P}.ncard ≠ 0 := by
      rw [ncard_over C τ hC hsq hsm (.inr w)]; exact (cntP_pos C _).ne'
    obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero hnc
    rcases P with q | u
    · exact (show False from hP).elim
    · exact ⟨u, hP⟩
  let g : InfPlace C → (topF C.n (C.toPoly.map (mapRingHom τ))).roots.toFinset := fun w =>
    ⟨(hu w).choose, Multiset.mem_toFinset.2 ((mem_roots hne).2 (hu w).choose_spec.1)⟩
  refine Finite.of_injective g fun w w' h => ?_
  have h' : (hu w).choose = (hu w').choose := congrArg Subtype.val h
  have := place_uniqueτ C τ hC hsq hsm (.inr w') (.inr w) (.inr (hu w').choose) (hu w').choose_spec
    (h' ▸ (hu w).choose_spec)
  exact Sum.inr_injective this

section Reduced

variable {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- **Reduced representatives on P** (Riemann over `K`). -/
theorem exists_reducedP (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsm𝕂 : SmoothProjP C.n (C.toPoly.map (mapRingHom (embσ σ))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmC : SmoothCp (bivσ σ C.toPoly))
    (hsmCI : SmoothCp (bivσ σ C.atInf.toPoly)) (A : Place C) (Dv : Divisor C) :
    ∃ (E : Divisor C) (r : ℤ) (a : FF C), IsReducedAlong C A E ∧
      PrincipalRel C Dv (E + r • Finsupp.single A 1) a := by
  classical
  set τ := embσ σ
  let S : ℤ → Prop := fun r => ∃ z : FF C, z ≠ 0 ∧ z ∈ LSpace C (Dv - r • Finsupp.single A 1)
  have hcA : 1 ≤ (cntP C A : ℤ) := by exact_mod_cast cntP_pos C A
  have hdeg : ∀ r : ℤ, degK3 (liftDivP C τ (Dv - r • Finsupp.single A 1)) =
      degK3 (liftDivP C τ Dv) - r * cntP C A := by
    intro r
    rw [liftDivP_sub, liftDivP_smul_single, sub_eq_add_neg, degK3_add, ← neg_smul, degK3_zsmul,
      degK3_ptsP C τ A (finite_overτ C τ hC hsm A), ← Set.ncard_eq_toFinset_card _ (finite_overτ C τ hC hsm A),
      ncard_over C τ hC hsq hsm A]
    ring
  -- bounded above
  have hbdd : ∃ b : ℤ, ∀ r, S r → r ≤ b := by
    refine ⟨max 0 (degK3 (liftDivP C τ Dv)), fun r ⟨z, hz0, hz⟩ => ?_⟩
    have h := degK3_liftDivP_nonneg C σ hC hsq hsm hsm𝕂 hint hsmC hsmCI _ z hz hz0
    rw [hdeg] at h
    rcases le_or_gt r 0 with hr | hr
    · exact hr.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
  -- nonempty
  have hne : ∃ r, S r := by
    set g : ℤ := (genusP C.n : ℤ)
    set r₁ : ℤ := -(|degK3 (liftDivP C τ Dv)| + g)
    refine ⟨r₁, ?_⟩
    obtain ⟨z, hz0, hz⟩ := exists_mem_LSpace C σ hC hsq hsm hsm𝕂 hint hsmC hsmCI (Dv - r₁ • Finsupp.single A 1) (by
      rw [← degK3_liftDivP_eq C τ hC hsq hsm, hdeg]
      have : 0 ≤ g := Nat.cast_nonneg _
      have h1 := le_abs_self (degK3 (liftDivP C τ Dv))
      have h2 := neg_abs_le (degK3 (liftDivP C τ Dv))
      have h3 : -r₁ * (cntP C A : ℤ) ≥ -r₁ := by
        have : 0 ≤ -r₁ := by have := abs_nonneg (degK3 (liftDivP C τ Dv)); omega
        nlinarith
      linarith)
    exact ⟨z, hz0, hz⟩
  obtain ⟨r₀, hr₀, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  obtain ⟨z, hz0, hz⟩ := hr₀
  -- the divisor of `z`
  have hv0 : ∀ q : Risch.GC.K.Place C, Risch.GC.K.Place.val C q z ≠ 0 := fun q =>
    Place.val_ne_zero'K C q hz0
  have hfin : {q : Risch.GC.K.Place C | Risch.GC.K.Place.val C q z ≠ 1}.Finite := by
    have hinf : (Set.range (Sum.inr : Risch.GC.K.InfPlace C → Risch.GC.K.Place C)).Finite := by
      have := infPlace_finiteP C hC hsq hsm
      exact Set.finite_range _
    refine (((HeightOneSpectrum.Support.finite (Risch.GC.K.OC C) z).union
      (HeightOneSpectrum.Support.finite (Risch.GC.K.OC C) z⁻¹)).image Sum.inl |>.union hinf).subset ?_
    rintro (v | w) hq
    · left
      refine ⟨v, ?_, rfl⟩
      have h1 : v.valuation (FF C) z ≠ 1 := hq
      have h0 : v.valuation (FF C) z ≠ 0 := hv0 (.inl v)
      rcases lt_or_gt_of_ne h1 with h | h
      · right
        show 1 < v.valuation (FF C) z⁻¹
        rw [map_inv₀]
        exact (one_lt_inv₀ (zero_lt_iff.2 h0)).2 h
      · left; exact h
    · right; exact ⟨w, rfl⟩
  let divZ : Risch.GC.K.Divisor C :=
    Finsupp.ofSupportFinite (fun q => -(WithZero.log (Risch.GC.K.Place.val C q z))) (by
      refine hfin.subset fun q hq => ?_
      intro h1
      apply hq
      show -(WithZero.log (Risch.GC.K.Place.val C q z)) = 0
      rw [h1, WithZero.log_one, neg_zero])
  have hdivZ : ∀ q, divZ q = -(WithZero.log (Risch.GC.K.Place.val C q z)) := fun q => by
    simp only [divZ, Finsupp.ofSupportFinite_coe]
  have hlogz : ∀ q, WithZero.log (Risch.GC.K.Place.val C q z) ≤
      (Dv - r₀ • Finsupp.single A 1 : Risch.GC.K.Divisor C) q := fun q =>
    (WithZero.log_le_iff_le_exp (hv0 q)).2 (hz q)
  refine ⟨Dv - r₀ • Finsupp.single A 1 + divZ, r₀, z⁻¹, ⟨?_, ?_⟩, inv_ne_zero hz0, fun q => ?_⟩
  · -- `E ≥ 0`
    rw [Finsupp.le_def]
    intro q
    rw [Finsupp.add_apply, hdivZ]
    have := hlogz q
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith
  · -- `L(E − A) = 0`
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨fun q => ?_, fun w hw => ?_⟩
    · rcases q with v | w' <;> simp [Risch.GC.K.Place.val]
    · by_contra hw0
      have hS : S (r₀ + 1) := by
        refine ⟨w * z, mul_ne_zero hw0 hz0, fun q => ?_⟩
        rw [Place.val_mul'K, ← WithZero.exp_log (hv0 q)]
        have h1 := hw q
        calc Risch.GC.K.Place.val C q w * WithZero.exp (WithZero.log (Risch.GC.K.Place.val C q z))
            ≤ WithZero.exp ((Dv - r₀ • Finsupp.single A 1 + divZ - Finsupp.single A 1 :
                Risch.GC.K.Divisor C) q) *
                WithZero.exp (WithZero.log (Risch.GC.K.Place.val C q z)) := mul_le_mul_left h1 _
          _ = WithZero.exp ((Dv - (r₀ + 1) • Finsupp.single A 1 : Risch.GC.K.Divisor C) q) := by
              rw [← WithZero.exp_add]
              congr 1
              simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
                Finsupp.smul_apply, smul_eq_mul, hdivZ]
              ring
      have := hmax _ hS
      omega
  · -- `D = E + r·A + (z⁻¹)`
    rw [Place.val_inv'K C q hz0, ← WithZero.exp_log (hv0 q), ← WithZero.exp_neg]
    congr 1
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hdivZ]
    ring

end Reduced

end Risch.AlgC.M4.P7
