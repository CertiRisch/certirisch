import Risch.AlgC.M4.L6
import Risch.AlgC.M4.TubeFactor

/-!
# ADR 0062 PK′, steps 2–4: tubes over the disc

* `evalP t₀` is multiplicative, and the full product of tubes evaluates to the fibre of `F` at `x_A + t₀`, so a root of
  a tube polynomial is a point of the curve;
* evaluating a power series over `ℤ_p` at `‖t₀‖ < 1` stays integral and within `‖t₀‖` of its constant term;
* a tube whose reduction is coprime to `y − ā` has no root `η` with `‖η − a‖ < 1` (Bézout, and norms).
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

theorem norm_cc_recentre_le (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f : PowerSeries ℤ_[p]) :
    ‖PowerSeries.constantCoeff (recentre t₀ f)‖ ≤ 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_recentre]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n => ?_
  exact (norm_rterm_le t₀ f 0 n).trans (pow_le_one₀ (norm_nonneg _) ht.le)

theorem norm_cc_recentre_sub_le (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f : PowerSeries ℤ_[p]) :
    ‖PowerSeries.constantCoeff (recentre t₀ f) - jz (PowerSeries.constantCoeff f)‖ ≤ ‖t₀‖ := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_recentre]
  have hsingle : jz (PowerSeries.coeff 0 f) = ∑' n : ℕ, if n = 0 then rterm t₀ f 0 n else 0 := by
    rw [tsum_ite_eq]; simp [rterm, cShift_eq]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hsingle,
    ← (summable_rterm t₀ ht f 0).tsum_sub (summable_of_ne_finset_zero (s := {0}) (by
      intro n hn; rw [Finset.mem_singleton] at hn; simp [hn]))]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, ite_false, sub_zero]
    exact (norm_rterm_le t₀ f 0 (n + 1)).trans (by simpa using pow_le_of_le_one (norm_nonneg _) ht.le (n.succ_ne_zero))

/-- `evalP t₀` as a ring hom. -/
noncomputable def evalPHom (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) : (PowerSeries ℤ_[p])[X] →+* ℂ_[p][X] :=
  mapRingHom (PowerSeries.constantCoeff.comp (recentreHom t₀ ht))

theorem evalP_eq_hom (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (R : (PowerSeries ℤ_[p])[X]) : evalP t₀ R = evalPHom t₀ ht R := by
  rw [evalP_eq_map, recentreP_eq_map t₀ ht, Polynomial.map_map]; rfl

theorem evalP_shiftT (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (xA : ℤ_[p]) (a : Biv p) :
    evalP t₀ (shiftT xA a) = fib a (jz xA + t₀) := by
  rw [evalP_eq_map, recentreP_eq_map t₀ ht, shiftT_recentre t₀ ht, shiftC_map_cc]

/-- A root of a tube polynomial is a point of the curve. -/
theorem evalPt_of_root (F : Biv p) (xA : ℤ_[p]) {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X])
    (hprod : shiftT xA F = ∏ i, R i) (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (η : ℂ_[p])
    (hη : (evalP t₀ (R j)).IsRoot η) : evalPt F (jz xA + t₀) η = 0 := by
  rw [evalPt_eq_fib, ← evalP_shiftT t₀ ht, hprod, evalP_eq_hom t₀ ht, map_prod, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [← evalP_eq_hom t₀ ht]; exact hη)

/-- A point of the curve over the disc is a root of some tube polynomial. -/
theorem exists_tube_root (F : Biv p) (xA : ℤ_[p]) {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X])
    (hprod : shiftT xA F = ∏ i, R i) (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (η : ℂ_[p])
    (hη : evalPt F (jz xA + t₀) η = 0) : ∃ j, (evalP t₀ (R j)).IsRoot η := by
  rw [evalPt_eq_fib, ← evalP_shiftT t₀ ht, hprod, evalP_eq_hom t₀ ht, map_prod, eval_prod] at hη
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hη
  exact ⟨j, by rw [IsRoot, evalP_eq_hom t₀ ht]; exact hj⟩

theorem norm_evalPHom_eval_le (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (w : (PowerSeries ℤ_[p])[X]) (η : ℂ_[p])
    (hη : ‖η‖ ≤ 1) : ‖(evalPHom t₀ ht w).eval η‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [norm_mul, norm_pow, evalPHom, coe_mapRingHom, coeff_map]
  exact (mul_le_mul_of_nonneg_right (norm_cc_recentre_le t₀ ht _) (by positivity)).trans
    ((one_mul _).le.trans (pow_le_one₀ (norm_nonneg _) hη))

/-- **A tube coprime to `y − ā` has no root near `a`.** -/
theorem not_root_of_coprime (R : (PowerSeries ℤ_[p])[X]) (hR : R.Monic) (a : ℤ_[p])
    (hcop : IsCoprime (redPT R) (X - Polynomial.C (PadicInt.toZMod a))) (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1)
    (η : ℂ_[p]) (hη : ‖η - jz a‖ < 1) : ¬ (evalP t₀ R).IsRoot η := by
  intro hroot
  have hlin : (X - Polynomial.C (PowerSeries.C a) : (PowerSeries ℤ_[p])[X]).Monic := monic_X_sub_C _
  have hred : redPT (X - Polynomial.C (PowerSeries.C a)) = X - Polynomial.C (PadicInt.toZMod a) := by
    simp [redPT]
  obtain ⟨u, w, huw⟩ := isCoprime_of_redPT hR hlin (by rw [hred]; exact hcop)
  have h1 := congrArg (fun P => (evalPHom t₀ ht P).eval η) huw
  simp only [map_add, map_mul, eval_add, eval_mul, map_one, eval_one] at h1
  rw [← evalP_eq_hom t₀ ht R, hroot.eq_zero, mul_zero, zero_add] at h1
  have hlin' : (evalPHom t₀ ht (X - Polynomial.C (PowerSeries.C a))).eval η = η - jz a := by
    rw [evalPHom, coe_mapRingHom, Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X, eval_C]
    simp only [RingHom.comp_apply]
    have : recentre t₀ (PowerSeries.C a) = PowerSeries.C (jz a) := by
      rw [show (PowerSeries.C a : PowerSeries ℤ_[p]) = ((Polynomial.C a : ℤ_[p][X]) : PowerSeries ℤ_[p]) by simp,
        recentre_coe]
      simp
    change η - PowerSeries.constantCoeff (recentre t₀ (PowerSeries.C a)) = _
    rw [this, PowerSeries.constantCoeff_C]; rfl
  rw [hlin'] at h1
  have hη1 : ‖η‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max (η - jz a) (jz a))
    rw [sub_add_cancel] at this
    exact this.trans (max_le hη.le (norm_jz_le a))
  have h2 : ‖(evalPHom t₀ ht w).eval η * (η - jz a)‖ < 1 := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖η - jz a‖ := mul_le_mul_of_nonneg_right (norm_evalPHom_eval_le t₀ ht w η hη1) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hη
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-! ### Sums over tube points -/

/-- **Reindexing.** If `f` vanishes off a finite set `S` of points, each in the tube (`P.2 ∈ Rts (P.1 − x₀)`), then the
sum over the disc and the tube's roots is the sum over `S`. -/
theorem finsum_tube_eq {M : Type*} [AddCommMonoid M] (x₀ : ℂ_[p]) (Rts : {t : ℂ_[p] // ‖t‖ < 1} → Finset ℂ_[p])
    (f : ℂ_[p] × ℂ_[p] → M) (S : Finset (ℂ_[p] × ℂ_[p])) (hf : ∀ P, P ∉ S → f P = 0)
    (hS : ∀ P ∈ S, ∃ h : ‖P.1 - x₀‖ < 1, P.2 ∈ Rts ⟨P.1 - x₀, h⟩) :
    ∑ᶠ t₀ : {t : ℂ_[p] // ‖t‖ < 1}, ∑ η ∈ Rts t₀, f (x₀ + t₀.1, η) = ∑ P ∈ S, f P := by
  classical
  -- the `t₀` that occur
  set T : Finset {t : ℂ_[p] // ‖t‖ < 1} := (S.image fun P => P.1 - x₀).subtype fun t => ‖t‖ < 1
  have hsupp : Function.support (fun t₀ : {t : ℂ_[p] // ‖t‖ < 1} => ∑ η ∈ Rts t₀, f (x₀ + t₀.1, η)) ⊆ T := by
    intro t₀ ht
    rw [Function.mem_support] at ht
    obtain ⟨η, -, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have hP : (x₀ + t₀.1, η) ∈ S := by by_contra h; exact hη (hf _ h)
    rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_image]
    exact ⟨_, hP, by simp⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  -- restrict the inner sums to `S`
  have hinner : ∀ t₀ ∈ T, ∑ η ∈ Rts t₀, f (x₀ + t₀.1, η) =
      ∑ η ∈ (Rts t₀).filter fun η => (x₀ + t₀.1, η) ∈ S, f (x₀ + t₀.1, η) := by
    intro t₀ _
    rw [Finset.sum_filter_of_ne]
    intro η _ hη; by_contra h; exact hη (hf _ h)
  rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun σ => (x₀ + σ.1.1, σ.2)) (fun P => if h : ‖P.1 - x₀‖ < 1 then ⟨⟨P.1 - x₀, h⟩, P.2⟩
    else ⟨⟨0, by simp⟩, P.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_sigma, Finset.mem_filter] at hσ
    exact hσ.2.2
  · intro P hP
    obtain ⟨h, hR⟩ := hS P hP
    simp only [Finset.mem_sigma, Finset.mem_filter, h, ↓reduceDIte]
    refine ⟨Finset.mem_subtype.2 (Finset.mem_image.2 ⟨P, hP, rfl⟩), hR, ?_⟩
    simpa using hP
  · intro σ _
    have h : ‖x₀ + σ.1.1 - x₀‖ < 1 := by simpa using σ.1.2
    simp only [h, ↓reduceDIte]
    ext <;> simp
  · intro P hP
    obtain ⟨h, -⟩ := hS P hP
    simp only [h, ↓reduceDIte]
    ext <;> simp
  · intro σ _; rfl

/-- If no point of `S` lies in the tube, the sum vanishes. -/
theorem finsum_tube_eq_zero {M : Type*} [AddCommMonoid M] (x₀ : ℂ_[p])
    (Rts : {t : ℂ_[p] // ‖t‖ < 1} → Finset ℂ_[p]) (f : ℂ_[p] × ℂ_[p] → M) (S : Finset (ℂ_[p] × ℂ_[p]))
    (hf : ∀ P, P ∉ S → f P = 0) (hS : ∀ P ∈ S, ∀ h : ‖P.1 - x₀‖ < 1, P.2 ∉ Rts ⟨P.1 - x₀, h⟩) :
    ∑ᶠ t₀ : {t : ℂ_[p] // ‖t‖ < 1}, ∑ η ∈ Rts t₀, f (x₀ + t₀.1, η) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun t₀ => Finset.sum_eq_zero fun η hη => ?_
  refine hf _ fun hP => hS _ hP (by simpa using t₀.2) ?_
  simpa using hη

/-- The support over the disc is finite when `f` vanishes off a finite set. -/
theorem tube_support_finite {M : Type*} [AddCommMonoid M] (x₀ : ℂ_[p])
    (Rts : {t : ℂ_[p] // ‖t‖ < 1} → Finset ℂ_[p]) (f : ℂ_[p] × ℂ_[p] → M) (S : Finset (ℂ_[p] × ℂ_[p]))
    (hf : ∀ P, P ∉ S → f P = 0) :
    (Function.support fun t₀ : {t : ℂ_[p] // ‖t‖ < 1} => ∑ η ∈ Rts t₀, f (x₀ + t₀.1, η)).Finite := by
  classical
  refine Set.Finite.subset ((S.image fun P => P.1 - x₀).subtype fun t => ‖t‖ < 1).finite_toSet fun t₀ ht => ?_
  rw [Function.mem_support] at ht
  obtain ⟨η, -, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hP : (x₀ + t₀.1, η) ∈ S := by by_contra h; exact hη (hf _ h)
  rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_image]
  exact ⟨_, hP, by simp⟩

end Risch.AlgC.M4
