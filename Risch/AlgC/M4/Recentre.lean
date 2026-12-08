import Risch.AlgC.M4.L6Defs
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# ADR 0062: Lemma 6′, S1 (re-centring is a ring homomorphism on the open unit disc)

The coefficient of `uᵏ` in `recentre t₀ f` is `Σ'ₙ aₙ·c_k(n)`, with `c_k(n) = [uᵏ](t₀ + u)ⁿ = C(n, k)·t₀ⁿ⁻ᵏ`. For
`‖t₀‖ < 1` these sums converge absolutely (`‖aₙ c_k(n)‖ ≤ ‖t₀‖ⁿ⁻ᵏ`). Additivity is `tsum_add`. Multiplicativity is the
Cauchy product of absolutely convergent series (Mathlib's `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`)
with `c_k(i + j) = Σ_{k₁+k₂=k} c_{k₁}(i)·c_{k₂}(j)`, which is `(t₀ + u)^(i+j) = (t₀ + u)ⁱ (t₀ + u)ʲ` at `uᵏ`.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- `c_k(n) = [uᵏ](t₀ + u)ⁿ`. -/
noncomputable def cShift (t₀ : ℂ_[p]) (k n : ℕ) : ℂ_[p] := ((X + C t₀) ^ n).coeff k

theorem cShift_eq (t₀ : ℂ_[p]) (k n : ℕ) : cShift t₀ k n = t₀ ^ (n - k) * (n.choose k : ℂ_[p]) :=
  coeff_X_add_C_pow t₀ n k

theorem cShift_add (t₀ : ℂ_[p]) (k i j : ℕ) :
    cShift t₀ k (i + j) = ∑ kk ∈ Finset.antidiagonal k, cShift t₀ kk.1 i * cShift t₀ kk.2 j := by
  simp only [cShift, pow_add, coeff_mul]

theorem norm_cShift_le (t₀ : ℂ_[p]) (k n : ℕ) : ‖cShift t₀ k n‖ ≤ ‖t₀‖ ^ (n - k) := by
  rw [cShift_eq, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] _)

theorem norm_jz_le (a : ℤ_[p]) : ‖jz a‖ ≤ 1 := by
  have h1 : ‖PadicInt.Coe.ringHom a‖ ≤ 1 := PadicInt.norm_le_one a
  unfold jz
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  erw [PadicComplex.norm_extends, PadicAlgCl.norm_extends]
  exact h1

/-- The `n`-th term of `[uᵏ] recentre t₀ f`. -/
noncomputable def rterm (t₀ : ℂ_[p]) (f : PowerSeries ℤ_[p]) (k n : ℕ) : ℂ_[p] :=
  jz (PowerSeries.coeff n f) * cShift t₀ k n

theorem coeff_recentre (t₀ : ℂ_[p]) (f : PowerSeries ℤ_[p]) (k : ℕ) :
    PowerSeries.coeff k (recentre t₀ f) = ∑' n, rterm t₀ f k n := by
  simp only [recentre, PowerSeries.coeff_mk, rterm, cShift_eq]
  congr 1; ext n; ring

theorem norm_rterm_le (t₀ : ℂ_[p]) (f : PowerSeries ℤ_[p]) (k n : ℕ) : ‖rterm t₀ f k n‖ ≤ ‖t₀‖ ^ (n - k) := by
  rw [rterm, norm_mul]
  exact (mul_le_mul (norm_jz_le _) (norm_cShift_le t₀ k n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem summable_pow_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (k : ℕ) : Summable fun n : ℕ => r ^ (n - k) :=
  (summable_nat_add_iff k).1 (by simpa using summable_geometric_of_lt_one h0 h1)

theorem summable_norm_rterm (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f : PowerSeries ℤ_[p]) (k : ℕ) :
    Summable fun n => ‖rterm t₀ f k n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_rterm_le t₀ f k)
    (summable_pow_sub _ (norm_nonneg _) ht k)

theorem summable_rterm (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f : PowerSeries ℤ_[p]) (k : ℕ) :
    Summable (rterm t₀ f k) :=
  (summable_norm_rterm t₀ ht f k).of_norm

theorem recentre_add (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f g : PowerSeries ℤ_[p]) :
    recentre t₀ (f + g) = recentre t₀ f + recentre t₀ g := by
  ext k
  rw [map_add, coeff_recentre, coeff_recentre, coeff_recentre,
    ← (summable_rterm t₀ ht f k).tsum_add (summable_rterm t₀ ht g k)]
  congr 1; ext n
  simp only [rterm, map_add, add_mul]

theorem recentre_one (t₀ : ℂ_[p]) : recentre t₀ 1 = 1 := by
  ext k
  rw [coeff_recentre, tsum_eq_single 0 (fun n hn => by simp [rterm, PowerSeries.coeff_one, hn])]
  simp [rterm, cShift, PowerSeries.coeff_one, coeff_one]

theorem recentre_mul (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f g : PowerSeries ℤ_[p]) :
    recentre t₀ (f * g) = recentre t₀ f * recentre t₀ g := by
  ext k
  rw [PowerSeries.coeff_mul]
  simp only [coeff_recentre]
  -- each product of two series is a Cauchy product
  have hcp : ∀ kk ∈ Finset.antidiagonal k, (∑' n, rterm t₀ f kk.1 n) * (∑' n, rterm t₀ g kk.2 n) =
      ∑' n, ∑ ij ∈ Finset.antidiagonal n, rterm t₀ f kk.1 ij.1 * rterm t₀ g kk.2 ij.2 :=
    fun kk _ => tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_rterm t₀ ht f _) (summable_norm_rterm t₀ ht g _)
  rw [Finset.sum_congr rfl hcp, ← Summable.tsum_finsetSum]
  · congr 1; ext n
    rw [Finset.sum_comm]
    simp only [rterm, PowerSeries.coeff_mul, map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [← hij, cShift_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kk _ => ?_
    ring
  · intro kk _
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (summable_norm_rterm t₀ ht f _) (summable_norm_rterm t₀ ht g _)).of_norm

/-- Re-centring on the open unit disc, as a ring homomorphism. -/
noncomputable def recentreHom (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) : PowerSeries ℤ_[p] →+* PowerSeries ℂ_[p] where
  toFun := recentre t₀
  map_one' := recentre_one t₀
  map_mul' := recentre_mul t₀ ht
  map_zero' := by
    ext k; rw [coeff_recentre]; simp [rterm]
  map_add' := recentre_add t₀ ht

/-! ### S2's ingredients -/

theorem recentreP_eq_map (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (R : (PowerSeries ℤ_[p])[X]) :
    recentreP t₀ R = R.map (recentreHom t₀ ht) := by
  classical
  ext1 i
  simp only [recentreP, finsetSum_coeff, coeff_monomial, coeff_map]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

/-- Reduction mod `(p, t)`: `ℤ_p⟦t⟧ → 𝔽_p`. -/
noncomputable abbrev redPS : PowerSeries ℤ_[p] →+* ZMod p := PadicInt.toZMod.comp PowerSeries.constantCoeff

theorem isUnit_of_redPS_ne_zero (a : PowerSeries ℤ_[p]) (h : redPS a ≠ 0) : IsUnit a := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  by_contra hu
  apply h
  have : PowerSeries.constantCoeff a ∈ IsLocalRing.maximalIdeal ℤ_[p] := hu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at this
  exact this

/-- Monic polynomials over `ℤ_p⟦t⟧` whose reductions mod `(p, t)` are coprime are coprime. -/
theorem isCoprime_of_redPT {f g : (PowerSeries ℤ_[p])[X]} (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (redPT f) (redPT g)) : IsCoprime f g := by
  rw [← isUnit_resultant_iff_isCoprime hf]
  have hfm : (redPT f).Monic := hf.map _
  rw [← isUnit_resultant_iff_isCoprime hfm, redPT, redPT, hf.natDegree_map, hg.natDegree_map] at h
  -- `redPT` is `map redPS`
  have h' : IsUnit (redPS (resultant f g)) := by
    rw [← resultant_map_map]; exact h
  exact isUnit_of_redPS_ne_zero _ h'.ne_zero

/-! ### S5's ingredients -/

theorem jz_injective' : Function.Injective (jz (p := p)) :=
  (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective


/-- Re-centring a polynomial is composing with `t₀ + u`. -/
theorem recentre_coe (t₀ : ℂ_[p]) (q : ℤ_[p][X]) :
    recentre t₀ (q : PowerSeries ℤ_[p]) = (((q.map jz).comp (X + C t₀) : ℂ_[p][X]) : PowerSeries ℂ_[p]) := by
  ext k
  rw [coeff_recentre, Polynomial.coeff_coe, comp, eval₂_eq_sum_range, natDegree_map_eq_of_injective jz_injective']
  rw [tsum_eq_sum (s := Finset.range (q.natDegree + 1)) (fun n hn => by
    simp only [Finset.mem_range, not_lt] at hn
    simp [rterm, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn)])]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, rterm, Polynomial.coeff_coe, cShift]

theorem order_finset_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ_[p]) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, PowerSeries.order_mul, ih, Finset.sum_insert has]

end Risch.AlgC.M4
