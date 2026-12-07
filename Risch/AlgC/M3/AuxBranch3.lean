import Risch.AlgC.M3.InfCond3
import Risch.AlgC.M1.OrdRedSeries
import Risch.AlgC.M1.OrdRedSound

/-!
# ADR 0060 stage S5a: `auxBranch` is the auxiliary branch (§11q)

**Cyclic-specific.** For a ring hom `φ : k[z] → L` killing a monic `μ` (evaluation at a root of `μ`), the lists of
`InfCond3` give the first `c` coefficients of the power series they stand for: products (`kMul_spec`), powers
(`kPow_spec`), and `auxBranch g c μ f θ`, which agrees with G5's `brK g (rev f) 0 θ(τ)` up to `tᶜ`
(`auxBranch_spec`; milestone 1's `oBranch_spec` with `k` for `𝔽_p`, and `α = 0`). `kInv_spec`: the computed inverse.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.AlgC.M1

variable {k : Type} [Field k] [DecidableEq k] {L : Type*} [Field L]

/-- The power series a list stands for. -/
noncomputable def kSer (φ : Poly k →+* L) (a : List (Poly k)) : PowerSeries L :=
  PowerSeries.mk fun i => φ (a.getD i 0)

lemma coeff_kSer (φ : Poly k →+* L) (a : List (Poly k)) (i : ℕ) :
    PowerSeries.coeff i (kSer φ a) = φ (a.getD i 0) := PowerSeries.coeff_mk _ _

lemma φ_modByMonicK (φ : Poly k →+* L) (μ r : Poly k) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : φ μ = 0) :
    φ (r.modByMonic μ) = φ r := by
  have h := CPolynomial.modByMonic_add_mul_divByMonic r μ ((CPolynomial.monic_toPoly_iff μ).2 hμ)
  conv_rhs => rw [← h]
  rw [map_add, map_mul, hφ, zero_mul, add_zero]

section Mul

variable (φ : Poly k →+* L) (μ : Poly k) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : φ μ = 0)
include hμ hφ

lemma kMul_spec (c : ℕ) (a b : List (Poly k)) :
    ∀ i < c, φ ((kMul c μ a b).getD i 0) = PowerSeries.coeff i (kSer φ a * kSer φ b) := by
  intro i hi
  rw [kMul, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    φ_modByMonicK φ μ _ hμ hφ, map_list_sum, List.map_map, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeff_kSer]

lemma kPow_spec (c : ℕ) (a : List (Poly k)) :
    ∀ m, ∀ i < c, φ ((kPow c μ a m).getD i 0) = PowerSeries.coeff i (kSer φ a ^ m) := by
  intro m
  induction m with
  | zero =>
    intro i hi
    rw [kPow, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp [φ_modByMonicK φ μ _ hμ hφ]
  | succ m ih =>
    intro i hi
    rw [kPow, kMul_spec φ μ hμ hφ c _ _ i hi, pow_succ]
    refine coeff_mul_congr c (fun j hj => ?_) (fun j _ => rfl) i hi
    rw [coeff_kSer, ih j hj]

end Mul

/-- The Newton lists before the fold's `c`-th step. -/
def kList (g c : ℕ) (μ θ : Poly k) (G : ℕ → k) : List (Poly k) :=
  (List.range c).foldl (kStep g μ θ G) []

lemma kList_succ (g c : ℕ) (μ θ : Poly k) (G : ℕ → k) :
    kList g (c + 1) μ θ G = kStep g μ θ G (kList g c μ θ G) c := by
  rw [kList, List.range_succ, List.foldl_append]; rfl

lemma kList_length (g : ℕ) (μ θ : Poly k) (G : ℕ → k) : ∀ c, (kList g c μ θ G).length = c
  | 0 => rfl
  | c + 1 => by
    rw [kList_succ, kStep]
    split_ifs with h
    · subst h; rfl
    · rw [List.length_append, kList_length g μ θ G c]; rfl

lemma kList_getD (g : ℕ) (μ θ : Poly k) (G : ℕ → k) :
    ∀ c c', c ≤ c' → ∀ j < c, (kList g c' μ θ G).getD j 0 = (kList g c μ θ G).getD j 0 := by
  intro c c' hcc'
  induction c' with
  | zero => intro j hj; omega
  | succ c' ih =>
    intro j hj
    rcases Nat.lt_or_ge c (c' + 1) with h | h
    · rw [kList_succ, kStep]
      split_ifs with h0
      · omega
      · rw [List.getD_append _ _ _ _ (by rw [kList_length]; omega)]
        exact ih (by omega) j hj
    · have : c = c' + 1 := by omega
      subst this; rfl

/-- **The auxiliary branch.** `auxBranch` agrees with G5's `brK g (rev f) 0 θ(τ)` up to `tᶜ`. -/
lemma auxBranch_spec (σ : k →+* L) (φ : Poly k →+* L) (hφC : ∀ a : k, φ (CPolynomial.C a) = σ a)
    (μ : Poly k) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : φ μ = 0)
    (g c : ℕ) (hg : ((g : ℕ) : L) ≠ 0) (f θ : Poly k) (hη : φ θ ≠ 0)
    (hP : φ θ ^ g = (((CPolynomial.toPoly f).reverse).map σ).coeff 0)
    (hinv : φ (kInv g μ θ) * (g * φ θ ^ (g - 1)) = 1) :
    ∀ j < c, φ ((auxBranch g c μ f θ).getD j 0) =
      PowerSeries.coeff j (brK g (((CPolynomial.toPoly f).reverse).map σ) 0 (φ θ)) := by
  classical
  set Gb := ((CPolynomial.toPoly f).reverse).map σ with hGb
  set G : ℕ → k := fun i => f.coeff (f.natDegree - i) * if i ≤ f.natDegree then 1 else 0 with hGdef
  have hGc : ∀ i, σ (G i) = PowerSeries.coeff i (shiftK Gb 0) := by
    intro i
    rw [shiftK, map_zero, add_zero, Polynomial.comp_X, Polynomial.coeff_coe, hGb, coeff_map, coeff_reverse,
      ← CPolynomial.natDegree_toPoly]
    simp only [hGdef]
    by_cases hi : i ≤ f.natDegree
    · rw [if_pos hi, mul_one, revAt_le hi, CPolynomial.coeff_toPoly]
    · rw [if_neg hi, mul_zero, map_zero, revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega), map_zero]
  set y : ℕ → L := fun j => φ ((kList g (j + 1) μ θ G).getD j 0) with hydef
  have hB : auxBranch g c μ f θ = kList g c μ θ G := rfl
  have hy_eq : ∀ j < c, φ ((kList g c μ θ G).getD j 0) = y j := fun j hj => by
    rw [hydef]; simp only; rw [kList_getD g μ θ G (j + 1) c (by omega) j (by omega)]
  have hy0 : y 0 = φ θ := by
    have hy0' : y 0 = φ ((kStep g μ θ G (kList g 0 μ θ G) 0).getD 0 0) := by
      rw [hydef]; simp only; rw [kList_succ]
    rw [hy0', kStep, if_pos rfl, List.getD_cons_zero]
    exact φ_modByMonicK φ μ _ hμ hφ
  have hrec : ∀ i, 1 ≤ i → i < c → y i = φ (kInv g μ θ) *
      (PowerSeries.coeff i (shiftK Gb 0) - PowerSeries.coeff i
        (((PowerSeries.trunc i (PowerSeries.mk y) : Polynomial L) : PowerSeries L) ^ g)) := by
    intro i hi1 hic
    have hoS : kSer φ (kList g i μ θ G) =
        ((PowerSeries.trunc i (PowerSeries.mk y) : Polynomial L) : PowerSeries L) := by
      ext j
      rw [coeff_kSer, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hj
      · rw [PowerSeries.coeff_mk, hydef]; simp only
        rw [kList_getD g μ θ G (j + 1) i (by omega) j (by omega)]
      · rw [List.getD_eq_default _ _ (by rw [kList_length]; omega), map_zero]
    have hyi : y i = φ ((kStep g μ θ G (kList g i μ θ G) i).getD i 0) := by
      rw [hydef]; simp only; rw [kList_succ]
    rw [hyi, kStep, if_neg (show i ≠ 0 by omega), List.getD_append_right _ _ _ _ (by rw [kList_length]),
      kList_length, Nat.sub_self, List.getD_cons_zero, φ_modByMonicK φ μ _ hμ hφ, map_mul, map_sub, hφC,
      hGc, kPow_spec φ μ hμ hφ (i + 1) _ g i (by omega), hoS]
  have hnewt := newton_coeff g c (shiftK Gb 0) y (φ (kInv g μ θ)) (by rw [hy0]; exact hinv)
    (by
      rw [hy0, hP, shiftK, Polynomial.C_0, add_zero, Polynomial.comp_X, Polynomial.coeff_coe])
    hrec
  have hP' : φ θ ^ g = Gb.eval 0 := by rw [hP, coeff_zero_eq_eval_zero]
  obtain ⟨hbr, hbr0⟩ := brK_spec' g hg Gb 0 (φ θ) hη hP'
  have huniq := coeff_eq_of_pow_coeff_eq g hg (brK g Gb 0 (φ θ)) (PowerSeries.mk y) c
    (by rw [hbr0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hy0])
    (by rw [hbr0]; exact hη)
    (fun i hi => by rw [hbr, hnewt i hi])
  intro j hj
  rw [hB, hy_eq j hj, huniq j hj, PowerSeries.coeff_mk]

/-- `normXgcd`'s Bézout identity for coprime inputs (over a field). -/
lemma normXgcd_bezout_oneK (a b : Poly k) (h : IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) :
    (CPolynomial.normXgcd a b 0).2.1 * a + (CPolynomial.normXgcd a b 0).2.2 * b = 1 := by
  classical
  have h1 : (CPolynomial.normXgcd a b 0).1 = 1 := by
    rw [← CPolynomial.toPoly_inj, CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one,
      normalize_eq_one]
    obtain ⟨u, v, huv⟩ := h
    refine isUnit_of_dvd_one ?_
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  have hb := CPolynomial.normXgcd_bezout a b 0
  revert h1 hb
  rcases CPolynomial.normXgcd a b 0 with ⟨r, u, v⟩
  intro h1 hb
  simp only [CPolynomial.Bezout] at h1 hb ⊢
  rw [h1] at hb
  exact hb.symm

/-- Evaluation at `t` through `σ`, as a ring hom on `k[z]`. -/
noncomputable def evK (σ : k →+* L) (t : L) : Poly k →+* L :=
  (Polynomial.eval₂RingHom σ t).comp (CPolynomial.ringEquiv (R := k)).toRingHom

lemma evK_apply (σ : k →+* L) (t : L) (a : Poly k) : evK σ t a = (CPolynomial.toPoly a).eval₂ σ t := by
  simp [evK, CPolynomial.ringEquiv_apply]

lemma evK_C (σ : k →+* L) (t : L) (a : k) : evK σ t (CPolynomial.C a) = σ a := by
  rw [evK_apply, CPolynomial.C_toPoly, eval₂_C]

/-- **The computed inverse** (`kInv`): if `θ` vanishes at no root of `μ`, `kInv` inverts `g·θ^{g−1}` at every root. -/
lemma kInv_spec [IsAlgClosed L] (σ : k →+* L) (g : ℕ) (hg : ((g : ℕ) : L) ≠ 0) (μ θ : Poly k)
    (hμ : (CPolynomial.toPoly μ).Monic) (hroots : ∀ t : L, evK σ t μ = 0 → evK σ t θ ≠ 0)
    (t : L) (ht : evK σ t μ = 0) :
    evK σ t (kInv g μ θ) * (g * evK σ t θ ^ (g - 1)) = 1 := by
  classical
  letI : Algebra k L := σ.toAlgebra
  set u : Poly k := CPolynomial.C (g : k) * θ ^ (g - 1) with hu
  have hφu : ∀ t : L, evK σ t u = g * evK σ t θ ^ (g - 1) := fun t => by
    rw [hu, map_mul, map_pow, evK_C, map_natCast]
  have hcop : IsCoprime (CPolynomial.toPoly u) (CPolynomial.toPoly μ) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed k L]
    intro t
    by_cases ht : evK σ t μ = 0
    · left
      have : aeval t (CPolynomial.toPoly u) = evK σ t u := by rw [evK_apply, aeval_def]; rfl
      rw [this, hφu]
      exact mul_ne_zero hg (pow_ne_zero _ (hroots t ht))
    · right
      have : aeval t (CPolynomial.toPoly μ) = evK σ t μ := by rw [evK_apply, aeval_def]; rfl
      rw [this]; exact ht
  have hb := normXgcd_bezout_oneK u μ hcop
  have h : evK σ t (CPolynomial.normXgcd u μ 0).2.1 * evK σ t u +
      evK σ t (CPolynomial.normXgcd u μ 0).2.2 * evK σ t μ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hb, map_one]
  rw [ht, mul_zero, add_zero] at h
  rw [kInv, φ_modByMonicK _ μ _ hμ ht, ← hφu]
  exact h

end Risch.AlgC.M3
