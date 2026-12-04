import Risch.AlgC.M1.DescentCoord
import Risch.AlgC.M3.NonWeier3
import Risch.AlgC.M3.K1Texts3
import Risch.AlgC.M3.ResRoot3

/-!
# ADR 0060 stage S3: M3-K1 `coord_poly3` (M1-S25-1 on K1)

Milestone 1's proof (finite places only), with the realization facts from `kumSqf` (`R.deg3`,
`fK_irreducible3`, `exists_lift_of`, `lift_deriv_of`) in place of `superM1`. General apart from `kumSqf`'s
shape `yⁿ = T`, `T` squarefree.
-/

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Laurent
open scoped Differential

namespace Risch.AlgC.M3

open Risch.AlgC.M1

section Pts

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

/-- The `DPlace` of given point data. -/
lemma dplace_of_pt3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) {T : PQ}
    (hT : superF inp.C = some T) {α β : Ck} (D : PtData inp.C.n (tCk T) α β) :
    ∃ q : DPlace Ck L, (∀ W, q.φ (R.ψ W) = expand D.s D.hs W) ∧ q.φ R.y = D.Y := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨φ, hφ, hφy⟩ := exists_lift_of R (fK_irreducible3 R hS) hT D.s D.hs D.Y D.hY
  exact ⟨dplaceOf φ D.s (fun k => by rw [← R.ψ_C, hφ, Hyp.expand_C, Risch.GCInt.C_eq_algebraMap'])
    (ld_ne_zero_of_order D.he D.hse) (lift_deriv_of R (R.deg3 hS) hT (by have := (Risch.AlgC.M2.kumSqf_shape hS hT).2.2; omega) D.s D.hs D.Y D.hY φ hφ hφy), hφ, hφy⟩


/-- **Coordinates without poles at an unramified `x = α`** (the rotation sum). -/
lemma coord_noPole_unram3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) {T : PQ}
    (hT : superF inp.C = some T) (W : ℕ → RatFunc Ck) (z : L)
    (hzW : z = ∑ k ∈ Finset.range inp.C.n, R.ψ (W k) * R.y ^ k)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order)
    (α : Ck) (hα : (tCk (Ck := Ck) T).eval α ≠ 0) :
    ∀ k0 < inp.C.n, W k0 ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) (W k0)).order := by
  classical
  obtain ⟨T', hTT, -⟩ := squarefree_of_kumSqf hS
  have hn2 : 2 ≤ inp.C.n := (Risch.AlgC.M2.kumSqf_shape hS hTT).1
  have hn : 0 < inp.C.n := by omega
  obtain ⟨η0, hη0⟩ := IsAlgClosed.exists_pow_nat_eq ((tCk (Ck := Ck) T).eval α) hn
  have hη00 : η0 ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hη0; exact hα hη0.symm
  obtain ⟨ζ, hζ⟩ := Risch.Super.exists_zeta (C := Ck) hn
  set D0 := ptUnram hn (tCk (Ck := Ck) T) α η0 hα hη0 with hD0
  have hωj : ∀ j : ℕ, (ζ ^ j) ^ inp.C.n = 1 := fun j => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hq : ∀ j : ℕ, ∃ q : DPlace Ck L, (∀ W, q.φ (R.ψ W) = expand D0.s D0.hs W) ∧
      q.φ R.y = HahnSeries.C (ζ ^ j) * D0.Y := fun j => dplace_of_pt3 hS R hT (D0.rot (ζ ^ j) (hωj j))
  choose q hqψ hqy using hq
  set E : ℕ → LaurentSeries Ck := fun k => expand D0.s D0.hs (W k) with hE
  have hs : D0.s = algebraMap Ck _ α + Hyp.T := rfl
  -- `x` has order `≥ 0` at every `q j`
  have hsx : ∀ j, 0 ≤ ((q j).φ R.x).order := fun j => by
    rw [← R.ψ_X, hqψ, Hyp.expand_X, hs]
    have hne : algebraMap Ck (LaurentSeries Ck) α + Hyp.T ≠ 0 := by
      intro h0
      have := congrArg (fun f : LaurentSeries Ck => f.coeff 1) h0
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at this
      rw [← Risch.GCInt.C_eq_algebraMap', HahnSeries.C_apply, HahnSeries.coeff_single,
        if_neg (by norm_num)] at this
      simp [Hyp.T] at this
    have h1 : (0 : WithTop ℤ) ≤ (algebraMap Ck (LaurentSeries Ck) α + Hyp.T).orderTop := by
      refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
      · rw [← Risch.GCInt.C_eq_algebraMap']; exact orderTop_C α
      · simp [Hyp.T]
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
    exact_mod_cast h1
  have hφz : ∀ j, (q j).φ z = ∑ k ∈ Finset.range inp.C.n,
      E k * HahnSeries.C ((ζ ^ j) ^ k) * D0.Y ^ k := fun j => by
    rw [hzW, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hqψ, hqy, mul_pow, ← map_pow]; ring
  intro k0 hk0 hW0
  -- the rotation sum
  have hrot : ∑ j ∈ Finset.range inp.C.n, HahnSeries.C ((ζ ^ (inp.C.n - k0)) ^ j) * (q j).φ z =
      HahnSeries.C (inp.C.n : Ck) * (E k0 * D0.Y ^ k0) := by
    simp_rw [hφz, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k0]
    · have : ∑ j ∈ Finset.range inp.C.n, HahnSeries.C ((ζ ^ (inp.C.n - k0)) ^ j) *
          (E k0 * HahnSeries.C ((ζ ^ j) ^ k0) * D0.Y ^ k0) =
          HahnSeries.C (∑ j ∈ Finset.range inp.C.n, (ζ ^ (inp.C.n - k0 + k0)) ^ j) * (E k0 * D0.Y ^ k0) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (ζ ^ (inp.C.n - k0 + k0)) ^ j = (ζ ^ (inp.C.n - k0)) ^ j * (ζ ^ j) ^ k0 by ring, map_mul]
        ring
      rw [this, geom_root_sum hn hζ, if_pos ⟨1, by omega⟩]
    · intro k hk hkk0
      have hk' := Finset.mem_range.1 hk
      have : ∑ j ∈ Finset.range inp.C.n, HahnSeries.C ((ζ ^ (inp.C.n - k0)) ^ j) *
          (E k * HahnSeries.C ((ζ ^ j) ^ k) * D0.Y ^ k) =
          HahnSeries.C (∑ j ∈ Finset.range inp.C.n, (ζ ^ (inp.C.n - k0 + k)) ^ j) * (E k * D0.Y ^ k) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (ζ ^ (inp.C.n - k0 + k)) ^ j = (ζ ^ (inp.C.n - k0)) ^ j * (ζ ^ j) ^ k by ring, map_mul]
        ring
      rw [this, geom_root_sum hn hζ, if_neg, map_zero, zero_mul]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · have h2 : inp.C.n * (c + 1 + 1) ≥ inp.C.n * 2 := Nat.mul_le_mul_left _ (by omega)
        omega
    · intro h; exact absurd (Finset.mem_range.2 hk0) h
  have hNN : NN (HahnSeries.C (inp.C.n : Ck) * (E k0 * D0.Y ^ k0)) := by
    rw [← hrot]
    exact NN_sum' _ _ fun j _ => NN_mul (NN_C' _) (NN_of_order (hz _ (hsx j)))
  -- `D0.Y` has order `0`, so `E k0` has order `≥ 0`
  have hY0 : D0.Y ≠ 0 := fun h0 => hη00 (by rw [← D0.hYc, h0]; rfl)
  have hYo : D0.Y.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [D0.hYc]; exact hη00)) ?_
    have := D0.hY0
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hY0] at this
    exact_mod_cast this
  have hE0 : E k0 ≠ 0 := (_root_.map_ne_zero _).2 hW0
  have hn0 : (inp.C.n : Ck) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hCn : (HahnSeries.C (inp.C.n : Ck) : LaurentSeries Ck) ≠ 0 := fun h =>
    hn0 (HahnSeries.C_injective (h.trans (map_zero _).symm))
  rcases hNN with h0 | h0
  · exfalso
    exact mul_ne_zero hCn (mul_ne_zero hE0 (pow_ne_zero _ hY0)) h0
  · rw [HahnSeries.order_mul hCn (mul_ne_zero hE0 (pow_ne_zero _ hY0)),
      HahnSeries.order_mul hE0 (pow_ne_zero _ hY0), HahnSeries.order_C, Risch.Super.order_pow_laurent hY0, hYo] at h0
    simp only [zero_add, mul_zero, add_zero] at h0
    exact h0


/-- **Coordinates without poles at a ramified `x = α`** (orders `n·o + k`, distinct mod `n`). -/
lemma coord_noPole_ram3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) {T : PQ}
    (hT : superF inp.C = some T) (W : ℕ → RatFunc Ck) (z : L)
    (hzW : z = ∑ k ∈ Finset.range inp.C.n, R.ψ (W k) * R.y ^ k)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order)
    (α : Ck) (hα : (tCk (Ck := Ck) T).eval α = 0) :
    ∀ k0 < inp.C.n, W k0 ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) (W k0)).order := by
  classical
  obtain ⟨T', hTT, -⟩ := squarefree_of_kumSqf hS
  have hn2 : 2 ≤ inp.C.n := (Risch.AlgC.M2.kumSqf_shape hS hTT).1
  have hn : 0 < inp.C.n := by omega
  obtain ⟨T'', hT'', hsq⟩ := squarefree_of_kumSqf hS
  have hTe' : T'' = T := Option.some.inj (hT''.symm.trans hT)
  rw [hTe'] at hsq
  have hTs : Squarefree (tCk (Ck := Ck) T) :=
    squarefree_map_of_separable ((PerfectField.separable_iff_squarefree).2 hsq)
  set D := Risch.AlgC.M1.ptRam hn (tCk (Ck := Ck) T) hTs α hα with hD
  obtain ⟨q, hqψ, hqy⟩ := dplace_of_pt3 hS R hT D
  set E : ℕ → LaurentSeries Ck := fun k => expand _ (isTransc_shift α) (W k) with hE
  have hs : D.s = Risch.Super.powN hn (algebraMap Ck _ α + Hyp.T) := rfl
  have hψ : ∀ W', q.φ (R.ψ W') = Risch.Super.powN hn (expand _ (isTransc_shift α) W') := fun W' => by
    rw [hqψ]
    exact Risch.Super.expand_powN hn (isTransc_shift α) W'
  -- `x` has order `≥ 0`, `y` has order `1`
  have hsx : 0 ≤ (q.φ R.x).order := by
    rw [← R.ψ_X, hψ, Hyp.expand_X, Risch.Super.order_powN hn (order_shift_nonneg α).2]
    exact mul_nonneg (by positivity) (order_shift_nonneg α).1
  have hY0 : D.Y ≠ 0 ∧ D.Y.order = 1 := by
    have hTc0 : tCk (Ck := Ck) T ≠ 0 := hTs.ne_zero
    have hex : expand D.s D.hs (algebraMap Ck[X] (RatFunc Ck) (tCk T)) =
        Risch.Super.powN hn (expand _ (isTransc_shift α) (algebraMap Ck[X] (RatFunc Ck) (tCk T))) :=
      Risch.Super.expand_powN hn (isTransc_shift α) _
    have hk1 : (expand _ (isTransc_shift α) (algebraMap Ck[X] (RatFunc Ck) (tCk (Ck := Ck) T))).order = 1 := by
      refine le_antisymm (order_expand_shift_le_one α hTc0 hTs) ?_
      rw [expand_shift_poly]
      exact order_kap_pos (fun h0 => hTc0 (taylor_injective α (by rw [h0, map_zero])))
        (by rw [taylor_coeff_zero]; exact hα)
    have hK0 : expand _ (isTransc_shift α) (algebraMap Ck[X] (RatFunc Ck) (tCk (Ck := Ck) T)) ≠ 0 :=
      (_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hTc0)
    have hYn := D.hY
    rw [hex] at hYn
    have hY0 : D.Y ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hYn
      exact (_root_.map_ne_zero _).2 hK0 hYn.symm
    refine ⟨hY0, ?_⟩
    have := congrArg HahnSeries.order hYn
    rw [Risch.Super.order_pow_laurent hY0, Risch.Super.order_powN hn hK0, hk1, mul_one] at this
    have hn' : (0 : ℤ) < inp.C.n := by exact_mod_cast hn
    nlinarith
  have hφz : q.φ z = ∑ k ∈ Finset.range inp.C.n, Risch.Super.powN hn (E k) * D.Y ^ k := by
    rw [hzW, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hψ, hqy]
  have hterm : ∀ k, W k ≠ 0 → Risch.Super.powN hn (E k) * D.Y ^ k ≠ 0 ∧
      (Risch.Super.powN hn (E k) * D.Y ^ k).order = inp.C.n * (E k).order + k := fun k hk => by
    have hE0 : E k ≠ 0 := (_root_.map_ne_zero _).2 hk
    have hP0 : Risch.Super.powN hn (E k) ≠ 0 := (_root_.map_ne_zero _).2 hE0
    refine ⟨mul_ne_zero hP0 (pow_ne_zero _ hY0.1), ?_⟩
    rw [HahnSeries.order_mul hP0 (pow_ne_zero _ hY0.1), Risch.Super.order_powN hn hE0,
      Risch.Super.order_pow_laurent hY0.1, hY0.2, mul_one]
  intro k0 hk0 hW0
  by_contra hneg
  push Not at hneg
  -- the term of least order
  set S := (Finset.range inp.C.n).filter (fun k => W k ≠ 0) with hSdef
  have hk0S : k0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk0, hW0⟩
  obtain ⟨k1, hk1S, hk1min⟩ := S.exists_min_image (fun k => (inp.C.n : ℤ) * (E k).order + k) ⟨k0, hk0S⟩
  have hk1 := Finset.mem_filter.1 hk1S
  have hk1n := Finset.mem_range.1 hk1.1
  set o := (inp.C.n : ℤ) * (E k1).order + k1 with ho
  have honeg : o < 0 := by
    have := hk1min k0 hk0S
    have h2 : (inp.C.n : ℤ) * (E k0).order + k0 < 0 := by
      have : (inp.C.n : ℤ) * (E k0).order ≤ -(inp.C.n : ℤ) := by nlinarith
      omega
    omega
  have hcoeff : (q.φ z).coeff o ≠ 0 := by
    rw [hφz, HahnSeries.coeff_sum, Finset.sum_eq_single k1]
    · have := (hterm k1 hk1.2)
      rw [ho, ← this.2]
      exact HahnSeries.coeff_order_eq_zero.not.2 this.1
    · intro k hk hkk1
      by_cases hWk : W k = 0
      · have : E k = 0 := by rw [hE]; simp only; rw [hWk, map_zero]
        rw [this, map_zero, zero_mul, HahnSeries.coeff_zero]
      · have hkS : k ∈ S := Finset.mem_filter.2 ⟨hk, hWk⟩
        have hle := hk1min k hkS
        have hkn := Finset.mem_range.1 hk
        have hne : (inp.C.n : ℤ) * (E k).order + k ≠ o := by
          intro heq
          have : ((k : ℤ) - k1) = (inp.C.n : ℤ) * ((E k1).order - (E k).order) := by rw [ho] at heq; linarith
          have hdvd : (inp.C.n : ℤ) ∣ ((k : ℤ) - k1) := ⟨_, this⟩
          have : (k : ℤ) - k1 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
          omega
        refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        rw [(hterm k hWk).2]
        exact lt_of_le_of_ne hle hne.symm
    · intro h; exact absurd hk1.1 h
  have hφne : q.φ z ≠ 0 := fun h0 => hcoeff (by rw [h0, HahnSeries.coeff_zero])
  have := HahnSeries.order_le_of_coeff_ne_zero hcoeff
  have := hz q hsx
  omega


end Pts

end Risch.AlgC.M3

section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Laurent
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
/-- **M3-K1-coord_poly (`coord_poly`; source: M1-S25-1. Polynomial coordinates from finite orders).** Generated K1 text (ADR 0060 part 2). -/
theorem coord_poly3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    ∃ b : Fin inp.C.n → Ck[X], z = ∑ k : Fin inp.C.n, aeval R.x (b k) * R.y ^ (k : ℕ) := by
  classical
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  haveI : Fact (Irreducible inp.C.toPolyK) := ‹_›
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS
  have hmax : BasisFacts inp.C (powB inp.C.n) (mcPow inp.C) := checkC01_basis (checkC01_mcPow3 inp.C hS)
  obtain ⟨W, hW⟩ := (R.toGd (R.deg3 hS)).decomp hmax z
  have hzW : z = ∑ k ∈ Finset.range inp.C.n, R.ψ (W k) * R.y ^ k := hW
  have hpoly : ∀ k, ∃ p : Ck[X], k < inp.C.n → W k = algebraMap Ck[X] (RatFunc Ck) p := by
    intro k
    by_cases hk : k < inp.C.n
    · obtain ⟨p, hp⟩ := ratFunc_poly (W k) fun α hW0 => by
        by_cases hα : (tCk (Ck := Ck) T).eval α = 0
        · exact coord_noPole_ram3 hS R hT W z hzW hz α hα k hk hW0
        · exact coord_noPole_unram3 hS R hT W z hzW hz α hα k hk hW0
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose p hp using hpoly
  refine ⟨fun k => p k, ?_⟩
  rw [hzW, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hp k k.2, R.ψ_algebraMap]
end Risch.AlgC.M1
end
