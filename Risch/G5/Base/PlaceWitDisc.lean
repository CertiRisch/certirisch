import Risch.G5.Base.PSInt
import Risch.JacK.DistRoots

/-! Moved verbatim from `Risch.G5.PlaceWitDisc` (ADR 0058 part A S2, pure moves, as debt 21 S4): its
section over `𝕂` only (integral and small polynomials, Lagrange bounds), which the generic `Risch.G5.K` chain
reuses, so that the chain does not import a module whose ℚ proofs are wrappers. -/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-! ## Integral and small polynomials over `𝕂` -/

section PolyNorm

/-- An ultrametric sum of terms of norm `< 1`. -/
lemma norm_sum_lt_one_K {ι' : Type*} (s : Finset ι') (g : ι' → 𝕂) (h : ∀ i ∈ s, ‖g i‖ < 1) :
    ‖∑ i ∈ s, g i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
  obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne g
  exact lt_of_le_of_lt hmax (h i hi)

/-- Polynomials over `𝕂` with integral coefficients, as a subring. -/
noncomputable def intSR : Subring 𝕂[X] where
  carrier := {P | ∀ k, ‖P.coeff k‖ ≤ 1}
  mul_mem' := fun {P Q} hP hQ k => by
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    calc ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ ≤ 1 * 1 := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := fun k => by
    rw [coeff_one]; split_ifs <;> simp
  add_mem' := fun {P Q} hP hQ k => by
    rw [coeff_add]; exact Risch.JacK.norm_add_le_one (hP k) (hQ k)
  zero_mem' := fun k => by simp
  neg_mem' := fun {P} hP k => by rw [coeff_neg, norm_neg]; exact hP k

lemma mem_intSR {P : 𝕂[X]} : P ∈ intSR (p := p) ↔ ∀ k, ‖P.coeff k‖ ≤ 1 := Iff.rfl

lemma C_mem_intSR {c : 𝕂} (hc : ‖c‖ ≤ 1) : C c ∈ intSR (p := p) := fun k => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma X_mem_intSR : (X : 𝕂[X]) ∈ intSR (p := p) := fun k => by
  rw [coeff_X]; split_ifs <;> simp

/-- All coefficients have norm `< 1`. -/
def SmallP (P : 𝕂[X]) : Prop := ∀ k, ‖P.coeff k‖ < 1

lemma SmallP.mem {P : 𝕂[X]} (h : SmallP P) : P ∈ intSR (p := p) := fun k => (h k).le

lemma smallP_zero : SmallP (0 : 𝕂[X]) := fun k => by simp

lemma SmallP.add {P Q : 𝕂[X]} (hP : SmallP P) (hQ : SmallP Q) : SmallP (P + Q) := fun k => by
  rw [coeff_add]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hP k) (hQ k))

lemma SmallP.neg {P : 𝕂[X]} (hP : SmallP P) : SmallP (-P) := fun k => by
  rw [coeff_neg, norm_neg]; exact hP k

lemma SmallP.sub {P Q : 𝕂[X]} (hP : SmallP P) (hQ : SmallP Q) : SmallP (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

lemma SmallP.mul_int {P Q : 𝕂[X]} (hP : SmallP P) (hQ : Q ∈ intSR (p := p)) : SmallP (P * Q) :=
  fun k => by
  rw [coeff_mul]
  refine norm_sum_lt_one_K _ _ fun x _ => ?_
  rw [norm_mul]
  calc ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ ≤ ‖P.coeff x.1‖ * 1 :=
        mul_le_mul_of_nonneg_left (hQ _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hP _

lemma SmallP.int_mul {P Q : 𝕂[X]} (hP : SmallP P) (hQ : Q ∈ intSR (p := p)) : SmallP (Q * P) := by
  rw [mul_comm]; exact hP.mul_int hQ

lemma smallP_C_mul {c : 𝕂} (hc : ‖c‖ < 1) {Q : 𝕂[X]} (hQ : Q ∈ intSR (p := p)) :
    SmallP (C c * Q) := by
  refine SmallP.mul_int (fun k => ?_) hQ
  rw [coeff_C]; split_ifs <;> simp [hc]

/-- Reduction by a monic integral polynomial keeps integrality. -/
lemma modByMonic_mem_intSR {P Q : 𝕂[X]} (hP : P ∈ intSR (p := p)) (hQ : Q ∈ intSR (p := p))
    (hQm : Q.Monic) : P %ₘ Q ∈ intSR (p := p) := by
  have hP' := Risch.JacK.intLift_map (p := p) hP
  have hQ' := Risch.JacK.intLift_map (p := p) hQ
  have hQ0m : (Risch.JacK.intLift Q).Monic :=
    Polynomial.monic_of_injective (fun a b h => Subtype.ext h) (by rw [hQ']; exact hQm)
  rw [← hP', ← hQ', ← Polynomial.map_modByMonic _ hQ0m]
  exact fun k => Risch.JacK.norm_coeff_map_le _ k

/-- Reduction by a monic integral polynomial keeps smallness. -/
lemma SmallP.modByMonic {P Q : 𝕂[X]} (hP : SmallP P) (hQ : Q ∈ intSR (p := p)) (hQm : Q.Monic) :
    SmallP (P %ₘ Q) := by
  have hP' := Risch.JacK.intLift_map (p := p) hP.mem
  have hQ' := Risch.JacK.intLift_map (p := p) hQ
  have hQ0m : (Risch.JacK.intLift Q).Monic :=
    Polynomial.monic_of_injective (fun a b h => Subtype.ext h) (by rw [hQ']; exact hQm)
  have hred : (Risch.JacK.intLift P).map Risch.JacK.resK = 0 := by
    ext k
    rw [coeff_map, Risch.JacK.coeff_intLift, coeff_zero]
    show Risch.JacK.rd (P.coeff k) = 0
    exact (Risch.JacK.rd_eq_zero_iff (hP k).le).2 (hP k)
  have h0 : ((Risch.JacK.intLift P %ₘ Risch.JacK.intLift Q).map Risch.JacK.resK) = 0 := by
    rw [Polynomial.map_modByMonic _ hQ0m, hred, zero_modByMonic]
  intro k
  rw [← hP', ← hQ', ← Polynomial.map_modByMonic _ hQ0m]
  have hk := congrArg (fun R => R.coeff k) h0
  simp only [coeff_map, coeff_zero] at hk
  have hn : ‖(((Risch.JacK.intLift P %ₘ Risch.JacK.intLift Q).coeff k : 𝒪[𝕂]) : 𝕂)‖ ≤ 1 :=
    (Risch.JacK.mem_integer_iff' _).1 (Subtype.prop _)
  rw [coeff_map]
  refine (Risch.JacK.rd_eq_zero_iff hn).1 ?_
  rw [Risch.JacK.rd_coe]; exact hk

open Classical in
/-- The Lagrange constant of a finite set of nodes. -/
noncomputable def lagC (s : Finset 𝕂) : ℝ := ∑ ξ ∈ s, ∏ ξ' ∈ s.erase ξ, ‖ξ - ξ'‖⁻¹

open Classical in
lemma lagC_nonneg (s : Finset 𝕂) : 0 ≤ lagC s :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => inv_nonneg.2 (norm_nonneg _)

lemma prod_X_sub_C_mem_intSR (s : Finset 𝕂) (hs : ∀ ξ ∈ s, ‖ξ‖ ≤ 1) :
    ∏ ξ ∈ s, (X - C ξ) ∈ intSR (p := p) :=
  Subring.prod_mem _ fun ξ hξ => Subring.sub_mem _ X_mem_intSR (C_mem_intSR (hs ξ hξ))

open Classical in
/-- **Small values at the nodes give small coefficients** (Lagrange interpolation). -/
lemma norm_coeff_le_of_eval (s : Finset 𝕂) (hs : ∀ ξ ∈ s, ‖ξ‖ ≤ 1) {r : 𝕂[X]}
    (hdeg : r.degree < s.card) {ε : ℝ} (hv : ∀ ξ ∈ s, ‖r.eval ξ‖ ≤ ε) (k : ℕ) :
    ‖r.coeff k‖ ≤ ε * lagC s := by
  rw [Lagrange.eq_interpolate (s := s) (v := id) (Set.injOn_id _) hdeg, Lagrange.interpolate_apply,
    finsetSum_coeff, lagC, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
  have hb : Lagrange.basis s id ξ = C (∏ ξ' ∈ s.erase ξ, (ξ - ξ')⁻¹) * ∏ ξ' ∈ s.erase ξ, (X - C ξ') := by
    rw [Lagrange.basis, map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [hb, ← mul_assoc, ← C_mul, coeff_C_mul, norm_mul, norm_mul, norm_prod]
  have h1 := prod_X_sub_C_mem_intSR (s.erase ξ) (fun ξ' h => hs ξ' (Finset.mem_of_mem_erase h)) k
  have h2 : ∏ ξ' ∈ s.erase ξ, ‖(ξ - ξ')⁻¹‖ = ∏ ξ' ∈ s.erase ξ, ‖ξ - ξ'‖⁻¹ :=
    Finset.prod_congr rfl fun _ _ => norm_inv _
  rw [h2]
  have hP : 0 ≤ ∏ ξ' ∈ s.erase ξ, ‖ξ - ξ'‖⁻¹ := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (norm_nonneg _)
  calc ‖eval (id ξ) r‖ * (∏ ξ' ∈ s.erase ξ, ‖ξ - ξ'‖⁻¹) * ‖(∏ ξ' ∈ s.erase ξ, (X - C ξ')).coeff k‖
      ≤ ε * (∏ ξ' ∈ s.erase ξ, ‖ξ - ξ'‖⁻¹) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hv ξ hξ) hP) h1 (norm_nonneg _) ?_
        exact mul_nonneg ((norm_nonneg _).trans (hv ξ hξ)) hP
    _ = ε * ∏ ξ' ∈ s.erase ξ, ‖ξ - ξ'‖⁻¹ := mul_one _

/-- **The nilpotence step.** If `Uᵈ ≡ Pm` up to a small polynomial, and `c ≡ U·h + r` modulo the
monic integral `Pm` with `h` integral and `r` small, then `c mod Pm` is integral and `(c mod Pm)ᵈ mod Pm`
is small. -/
lemma nil_of_congr {Pm U c h r : 𝕂[X]} (d : ℕ) (hPm : Pm ∈ intSR (p := p)) (hPmm : Pm.Monic)
    (hU : U ∈ intSR (p := p)) (hS0 : SmallP (U ^ d - Pm)) (hh : h ∈ intSR (p := p)) (hr : SmallP r)
    (hc : Pm ∣ c - (U * h + r)) :
    c %ₘ Pm ∈ intSR (p := p) ∧ SmallP ((c %ₘ Pm) ^ d %ₘ Pm) := by
  have hmod : c %ₘ Pm = (U * h + r) %ₘ Pm := modByMonic_eq_of_dvd_sub hPmm hc
  have hUh : U * h + r ∈ intSR (p := p) := Subring.add_mem _ (Subring.mul_mem _ hU hh) hr.mem
  refine ⟨hmod ▸ modByMonic_mem_intSR hUh hPm hPmm, ?_⟩
  have hdvd1 : Pm ∣ c %ₘ Pm - (U * h + r) := by
    have h1 : c %ₘ Pm - (U * h + r) = (c - (U * h + r)) - Pm * (c /ₘ Pm) := by
      have := modByMonic_add_div c Pm
      linear_combination this
    rw [h1]
    exact dvd_sub hc (dvd_mul_right _ _)
  set E := ∑ i ∈ Finset.range d, (U * h + r) ^ i * (U * h) ^ (d - 1 - i) with hE
  have hEm : E ∈ intSR (p := p) :=
    Subring.sum_mem _ fun i _ => Subring.mul_mem _ (Subring.pow_mem _ hUh _)
      (Subring.pow_mem _ (Subring.mul_mem _ hU hh) _)
  have hgeom := geom_sum₂_mul (U * h + r) (U * h) d
  rw [← hE, add_sub_cancel_left] at hgeom
  have h2 : (c %ₘ Pm) ^ d %ₘ Pm = ((U ^ d - Pm) * h ^ d + E * r) %ₘ Pm := by
    refine modByMonic_eq_of_dvd_sub hPmm ?_
    have h3 : (c %ₘ Pm) ^ d - ((U ^ d - Pm) * h ^ d + E * r) =
        ((c %ₘ Pm) ^ d - (U * h + r) ^ d) + Pm * h ^ d := by
      rw [mul_pow] at hgeom
      linear_combination -hgeom
    rw [h3]
    exact dvd_add (dvd_trans hdvd1 (sub_dvd_pow_sub_pow _ _ _)) (dvd_mul_right _ _)
  rw [h2]
  exact ((hS0.mul_int (Subring.pow_mem _ hh _)).add (hr.int_mul hEm)).modByMonic hPm hPmm

/-- `(X − a)^{#s}` and `∏_{ξ ∈ s} (X − ξ)` differ by a small polynomial when every `ξ` is close to `a`. -/
lemma small_pow_sub_prod (a : 𝕂) (ha : ‖a‖ ≤ 1) (s : Finset 𝕂) (hs : ∀ ξ ∈ s, ‖ξ - a‖ < 1) :
    SmallP ((X - C a) ^ s.card - ∏ ξ ∈ s, (X - C ξ)) := by
  classical
  have hU : X - C a ∈ intSR (p := p) := Subring.sub_mem _ X_mem_intSR (C_mem_intSR ha)
  induction s using Finset.induction_on with
  | empty => simp [smallP_zero]
  | insert b s hb ih =>
    have hb1 : ‖b - a‖ < 1 := hs b (Finset.mem_insert_self _ _)
    have ih' := ih fun ξ h => hs ξ (Finset.mem_insert_of_mem h)
    have hprod : ∏ ξ ∈ s, (X - C ξ) ∈ intSR (p := p) := prod_X_sub_C_mem_intSR s fun ξ h => by
      have := ih'.mem
      have h1 := hs ξ (Finset.mem_insert_of_mem h)
      calc ‖ξ‖ = ‖(ξ - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ 1 := Risch.JacK.norm_add_le_one h1.le ha
    rw [Finset.card_insert_of_notMem hb, Finset.prod_insert hb, pow_succ]
    have : (X - C a) ^ s.card * (X - C a) - (X - C b) * ∏ ξ ∈ s, (X - C ξ) =
        ((X - C a) ^ s.card - ∏ ξ ∈ s, (X - C ξ)) * (X - C a) + C (b - a) * ∏ ξ ∈ s, (X - C ξ) := by
      rw [C_sub]; ring
    rw [this]
    exact (ih'.mul_int hU).add (smallP_C_mul hb1 hprod)

/-- Close `n`-th roots: `‖u − w‖ ≤ ‖uⁿ − wⁿ‖` when `‖u‖ = 1`, `‖u − w‖ < 1` and `p ∤ n`. -/
lemma norm_sub_le_pow_sub (n : ℕ) (hn : ‖(n : 𝕂)‖ = 1) (u w : 𝕂) (hu : ‖u‖ = 1)
    (huw : ‖u - w‖ < 1) : ‖u - w‖ ≤ ‖u ^ n - w ^ n‖ := by
  have hn0 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, norm_zero] at hn; exact absurd hn zero_ne_one
    · exact h0
  have hw : ‖w‖ = 1 := by
    rw [← hu]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hu, ← norm_neg, neg_sub]; exact huw)
  have hterm : ∀ i < n, ‖u ^ i * w ^ (n - 1 - i) - u ^ (n - 1)‖ < 1 := by
    intro i hi
    have hsplit : u ^ (n - 1) = u ^ i * u ^ (n - 1 - i) := by rw [← pow_add]; congr 1; omega
    rw [hsplit, ← mul_sub, norm_mul, norm_pow, hu, one_pow, one_mul]
    have hg := Commute.geom_sum₂_mul (Commute.all w u) (n - 1 - i)
    rw [← hg, norm_mul]
    have hs : ‖∑ k ∈ Finset.range (n - 1 - i), w ^ k * u ^ (n - 1 - i - 1 - k)‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by
        rw [norm_mul, norm_pow, norm_pow, hw, hu, one_pow, one_pow, one_mul]
    calc ‖∑ k ∈ Finset.range (n - 1 - i), w ^ k * u ^ (n - 1 - i - 1 - k)‖ * ‖w - u‖
        ≤ 1 * ‖w - u‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ < 1 := by rw [one_mul, ← norm_neg, neg_sub]; exact huw
  set Q := ∑ i ∈ Finset.range n, u ^ i * w ^ (n - 1 - i) with hQ
  have hsum : ‖Q - (n : 𝕂) * u ^ (n - 1)‖ < 1 := by
    have : Q - (n : 𝕂) * u ^ (n - 1) = ∑ i ∈ Finset.range n, (u ^ i * w ^ (n - 1 - i) - u ^ (n - 1)) := by
      rw [hQ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [this]
    exact norm_sum_lt_one_K _ _ fun i hi => hterm i (Finset.mem_range.1 hi)
  have hnu : ‖(n : 𝕂) * u ^ (n - 1)‖ = 1 := by rw [norm_mul, norm_pow, hn, hu, one_pow, one_mul]
  have hQ1 : ‖Q‖ = 1 := by rw [← hnu]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hnu]; exact hsum)
  have := geom_sum₂_mul u w n
  rw [← hQ] at this
  rw [← this, norm_mul, hQ1, one_mul]

lemma comp_mem_intSR {P Q : 𝕂[X]} (hP : P ∈ intSR (p := p)) (hQ : Q ∈ intSR (p := p)) :
    P.comp Q ∈ intSR (p := p) := by
  rw [comp_eq_sum_left, Polynomial.sum]
  exact Subring.sum_mem _ fun e _ => Subring.mul_mem _ (C_mem_intSR (hP e)) (Subring.pow_mem _ hQ _)

lemma mem_intSR_of_X_pow_mul {P : 𝕂[X]} (k : ℕ) (h : X ^ k * P ∈ intSR (p := p)) :
    P ∈ intSR (p := p) := fun i => by
  have := h (i + k)
  rwa [coeff_X_pow_mul] at this

end PolyNorm

end Risch.G5
