import Risch.G5.PlaceWit
import Risch.G5.CompPlace
import Risch.G5.CompRep
import Risch.G5.RootSep
import Risch.G5.PSInt
import Risch.G5.S5Prep
import Risch.G5.BasePt
import Risch.G5.CompleteDefs

/-!
# ADR 0038 amendment G, W4 (G-S4): witnesses in `A`'s disc

For a place `v` over `π` all of whose `𝕂`-points reduce to `Ā` (`x_A` integral, `y_A` a unit, a good
prime `p`):
* every residue embedding gives a point over `v` near `(x_A, y_A)` (`close_of_hom`); two embeddings with
  the same `x̄` agree on `ȳ` (`eq_of_pow_eq_of_norm_sub_lt`), so `κ(v) = ℚ(x̄)` and the residue map
  lands onto `ℚ[z]/(π)` with `x ↦ z` (`exists_resMap_pi`); W2's core gives the witness, `μ = π`,
  `α = z`;
* `nilP` for `α − x_A` and `ys₀ − y_A`, read over `𝕂` (`nilP_of_map`): `π = ∏ (X − ξ)` with every
  `ξ` near `x_A`, so `(X − x_A)^d ≡ π` up to a small polynomial (`small_pow_sub_prod`); and
  `ȳ ≡ G(x − x_A) (mod π)` up to a small polynomial, `G` the truncated branch of `yⁿ = f(x_A + t)`
  (`exists_branch_approx`, from `intPS_branch`), by Lagrange interpolation at the roots
  (`norm_coeff_le_of_eval`) and the separation of `n`-th roots (`norm_sub_le_pow_sub`); then
  `nil_of_congr`. No completion of `ℤ_p[z]/(μ)` is used: only `𝕂`'s norm and `ℤ_p⟦t⟧`.
* `A`'s place: `π = x − x_A`, and its only point is `(x_A, y_A)` (`overPl_rat_eq`).

G-S1 (W1, `checkIrrZ_complete`) is not yet available on this branch: its corollary for
`checkIrrQZ` is the hypothesis `hZ` of `exists_placeW_disc_of`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-! ## Integral and small polynomials over `𝕂` -/

section PolyNorm

/-- An ultrametric sum of terms of norm `< 1`. -/
lemma norm_sum_lt_one {ι' : Type*} (s : Finset ι') (g : ι' → 𝕂) (h : ∀ i ∈ s, ‖g i‖ < 1) :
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
  refine norm_sum_lt_one _ _ fun x _ => ?_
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
    exact norm_sum_lt_one _ _ fun i hi => hterm i (Finset.mem_range.1 hi)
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

/-! ## The branch of `y` at `A`, truncated -/

section Branch

local notation "ιK" => algebraMap ℚ 𝕂

lemma map_mem_intSR_of_polyInt (a : PQ) (ha : polyInt p a = true) :
    (CPolynomial.toPoly a).map ιK ∈ intSR (p := p) := fun k => by
  rw [coeff_map]
  by_cases hk : k ≤ a.natDegree
  · rw [← CPolynomial.coeff_toPoly]
    simp only [polyInt, List.all_eq_true, List.mem_range] at ha
    exact norm_le_one_of_pInt _ (ha k (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega), map_zero,
      norm_zero]
    exact zero_le_one

/-- **The truncated branch.** For `yAⁿ = f(xA)` with `xA` integral and `yA` a unit (`p ∤ n`), a
polynomial `G = yA + X·Q` with integral coefficients and `Gⁿ ≡ f(xA + X) (mod X^K)`, the error
`X^K·H` integral. -/
lemma exists_branch_approx (f : PQ) (hfi : polyInt p f = true) (n : ℕ) (hn : 1 ≤ n)
    (hpn : ¬ p ∣ n) (xA yA : ℚ) (hx : pInt p xA = true) (hy : pUnit p yA = true)
    (hA : yA ^ n = (CPolynomial.toPoly f).eval xA) (K : ℕ) :
    ∃ G H Q : ℚ[X], G.map ιK ∈ intSR (p := p) ∧ H.map ιK ∈ intSR (p := p) ∧
      Q.map ιK ∈ intSR (p := p) ∧ G = Polynomial.C yA + X * Q ∧
      G ^ n - (CPolynomial.toPoly f).comp (X + Polynomial.C xA) = X ^ K * H := by
  set F : ℚ[X] := (CPolynomial.toPoly f).comp (X + Polynomial.C xA) with hFdef
  have hFint : F.map ιK ∈ intSR (p := p) := by
    rw [hFdef, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    exact comp_mem_intSR (map_mem_intSR_of_polyInt f hfi)
      (Subring.add_mem _ X_mem_intSR (C_mem_intSR (norm_le_one_of_pInt _ hx)))
  have hyA0 : yA ≠ 0 := by
    intro h0
    have := norm_eq_one_of_pUnit (p := p) yA hy
    rw [h0, map_zero, norm_zero] at this; exact zero_ne_one this
  -- the branch over `ℚ`
  set Fh : (PowerSeries ℚ)[X] := X ^ n - Polynomial.C (F : PowerSeries ℚ) with hFh
  have hF0 : PowerSeries.constantCoeff (F : PowerSeries ℚ) = (CPolynomial.toPoly f).eval xA := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hFdef,
      coeff_zero_eq_eval_zero, eval_comp]
    simp
  have h₁ : (Fh.map PowerSeries.constantCoeff).eval yA = 0 := by
    rw [hFh]; simp [hF0, hA]
  have h₂ : (Fh.map PowerSeries.constantCoeff).derivative.eval yA ≠ 0 := by
    rw [hFh]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (pow_ne_zero _ hyA0)
  obtain ⟨Gs, hGs, hGs0⟩ := PowerSeries.exists_root_hensel Fh yA h₁ h₂
  have hGn : Gs ^ n = (F : PowerSeries ℚ) := by
    have := hGs.eq_zero
    rw [hFh] at this
    simpa [sub_eq_zero] using this
  -- integrality of the branch
  have hGint : ∀ k, ‖ιK (PowerSeries.coeff k Gs)‖ ≤ 1 := by
    set Gp := PowerSeries.map (algebraMap ℚ ℚ_[p]) Gs
    have hFp : IntPS (PowerSeries.map (algebraMap ℚ ℚ_[p]) (F : PowerSeries ℚ)) := fun k => by
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, eq_ratCast, ← norm_algebraMap_rat]
      have := hFint k
      rwa [coeff_map] at this
    have hGp := intPS_branch n hn hpn _ Gp hFp (by rw [← map_pow, hGn]) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hGs0, eq_ratCast, ← norm_algebraMap_rat]
      exact norm_eq_one_of_pUnit yA hy)
    intro k
    have := hGp k
    rwa [PowerSeries.coeff_map, eq_ratCast, ← norm_algebraMap_rat] at this
  -- truncate
  set G : ℚ[X] := PowerSeries.trunc (K + 1) Gs with hG
  have hGm : G.map ιK ∈ intSR (p := p) := fun k => by
    rw [coeff_map, hG, PowerSeries.coeff_trunc]
    split_ifs
    · exact hGint k
    · simp
  have hG0 : G.coeff 0 = yA := by
    rw [hG, PowerSeries.coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hGs0]
  obtain ⟨Q, hQ⟩ : X ∣ G - Polynomial.C yA := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, hG0, sub_self]
  have hQm : Q.map ιK ∈ intSR (p := p) := by
    refine mem_intSR_of_X_pow_mul 1 ?_
    rw [pow_one, ← Polynomial.map_X ιK, ← Polynomial.map_mul, ← hQ, Polynomial.map_sub,
      Polynomial.map_C]
    exact Subring.sub_mem _ hGm (C_mem_intSR (norm_le_one_of_pInt _ (by
      simp only [pUnit, Bool.and_eq_true] at hy; exact hy.1)))
  obtain ⟨H', hH'⟩ : X ^ (K + 1) ∣ G ^ n - F := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [coeff_sub, sub_eq_zero]
    have h1 : (G ^ n).coeff m = PowerSeries.coeff m (PowerSeries.trunc (K + 1) ((G : PowerSeries ℚ) ^ n) : PowerSeries ℚ) := by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true hm), ← Polynomial.coe_pow,
        Polynomial.coeff_coe]
    rw [h1, hG, PowerSeries.trunc_trunc_pow, hGn, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left_of_eq_true _ _ (eq_true hm), Polynomial.coeff_coe]
  have hH'm : H'.map ιK ∈ intSR (p := p) := by
    refine mem_intSR_of_X_pow_mul (K + 1) ?_
    rw [← Polynomial.map_X ιK, ← Polynomial.map_pow, ← Polynomial.map_mul, ← hH', Polynomial.map_sub,
      Polynomial.map_pow]
    exact Subring.sub_mem _ (Subring.pow_mem _ hGm _) hFint
  refine ⟨G, X * H', Q, hGm, ?_, hQm, by rw [← hQ]; ring, by rw [hH']; ring⟩
  rw [Polynomial.map_mul, Polynomial.map_X]
  exact Subring.mul_mem _ X_mem_intSR hH'm

end Branch


/-! ## The computable side: `nred`, `powMod`, `nilP` -/

section Bridge

local notation "ιK" => algebraMap ℚ 𝕂

lemma toPoly_nred {μ : PQ} (hm : (CPolynomial.toPoly μ).Monic) (a : PQ) :
    CPolynomial.toPoly (nred μ a) = CPolynomial.toPoly a %ₘ CPolynomial.toPoly μ := by
  rw [nred, toPoly_mod_monic hm, ← modByMonic_eq_mod _ hm]

lemma nred_eq_of_ev {μ : PQ} (hm : (CPolynomial.toPoly μ).Monic) {a b : PQ} (h : ev μ a = ev μ b) :
    nred μ a = nred μ b := by
  apply CPolynomial.toPoly_injective
  rw [toPoly_nred hm, toPoly_nred hm]
  refine modByMonic_eq_of_dvd_sub hm ?_
  rw [ev_apply, ev_apply, AdjoinRoot.mk_eq_mk] at h
  exact h

lemma toPoly_powMod {μ : PQ} (hm : (CPolynomial.toPoly μ).Monic) (a : PQ) :
    ∀ k, CPolynomial.toPoly (powMod μ a k) = CPolynomial.toPoly a ^ k %ₘ CPolynomial.toPoly μ
  | 0 => by rw [powMod, toPoly_nred hm, CPolynomial.toPoly_one, pow_zero]
  | k + 1 => by
    rw [powMod, toPoly_nred hm, CPolynomial.toPoly_mul, toPoly_powMod hm a k, pow_succ]
    refine modByMonic_eq_of_dvd_sub hm ?_
    have := modByMonic_add_div (CPolynomial.toPoly a ^ k) (CPolynomial.toPoly μ)
    have e : CPolynomial.toPoly a ^ k %ₘ CPolynomial.toPoly μ * CPolynomial.toPoly a -
        CPolynomial.toPoly a ^ k * CPolynomial.toPoly a =
        CPolynomial.toPoly μ * (-(CPolynomial.toPoly a ^ k /ₘ CPolynomial.toPoly μ * CPolynomial.toPoly a)) := by
      linear_combination CPolynomial.toPoly a * this
    rw [e]; exact dvd_mul_right _ _

lemma polyInt_of_map (a : PQ) (h : (CPolynomial.toPoly a).map ιK ∈ intSR (p := p)) :
    polyInt p a = true := by
  simp only [polyInt, List.all_eq_true, List.mem_range]
  intro i _
  refine pInt_of_norm _ ?_
  have := h i
  rwa [coeff_map, ← CPolynomial.coeff_toPoly, norm_algebraMap_rat] at this

lemma polyZero_of_map (a : PQ) (h : SmallP ((CPolynomial.toPoly a).map ιK)) :
    polyZero p a = true := by
  simp only [polyZero, List.all_eq_true, List.mem_range]
  intro i _
  refine pZero_of_norm _ ?_
  have := h i
  rwa [coeff_map, ← CPolynomial.coeff_toPoly, norm_algebraMap_rat] at this

omit hp in
lemma nilP_congr (μ : PQ) {a b : PQ} (h : nred μ a = nred μ b) : nilP p μ a = nilP p μ b := by
  simp only [nilP, h]

/-- `nilP` from its reading over `𝕂`. -/
lemma nilP_of_map (μ a : PQ) (hm : (CPolynomial.toPoly μ).Monic)
    (hμ : (CPolynomial.toPoly μ).map ιK ∈ intSR (p := p))
    (h1 : (CPolynomial.toPoly a).map ιK %ₘ (CPolynomial.toPoly μ).map ιK ∈ intSR (p := p))
    (h2 : SmallP (((CPolynomial.toPoly a).map ιK %ₘ (CPolynomial.toPoly μ).map ιK) ^
      (CPolynomial.toPoly μ).natDegree %ₘ (CPolynomial.toPoly μ).map ιK)) : nilP p μ a = true := by
  have hmm : ((CPolynomial.toPoly μ).map ιK).Monic := hm.map _
  have e1 : (CPolynomial.toPoly (nred μ a)).map ιK =
      (CPolynomial.toPoly a).map ιK %ₘ (CPolynomial.toPoly μ).map ιK := by
    rw [toPoly_nred hm, Polynomial.map_modByMonic _ hm]
  simp only [nilP, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, polyInt_of_map μ hμ⟩, polyInt_of_map _ (e1 ▸ h1)⟩, polyZero_of_map _ ?_⟩
  · rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]; exact hm.coeff_natDegree
  · rw [toPoly_powMod hm, Polynomial.map_modByMonic _ hm, Polynomial.map_pow, e1,
      CPolynomial.natDegree_toPoly]
    exact h2

end Bridge

/-! ## The points of a place in `A`'s disc -/

section Points

local notation "ιK" => algebraMap ℚ 𝕂

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f) (gw : GoodW)
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
/-- A ring hom `OC C → 𝕂` evaluates at `(ψ x, ψ y)`. -/
lemma hom_eq_evK (ψ : OC C →+* 𝕂) (ξ : 𝕂) (hξ : ∀ a : ℚ[X], ψ (algebraMap ℚ[X] (OC C) a) = aeval ξ a)
    (a : OC C) : ψ a = evK (p := p) (coOC C hf gw hgw a) ξ (ψ (yOC C)) := by
  have ha : a = ∑ k : Fin C.n, algebraMap ℚ[X] (OC C) (coOC C hf gw hgw a k) * yOC C ^ (k : ℕ) := by
    apply Subtype.ext
    rw [coOC_spec C hf gw hgw a]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
    rfl
  conv_lhs => rw [ha]
  rw [map_sum, evK]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, hξ, toKK, eval_map, aeval_def]

include hf gw hgw in
/-- **The point of a residue embedding.** A ring hom `ψ : OC C → 𝕂` with kernel `v` gives the point
`(ψ x, ψ y)` over `v`. -/
lemma overPl_of_hom (v : HeightOneSpectrum (OC C)) (ψ : OC C →+* 𝕂)
    (hker : RingHom.ker ψ = v.asIdeal) (ξ : 𝕂)
    (hξ : ∀ a : ℚ[X], ψ (algebraMap ℚ[X] (OC C) a) = aeval ξ a)
    (hon : ψ (yOC C) ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ) :
    OverPl (p := p) C f (.inl v) (some (ξ, ψ (yOC C))) := by
  refine overPl_of_eq C hf gw hgw ξ _ hon v ?_
  ext a
  rw [← hker, RingHom.mem_ker, mem_evIdeal, ← hom_eq_evK C hf gw hgw ψ ξ hξ]

include hf in
lemma yOC_pow_eq : yOC C ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
  apply Subtype.ext
  have h := aeval_yF_toPoly C
  rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  push_cast
  exact h

include hf gw hgw in
/-- **Closeness at a point of a disc place.** -/
lemma close_of_hom (hfi : polyInt p f = true) (xA yA : ℚ) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA)
    (ψ : OC C →+* 𝕂) (hker : RingHom.ker ψ = v.asIdeal) (ξ : 𝕂)
    (hξ : ∀ a : ℚ[X], ψ (algebraMap ℚ[X] (OC C) a) = aeval ξ a) :
    ‖ξ‖ ≤ 1 ∧ ‖ξ - ιK xA‖ < 1 ∧ ‖ψ (yOC C) - ιK yA‖ < 1 ∧ ‖ψ (yOC C)‖ = 1 ∧
      ψ (yOC C) ^ C.n = aeval ξ (CPolynomial.toPoly f) ∧
      OverPl (p := p) C f (.inl v) (some (ξ, ψ (yOC C))) := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hpow : ψ (yOC C) ^ C.n = aeval ξ (CPolynomial.toPoly f) := by
    rw [← map_pow, yOC_pow_eq C hf, hξ]
  have hon : ψ (yOC C) ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := by
    rw [hpow, toKK, eval_map, aeval_def]
  have hP := overPl_of_hom C hf gw hgw v ψ hker ξ hξ hon
  have hred := hV _ hP
  have hξ1 : ‖ξ‖ ≤ 1 := by
    by_contra hgt
    rw [redPt_big ξ _ (not_le.1 hgt)] at hred
    exact absurd hred (by simp [ptBar])
  rw [redPt_int ξ _ hξ1, ptBar, Option.some.injEq, Prod.mk.injEq] at hred
  have hxA1 : ‖ιK xA‖ ≤ 1 := norm_le_one_of_pInt _ hx
  have hyA1 : ‖ιK yA‖ = 1 := norm_eq_one_of_pUnit _ hy
  have hη1 : ‖ψ (yOC C)‖ ≤ 1 := by
    have h1 : ‖ψ (yOC C)‖ ^ C.n ≤ 1 := by
      rw [← norm_pow, hpow]; exact norm_aeval_le_one f hfi ξ hξ1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  have hyc : ‖ψ (yOC C) - ιK yA‖ < 1 := (Risch.JacK.rd_eq_iff hη1 hyA1.le).1 hred.2
  refine ⟨hξ1, (Risch.JacK.rd_eq_iff hξ1 hxA1).1 hred.1, hyc, ?_, hpow, hP⟩
  rw [← hyA1]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hyA1]; exact hyc)

open Classical in
/-- The roots in `𝕂` of an irreducible `a ∈ ℚ[X]`. -/
noncomputable abbrev rootsK (a : ℚ[X]) : Finset 𝕂 := (a.map ιK).roots.toFinset

omit [Fact (Irreducible C.toPolyK)] in
lemma card_rootsK {a : ℚ[X]} (ha : Irreducible a) : (rootsK (p := p) a).card = a.natDegree := by
  classical
  have hsep := (ha.separable).map (f := ιK)
  rw [rootsK, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

omit [Fact (Irreducible C.toPolyK)] in
lemma mem_rootsK {a : ℚ[X]} (ha : a ≠ 0) {ξ : 𝕂} : ξ ∈ rootsK (p := p) a ↔ aeval ξ a = 0 := by
  classical
  rw [rootsK, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero ha), IsRoot, eval_map,
    ← aeval_def]

omit [Fact (Irreducible C.toPolyK)] in
/-- A ring hom out of `ℚ[x]` is evaluation at the image of `x`. -/
lemma hom_polyQ {R : Type*} [CommRing R] [Algebra ℚ R] (g : ℚ[X] →+* R) (a : ℚ[X]) :
    g a = aeval (g X) a := by
  have : g = (aeval (g X)).toRingHom :=
    Polynomial.ringHom_ext (fun q => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      exact RingHom.congr_fun (RingHom.ext_rat (g.comp Polynomial.C) (algebraMap ℚ R)) q)
      (by simp)
  conv_lhs => rw [this]
  rfl

include hf gw hgw in
/-- **The residue field of a disc place is `ℚ(x̄)`** (two embeddings with the same `x̄` have the same
`ȳ`, the `n`-th root of `f(x̄)` close to `y_A`): a surjection `φ : OC C → ℚ[z]/(π)` with kernel `v`
sending `x` to `z`. -/
theorem exists_resMap_pi (hfi : polyInt p f = true) (hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1) (xA yA : ℚ)
    (hx : pInt p xA = true) (hy : pUnit p yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA)
    (π : PQ) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ φ : OC C →+* Kμ π, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
      φ (algebraMap ℚ[X] (OC C) X) = AdjoinRoot.root (CPolynomial.toPoly π) := by
  classical
  have : Fact (Irreducible (CPolynomial.toPoly π)) := ⟨hπ⟩
  obtain ⟨μ, hμm, hμirr, φ1, hφ1s, hker1⟩ := exists_resField f hf gw hgw π hπm v hv
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  have hπv : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under ℚ[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  -- the embeddings of `ℚ[z]/(μ)`, by the roots of `μ`
  let σ : ∀ θ : 𝕂, aeval θ (CPolynomial.toPoly μ) = 0 → Kμ μ →+* 𝕂 := fun θ hθ =>
    AdjoinRoot.lift ιK θ (by rw [← aeval_def]; exact hθ)
  let ξf : 𝕂 → 𝕂 := fun θ => if hθ : aeval θ (CPolynomial.toPoly μ) = 0 then
    σ θ hθ (φ1 (algebraMap ℚ[X] (OC C) X)) else 0
  have hxi : ∀ θ (hθ : aeval θ (CPolynomial.toPoly μ) = 0) (a : ℚ[X]),
      (σ θ hθ).comp φ1 (algebraMap ℚ[X] (OC C) a) = aeval (ξf θ) a := by
    intro θ hθ a
    have := hom_polyQ (((σ θ hθ).comp φ1).comp (algebraMap ℚ[X] (OC C))) a
    simp only [RingHom.comp_apply] at this ⊢
    rw [this]
    simp [ξf, hθ]
  have hkerσ : ∀ θ (hθ : aeval θ (CPolynomial.toPoly μ) = 0),
      RingHom.ker ((σ θ hθ).comp φ1) = v.asIdeal := fun θ hθ => by
    rw [RingHom.ker_comp_of_injective _ (σ θ hθ).injective, hker1]
  have hmaps : Set.MapsTo ξf (rootsK (p := p) (CPolynomial.toPoly μ))
      (rootsK (p := p) (CPolynomial.toPoly π)) := by
    intro θ hθ
    have hθ' := (mem_rootsK hμirr.ne_zero).1 hθ
    rw [Finset.mem_coe, mem_rootsK hπ.ne_zero, ← hxi θ hθ', ← RingHom.mem_ker, hkerσ θ hθ']
    exact hπv
  have hinj : Set.InjOn ξf (rootsK (p := p) (CPolynomial.toPoly μ)) := by
    intro θ₁ h₁ θ₂ h₂ he
    have h₁' := (mem_rootsK hμirr.ne_zero).1 h₁
    have h₂' := (mem_rootsK hμirr.ne_zero).1 h₂
    obtain ⟨-, -, c₁, n₁, p₁, -⟩ := close_of_hom C hf gw hgw hfi xA yA hx hy v hV _ (hkerσ θ₁ h₁')
      (ξf θ₁) (hxi θ₁ h₁')
    obtain ⟨-, -, c₂, -, p₂, -⟩ := close_of_hom C hf gw hgw hfi xA yA hx hy v hV _ (hkerσ θ₂ h₂')
      (ξf θ₂) (hxi θ₂ h₂')
    have hη : (σ θ₁ h₁').comp φ1 (yOC C) = (σ θ₂ h₂').comp φ1 (yOC C) := by
      refine eq_of_pow_eq_of_norm_sub_lt C.n hpn _ _ (by rw [p₁, p₂, he]) n₁ ?_
      have : (σ θ₁ h₁').comp φ1 (yOC C) - (σ θ₂ h₂').comp φ1 (yOC C) =
          ((σ θ₁ h₁').comp φ1 (yOC C) - ιK yA) - ((σ θ₂ h₂').comp φ1 (yOC C) - ιK yA) := by ring
      rw [this]
      rw [sub_eq_add_neg]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt c₁ ?_)
      rw [norm_neg]; exact c₂
    have hψ : (σ θ₁ h₁').comp φ1 = (σ θ₂ h₂').comp φ1 :=
      ringHom_ext_OC C f hf gw hgw (fun a => by rw [hxi θ₁ h₁', hxi θ₂ h₂', he]) hη
    have hσ : σ θ₁ h₁' = σ θ₂ h₂' := by
      refine RingHom.ext fun k => ?_
      obtain ⟨z, rfl⟩ := hφ1s k
      exact RingHom.congr_fun hψ z
    have := RingHom.congr_fun hσ (AdjoinRoot.root _)
    simpa [σ, AdjoinRoot.lift_root] using this
  have hcard := Finset.card_le_card_of_injOn ξf hmaps hinj
  rw [card_rootsK hμirr, card_rootsK hπ] at hcard
  -- `ℚ[z]/(π) → ℚ[z]/(μ)`, `z ↦ φ1(x)`, is onto
  have hπx : aeval (φ1 (algebraMap ℚ[X] (OC C) X)) (CPolynomial.toPoly π) = 0 := by
    have h := hom_polyQ (φ1.comp (algebraMap ℚ[X] (OC C))) (CPolynomial.toPoly π)
    simp only [RingHom.comp_apply] at h
    rw [← h]
    rw [← RingHom.mem_ker, hker1]; exact hπv
  let j : Kμ π →+* Kμ μ := AdjoinRoot.lift (algebraMap ℚ (Kμ μ)) (φ1 (algebraMap ℚ[X] (OC C) X))
    (by rw [← aeval_def]; exact hπx)
  have hjinj : Function.Injective j := j.injective
  let jl := j.toRatAlgHom.toLinearMap
  have hfr1 : Module.finrank ℚ (Kμ π) = (CPolynomial.toPoly π).natDegree := by
    rw [(AdjoinRoot.powerBasis hπ.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfr2 : Module.finrank ℚ (Kμ μ) = (CPolynomial.toPoly μ).natDegree := by
    rw [(AdjoinRoot.powerBasis hμirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have : FiniteDimensional ℚ (Kμ π) := (AdjoinRoot.powerBasis hπ.ne_zero).finite
  have : FiniteDimensional ℚ (Kμ μ) := (AdjoinRoot.powerBasis hμirr.ne_zero).finite
  have hle := LinearMap.finrank_le_finrank_of_injective (f := jl) hjinj
  have hsurj : Function.Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := jl) (by omega)).1 hjinj
  let e : Kμ π ≃+* Kμ μ := RingEquiv.ofBijective j ⟨hjinj, hsurj⟩
  refine ⟨e.symm.toRingHom.comp φ1, e.symm.surjective.comp hφ1s, ?_, ?_⟩
  · rw [RingHom.ker_comp_of_injective _ e.symm.injective, hker1]
  · show e.symm _ = _
    rw [RingEquiv.symm_apply_eq]
    show _ = j (AdjoinRoot.root _)
    rw [AdjoinRoot.lift_root]

end Points

end Risch.G5
