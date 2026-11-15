import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Basic
import Risch.Jac.Disc.Poly

/-!
# ADR 0027 K1b: tiny Abel over `ℂ_p`, part 2: distinguished polynomials over `𝒪 = 𝒪_{ℂ_p}`

The parallel copy of `Risch/Jac/Disc/Decay.lean` (ADR 0023; stop trigger S2: that file is not
edited) over the closed unit ball `OC p` of `ℂ_p` in place of `ℤ_p`. The only change of substance:
`x ∈ (p)^k ⇒ ‖x‖ ≤ p^{-k}` (`norm_le_of_mem_span_pow`) replaces `PadicInt.norm_le_pow_iff_mem_span_pow`.
`Poly.lean` (`resP`) is generic and is reused.

K1b's model (ADR 0027, M-2): `ℂ_p` contains `ℚ_p(√a)` isometrically; a conjugate pair's factors
`A₀ ± √a B₀` are distinguished over `𝒪` because `ℚ_p(√a)` is unramified (lower coefficients in `p𝒪`).
-/

open Polynomial

namespace Risch.JacK.Cp

open Risch.Jac.Padic (resP resP_def resP_of_natDegree_eq_zero)

variable {p : ℕ} [hp : Fact p.Prime]

/-- The closed unit ball of `ℂ_p`, as a subring. -/
def OC (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by rw [one_mul]; exact hb)
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

/-- `𝒪`, as a type. -/
abbrev OCp (p : ℕ) [Fact p.Prime] : Type := ↥(OC p)

/-- The inclusion `𝒪 → ℂ_p`. -/
noncomputable abbrev ι : OCp p →+* ℂ_[p] := (OC p).subtype

lemma norm_ι_le_one (x : OCp p) : ‖ι x‖ ≤ 1 := x.2

lemma norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  exact_mod_cast h

lemma norm_natCast (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  have h := PadicComplex.norm_extends' p (n : ℚ_[p])
  exact_mod_cast h

/-- `x ∈ (p)^k ⇒ ‖x‖ ≤ p^{-k}`. -/
lemma norm_le_of_mem_span_pow {x : OCp p} {k : ℕ} (hx : x ∈ Ideal.span {(p : OCp p) ^ k}) :
    ‖ι x‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p, inv_pow, mul_comm]
  exact mul_le_of_le_one_right (by positivity) (norm_ι_le_one y)


/-- The ideal `(p)` of `ℤ_p`. -/
noncomputable abbrev Ip (p : ℕ) [Fact p.Prime] : Ideal (OCp p) := Ideal.span {(p : OCp p)}

/-- `W` is distinguished: monic, and `W - X^deg W` has all coefficients in `(p)`. -/
def Dist (W : (OCp p)[X]) : Prop :=
  W.Monic ∧ W - X ^ W.natDegree ∈ Ideal.map C (Ip p)

lemma Dist.monic {W : (OCp p)[X]} (h : Dist W) : W.Monic := h.1

lemma Dist.mul {W V : (OCp p)[X]} (hW : Dist W) (hV : Dist V) : Dist (W * V) := by
  refine ⟨hW.1.mul hV.1, ?_⟩
  rw [hW.1.natDegree_mul hV.1, pow_add]
  have : W * V - X ^ W.natDegree * X ^ V.natDegree =
      (W - X ^ W.natDegree) * V + X ^ W.natDegree * (V - X ^ V.natDegree) := by ring
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ hW.2) (Ideal.mul_mem_left _ _ hV.2)

lemma dist_one : Dist (1 : (OCp p)[X]) := ⟨monic_one, by simp⟩

lemma Dist.pow {W : (OCp p)[X]} (hW : Dist W) (n : ℕ) : Dist (W ^ n) := by
  induction n with
  | zero => simpa using dist_one
  | succ n ih => rw [pow_succ]; exact ih.mul hW

lemma dist_X_sub_C {a : OCp p} (ha : a ∈ Ip p) : Dist (X - C a) := by
  refine ⟨monic_X_sub_C a, ?_⟩
  rw [natDegree_X_sub_C, pow_one, sub_sub_cancel_left, ← map_neg]
  exact Ideal.mem_map_of_mem _ (neg_mem ha)

/-- Reduction by a monic polynomial keeps coefficients in an ideal. -/
lemma modByMonic_mem_map_C {R : Type*} [CommRing R] {J : Ideal R} {W f : R[X]}
    (hW : W.Monic) (hf : f ∈ Ideal.map C J) : f %ₘ W ∈ Ideal.map C J := by
  rw [Ideal.mem_map_C_iff] at hf ⊢
  have h0 : f.map (Ideal.Quotient.mk J) = 0 := by
    ext n; simp [coeff_map, Ideal.Quotient.eq_zero_iff_mem.2 (hf n)]
  have h1 : (f %ₘ W).map (Ideal.Quotient.mk J) = 0 := by
    rw [map_modByMonic _ hW, h0, zero_modByMonic]
  intro n
  have := congrArg (fun g => coeff g n) h1
  simpa [coeff_map, Ideal.Quotient.eq_zero_iff_mem] using this

lemma resP_mem_of_dvd {W : (OCp p)[X]} (hW : Dist W) (n : ℕ) {J : Ideal (OCp p)}
    (f : (OCp p)[X]) (hdvd : W ∣ X ^ n - f) (hmem : f ∈ Ideal.map C J) :
    resP W (X ^ n) ∈ J := by
  rw [resP_def, modByMonic_eq_of_dvd_sub hW.1 hdvd]
  have := modByMonic_mem_map_C (W := W) hW.1 hmem
  rw [Ideal.mem_map_C_iff] at this
  exact this _

/-- The decay: `c_n(W) = resP W (Xⁿ) ∈ (p)^⌊n / deg W⌋`. -/
lemma resP_X_pow_mem {W : (OCp p)[X]} (hW : Dist W) (n : ℕ) :
    resP W (X ^ n) ∈ Ip p ^ (n / W.natDegree) := by
  refine resP_mem_of_dvd hW n ((-(W - X ^ W.natDegree)) ^ (n / W.natDegree) *
    X ^ (n % W.natDegree)) ?_ ?_
  · have h1 : (X : (OCp p)[X]) ^ n =
        (X ^ W.natDegree) ^ (n / W.natDegree) * X ^ (n % W.natDegree) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have h3 := sub_dvd_pow_sub_pow (X ^ W.natDegree) (-(W - X ^ W.natDegree)) (n / W.natDegree)
    rw [sub_neg_eq_add, add_sub_cancel] at h3
    rw [h1, ← sub_mul]
    exact h3.mul_right _
  · rw [Ideal.map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hW.2) _)

lemma norm_resP_X_pow_le {W : (OCp p)[X]} (hW : Dist W) (n : ℕ) :
    ‖ι (resP W (X ^ n))‖ ≤ ((p : ℝ) ^ (n / W.natDegree))⁻¹ := by
  have := resP_X_pow_mem hW n
  rw [Ideal.span_singleton_pow] at this
  exact norm_le_of_mem_span_pow this

/-- `(n + 1) / p^⌊n/e⌋ ≤ e` for `e ≥ 1`. -/
lemma succ_div_pow_le (e n : ℕ) (he : 0 < e) :
    ((n : ℝ) + 1) * ((p : ℝ) ^ (n / e))⁻¹ ≤ e := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set q := n / e
  have h1 : n + 1 ≤ e * (q + 1) := Nat.lt_mul_div_succ n he
  have h2 : q + 1 ≤ p ^ q :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp2 q)
  have hpq : (0 : ℝ) < (p : ℝ) ^ q := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpq]
  have : ((n : ℝ) + 1) ≤ e * (q + 1) := by exact_mod_cast h1
  have h2' : ((q : ℝ) + 1) ≤ (p : ℝ) ^ q := by exact_mod_cast h2
  nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

/-- The uniform bound `(n + 1) ‖c_n(W)‖ ≤ deg W`. -/
lemma succ_mul_norm_resP_le {W : (OCp p)[X]} (hW : Dist W) (n : ℕ) :
    ((n : ℝ) + 1) * ‖ι (resP W (X ^ n))‖ ≤ W.natDegree := by
  rcases Nat.eq_zero_or_pos W.natDegree with h0 | he
  · rw [resP_of_natDegree_eq_zero hW.1 h0, map_zero, norm_zero, mul_zero, h0, Nat.cast_zero]
  exact (mul_le_mul_of_nonneg_left (norm_resP_X_pow_le hW n) (by positivity)).trans
    (succ_div_pow_le _ n he)

/-- Decay to 0: `(n + 1) ‖c_n(W)‖ → 0`. -/
lemma tendsto_succ_mul_norm_resP {W : (OCp p)[X]} (hW : Dist W) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ‖ι (resP W (X ^ n))‖) Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos W.natDegree with h0 | he
  · simp [resP_of_natDegree_eq_zero hW.1 h0]
  set e := W.natDegree
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  -- (q + 1) / p^q → 0
  have hq : Filter.Tendsto (fun q : ℕ => ((q : ℝ) + 1) * ((p : ℝ) ^ q)⁻¹) Filter.atTop
      (nhds 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 hp1
    have b : Filter.Tendsto (fun q : ℕ => ((p : ℝ) ^ q)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt hp1).inv_tendsto_atTop
    have := a.add b
    simp only [pow_one, add_zero] at this
    refine this.congr (fun q => ?_)
    rw [div_eq_mul_inv, add_mul, one_mul]
  have hcomp := (hq.comp (Nat.tendsto_div_const_atTop he.ne')).const_mul ((e : ℝ) + e)
  rw [mul_zero] at hcomp
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hcomp
  -- (n + 1) ‖c_n‖ ≤ (n + 1) / p^q ≤ 2 e (q + 1) / p^q
  have h1 : n + 1 ≤ e * (n / e + 1) := Nat.lt_mul_div_succ n he
  have h1' : ((n : ℝ) + 1) ≤ e * ((n / e : ℕ) + 1) := by exact_mod_cast h1
  have hb := norm_resP_X_pow_le hW n
  simp only [Function.comp]
  have hpos : (0 : ℝ) ≤ ((p : ℝ) ^ (n / e))⁻¹ := by positivity
  calc ((n : ℝ) + 1) * ‖ι (resP W (X ^ n))‖ ≤ ((n : ℝ) + 1) * ((p : ℝ) ^ (n / e))⁻¹ :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (e * ((n / e : ℕ) + 1)) * ((p : ℝ) ^ (n / e))⁻¹ := mul_le_mul_of_nonneg_right h1' hpos
    _ ≤ ((e : ℝ) + e) * ((((n / e : ℕ) : ℝ) + 1) * ((p : ℝ) ^ (n / e))⁻¹) := by
        have : (0 : ℝ) ≤ (((n / e : ℕ) : ℝ) + 1) * ((p : ℝ) ^ (n / e))⁻¹ := by positivity
        nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end Risch.JacK.Cp
