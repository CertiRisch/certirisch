import Risch.GCInt.Witnessed

/-!
# ADR 0032 stage GI2: no finite residues (Decisions 5), the Laurent-series part

Orders in `Ck((t))`, generic:
* `NN f` (`f = 0 ∨ 0 ≤ ord f`) is closed under `+`, `·`, `ℚ`, so `p(s)` is `NN` for `NN s`;
* an element integral over `Ck⟦t⟧` is `NN` (`Ck⟦t⟧` is integrally closed);
* `ord(ld f) = ord f − 1` when `ord f ≠ 0`;
* **the squarefree bound:** with a Bézout pair `u·D + v·D′ = 1` and `NN s`, `ord D(s) ≤ ord(ld s) + 1`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

variable {Ck : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- No pole: `f = 0` or `ord f ≥ 0`. -/
def NN (f : LaurentSeries Ck) : Prop := f = 0 ∨ 0 ≤ f.order

lemma NN_add {f g : LaurentSeries Ck} (hf : NN f) (hg : NN g) : NN (f + g) := by
  by_cases h : f + g = 0
  · exact Or.inl h
  rcases hf with rfl | hf
  · rwa [zero_add]
  rcases hg with rfl | hg
  · rw [add_zero]; exact Or.inr hf
  exact Or.inr (le_trans (le_min hf hg) (HahnSeries.min_order_le_order_add h))

lemma NN_mul {f g : LaurentSeries Ck} (hf : NN f) (hg : NN g) : NN (f * g) := by
  rcases hf with rfl | hf
  · rw [zero_mul]; exact Or.inl rfl
  rcases hg with rfl | hg
  · rw [mul_zero]; exact Or.inl rfl
  by_cases h0 : f = 0
  · rw [h0, zero_mul]; exact Or.inl rfl
  by_cases h1 : g = 0
  · rw [h1, mul_zero]; exact Or.inl rfl
  exact Or.inr (by rw [HahnSeries.order_mul h0 h1]; omega)

lemma NN_algebraMap (c : Ck) : NN (algebraMap Ck (LaurentSeries Ck) c) := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact Or.inl rfl
  · right
    rw [← C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.order_single hc]

lemma NN_rat (q : ℚ) : NN (algebraMap ℚ (LaurentSeries Ck) q) := by
  rw [eq_ratCast, ← map_ratCast (algebraMap Ck (LaurentSeries Ck)) q]; exact NN_algebraMap _

lemma NN_pow {s : LaurentSeries Ck} (hs : NN s) (k : ℕ) : NN (s ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← map_one (algebraMap Ck (LaurentSeries Ck))]; exact NN_algebraMap 1
  | succ k ih => rw [pow_succ]; exact NN_mul ih hs

lemma NN_aeval {s : LaurentSeries Ck} (hs : NN s) (p : ℚ[X]) : NN (aeval s p) := by
  induction p using Polynomial.induction_on with
  | C q => rw [aeval_C]; exact NN_rat q
  | add p q hp hq => rw [map_add]; exact NN_add hp hq
  | monomial k q _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact NN_mul (NN_rat q) (NN_pow hs _)

lemma exists_coe_of_order_nonneg {f : LaurentSeries Ck} (h : 0 ≤ f.order) :
    ∃ F : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck F = f := by
  refine ⟨PowerSeries.X ^ f.order.toNat * f.powerSeriesPart, ?_⟩
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, Int.toNat_of_nonneg h]
  exact LaurentSeries.single_order_mul_powerSeriesPart f

lemma NN_coe (F : PowerSeries Ck) : NN (HahnSeries.ofPowerSeries ℤ Ck F) :=
  Or.inr (order_ofPowerSeries_nonneg F)

/-- An element integral over `Ck⟦t⟧` has no pole. -/
lemma NN_of_isIntegral {z : LaurentSeries Ck} (hz : IsIntegral (PowerSeries Ck) z) : NN z := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  rw [LaurentSeries.coe_algebraMap]; exact NN_coe y

lemma res_eq_zero_of_NN {f : LaurentSeries Ck} (h : NN f) : res f = 0 := by
  rcases h with rfl | h
  · rfl
  · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- `ord (ld f) = ord f − 1` when `ord f ≠ 0`. -/
lemma order_ld {f : LaurentSeries Ck} (hf : f ≠ 0) (h0 : f.order ≠ 0) :
    ld f ≠ 0 ∧ (ld f).order = f.order - 1 := by
  have hc : (ld f).coeff (f.order - 1) ≠ 0 := by
    rw [ld, Laurent.coeff_derivative, sub_add_cancel]
    exact mul_ne_zero (by exact_mod_cast h0) (HahnSeries.coeff_order_eq_zero.not.mpr hf)
  have hne : ld f ≠ 0 := fun h => hc (by rw [h]; rfl)
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  by_contra hlt
  push Not at hlt
  change (LaurentSeries.derivative Ck f).order < _ at hlt
  have h1 := HahnSeries.coeff_order_eq_zero.not.mpr hne
  rw [ld, Laurent.coeff_derivative, HahnSeries.coeff_eq_zero_of_lt_order (by omega), mul_zero] at h1
  exact h1 rfl

lemma ld_aeval (p : ℚ[X]) (s : LaurentSeries Ck) : ld (aeval s p) = aeval s (derivative p) * ld s := by
  rw [aeval_def, aeval_def]
  exact D_eval₂ (ld (C := Ck)) ld_add (fun a b => ld_mul a b) ld_algebraMap_rat p s

lemma order_ld_nonneg {s : LaurentSeries Ck} (hs : NN s) (hls : ld s ≠ 0) : 0 ≤ (ld s).order := by
  rcases hs with rfl | hs
  · exact absurd (by rw [ld]; exact map_zero _) hls
  obtain ⟨S, rfl⟩ := exists_coe_of_order_nonneg hs
  rcases NN_coe (PowerSeries.derivative (R := Ck) S) with h | h
  · exact absurd (by rw [ld, derivative_coe]; exact h) hls
  · rwa [ld, derivative_coe]

/-- **The squarefree bound.** With `u·D + v·D′ = 1` and `s` without a pole, `ord D(s) ≤ ord(ld s) + 1`. -/
lemma order_aeval_le {D u v : ℚ[X]} (hb : u * D + v * derivative D = 1) {s : LaurentSeries Ck}
    (hs : NN s) (hD : aeval s D ≠ 0) (hls : ld s ≠ 0) : (aeval s D).order ≤ (ld s).order + 1 := by
  have hlsn := order_ld_nonneg hs hls
  by_contra hlt
  push Not at hlt
  have hd0 : (aeval s D).order ≠ 0 := by omega
  obtain ⟨hl0, hlo⟩ := order_ld hD hd0
  rw [ld_aeval] at hl0 hlo
  have hD' : aeval s (derivative D) ≠ 0 := left_ne_zero_of_mul hl0
  rw [HahnSeries.order_mul hD' hls] at hlo
  -- Bézout at `s`
  have e := congrArg (aeval s) hb
  rw [map_add, map_mul, map_mul, map_one] at e
  have hu := NN_aeval hs u
  have hv := NN_aeval hs v
  have h1 : NN (aeval s u * aeval s D) ∧ (aeval s u * aeval s D = 0 ∨ 1 ≤ (aeval s u * aeval s D).order) := by
    refine ⟨NN_mul hu (Or.inr (by omega)), ?_⟩
    rcases hu with h | h
    · left; rw [h, zero_mul]
    · by_cases hu0 : aeval s u = 0
      · left; rw [hu0, zero_mul]
      · right; rw [HahnSeries.order_mul hu0 hD]; omega
  have h2 : aeval s v * aeval s (derivative D) = 0 ∨ 1 ≤ (aeval s v * aeval s (derivative D)).order := by
    rcases hv with h | h
    · left; rw [h, zero_mul]
    · by_cases hv0 : aeval s v = 0
      · left; rw [hv0, zero_mul]
      · right; rw [HahnSeries.order_mul hv0 hD']; omega
  have h3 : (1 : LaurentSeries Ck).order = 0 := HahnSeries.order_one
  rcases h1.2 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2, add_zero] at e; exact zero_ne_one e
  · rw [h1, zero_add] at e; rw [e] at h2; omega
  · rw [h2, add_zero] at e; rw [e] at h1; omega
  · have := HahnSeries.min_order_le_order_add (x := aeval s u * aeval s D)
      (y := aeval s v * aeval s (derivative D)) (by rw [e]; exact one_ne_zero)
    rw [e] at this; omega

/-! ## The per-place statement (Decisions 5) -/

section Place

open scoped Differential

variable {inp : GInput} {L : Type u} [Field L] [Differential L] [Algebra Ck L] [CharZero L]
  (R : GReal inp Ck L)

/-- At any place, with the derivation as a value: `ld (φ x) = φ(x′)·w` (§4.3 item 1). -/
lemma DPlace.ld_x (p : DPlace Ck L) : ld (p.φ R.x) = p.φ (R.x′) * p.w := p.deriv R.x

/-- **Where `x′ = 1` is used** (§4.3 item 6): at any place, `w = ld (φ x)`. -/
lemma DPlace.w_eq (p : DPlace Ck L) : p.w = ld (p.φ R.x) := by
  rw [DPlace.ld_x, R.x_deriv, map_one, one_mul]

lemma DPlace.φ_aeval_x (p : DPlace Ck L) (D : ℚ[X]) : p.φ (aeval R.x D) = aeval (p.φ R.x) D :=
  map_aeval_rat p.φ R.x D

/-- **`r dx` has no pole (Decisions 5), at one place.** At a place where `x` has no pole, if
`Gᵏ = D(x)·Q` with `φ(G)`, `φ(Q)` pole-free and `D` squarefree (a Bézout pair), then
`φ(G/D(x))·w` has no pole. -/
theorem DPlace.NN_nil (p : DPlace Ck L) {G Q : L} {D u v : ℚ[X]} {k : ℕ}
    (hb : u * D + v * derivative D = 1) (hGQ : G ^ k = aeval R.x D * Q) (hG : NN (p.φ G))
    (hQ : NN (p.φ Q)) (hx : NN (p.φ R.x)) (hD : aeval R.x D ≠ 0) :
    NN (p.φ (G / aeval R.x D) * p.w) := by
  set s := p.φ R.x
  have hls : ld s ≠ 0 := by rw [← DPlace.w_eq R p]; exact p.w_ne
  have hDs : aeval s D ≠ 0 := by
    rw [← DPlace.φ_aeval_x R p]; exact (map_ne_zero p.φ).2 hD
  rw [map_div₀, DPlace.φ_aeval_x R p, DPlace.w_eq R p]
  rcases hG with hG0 | hG
  · rw [hG0, zero_div, zero_mul]; exact Or.inl rfl
  by_cases hG0 : p.φ G = 0
  · rw [hG0, zero_div, zero_mul]; exact Or.inl rfl
  right
  have hlsn := order_ld_nonneg hx hls
  rw [HahnSeries.order_mul (div_ne_zero hG0 hDs) hls, order_div hG0 hDs]
  have hDn : 0 ≤ (aeval s D).order := (NN_aeval hx D).resolve_left hDs
  by_cases hd : (aeval s D).order = 0
  · omega
  -- `ord D(s) ≥ 1`: then `k ≥ 1` and `ord φ(G) ≥ 1`
  have hk := congrArg p.φ hGQ
  rw [map_pow, map_mul, DPlace.φ_aeval_x R p] at hk
  have hpow : p.φ G ^ k ≠ 0 := pow_ne_zero _ hG0
  have hQ0 : p.φ Q ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact hpow hk
  have hQn : 0 ≤ (p.φ Q).order := hQ.resolve_left hQ0
  have ho := congrArg HahnSeries.order hk
  rw [order_pow' hG0, HahnSeries.order_mul hDs hQ0] at ho
  have hb' := order_aeval_le hb hx hDs hls
  rcases k with _ | k
  · simp at ho; omega
  · have : 1 ≤ (p.φ G).order := by
      by_contra hlt
      push Not at hlt
      have : (p.φ G).order = 0 := by omega
      rw [this, mul_zero] at ho; omega
    omega

/-- **No finite residue by nilpotency (Decisions 5), at one place.** At a place where `x` has no
pole, if `Gᵏ = D(x)·Q` with `φ(G)`, `φ(Q)` pole-free and `D` squarefree (a Bézout pair), then
`res_p(G/D(x) dx) = 0`. -/
theorem DPlace.res_nil (p : DPlace Ck L) {G Q : L} {D u v : ℚ[X]} {k : ℕ}
    (hb : u * D + v * derivative D = 1) (hGQ : G ^ k = aeval R.x D * Q) (hG : NN (p.φ G))
    (hQ : NN (p.φ Q)) (hx : NN (p.φ R.x)) (hD : aeval R.x D ≠ 0) :
    p.res (G / aeval R.x D) = 0 :=
  res_eq_zero_of_NN (DPlace.NN_nil R p hb hGQ hG hQ hx hD)

end Place

end Risch.GCInt
