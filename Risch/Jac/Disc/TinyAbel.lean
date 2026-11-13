import Risch.Jac.Disc.Series

/-!
# Tiny Abel, part 4: the telescoping and the estimate

One residue disc carries, in the parameter `t`:
* `ω ∈ ℤ_p⟦t⟧`, a regular differential `ω(t) dt`, and `F ∈ ℚ_p⟦t⟧` with `F' = ω` (its integral,
  of logarithmic growth);
* the Weierstrass data of a function `φ₀` on the disc: `φ₀ = c · u · Z / D` with `Z`, `D`
  distinguished (the zeros and the poles of `φ₀` in the disc) and `u` a unit of `ℤ_p⟦t⟧`;
* **the specialization hypothesis** `u Z = D + p B` with `B` integral: after scaling, `φ₀ = c (1 + φ)`
  with `φ = p B / D`, so `φ₀ ≡ c mod p`. This is the output of J2's specialization lemma (it also
  forces `deg Z = deg D`: degree 0 in the disc).

`λ := res_Z (F Z') - res_D (F D')` is `∑_{zeros} F - ∑_{poles} F` (J1's power-sum lemma, not proved
here, identifies the two; here `λ` is defined by residues).

**Theorem (tiny Abel, `tiny_abel`).** For finitely many discs, if
`∑ᵢ res_{Dᵢ^j} (ωᵢ Bᵢ^j) = 0` for every `j ≥ 1` (**the residue-theorem hypothesis**: the residue
theorem for `φ^j ω`, divided by `p^j`), then `∑ᵢ λᵢ = 0`.

Proof: `dlog(1 + φ) = ∑_{k<N} (-φ)^k φ' + (-φ)^N dlog(1 + φ)`; each `F (-φ)^k φ'` term is, by
exactness, `-(1/(k+1))` times the residue of `(-φ)^(k+1) ω`, which sums to 0 over the discs; the
remainder has norm `≤ C (N + 2) deg · p^-(N+1) → 0`.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/Main.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PS" => PowerSeries ℚ_[p]
local notation "∂" => PowerSeries.derivative

/-! ### Bounded coefficients -/

/-- All coefficients have norm at most `r`. -/
def Bdd (r : ℝ) (H : PS) : Prop := ∀ n, ‖PowerSeries.coeff n H‖ ≤ r

lemma Integral.bdd {H : PS} (h : Integral H) : Bdd 1 H := h

lemma Bdd.mul {r s : ℝ} {A B : PS} (hA : Bdd r A) (hB : Bdd s B) (hr : 0 ≤ r) :
    Bdd (r * s) (A * B) := fun n => by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hr ((norm_nonneg _).trans (hB 0))) (fun ij _ => ?_)
  rw [norm_mul]; exact mul_le_mul (hA _) (hB _) (norm_nonneg _) hr

lemma Bdd.sub {r : ℝ} {A B : PS} (hA : Bdd r A) (hB : Bdd r B) : Bdd r (A - B) := fun n => by
  rw [map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA n) ?_)
  rw [norm_neg]; exact hB n

lemma Bdd.neg {r : ℝ} {A : PS} (hA : Bdd r A) : Bdd r (-A) := fun n => by
  rw [map_neg, norm_neg]; exact hA n

lemma Bdd.pow {r : ℝ} {A : PS} (hA : Bdd r A) (hr : 0 ≤ r) (N : ℕ) : Bdd (r ^ N) (A ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero]; exact integral_one
  | succ N ih => rw [pow_succ, pow_succ]; exact ih.mul hA (pow_nonneg hr N)

lemma Bdd.derivative {r : ℝ} {A : PS} (hA : Bdd r A) (hr : 0 ≤ r) : Bdd r (∂ A) := fun n => by
  rw [PowerSeries.coeff_derivative, norm_mul]
  exact (mul_le_mul (hA _) (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℚ_[p] (n + 1))
      (norm_nonneg _) hr).trans_eq (mul_one r)

lemma Bdd.smul {r : ℝ} {A : PS} (hA : Bdd r A) (c : ℚ_[p]) : Bdd (‖c‖ * r) (c • A) := fun n => by
  rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hA n) (norm_nonneg _)

/-- `‖(A H)ₙ‖ ≤ C r (n + 1)` when `‖Aₙ‖ ≤ C (n + 1)` and `‖Hₙ‖ ≤ r`. -/
lemma growth_mul_bdd {A H : PS} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hA : ∀ n, ‖PowerSeries.coeff n A‖ ≤ C * (n + 1)) (hH : Bdd r H) (n : ℕ) :
    ‖PowerSeries.coeff n (A * H)‖ ≤ C * r * (n + 1) := by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun ij hij => ?_)
  have hij : ij.1 + ij.2 = n := by simpa using hij
  have hi : (ij.1 : ℝ) ≤ n := by exact_mod_cast (show ij.1 ≤ n by omega)
  rw [norm_mul]
  calc ‖PowerSeries.coeff ij.1 A‖ * ‖PowerSeries.coeff ij.2 H‖ ≤ C * (ij.1 + 1) * r :=
        mul_le_mul (hA _) (hH _) (norm_nonneg _) (by positivity)
    _ ≤ C * r * (n + 1) := by nlinarith [mul_nonneg hC hr]

/-! ### One disc -/

/-- The data of one residue disc. -/
structure Disc (p : ℕ) [Fact p.Prime] where
  /-- the differential `ω(t) dt` -/
  ω : PowerSeries ℚ_[p]
  /-- its integral -/
  F : PowerSeries ℚ_[p]
  /-- zeros of `φ₀` in the disc -/
  Z : ℤ_[p][X]
  /-- poles of `φ₀` in the disc -/
  D : ℤ_[p][X]
  /-- the unit part -/
  u : PowerSeries ℚ_[p]
  /-- its inverse -/
  uinv : PowerSeries ℚ_[p]
  /-- `φ = p B / D` -/
  B : PowerSeries ℚ_[p]

/-- The hypotheses on one disc. -/
structure Disc.Hyp (δ : Disc p) : Prop where
  ω_int : Integral δ.ω
  F_deriv : ∂ δ.F = δ.ω
  Z_dist : Dist δ.Z
  D_dist : Dist δ.D
  u_int : Integral δ.u
  uinv_int : Integral δ.uinv
  u_mul : δ.u * δ.uinv = 1
  B_int : Integral δ.B
  /-- the specialization hypothesis: `φ₀ / c = u Z / D = 1 + p B / D` -/
  spec : δ.u * ps δ.Z = ps δ.D + (p : ℚ_[p]) • δ.B

namespace Disc

variable (δ : Disc p)

/-- `ψ = p B`, so `φ = ψ / D`. -/
noncomputable def ψ : PS := (p : ℚ_[p]) • δ.B

/-- `ε = ψ' D - ψ D'`, so `φ' = ε / D²`. -/
noncomputable def ε : PS := ∂ δ.ψ * ps δ.D - δ.ψ * ps (derivative δ.D)

/-- `λ = ∑_{zeros} F - ∑_{poles} F`, as residues. -/
noncomputable def lam : ℚ_[p] :=
  res δ.Z (δ.F * ps (derivative δ.Z)) - res δ.D (δ.F * ps (derivative δ.D))

/-- The residue of `(-φ)^j ω` over the disc. -/
noncomputable def rho (j : ℕ) : ℚ_[p] := res (δ.D ^ j) (δ.ω * (-δ.ψ) ^ j)

/-- The remainder after `N` steps: the residue of `F (-φ)^N dlog(1 + φ)`. -/
noncomputable def rem (N : ℕ) : ℚ_[p] :=
  res (δ.D ^ (N + 1) * δ.Z) (δ.F * (-δ.ψ) ^ N * δ.ε * δ.uinv)

variable {δ}

/-- `F` has logarithmic growth, since `F' = ω` is integral. -/
lemma Hyp.F_growth (h : δ.Hyp) : Growth δ.F := growth_of_derivative h.ω_int h.F_deriv

lemma Hyp.ψ_bdd (h : δ.Hyp) : Bdd (p : ℝ)⁻¹ δ.ψ := by
  have := h.B_int.bdd.smul (p : ℚ_[p])
  rwa [Padic.norm_p, mul_one] at this

lemma Hyp.ε_bdd (h : δ.Hyp) : Bdd (p : ℝ)⁻¹ δ.ε := by
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have h1 := (h.ψ_bdd.derivative h0).mul (integral_ps δ.D).bdd h0
  have h2 := h.ψ_bdd.mul (integral_ps (derivative δ.D)).bdd h0
  rw [mul_one] at h1 h2
  exact h1.sub h2

lemma Hyp.ψ_int (h : δ.Hyp) : Integral δ.ψ := fun n =>
  (h.ψ_bdd n).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))

lemma Hyp.ε_int (h : δ.Hyp) : Integral δ.ε := fun n =>
  (h.ε_bdd n).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))

/-- Step 1: `λ = res_{DZ} (F u⁻¹ ε)`. -/
lemma Hyp.lam_eq (h : δ.Hyp) : δ.lam = res (δ.D * δ.Z) (δ.F * δ.uinv * δ.ε) := by
  have hZ := h.Z_dist; have hD := h.D_dist; have hF := h.F_growth
  have g1 := hF.mul_integral (integral_ps (derivative δ.Z))
  have g2 := hF.mul_integral (integral_ps (derivative δ.D))
  rw [lam, ← res_mul_mul hZ hD g1, ← res_mul_mul hD hZ g2, mul_comm δ.Z δ.D,
    ← res_sub (hD.mul hZ) (g1.mul_integral (integral_ps _)) (g2.mul_integral (integral_ps _))]
  -- the algebraic identity
  have hs := h.spec
  have hs' := congrArg (∂) hs
  rw [Derivation.leibniz, map_add, derivative_ps, derivative_ps] at hs'
  have hU : ps (δ.D * δ.Z) = ps δ.D * ps δ.Z := map_mul psH _ _
  have key : δ.F * ps (derivative δ.Z) * ps δ.D - δ.F * ps (derivative δ.D) * ps δ.Z =
      δ.F * δ.uinv * δ.ε - (δ.F * δ.uinv * ∂ δ.u) * ps (δ.D * δ.Z) := by
    have h1 : δ.uinv * δ.u = 1 := by rw [mul_comm]; exact h.u_mul
    rw [hU, ε, ψ]
    linear_combination (δ.F * δ.uinv * ps δ.D) * hs' -
      (δ.F * δ.uinv * ps (derivative δ.D)) * hs -
      (δ.F * ps (derivative δ.Z) * ps δ.D - δ.F * ps (derivative δ.D) * ps δ.Z) * h1
  have gA := (hF.mul_integral h.uinv_int).mul_integral h.ε_int
  have gB := (hF.mul_integral h.uinv_int).mul_integral h.u_int.derivative
  rw [key, res_sub (hD.mul hZ) gA (gB.mul_integral (integral_ps _)), res_mul_self (hD.mul hZ) gB,
    sub_zero]

lemma Hyp.growth_term (h : δ.Hyp) (k : ℕ) (Q : ℤ_[p][X]) :
    Growth (δ.F * (-δ.ψ) ^ k * δ.ε * ps Q) :=
  ((h.F_growth.mul_integral (h.ψ_int.neg.pow k)).mul_integral h.ε_int).mul_integral
    (integral_ps Q)

/-- Steps 2–3, the telescoping: `λ = ∑_{k<N} res_{D^(k+2)} (F (-ψ)^k ε) + rem N`. -/
lemma Hyp.lam_eq_sum (h : δ.Hyp) (N : ℕ) :
    δ.lam = ∑ k ∈ Finset.range N, res (δ.D ^ (k + 2)) (δ.F * (-δ.ψ) ^ k * δ.ε) + δ.rem N := by
  have hZ := h.Z_dist; have hD := h.D_dist; have hF := h.F_growth
  have gA := (hF.mul_integral h.uinv_int).mul_integral h.ε_int
  rw [h.lam_eq, ← res_mul_mul (hD.mul hZ) (hD.pow N) gA,
    show δ.D * δ.Z * δ.D ^ N = δ.D ^ (N + 1) * δ.Z by ring]
  -- the geometric-sum identity
  set x := -δ.ψ
  set y := ps δ.D
  set U := ps δ.Z
  have hU : U = δ.uinv * (y - x) := by
    have h1 : δ.uinv * δ.u = 1 := by rw [mul_comm]; exact h.u_mul
    have hs := h.spec
    simp only [x, ψ]
    linear_combination (-U) * h1 + δ.uinv * hs
  have hgeom := geom_sum₂_mul x y N
  have hfac : ∑ k ∈ Finset.range N, δ.F * x ^ k * δ.ε * ps (δ.D ^ (N - 1 - k) * δ.Z) =
      δ.F * δ.ε * U * ∑ k ∈ Finset.range N, x ^ k * y ^ (N - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show ps (δ.D ^ (N - 1 - k) * δ.Z) = y ^ (N - 1 - k) * U by
      simp only [y, U, ps, map_mul, map_pow]]
    ring
  have hsum : δ.F * δ.uinv * δ.ε * ps (δ.D ^ N) =
      ∑ k ∈ Finset.range N, δ.F * x ^ k * δ.ε * ps (δ.D ^ (N - 1 - k) * δ.Z) +
        δ.F * x ^ N * δ.ε * δ.uinv := by
    rw [hfac, show ps (δ.D ^ N) = y ^ N by simp only [y, ps, map_pow]]
    linear_combination (-(δ.F * δ.ε * ∑ k ∈ Finset.range N, x ^ k * y ^ (N - 1 - k))) * hU -
      (-(δ.F * δ.ε * δ.uinv)) * hgeom
  have gS : ∀ k ∈ Finset.range N, Growth (δ.F * x ^ k * δ.ε * ps (δ.D ^ (N - 1 - k) * δ.Z)) :=
    fun k _ => h.growth_term k _
  have gR : Growth (δ.F * x ^ N * δ.ε * δ.uinv) :=
    ((hF.mul_integral (h.ψ_int.neg.pow N)).mul_integral h.ε_int).mul_integral h.uinv_int
  have hWN := (hD.pow (N + 1)).mul hZ
  rw [hsum, res_add hWN (by
      have : ∀ t : Finset ℕ, (∀ k ∈ t, Growth (δ.F * x ^ k * δ.ε * ps (δ.D ^ (N - 1 - k) * δ.Z)))
          → Growth (∑ k ∈ t, δ.F * x ^ k * δ.ε * ps (δ.D ^ (N - 1 - k) * δ.Z)) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simpa using (integral_one (p := p)).growth.sub (integral_one (p := p)).growth
        | insert b t hb ih =>
          rw [Finset.sum_insert hb]
          exact (ht b (by simp)).add (ih (fun i hi => ht i (by simp [hi])))
      exact this _ gS) gR, res_sum hWN _ _ gS]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  have hW : δ.D ^ (N + 1) * δ.Z = δ.D ^ (k + 2) * (δ.D ^ (N - 1 - k) * δ.Z) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [hW, res_mul_mul (hD.pow (k + 2)) ((hD.pow _).mul hZ)
    ((h.F_growth.mul_integral (h.ψ_int.neg.pow k)).mul_integral h.ε_int)]

/-- Step 3, one term: `(k + 1) · res_{D^(k+2)} (F (-ψ)^k ε) = res_{D^(k+1)} ((-ψ)^(k+1) ω)`,
by exactness of `d (F (-ψ)^(k+1) / D^(k+1))`. -/
lemma Hyp.term_eq (h : δ.Hyp) (k : ℕ) :
    ((k : ℚ_[p]) + 1) * res (δ.D ^ (k + 2)) (δ.F * (-δ.ψ) ^ k * δ.ε) = δ.rho (k + 1) := by
  have hD := h.D_dist
  set x := -δ.ψ
  have gG : Growth (δ.F * x ^ (k + 1)) := h.F_growth.mul_integral (h.ψ_int.neg.pow _)
  have hex := res_exact hD (k + 1) gG
  have hnum : ∂ (δ.F * x ^ (k + 1)) * ps δ.D -
      ((k + 1 : ℕ) : ℚ_[p]) • (δ.F * x ^ (k + 1) * ps (derivative δ.D)) =
      δ.ω * x ^ (k + 1) * ps δ.D - ((k : ℚ_[p]) + 1) • (δ.F * x ^ k * δ.ε) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, h.F_deriv]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, PowerSeries.smul_eq_C_mul, x,
      map_neg, ε]
    push_cast
    rw [map_add, map_one, map_natCast]
    ring
  rw [hnum, res_sub (hD.pow _) ((h.ω_int.mul (h.ψ_int.neg.pow _)).growth.mul_integral
      (integral_ps _)) (((h.F_growth.mul_integral (h.ψ_int.neg.pow k)).mul_integral
      h.ε_int).smul _), res_smul, pow_succ δ.D (k + 1),
    res_mul_mul (hD.pow _) hD (h.ω_int.mul (h.ψ_int.neg.pow _)).growth, sub_eq_zero] at hex
  rw [rho, hex, ← pow_succ]

/-- Step 4, the estimate: the remainder tends to 0. -/
lemma Hyp.tendsto_rem (h : δ.Hyp) : Filter.Tendsto δ.rem Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hF⟩ := h.F_growth
  set r : ℝ := (p : ℝ)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  set e : ℝ := δ.D.natDegree + δ.Z.natDegree
  have hbound : ∀ N, ‖δ.rem N‖ ≤ (C * r * e) * ((N + 1) * r ^ N) := by
    intro N
    have hH : Bdd (r ^ N * r * 1) ((-δ.ψ) ^ N * δ.ε * δ.uinv) :=
      ((h.ψ_bdd.neg.pow hr0 N).mul h.ε_bdd (pow_nonneg hr0 N)).mul h.uinv_int.bdd
        (by positivity)
    have hWN := (h.D_dist.pow (N + 1)).mul h.Z_dist
    have := norm_res_le hWN (by positivity) (growth_mul_bdd hC (by positivity) hF hH)
    rw [rem, show δ.F * (-δ.ψ) ^ N * δ.ε * δ.uinv = δ.F * ((-δ.ψ) ^ N * δ.ε * δ.uinv) by ring]
    refine this.trans ?_
    rw [(h.D_dist.pow _).1.natDegree_mul h.Z_dist.1, h.D_dist.1.natDegree_pow]
    push_cast
    have hD0 : (0 : ℝ) ≤ δ.D.natDegree := Nat.cast_nonneg _
    have hZ0 : (0 : ℝ) ≤ δ.Z.natDegree := Nat.cast_nonneg _
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
    have : (0 : ℝ) ≤ C * r ^ N * r := by positivity
    simp only [e]
    nlinarith [mul_nonneg this hZ0, mul_nonneg (mul_nonneg this hZ0) hN]
  have hlim : Filter.Tendsto (fun N : ℕ => (C * r * e) * ((N + 1) * r ^ N)) Filter.atTop
      (nhds 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have := (a.add b).const_mul (C * r * e)
    simp only [add_zero, mul_zero] at this
    exact this.congr (fun N => by ring)
  exact squeeze_zero_norm hbound hlim

/-- The residue of `(-φ)^j ω` is `(-p)^j` times that of `B^j ω`. -/
lemma rho_eq (δ : Disc p) (j : ℕ) :
    δ.rho j = (-(p : ℚ_[p])) ^ j * res (δ.D ^ j) (δ.ω * δ.B ^ j) := by
  rw [rho, ψ, ← neg_smul, _root_.smul_pow, mul_smul_comm, res_smul]

end Disc

/-- **The tiny Abel theorem** (residue form, any number of discs). If the residue theorem holds
for every `φ^j ω` (`j ≥ 1`), summed over the discs, then `∑ᵢ λᵢ = 0`. -/
theorem tiny_abel {ι : Type*} (s : Finset ι) (δ : ι → Disc p) (h : ∀ i ∈ s, (δ i).Hyp)
    (hres : ∀ j : ℕ, 1 ≤ j → ∑ i ∈ s, res ((δ i).D ^ j) ((δ i).ω * (δ i).B ^ j) = 0) :
    ∑ i ∈ s, (δ i).lam = 0 := by
  -- the telescoped terms cancel across the discs
  have hconst : ∀ N, ∑ i ∈ s, (δ i).lam = ∑ i ∈ s, (δ i).rem N := by
    intro N
    have hT : ∀ i ∈ s, ∀ k : ℕ, res ((δ i).D ^ (k + 2)) ((δ i).F * (-(δ i).ψ) ^ k * (δ i).ε) =
        ((k : ℚ_[p]) + 1)⁻¹ * (δ i).rho (k + 1) := by
      intro i hi k
      have hk : ((k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [← (h i hi).term_eq k, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    rw [Finset.sum_congr rfl (fun i hi => (h i hi).lam_eq_sum N), Finset.sum_add_distrib,
      add_eq_right, Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [Finset.sum_congr rfl (fun i hi => hT i hi k), ← Finset.mul_sum]
    simp only [Disc.rho_eq]
    rw [← Finset.mul_sum, hres (k + 1) (by omega), mul_zero, mul_zero]
  have ht : Filter.Tendsto (fun N => ∑ i ∈ s, (δ i).rem N) Filter.atTop (nhds 0) :=
    by simpa using tendsto_finsetSum s (fun i hi => (h i hi).tendsto_rem)
  simp only [← hconst] at ht
  exact tendsto_const_nhds_iff.mp ht

/-- One disc. -/
theorem tiny_abel_one (δ : Disc p) (h : δ.Hyp)
    (hres : ∀ j : ℕ, 1 ≤ j → res (δ.D ^ j) (δ.ω * δ.B ^ j) = 0) : δ.lam = 0 := by
  simpa using tiny_abel {()} (fun _ => δ) (by simpa using h) (by simpa using hres)

end Risch.Jac.Padic
