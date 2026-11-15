import Risch.JacK.KcheckComplete
import Risch.JacK.F8Core
import Risch.JacK.RunK
import Risch.Jac.RatCantor

/-!
# ADR 0027 K6: completeness (T19–T21)

* T19 `stepK_complete`: at an eligible prime, the step finds a certificate once `maxK` is large;
* T20 `exists_eligible`: eligible primes exist;
* T21 `rischK_total`: for large bounds the run never answers `noPrime`.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

section Hensel

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma norm_le_of_pow_dvd {x : ℤ_[p]} {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ x) :
    ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow]; exact Ideal.mem_span_singleton.2 h

/-- **`henselSqrt` passes `pembOK`.** -/
lemma pembOK_hensel (hp2 : p ≠ 2) {d : ℚ} (hdi : pInt p d = true) (hd0 : modP p d ≠ 0) {s : ℕ}
    {ρ : ℤ_[p]} (hρ : (ρ : ℚ_[p]) ^ 2 = d) (hρs : red ρ = s) {k : ℕ} (hk : 1 ≤ k) :
    pembOK d false ⟨p, s, k, henselSqrt p d s k⟩ = true := by
  have hdv := henselSqrt_spec hp2 hdi hd0 hρ hρs hk
  set sk := henselSqrt p d s k
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hres : ((sk : ℤ) : ZMod p) = (s : ZMod p) := by
    have h1 : (p : ℤ_[p]) ∣ (sk : ℤ_[p]) - ρ := (dvd_pow_self _ (by omega)).trans hdv
    have h2 : red ((sk : ℤ_[p]) - ρ) = 0 := by
      obtain ⟨c, hc⟩ := h1; rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_sub, sub_eq_zero, map_intCast, hρs] at h2
    exact h2
  have hv : ((sk : ℚ) ^ 2 - d) = 0 ∨ (k : ℤ) ≤ vq p ((sk : ℚ) ^ 2 - d) := by
    by_cases hq : (sk : ℚ) ^ 2 - d = 0
    · exact Or.inl hq
    right
    have hdv2 : (p : ℤ_[p]) ^ k ∣ (sk : ℤ_[p]) ^ 2 - ρ ^ 2 := by
      rw [sq_sub_sq]; exact dvd_mul_of_dvd_right hdv _
    have hn := norm_le_of_pow_dvd hdv2
    have hcast : (((sk : ℤ_[p]) ^ 2 - ρ ^ 2 : ℤ_[p]) : ℚ_[p]) = (((sk : ℚ) ^ 2 - d : ℚ) : ℚ_[p]) := by
      push_cast; rw [hρ]
    rw [PadicInt.norm_def, hcast, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq] at hn
    push_cast at hn
    rw [vq_eq]
    have := (zpow_le_zpow_iff_right₀ hp1).1 hn
    omega
  simp only [pembOK, Bool.and_eq_true, decide_eq_true_eq, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq]
  exact ⟨⟨⟨hp.out, hp2⟩, hk⟩, ⟨⟨hdi, hd0⟩, hres⟩, hv⟩

end Hensel

section Step

/-- **What makes the step succeed**: for some `s` the reduction and `ordMod` succeed, and either the
multiple is `0` or some precision `k < maxK` gives a passing certificate. -/
lemma stepK_isSome_of {bK : KBounds} {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)]
    {p : ℕ} [hp : Fact (Nat.Prime p)] {s : ℕ} (hs : s ∈ sqrtsFor p inp res) {Dbar : MP (ZMod p)}
    (hD : redMP p s (resDiv inp.P res) = some Dbar) {m : ℕ}
    (hm : ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuelK p (genus inp.P)) = some m)
    (hk : (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m).u.natDegree = 0 ∨
      ∃ k < bK.maxK, checkK inp ⟨res, ⟨p, s, k + 1, henselSqrt p res.d s (k + 1)⟩, m,
        @kprod inp.P res.d _ ⟨p, s, k + 1, henselSqrt p res.d s (k + 1)⟩ hp
          (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m)⟩ = true) :
    (stepK bK inp res p).isSome := by
  unfold stepK
  rw [List.findSome?_isSome_iff]
  refine ⟨s, hs, ?_⟩
  simp only [hD, hm]
  split_ifs with h0
  · rfl
  · obtain ⟨k, hk, hc⟩ := hk.resolve_left h0
    rw [List.findSome?_isSome_iff]
    refine ⟨k, List.mem_range.2 hk, ?_⟩
    rw [if_pos hc]; rfl

/-- **What makes `checkK` pass.** -/
lemma checkK_of {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)]
    (hres : checkRes inp res = true) {e : PEmb} (hpe : Nat.Prime e.p) {m : ℕ} {w : KWit}
    (hpemb : pembOK res.d (ratRes inp res) e = true) (hm : 1 ≤ m)
    (hk : @kcheck inp.P res.d _ e ⟨hpe⟩
      (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m) w = true) :
    checkK inp ⟨res, e, m, w⟩ = true := by
  have hd := not_sq_num_den (Fact.out : ¬ IsSquare res.d)
  simp only [checkK, hres, Bool.true_and, hd, not_false_eq_true, ↓reduceDIte, checkKPrime, hpe,
    hpemb, Bool.and_eq_true, decide_eq_true_eq, hm, true_and]
  exact hk

end Step

end Risch.JacK
