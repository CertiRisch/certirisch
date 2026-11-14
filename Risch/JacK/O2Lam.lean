import Risch.JacK.O2Ell
import Risch.JacK.Cp.BaseChange
import Risch.JacK.Cp.DiscOf

/-!
# ADR 0027 K5 (Step 5 at conjugate pairs): `λ` of a conjugate pair, in `ℚ_p`

`lam_conj_pair`: the `+` disc (zeros `W^N`, `ω = s⁻¹ω₀`) and the `ι` disc (zeros `σW^N`, `−ω`), both with
poles `t^e`, of a conjugate pair have `λ₊ + λ_ι = N·Σₙ cₙ(ω₀) L₀ₙ` (`L₀ = ell0 W`), the form T6's `hΛ` takes with
`ℓ = L₀`, `Δ = 2B` (`conj_ell_congr`).
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

open Risch.JacK.Cp (OCp ι jq)

/-- `ℤ_p → 𝒪₂`. -/
noncomputable def QP2.e₂ (Q : QP2 p) : ℤ_[p] →+* Q.R :=
  (algebraMap ℤ_[p] 𝕂).codRestrict Q.R fun z => ⟨z, 0, by simp⟩

lemma ι_κ₂_e₂ (z : ℤ_[p]) : ι (Q.κ₂ (Q.e₂ z)) = jq (z : ℚ_[p]) := by
  rw [Q.ι_κ₂]
  change algebraMap 𝕂 ℂ_[p] (ψ z) = _
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂, ← IsScalarTower.algebraMap_apply]; rfl

/-- `ι κ₂ (x − σ x) = 2 jz(v) ŝ`. -/
lemma ι_κ₂_sub_sig (x : Q.R) :
    ι (Q.κ₂ x) - ι (Q.κ₂ (Q.sig x)) =
      2 * jq (Q.cv x : ℚ_[p]) * algebraMap 𝕂 ℂ_[p] Q.s := by
  rw [Q.ι_κ₂, Q.ι_κ₂, ← map_sub, sub_sig_coe, map_mul, map_mul, map_ofNat,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂, ← IsScalarTower.algebraMap_apply ℚ_[p] 𝕂 ℂ_[p]]
  rfl

lemma Cp_integ_neg (ω : PowerSeries ℂ_[p]) : Cp.integ (-ω) = -Cp.integ ω := by
  ext n; simp only [Cp.integ, PowerSeries.coeff_mk, map_neg]; split_ifs <;> simp [neg_div]

/-- A series over `ℚ_p` whose image in `ℂ_p` is summable is summable (`jq` is isometric). -/
lemma summable_of_jq {g : ℕ → ℚ_[p]} (h : Summable fun n => jq (g n)) : Summable g := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have ht := h.tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  simpa only [Cp.norm_jq] using ht

/-- **`λ` of a conjugate pair** (its `+` and `ι` discs together, poles `t^e` in both), in `ℚ_p`:
`λ₊ + λ_ι = N·Σₙ cₙ(ω₀) L₀ₙ` (`ω = s⁻¹ ω₀` on the `+` branch, `−ω` on the `ι` branch). -/
theorem lam_conj_pair {δp δi : Cp.Disc p} (hp' : δp.Hyp) (hi : δi.Hyp) {W : Polynomial Q.R}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {N : ℕ} {ω₀ : PowerSeries ℤ_[p]}
    {sinv : Q.R} (hsinv : (sinv : 𝕂) * Q.s = 1)
    (hFp : δp.F = Cp.integ (Cp.toC (PowerSeries.map Q.κ₂
      (PowerSeries.C sinv * PowerSeries.map Q.e₂ ω₀))))
    (hFi : δi.F = Cp.integ (Cp.toC (PowerSeries.map Q.κ₂
      (-(PowerSeries.C sinv * PowerSeries.map Q.e₂ ω₀)))))
    {e : ℕ} (hZp : δp.Z = (W.map Q.κ₂) ^ N) (hDp : δp.D = X ^ e)
    (hZi : δi.Z = ((W.map Q.sig).map Q.κ₂) ^ N) (hDi : δi.D = X ^ e) :
    Summable (fun n => cω (Risch.Jac.Padic.toQ ω₀) n * PowerSeries.coeff n (ell0 W)) ∧
    δp.lam + δi.lam = N * jq (∑' n, cω (Risch.Jac.Padic.toQ ω₀) n * PowerSeries.coeff n (ell0 W)) := by
  have hF0 : ∀ ω : PowerSeries ℂ_[p], PowerSeries.constantCoeff (Cp.integ ω) = 0 := fun ω => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Cp.integ, PowerSeries.coeff_mk, if_pos rfl]
  set Fp := δp.F
  have hFi' : δi.F = -Fp := by rw [hFi, map_neg, map_neg, Cp_integ_neg, ← hFp]
  obtain ⟨s2', l1⟩ := lam_conj hp' (by show PowerSeries.constantCoeff Fp = 0; rw [hFp]; exact hF0 _) hW hZp hDp
  obtain ⟨s1, l2⟩ := lam_conj hi (by rw [hFi]; exact hF0 _) (Q.isDistinguishedAt_map_sig hW) hZi hDi
  rw [hFi'] at s1 l2
  simp only [map_neg, neg_mul] at s1 l2
  have s1' := s1.neg
  simp only [neg_neg] at s1'
  have hterm : ∀ n, Fp.coeff n * ι (Q.κ₂ (psR W n)) - Fp.coeff n * ι (Q.κ₂ (psR (W.map Q.sig) n)) =
      jq (cω (Risch.Jac.Padic.toQ ω₀) n * PowerSeries.coeff n (ell0 W)) := by
    intro n
    rw [← mul_sub, ← psR_map Q.sig hW.monic, ι_κ₂_sub_sig, hFp]
    rcases n with _ | n
    · simp [Cp.integ, cω]
    · rw [Cp.integ, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel,
        PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
        map_mul, map_mul, ι_κ₂_e₂, cω, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, ell0,
        PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n), PowerSeries.coeff_map]
      have hs1 : ι (Q.κ₂ sinv) * algebraMap 𝕂 ℂ_[p] Q.s = 1 := by
        rw [Q.ι_κ₂, ← map_mul, hsinv, map_one]
      have hn : ((n : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hc : ∀ z : ℤ_[p], PadicInt.Coe.ringHom z = (z : ℚ_[p]) := fun _ => rfl
      simp only [map_mul, map_div₀, map_ofNat, map_natCast, hc]
      push_cast
      field_simp
      linear_combination (jq ((PowerSeries.coeff n ω₀ : ℤ_[p]) : ℚ_[p]) *
        jq ((Q.cv (psR W (n + 1)) : ℤ_[p]) : ℚ_[p])) * hs1
  have hsum : Summable (fun n => cω (Risch.Jac.Padic.toQ ω₀) n * PowerSeries.coeff n (ell0 W)) :=
    summable_of_jq ((s2'.sub s1').congr hterm)
  refine ⟨hsum, ?_⟩
  rw [l1, l2, tsum_neg, Summable.map_tsum hsum jq Cp.continuous_jq, ← tsum_congr hterm,
    Summable.tsum_sub s2' s1']
  ring

end Risch.JacK.O2
