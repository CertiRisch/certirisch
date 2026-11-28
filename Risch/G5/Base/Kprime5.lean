import Risch.G5.Base.S0Small
import Risch.G5.RouteBDefs

/-! Moved verbatim from `Risch.G5.Kprime5` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly IsDedekindDomain Polynomial

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- An integral series with unit constant term has an integral inverse. -/
lemma intPS_inv_of_unit {p : ℕ} [Fact p.Prime] (Y₀ Yinv : PowerSeries ℚ_[p]) (hY₀int : IntPS Y₀)
    (hY₀1 : ‖PowerSeries.constantCoeff Y₀‖ = 1) (hYi : Y₀ * Yinv = 1) : IntPS Yinv := by
  have hUu : IsUnit (liftZ Y₀ hY₀int) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      liftZ, PowerSeries.coeff_mk, PadicInt.isUnit_iff]
    change ‖((toZp _ _ : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [coe_toZp, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hY₀1
  set mU : PowerSeries ℚ_[p] := PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (↑hUu.unit⁻¹) with hmU
  have h1 : Y₀ * mU = 1 := by
    have := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) (IsUnit.mul_val_inv hUu)
    rwa [map_mul, map_liftZ, map_one] at this
  have : Yinv = mU := by
    calc Yinv = Yinv * (Y₀ * mU) := by rw [h1, mul_one]
      _ = (Y₀ * Yinv) * mU := by ring
      _ = mU := by rw [hYi, one_mul]
  rw [this, hmU]; exact intPS_map _

/-- A tiny-Abel residue of `disc5` from the coefficient of `ω·(S − t^K)^k`
(`S − t^K = p·G₁`, `res_X_pow`). -/
lemma res5 {p : ℕ} [Fact p.Prime] (ω : PowerSeries ℚ_[p]) (W : ℤ_[p][X]) (N K : ℕ)
    (hKW : N * W.natDegree = K) (hKpos : 1 ≤ K) (hU hUinv G₁ : PowerSeries ℤ_[p])
    (S : PowerSeries ℚ_[p]) (hSint : IntPS S)
    (hG₁ : liftZ S hSint - PowerSeries.X ^ (N * W.natDegree) = PowerSeries.C (p : ℤ_[p]) * G₁)
    (k : ℕ) (hk : 1 ≤ k) (hstep : PowerSeries.coeff (k * K - 1) (ω * (S - PowerSeries.X ^ K) ^ k) = 0) :
    Risch.Jac.Padic.res ((disc5 ω W N hU hUinv G₁).D ^ k)
      ((disc5 ω W N hU hUinv G₁).ω * (disc5 ω W N hU hUinv G₁).B ^ k) = 0 := by
  have hD : (disc5 ω W N hU hUinv G₁).D ^ k = (X : ℤ_[p][X]) ^ (k * K) := by
    show ((X ^ W.natDegree) ^ N) ^ k = _
    rw [← pow_mul, ← pow_mul, ← hKW]; ring_nf
  rw [hD, Risch.JacK.res_X_pow _ (Nat.mul_le_mul hk hKpos)]
  -- `p^k B^k = (S − t^K)^k`
  have hpB : PowerSeries.C ((p : ℚ_[p]) ^ k) * (disc5 ω W N hU hUinv G₁).B ^ k =
      (S - PowerSeries.X ^ K) ^ k := by
    have := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) hG₁
    rw [map_sub, map_liftZ, map_pow, PowerSeries.map_X, map_mul, PowerSeries.map_C, hKW] at this
    show _ * PowerSeries.map _ G₁ ^ k = _
    rw [this, mul_pow, ← map_pow]
    simp
  have hp0 : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have : PowerSeries.coeff (k * K - 1) ((disc5 ω W N hU hUinv G₁).ω * (disc5 ω W N hU hUinv G₁).B ^ k) =
      ((p : ℚ_[p]) ^ k)⁻¹ * PowerSeries.coeff (k * K - 1) ((disc5 ω W N hU hUinv G₁).ω *
        (PowerSeries.C ((p : ℚ_[p]) ^ k) * (disc5 ω W N hU hUinv G₁).B ^ k)) := by
    rw [mul_left_comm (disc5 ω W N hU hUinv G₁).ω, PowerSeries.coeff_C_mul, inv_mul_cancel_left₀ hp0]
  rw [this, hpB]
  show _ * PowerSeries.coeff (k * K - 1) (ω * _) = 0
  rw [hstep, mul_zero]

end Risch.G5
