import Risch.JacK.O2Disc
import Risch.JacK.WDiscRes
import Risch.JacK.Cp.BaseChange
/-!
# ADR 0027 K1b: the residue terms of a conjugate pair's two discs

At a conjugate pair centre `c`, the `+` disc (branch `Y`, poles `Z′`) and the `ι` disc (branch `−Y`,
poles `Z`) both have poles; their residue terms together are `a^{-j}` times the `x`-line residue of the
partial-fraction numerator `rr` at `Gc^j` (`Gc(c + t) = Z Z′`, over `ℤ_p` in the use): the trace
identity `conj_key` (`ω₊(A₁+B₁Y)^j + ω₋(A₁−B₁Y)^j = 2HQ_j`) over the common denominator `(Z Z′)^j`
(`res_mul_mul`), then `conj_disc_res`.
-/

open Polynomial

namespace Risch.JacK.O2
open Risch.Jac.Padic (sh sh_add sh_sub sh_mul sh_C)

lemma sh_eq_aeval {R : Type*} [CommRing R] (c : R) (A : R[X]) :
    sh c A = aeval (PowerSeries.C c + PowerSeries.X) A := by
  rw [sh, ← Polynomial.eval₂_C_X_eq_coe, aeval_def, eval₂_comp]
  simp [eval₂_add, eval₂_X, eval₂_C, add_comm]

/-- **The trace identity at a conjugate pair**: the two branches' numerators over the common
denominator `(Z Z′)^j` sum to `rr(c + t)` plus a multiple of `(Z Z′)^j`. -/
lemma conj_key {R : Type*} [CommRing R] {f A₁ B₁ H rr S Wo Gc Z Z' : R[X]} {c : R}
    {Y Yinv Woinv G₁ G₁b : PowerSeries R} {j : ℕ}
    (hY : Y ^ 2 = sh c f) (hYi : Y * Yinv = 1) (hWo : sh c Wo * Woinv = 1)
    (hp : sh c A₁ + sh c B₁ * Y = (Z : PowerSeries R) * G₁)
    (hm : sh c A₁ - sh c B₁ * Y = (Z' : PowerSeries R) * G₁b)
    (hGc : Gc.comp (X + C c) = Z * Z')
    (hS : C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 - rr * Wo ^ j = Gc ^ j * S) :
    sh c H * Yinv * (((Z : PowerSeries R) * G₁) ^ j - ((Z' : PowerSeries R) * G₁b) ^ j) *
        Woinv ^ j =
      sh c rr + (((Z * Z') ^ j : R[X]) : PowerSeries R) * (sh c S * Woinv ^ j) := by
  have hy : Y ^ 2 = aeval (PowerSeries.C c + PowerSeries.X) f := by rw [hY, sh_eq_aeval]
  have hy' : (-Y) ^ 2 = aeval (PowerSeries.C c + PowerSeries.X) f := by rw [neg_sq, hy]
  have e1 := pow_branch_gen A₁ B₁ f (PowerSeries.C c + PowerSeries.X) Y hy j
  have e2 := pow_branch_gen A₁ B₁ f (PowerSeries.C c + PowerSeries.X) (-Y) hy' j
  simp only [← sh_eq_aeval c] at e1 e2
  have hpow : ∀ (P : R[X]) (n : ℕ), sh c (P ^ n) = sh c P ^ n := fun P n => by
    rw [sh, sh, pow_comp, Polynomial.coe_pow]
  have hGj : sh c (Gc ^ j) = (((Z * Z') ^ j : R[X]) : PowerSeries R) := by
    rw [sh, pow_comp, hGc]
  have hS' := congrArg (sh c) hS
  rw [sh_sub, sh_mul, sh_mul, sh_mul, sh_C, hpow, sh_mul, hGj] at hS'
  rw [show (PowerSeries.C (2 : R)) = 2 from map_ofNat _ 2] at hS'
  have hWj : sh c Wo ^ j * Woinv ^ j = 1 := by rw [← mul_pow, hWo, one_pow]
  rw [← hp, ← hm]
  have e2' : (sh c A₁ - sh c B₁ * Y) ^ j = sh c (Risch.Jac.Padic.tr A₁ B₁ f j).1 -
      sh c (Risch.Jac.Padic.tr A₁ B₁ f j).2 * Y := by
    rw [show sh c A₁ - sh c B₁ * Y = sh c A₁ + sh c B₁ * -Y by ring, e2]; ring
  rw [e1, e2']
  linear_combination (2 * sh c H * sh c (Risch.Jac.Padic.tr A₁ B₁ f j).2 * Woinv ^ j) * hYi +
    Woinv ^ j * hS' + sh c rr * hWj

section CpRes

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

open Risch.JacK.Cp (OCp ι toC res ps Dist integral_toC)

lemma Cp_res_ps {W : (OCp p)[X]} (hW : Dist W) (N : (OCp p)[X]) : res W (ps N) = ι (Risch.Jac.Padic.resP W N) := by
  have := (Cp.res_mul_ps hW (Cp.integral_one (p := p)).growth N).2
  rw [one_mul] at this
  rw [this, tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, ite_eq_right hn, zero_mul])]
  simp

lemma ps_map_κ₂ (P : Polynomial Q.R) : ps (P.map Q.κ₂) = toC (PowerSeries.map Q.κ₂ (P : PowerSeries Q.R)) := by
  ext n
  rw [Cp.coeff_ps, PowerSeries.coeff_map, PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_map]; rfl

/-- **The residue terms of the two discs of a conjugate pair**, together: `a^{-j}` times the
`x`-line residue of the partial-fraction numerator `rr` at `Gc^j` (`Gc(c + t) = Z Z′`). -/
theorem conj_disc_res {f A₁ B₁ H rr S Wo Gc Z Z' : Polynomial Q.R} {c a : Q.R}
    {Y Yinv Woinv G₁ G₁b : PowerSeries Q.R} {j : ℕ}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hZ' : Z'.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (hGcm : Gc.Monic)
    (hY : Y ^ 2 = sh c f) (hYi : Y * Yinv = 1) (hWo : sh c Wo * Woinv = 1)
    (hp : sh c A₁ + sh c B₁ * Y = (Z : PowerSeries Q.R) * G₁)
    (hm : sh c A₁ - sh c B₁ * Y = (Z' : PowerSeries Q.R) * G₁b)
    (hGc : Gc.comp (X + C c) = Z * Z')
    (hS : C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 - rr * Wo ^ j = Gc ^ j * S) :
    res ((Z'.map Q.κ₂) ^ j) (toC (PowerSeries.map Q.κ₂ (sh c H * Yinv)) *
        ((ι (Q.κ₂ a))⁻¹ • toC (PowerSeries.map Q.κ₂ (G₁ * Woinv))) ^ j) +
      res ((Z.map Q.κ₂) ^ j) (toC (PowerSeries.map Q.κ₂ (sh c H * -Yinv)) *
        ((ι (Q.κ₂ a))⁻¹ • toC (PowerSeries.map Q.κ₂ (G₁b * Woinv))) ^ j) =
      (ι (Q.κ₂ a))⁻¹ ^ j * ι (Q.κ₂ (Risch.Jac.Padic.resP (Gc ^ j) rr)) := by
  set Φ : PowerSeries Q.R →+* PowerSeries ℂ_[p] := toC.comp (PowerSeries.map Q.κ₂) with hΦ
  have hΦa : ∀ x, toC (PowerSeries.map Q.κ₂ x) = Φ x := fun _ => rfl
  simp only [hΦa]
  rw [_root_.smul_pow, mul_smul_comm, Cp.res_smul, _root_.smul_pow, mul_smul_comm, Cp.res_smul,
    ← mul_add]
  congr 1
  have hD1 : Dist ((Z'.map Q.κ₂) ^ j) := (Q.dist_map hZ').pow j
  have hD2 : Dist ((Z.map Q.κ₂) ^ j) := (Q.dist_map hZ).pow j
  have gI : ∀ x, Cp.Growth (Φ x) := fun x => (integral_toC _).growth
  have hpsZ : ∀ P : Polynomial Q.R, ps ((P.map Q.κ₂) ^ j) = Φ ((P ^ j : Polynomial Q.R) : PowerSeries Q.R) := by
    intro P; rw [← Polynomial.map_pow, ps_map_κ₂]; rfl
  rw [← map_pow Φ, ← map_mul Φ, ← map_pow Φ, ← map_mul Φ]
  rw [← Cp.res_mul_mul hD1 hD2 (gI _), ← Cp.res_mul_mul hD2 hD1 (gI _), mul_comm ((Z.map Q.κ₂) ^ j),
    ← Cp.res_add (hD1.mul hD2) ((gI _).mul_integral (Cp.integral_ps _))
      ((gI _).mul_integral (Cp.integral_ps _)), hpsZ, hpsZ, ← map_mul, ← map_mul, ← map_add]
  have key := conj_key (j := j) hY hYi hWo hp hm hGc hS
  have hsum : sh c H * Yinv * (G₁ * Woinv) ^ j * ((Z ^ j : Polynomial Q.R) : PowerSeries Q.R) +
      sh c H * -Yinv * (G₁b * Woinv) ^ j * ((Z' ^ j : Polynomial Q.R) : PowerSeries Q.R) =
      sh c H * Yinv * (((Z : PowerSeries Q.R) * G₁) ^ j - ((Z' : PowerSeries Q.R) * G₁b) ^ j) *
        Woinv ^ j := by
    simp only [Polynomial.coe_pow]; ring
  have hpsΦ : ∀ P : Polynomial Q.R, Φ (P : PowerSeries Q.R) = ps (P.map Q.κ₂) :=
    fun P => (ps_map_κ₂ P).symm
  have hDeq : (Z'.map Q.κ₂) ^ j * (Z.map Q.κ₂) ^ j = ((Z * Z') ^ j).map Q.κ₂ := by
    rw [Polynomial.map_pow, Polynomial.map_mul, mul_pow, mul_comm]
  have hD : Dist (((Z * Z') ^ j).map Q.κ₂) := hDeq ▸ hD1.mul hD2
  rw [hsum, key, map_add, map_mul, show sh c rr = ((rr.comp (X + C c) : Polynomial Q.R) :
    PowerSeries Q.R) from rfl, hpsΦ, hpsΦ, hDeq, mul_comm (ps _),
    Cp.res_add hD (Cp.integral_ps _).growth ((gI _).mul_integral (Cp.integral_ps _)),
    Cp.res_mul_self hD (gI _), add_zero, Cp_res_ps hD,
    Cp.resP_map Q.κ₂ ((hZ.monic.mul hZ'.monic).pow j), ← hGc, ← pow_comp,
    Risch.Jac.Padic.resP_comp_X_add_C (hGcm.pow j)]

end CpRes

end Risch.JacK.O2
