import Risch.JacK.DiscSpec
import Risch.JacK.Cp.Assembly

/-!
# ADR 0027 K5 (T8): the per-disc contributions to the assembled tiny Abel

Each disc kind's datum (mapped to `ℂ_p`) with `Disc.Hyp`, and its residue terms in the form
`tiny_abel_assembled` takes: `(jq a)^{-j}·jz(resP(G^j, rr))` for every partial-fraction numerator `rr`
(`pair_contrib`, `wdisc_contrib`), `−(jq a)^{-j}·jz(resP(Den^j, N_j))` at `∞` (`inf_contrib`, the
Weierstrass disc `z = 0` of the reflected model). Conjugate pairs: `O2.conj_contrib`.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic (Dist sh toQ Dx)
open Risch.JacK.Cp (jq jz)

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The rational pair's contribution** to `tiny_abel_assembled`: its disc (over `ℂ_p`) and its
residue terms, `(jq a)^{-j}·resP(G^j, rr)` for every partial-fraction numerator `rr`. -/
theorem pair_contrib {f A B A₁ B₁ Den Wo W V H : ℤ_[p][X]} {c a : ℤ_[p]} (N : ℕ)
    {Y Yinv h hinv h' Wi : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hYi : Y * Yinv = 1)
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hV : V.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (ha : IsUnit a)
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hDen : Den = Dx c (V ^ N) * Wo) (hWi : sh c Wo * Wi = 1) (hh : h * hinv = 1)
    (hG : sh c A + sh c B * Y = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h)
    (hGm : sh c A - sh c B * Y = ((V ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h') :
    (Cp.Disc.ofZp (discOf (sh c H * Yinv) (W ^ N) (V ^ N) a h hinv (sh c Wo) Wi
      (sh c A₁ + sh c B₁ * Y))).Hyp ∧
    ∀ j : ℕ, ∀ rr : ℤ_[p][X], Dx c (V ^ N) ^ j ∣ C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 - rr * Wo ^ j →
      Cp.res ((Cp.Disc.ofZp (discOf (sh c H * Yinv) (W ^ N) (V ^ N) a h hinv (sh c Wo) Wi
        (sh c A₁ + sh c B₁ * Y))).D ^ j)
        ((Cp.Disc.ofZp (discOf (sh c H * Yinv) (W ^ N) (V ^ N) a h hinv (sh c Wo) Wi
          (sh c A₁ + sh c B₁ * Y))).ω *
          (Cp.Disc.ofZp (discOf (sh c H * Yinv) (W ^ N) (V ^ N) a h hinv (sh c Wo) Wi
            (sh c A₁ + sh c B₁ * Y))).B ^ j) =
      (jq (a : ℚ_[p]))⁻¹ ^ j * jz (Risch.Jac.Padic.resP (Dx c (V ^ N) ^ j) rr) := by
  have hhyp := pair_disc_hyp (H := H) (Yinv := Yinv) N (dist_of_isDistinguishedAt hW) (dist_of_isDistinguishedAt hV)
    ha hA hB hDen hWi hh hG
  refine ⟨Cp.Disc.ofZp_hyp hhyp, fun j rr ⟨S, hS⟩ => ?_⟩
  have := pair_disc_res (H := H) (rr := rr) (S := S) N hV hY hYi hA hB hDen hWi hGm j hS
  refine (Cp.Disc.ofZp_res hhyp j).trans ((congrArg jq this).trans ?_)
  rw [map_mul, map_pow, map_inv₀]
  rfl

local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero
local notation "ddz" => PowerSeries.derivative (R := ℤ_[p])

/-- **A Weierstrass disc's contribution** (centre `r`, `x = r + s²U₀(s²)`, poles `s^{2e}`). -/
theorem wdisc_contrib {f A B A₁ B₁ Wo H Z : ℤ_[p][X]} {r a : ℤ_[p]} {e : ℕ}
    {U0 U0inv Woinv h hinv : PowerSeries ℤ_[p]}
    (hU0 : aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X)
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (ha : IsUnit a)
    (hU0i : U0 * U0inv = 1) (hWo : aeval (PowerSeries.C r + PowerSeries.X * U0) Wo * Woinv = 1)
    (hh : h * hinv = 1)
    (hA : A = C a * ((X - C r) ^ e * Wo) + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hG : aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) A +
      PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) B = (Z : PowerSeries ℤ_[p]) * h) :
    let δ := Cp.Disc.ofZp (discOf (E2 (PowerSeries.C 2 * aeval (PowerSeries.C r + PowerSeries.X * U0) H *
        ddz (PowerSeries.X * U0))) Z (X ^ (2 * e)) a h hinv
      (E2 (U0 ^ e * aeval (PowerSeries.C r + PowerSeries.X * U0) Wo)) (E2 (U0inv ^ e * Woinv))
      (aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) A₁ +
        PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) B₁))
    δ.Hyp ∧ ∀ j : ℕ, 1 ≤ e * j → ∀ rr : ℤ_[p][X],
      (X - C r) ^ (e * j) ∣ C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 - rr * Wo ^ j →
      Cp.res (δ.D ^ j) (δ.ω * δ.B ^ j) =
        (jq (a : ℚ_[p]))⁻¹ ^ j * jz (Risch.Jac.Padic.resP ((X - C r) ^ (e * j)) rr) := by
  intro δ
  have hhyp := wdisc_disc_hyp (H := H) (dist_of_isDistinguishedAt hZ) ha hU0i hWo hh hA hB hG
  refine ⟨Cp.Disc.ofZp_hyp hhyp, fun j hej rr ⟨T, hT⟩ => ?_⟩
  have hdec : C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 = rr * Wo ^ j + (X - C r) ^ (e * j) * T := by
    rw [← hT]; ring
  have := wdisc_disc_res (a := a) hU0 hU0i hWo hej hdec
  refine (Cp.Disc.ofZp_res hhyp j).trans ((congrArg jq this).trans ?_)
  rw [map_mul, map_pow, map_inv₀]
  rfl

lemma reflect_eq_X_pow_mul {R : Type*} [CommRing R] {P : R[X]} {m K : ℕ} (hP : P.natDegree ≤ m)
    (hmK : m ≤ K) : P.reflect K = (X - C 0) ^ (K - m) * P.reflect m := by
  have h := reflect_mul P (1 : R[X]) hP (show (1 : R[X]).natDegree ≤ K - m by simp)
  rw [mul_one, show m + (K - m) = K by omega] at h
  rw [h, C_0, sub_zero, ← C_1, ← mul_one (C (1 : R) : R[X]), ← pow_zero (X : R[X]),
    reflect_C_mul_X_pow, revAt_le (Nat.zero_le _), Nat.sub_zero, C_1, one_mul, mul_comm]

/-- **The disc at `∞`'s contribution** (the Weierstrass disc `z = 0` of the reflected model;
`Den` monic of degree `m < K`). -/
theorem inf_contrib {f A B A₁ B₁ Den H Z : ℤ_[p][X]} {a : ℤ_[p]} {g K : ℕ} (hg : 1 ≤ g)
    (hf : f.natDegree ≤ 2 * g + 2) (hK : g + 1 ≤ K) (hA₁ : A₁.natDegree ≤ K)
    (hB₁ : B₁.natDegree ≤ K - (g + 1)) (hH : H.natDegree ≤ g - 1) (hDen : Den.Monic)
    (hKD : Den.natDegree < K) {U U' Wi h hinv : PowerSeries ℤ_[p]}
    (hU : aeval (PowerSeries.C 0 + PowerSeries.X * U) (f.reflect (2 * g + 2)) = PowerSeries.X)
    (hUi : U * U' = 1)
    (hWo : aeval (PowerSeries.C 0 + PowerSeries.X * U) (Den.reflect Den.natDegree) * Wi = 1)
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (ha : IsUnit a) (hh : h * hinv = 1)
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hG : aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (A.reflect K) +
      PowerSeries.X * aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (B.reflect (K - (g + 1))) =
        (Z : PowerSeries ℤ_[p]) * h) :
    let δ := Cp.Disc.ofZp (discOf (E2 (PowerSeries.C 2 *
        aeval (PowerSeries.C 0 + PowerSeries.X * U) (-H.reflect (g - 1)) * ddz (PowerSeries.X * U)))
      Z (X ^ (2 * (K - Den.natDegree))) a h hinv
      (E2 (U ^ (K - Den.natDegree) * aeval (PowerSeries.C 0 + PowerSeries.X * U) (Den.reflect Den.natDegree)))
      (E2 (U' ^ (K - Den.natDegree) * Wi))
      (aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (A₁.reflect K) +
        PowerSeries.X * aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (B₁.reflect (K - (g + 1)))))
    δ.Hyp ∧ ∀ j : ℕ, 1 ≤ j →
      Cp.res (δ.D ^ j) (δ.ω * δ.B ^ j) =
        -((jq (a : ℚ_[p]))⁻¹ ^ j * jz (Risch.Jac.Padic.resP (Den ^ j) (C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2))) := by
  intro δ
  set m := Den.natDegree
  have hA' : A.reflect K = C a * ((X - C 0) ^ (K - m) * Den.reflect m) + C (p : ℤ_[p]) * A₁.reflect K := by
    rw [hA, reflect_add, reflect_C_mul, reflect_C_mul, reflect_eq_X_pow_mul le_rfl hKD.le]
  have hB' : B.reflect (K - (g + 1)) = C (p : ℤ_[p]) * B₁.reflect (K - (g + 1)) := by
    rw [hB, reflect_C_mul]
  have hhyp := wdisc_disc_hyp (H := -H.reflect (g - 1)) (dist_of_isDistinguishedAt hZ) ha hUi hWo hh hA' hB' hG
  refine ⟨Cp.Disc.ofZp_hyp hhyp, fun j hj => ?_⟩
  have := infdisc_res (A := A₁) (B := B₁) hg hf hK hA₁ hB₁ hH hDen hKD hj hU hUi hWo
  refine (Cp.Disc.ofZp_res hhyp j).trans ?_
  have e : Risch.Jac.Padic.res ((X ^ (2 * (K - m))) ^ j)
      (toQ (E2 (PowerSeries.C 2 * aeval (PowerSeries.C 0 + PowerSeries.X * U) (-H.reflect (g - 1)) *
        ddz (PowerSeries.X * U))) *
      ((a : ℚ_[p])⁻¹ • toQ ((aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (A₁.reflect K) +
        PowerSeries.X * aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U)) (B₁.reflect (K - (g + 1)))) *
          E2 (U' ^ (K - m) * Wi))) ^ j) =
      (a : ℚ_[p])⁻¹ ^ j * -((Risch.Jac.Padic.resP (Den ^ j) (C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2) :
        ℤ_[p]) : ℚ_[p]) := by
    rw [_root_.smul_pow, mul_smul_comm, Risch.Jac.Padic.res_smul, ← pow_mul, mul_assoc, ← this]
  refine (congrArg jq e).trans ?_
  rw [map_mul, map_pow, map_inv₀, map_neg, mul_neg]
  rfl

end Risch.JacK
