import Risch.JacK.O2Pkg
import Risch.JacK.O2Res

/-!
# ADR 0027 K5 (T8): a conjugate pair's contribution

`conj_contrib`: the `+` and `ι` discs (`conj_disc_hyp` with `Y` and `−Y`) and their residue terms
together (`conj_disc_res`), in `tiny_abel_assembled`'s form.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

open Risch.Jac.Padic (sh)
open Risch.JacK.Cp (OCp ι toC)

/-- **A conjugate pair's contribution**: its two discs (branches `Y`, `−Y`; zeros `Z`, `Z′`; common poles
`t^e`) and their residue terms together. -/
theorem conj_contrib {f A B A₁ B₁ Den Wo H Gc Z Z' : Polynomial Q.R} {c a : Q.R} {e : ℕ}
    {Y Yinv h hinv h' hinv' Wi : PowerSeries Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hZ' : Z'.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) (ha : IsUnit a)
    (hY : Y ^ 2 = sh c f) (hYi : Y * Yinv = 1)
    (hA : A = C a * Den + C (p : Q.R) * A₁) (hB : B = C (p : Q.R) * B₁)
    (hDen : sh c Den = ((X ^ e : Polynomial Q.R) : PowerSeries Q.R) * sh c Wo)
    (hWi : sh c Wo * Wi = 1) (hh : h * hinv = 1) (hh' : h' * hinv' = 1)
    (hG : sh c A + sh c B * Y = (Z : PowerSeries Q.R) * h)
    (hG' : sh c A - sh c B * Y = (Z' : PowerSeries Q.R) * h')
    (hGcm : Gc.Monic) (hGc : Gc.comp (X + C c) = X ^ e) :
    let δp := Cp.discOf (PowerSeries.map Q.κ₂ (sh c H * Yinv)) (Z.map Q.κ₂) (X ^ e) (Q.κ₂ a)
      (PowerSeries.map Q.κ₂ h) (PowerSeries.map Q.κ₂ hinv) (PowerSeries.map Q.κ₂ (sh c Wo))
      (PowerSeries.map Q.κ₂ Wi) (PowerSeries.map Q.κ₂ (sh c A₁ + sh c B₁ * Y))
    let δi := Cp.discOf (PowerSeries.map Q.κ₂ (sh c H * -Yinv)) (Z'.map Q.κ₂) (X ^ e) (Q.κ₂ a)
      (PowerSeries.map Q.κ₂ h') (PowerSeries.map Q.κ₂ hinv') (PowerSeries.map Q.κ₂ (sh c Wo))
      (PowerSeries.map Q.κ₂ Wi) (PowerSeries.map Q.κ₂ (sh c A₁ + sh c B₁ * -Y))
    δp.Hyp ∧ δi.Hyp ∧ ∀ j : ℕ, ∀ rr : Polynomial Q.R,
      Gc ^ j ∣ C 2 * H * (Risch.Jac.Padic.tr A₁ B₁ f j).2 - rr * Wo ^ j →
      Cp.res (δp.D ^ j) (δp.ω * δp.B ^ j) + Cp.res (δi.D ^ j) (δi.ω * δi.B ^ j) =
        (ι (Q.κ₂ a))⁻¹ ^ j * ι (Q.κ₂ (Risch.Jac.Padic.resP (Gc ^ j) rr)) := by
  intro δp δi
  refine ⟨conj_disc_hyp hZ ha hA hB hDen hWi hh hG,
    conj_disc_hyp hZ' ha hA hB hDen hWi hh' (by rw [mul_neg, ← sub_eq_add_neg]; exact hG'),
    fun j rr ⟨S, hS⟩ => ?_⟩
  have hD : (X ^ e : Polynomial Q.R).IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) := by
    refine ⟨⟨fun {n} hn => ?_⟩, monic_X_pow e⟩
    rw [natDegree_X_pow] at hn
    rw [coeff_X_pow, if_neg hn.ne]; exact Ideal.zero_mem _
  have hres := conj_disc_res (H := H) (S := S) (a := a) hD hGcm hY hYi hWi hGc
    (by rw [hS])
  have e1 : ((X ^ e : Polynomial Q.R).map Q.κ₂) = (X ^ e : Polynomial (OCp p)) := by
    rw [Polynomial.map_pow, map_X]
  rw [e1] at hres
  show Cp.res ((X ^ e) ^ j) (toC (PowerSeries.map Q.κ₂ (sh c H * Yinv)) *
      ((ι (Q.κ₂ a))⁻¹ • toC (PowerSeries.map Q.κ₂ (sh c A₁ + sh c B₁ * Y) * PowerSeries.map Q.κ₂ Wi)) ^ j) +
    Cp.res ((X ^ e) ^ j) (toC (PowerSeries.map Q.κ₂ (sh c H * -Yinv)) *
      ((ι (Q.κ₂ a))⁻¹ • toC (PowerSeries.map Q.κ₂ (sh c A₁ + sh c B₁ * -Y) * PowerSeries.map Q.κ₂ Wi)) ^ j) = _
  rw [← map_mul, ← map_mul, show sh c A₁ + sh c B₁ * -Y = sh c A₁ - sh c B₁ * Y by ring]
  exact hres

end Risch.JacK.O2
