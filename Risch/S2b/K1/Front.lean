import Risch.S2b.K1.Spec
import Risch.P11b.Spec.ExpFrontExec

/-!
# E1b-K: the exp front end's facts over `K₀` (ports of `Risch.P11b`'s `expND_eq_some`, `pm_hExec`,
`expND_facts`, `expBD_fields`, `pm_mulXz` to `expNDK`/`expBDK`; same proofs)
-/

namespace Risch.S2b.K1

open Polynomial WithZero Risch.Rde Risch.Run Risch.Exp Risch.P11b
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]
variable {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n)
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : LvlK K₀ n →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- What `expND` computes, unfolded. -/
theorem expNDK_eq_some {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) (F : ExpNDK K₀ n m)
    (hF : expNDK T' b0 f g = some F) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    let fr := (ofLK f).1
    let gr : Fin m → RatFn (LvlK K₀ n) := fun i => (ofLK (g i)).1
    let e := lcmL fun i => (gr i).den
    let en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
    let p := CPolynomial.gcdU F.dn en
    F.kf = ordX fr.den ∧ F.dn = CPolynomial.divR fr.den (CPolynomial.X ^ F.kf) ∧
      F.h = monicP (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
        (CPolynomial.gcdU p (CPolynomial.derivative p))) ∧ F.h ≠ 0 ∧ F.a = F.dn * F.h ∧
      F.bnum = F.h * fr.num - CPolynomial.X ^ F.kf * F.dn *
        Poly.polyDM (CPolynomial.C (T'.D b0) * CPolynomial.X) F.h ∧
      ∀ i, F.G i = ⟨F.dn * F.h ^ 2 * (gr i).num, (gr i).den, (gr i).den_ne_zero⟩ := by
  unfold expNDK at hF
  dsimp only at hF
  split_ifs at hF with hh
  cases hF
  exact ⟨rfl, rfl, rfl, hh, rfl, rfl, fun _ => rfl⟩

/-- `pm` of the executable `h`: a unit multiple of `hNDn D E`. -/
theorem pm_hExecK (dn en : Poly (LvlK K₀ n)) (hdn : dn ≠ 0) (hen : en ≠ 0) :
    let p := CPolynomial.gcdU dn en
    let hx := CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
      (CPolynomial.gcdU p (CPolynomial.derivative p))
    hx ≠ 0 ∧ pm φ hx = hNDn (pm φ dn) (pm φ en) := by
  intro p hx
  have hpm : pm φ hx = hNDn (pm φ dn) (pm φ en) := by
    simp only [hx, p, hNDn, pm_divR, pm_gcdU, pm_derivative]
  refine ⟨fun h0 => ?_, hpm⟩
  have := hNDn_ne_zero ((pm_eq_zero_iff φ dn).not.mpr hdn) ((pm_eq_zero_iff φ en).not.mpr hen)
  rw [← hpm, h0, pm_zero] at this
  exact this rfl

/-- Facts about `expND`'s output in the model: `t ∤ dₙ`, `t ∤ h`, both nonzero. -/
theorem expNDK_facts {m : ℕ} (f : LvlK K₀ (n + 1)) (g : Fin m → LvlK K₀ (n + 1)) (F : ExpNDK K₀ n m)
    (hF : expNDK T' b0 f g = some F) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    pm φ F.dn ≠ 0 ∧ ¬ X ∣ pm φ F.dn ∧ pm φ F.h ≠ 0 ∧ ¬ X ∣ pm φ F.h ∧
      pm φ (ofLK f).1.den = X ^ F.kf * pm φ F.dn := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  obtain ⟨hkf, hdn, hhF, hh0, -, -, -⟩ := expNDK_eq_some T' b0 f g F hF
  set fr := (ofLK f).1
  set gr : Fin m → RatFn (LvlK K₀ n) := fun i => (ofLK (g i)).1
  set e := lcmL fun i => (gr i).den
  set en := CPolynomial.divR e (CPolynomial.X ^ ordX e)
  have he0 : e ≠ 0 := lcmL_ne_zero gr
  obtain ⟨-, hXE⟩ := pm_split_X φ e he0
  obtain ⟨hfsplit, hXD⟩ := pm_split_X φ fr.den fr.den_ne_zero
  rw [← hkf, ← hdn] at hfsplit hXD
  have hD0 : pm φ F.dn ≠ 0 := fun h0 => hXD (h0 ▸ dvd_zero X)
  have hE0 : pm φ en ≠ 0 := fun h0 => hXE (h0 ▸ dvd_zero X)
  have hdn0 : F.dn ≠ 0 := (pm_eq_zero_iff φ _).not.mp hD0
  have hen0 : en ≠ 0 := (pm_eq_zero_iff φ _).not.mp hE0
  obtain ⟨hx0, hpmx⟩ := pm_hExecK φ F.dn en hdn0 hen0
  have hh0' : pm φ F.h ≠ 0 := (pm_eq_zero_iff φ _).not.mpr hh0
  refine ⟨hD0, hXD, hh0', ?_, hfsplit⟩
  have hlc0 : (CPolynomial.divR (CPolynomial.gcdU en (CPolynomial.derivative en))
      (CPolynomial.gcdU (CPolynomial.gcdU F.dn en)
        (CPolynomial.derivative (CPolynomial.gcdU F.dn en)))).leadingCoeff ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr ((pm_eq_zero_iff φ _).not.mpr hx0)
    rw [leadingCoeff_pm] at this
    exact fun h => this (by rw [h, map_zero])
  rw [← valuation_algebraMap_eq_one_iff irreducible_X, hhF, pm_monicP φ _ hx0, hpmx,
    val_mul_C irreducible_X (inv_ne_zero ((map_ne_zero φ).mpr hlc0))]
  have hd : valuationAt irreducible_X (φk (pm φ F.dn)) = exp (-0) := by
    rw [neg_zero, exp_zero]; exact (valuation_algebraMap_eq_one_iff _ _).mpr hXD
  have he : valuationAt irreducible_X (φk (pm φ en)) = exp (-0) := by
    rw [neg_zero, exp_zero]; exact (valuation_algebraMap_eq_one_iff _ _).mpr hXE
  rw [(val_hNDn hD0 hE0 irreducible_X hd he).1]
  simp

/-- `expBD`'s fields, unfolded. -/
theorem expBDK_fields {m : ℕ} (F : ExpNDK K₀ n m) (nS : ℤ) :
    let N : ℕ := (max 0 (-(F.nb.getD 0))).toNat
    let E := expBDK T' b0 F nS
    let d := lcmL fun i => (E.Gs i).den
    let qp : Fin m → Poly (LvlK K₀ n) := fun i =>
      CPolynomial.divR ((E.Gs i).num * CPolynomial.divR d (E.Gs i).den) d
    E.A = F.a * CPolynomial.X ^ N ∧
      E.B = mulXz F.bnum ((N : ℤ) - F.kf) +
        CPolynomial.C ((nS : LvlK K₀ n) * T'.D b0) * F.a * CPolynomial.X ^ N ∧
      (∀ i, E.Gs i = ⟨(F.G i).num * CPolynomial.X ^ ((N : ℤ) - nS).toNat, (F.G i).den,
        (F.G i).den_ne_zero⟩) ∧
      E.H = F.h * CPolynomial.X ^ (-nS).toNat ∧
      E.nD0 = max 0 ((maxDeg qp : ℤ) - max (degZ E.B) (E.A.natDegree : ℤ)) :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- `mulXz p e`, mapped: `p·tᵉ` exactly, when `t^{−e} ∣ p` for `e < 0`. -/
theorem pm_mulXzK [Differential (LvlK K₀ n)] {p : Poly (LvlK K₀ n)} {e : ℤ} (he : e < 0 → p ≠ 0 → (-e).toNat ≤ ordX p) :
    φk (pm φ (mulXz p e)) * φk (X ^ (-e).toNat) = φk (pm φ p) * φk (X ^ e.toNat) := by
  unfold mulXz
  split_ifs with h0
  · rw [pm_mul, pm_pow, pm_X, show (-e).toNat = 0 by omega, pow_zero, map_one, mul_one, map_mul]
  · rw [show e.toNat = 0 by omega, pow_zero, map_one, mul_one]
    by_cases hp : p = 0
    · subst hp; simp only [pm_divR, pm_zero, EuclideanDomain.zero_div, map_zero, zero_mul]
    obtain ⟨hs, -⟩ := pm_split_X φ p hp
    have hk := he (by omega) hp
    rw [pm_divR, pm_pow, pm_X, ← map_mul]
    congr 1
    obtain ⟨u, hu⟩ : X ^ (-e).toNat ∣ pm φ p := by
      rw [hs]; exact dvd_mul_of_dvd_left (pow_dvd_pow X hk) _
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ X_ne_zero), mul_comm]


end Risch.S2b.K1
