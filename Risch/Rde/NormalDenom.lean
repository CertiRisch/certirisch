import Risch.Rde.WeakNorm

/-!
# The normal part of the denominator (Bronstein Thm 6.1.2, p.184; Cor. 6.1.1, p.185)

ADR 0005, P8; signed off 2026-11-02. For `Dy + f·y = g` with `f` weakly normalized and witnessed
splittings and gcds (`NormalDenomEv`):
* `normalDenom_next`: solutions in `k(t)` correspond to solutions `q = y·h ∈ k⟨t⟩` of
  `d_n h·Dq + (d_n h f − d_n Dh)·q = d_n h² g` (Cor. 6.1.1(i)).
* `normalDenom_no`: if `e_n ∤ d_n h²` there is no solution (Cor. 6.1.1(ii)).

`h` is computed from `gcd(·, D·)` where Bronstein uses `d/dt`. For polynomials whose irreducible
factors are all normal the two agree (ADR 0005 P8.6, L-1).

The proof is local (`valuation_mul_h_le_one`): at a normal irreducible `p` where `y` has a pole
of order `n`, the pole order of `g` is `n + 1` if `f` has at most a simple pole there (using
weak normality for the simple pole) and `n + δ` if `f` has a pole of order `δ ≥ 2`. In each case
`ord_p h = n`.
-/

namespace Risch.Rde

open Polynomial WithZero
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-- Witnesses for RdeNormalDenominator (p.185), as signed off. -/
structure NormalDenomEv (k : Type*) [Field k] where
  sd : SplitEv k
  se : SplitEv k
  c₀ : GcdEv k
  c₁ : GcdEv k
  c₂ : GcdEv k
  h : k[X]

def NormalDenomEv.Check (η : k[X]) (f g : RatFunc k) (e : NormalDenomEv k) : Prop :=
  e.sd.Check η f.denom ∧ e.se.Check η g.denom ∧ e.c₀.Check e.sd.dn e.se.dn ∧
    e.c₁.Check e.se.dn ((𝒟 η) e.se.dn) ∧ e.c₂.Check e.c₀.g ((𝒟 η) e.c₀.g) ∧
    e.c₁.g = e.h * e.c₂.g

section Local

variable {η p : k[X]} (hp : Irreducible p) (hn : IsNormalPoly η p)

local notation "ν" => valuationAt hp

omit [CharZero k] in
include hp hn in
theorem not_dvd_implicitDeriv_self : ¬ p ∣ (𝒟 η) p := fun h =>
  hp.not_isUnit (hn.isUnit_of_dvd' (dvd_refl p) h)

omit [CharZero k] [Differential k] in
include hp in
theorem not_dvd_C {c : k} (hc : c ≠ 0) : ¬ p ∣ C c := fun h =>
  hp.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 c hc)))

omit [CharZero k] in
include hp hn in
/-- `ν(Dp/p) = exp 1`. -/
theorem valuation_deriv_div_self : ν ((Δ η) (φ p) / φ p) = exp 1 := by
  rw [map_div₀, monomialDerivation_algebraMap_eq_implicitDeriv,
    (valuation_algebraMap_eq_one_iff hp _).mpr (not_dvd_implicitDeriv_self hp hn),
    valuation_algebraMap_self, one_div, ← exp_neg, neg_neg]

omit [Differential k] in
include hp in
/-- A nonzero integer has valuation `1`. -/
theorem valuation_intCast {e : ℤ} (he : e ≠ 0) : ν (e : RatFunc k) = 1 := by
  rw [show (e : RatFunc k) = φ (C (e : k)) by simp]
  exact (valuation_algebraMap_eq_one_iff hp _).mpr (not_dvd_C hp (by exact_mod_cast he))

include hp hn in
/-- **The logarithmic derivative has a simple pole** at `p` wherever `x` has a zero or pole:
`ν x = exp(−e)`, `e ≠ 0` ⇒ `ν(Dx/x) = exp 1`. -/
theorem valuation_logDeriv_eq {x : RatFunc k} (hx : x ≠ 0) {e : ℤ} (hxe : ν x = exp (-e))
    (he : e ≠ 0) : ν ((Δ η) x / x) = exp 1 := by
  have h1 := valuation_logDeriv_sub_le_one hp η hx hxe
  have h2 : ν ((e : RatFunc k) * ((Δ η) (φ p) / φ p)) = exp 1 := by
    rw [map_mul, valuation_intCast hp he, one_mul, valuation_deriv_div_self hp hn]
  have hlt : ν ((Δ η) x / x - e * ((Δ η) (φ p) / φ p)) < ν ((e : RatFunc k) * ((Δ η) (φ p) / φ p)) := by
    rw [h2]; exact h1.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)
  have := Valuation.map_add_eq_of_lt_right ν hlt
  rwa [sub_add_cancel, h2] at this

include hp hn in
/-- For a polynomial `P` with a zero of order `e ≥ 1` at `p`, `DP` has a zero of order `e − 1`. -/
theorem valuation_implicitDeriv_poly {P : k[X]} (hP : P ≠ 0) {e : ℤ} (hPe : ν (φ P) = exp (-e))
    (he : 0 < e) : ν (φ ((𝒟 η) P)) = exp (-(e - 1)) := by
  have hφ : φ P ≠ 0 := RatFunc.algebraMap_ne_zero hP
  have h := valuation_logDeriv_eq hp hn hφ hPe he.ne'
  rw [map_div₀, monomialDerivation_algebraMap_eq_implicitDeriv, hPe] at h
  rw [div_eq_iff exp_ne_zero] at h
  rw [h, ← exp_add]; congr 1; ring

omit [CharZero k] [Differential k] in
include hp in
/-- **A witnessed gcd** attains the larger of the two valuations. -/
theorem valuation_gcd {A B : k[X]} {G : GcdEv k} (hG : G.Check A B) :
    ν (φ G.g) = max (ν (φ A)) (ν (φ B)) := by
  obtain ⟨ha, hb, hst⟩ := hG
  apply le_antisymm
  · rw [← hst, map_add, map_mul, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (valuation_algebraMap_le_one hp _)
    · rw [map_mul]; exact mul_le_of_le_one_left' (valuation_algebraMap_le_one hp _)
  · refine max_le ?_ ?_
    · rw [ha, map_mul, map_mul]; exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hp _)
    · rw [hb, map_mul, map_mul]; exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hp _)


omit [CharZero k] [Differential k] in
include hp in
/-- The valuation of a reduced fraction whose denominator is `s·d` with `p ∤ s`. -/
theorem valuation_of_denom {x : RatFunc k} {s d : k[X]} (hden : x.denom = s * d) (hs : ¬ p ∣ s)
    {δ : ℤ} (hd : ν (φ d) = exp (-δ)) (_hδ : 0 ≤ δ) :
    (0 < δ → ν x = exp δ) ∧ (δ = 0 → ν x ≤ 1) := by
  have hden0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hvden : ν (φ x.denom) = exp (-δ) := by
    rw [hden, map_mul, map_mul, (valuation_algebraMap_eq_one_iff hp _).mpr hs, one_mul, hd]
  refine ⟨fun hpos => ?_, fun h0 => ?_⟩
  · have hpd : p ∣ x.denom := by
      by_contra hnd
      rw [(valuation_algebraMap_eq_one_iff hp _).mpr hnd] at hvden
      have := exp_injective (hvden.symm.trans exp_zero.symm); omega
    have hpn : ¬ p ∣ x.num := fun h1 =>
      hp.not_isUnit ((RatFunc.isCoprime_num_denom x).isUnit_of_dvd' h1 hpd)
    conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [map_div₀, (valuation_algebraMap_eq_one_iff hp _).mpr hpn, hvden, one_div, ← exp_neg,
      neg_neg]
  · rw [valuation_le_one_iff hp]
    intro hpd
    rw [h0, neg_zero, exp_zero] at hvden
    exact ((valuation_algebraMap_eq_one_iff hp _).mp hvden) hpd

end Local

/-- **The local lemma (Thm 6.1.2(i), p.184).** If `f` is weakly normalized, every solution `y`
satisfies `ν_p(y·h) ≤ 1` at every normal irreducible `p`. -/
theorem valuation_mul_h_le_one (η : k[X]) (f g : RatFunc k) (hwn : IsWeaklyNormalized η f)
    (e : NormalDenomEv k) (he : e.Check η f g) (y : RatFunc k) (hy : (Δ η) y + f * y = g)
    {π : k[X]} (hπ : Irreducible π) (hπn : IsNormalPoly η π) :
    valuationAt hπ (y * φ e.h) ≤ 1 := by
  set ν := valuationAt hπ
  obtain ⟨hsd, hse, hc0, hc1, hc2, hh⟩ := he
  by_cases hy0 : y = 0
  · rw [hy0, zero_mul, map_zero]; exact zero_le
  obtain ⟨ey, hey⟩ := exists_valuation_eq_exp hπ hy0
  have hhv : ν (φ e.h) ≤ 1 := valuation_algebraMap_le_one hπ _
  by_cases hey0 : 0 ≤ ey
  · rw [map_mul, hey]
    exact mul_le_one' (by rw [← exp_zero, exp_le_exp]; omega) hhv
  push Not at hey0
  set n : ℤ := -ey with hn
  -- `π` does not divide the special parts
  have hnot : ∀ {sp : SplitEv k} {d : k[X]}, sp.Check η d → d ≠ 0 → ¬ π ∣ sp.ds := by
    intro sp d hsp hd0 hdiv
    have hds0 : sp.ds ≠ 0 := by rintro h0; rw [hsp.1, h0, zero_mul] at hd0; exact hd0 rfl
    exact not_isSpecialPoly_of_normal hπ hπn ((SplitEv.sound hsp).2.of_dvd hds0 hdiv)
  have hfd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd0 : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hdn0 : e.sd.dn ≠ 0 := by rintro h0; rw [hsd.1, h0, mul_zero] at hfd0; exact hfd0 rfl
  have hen0 : e.se.dn ≠ 0 := by rintro h0; rw [hse.1, h0, mul_zero] at hgd0; exact hgd0 rfl
  obtain ⟨δ, hδ⟩ := exists_valuation_eq_exp hπ (RatFunc.algebraMap_ne_zero hdn0)
  obtain ⟨ε, hε⟩ := exists_valuation_eq_exp hπ (RatFunc.algebraMap_ne_zero hen0)
  have hδ0 : 0 ≤ δ := by
    have := valuation_algebraMap_le_one hπ e.sd.dn
    rw [hδ, ← exp_zero, exp_le_exp] at this; omega
  have hε0 : 0 ≤ ε := by
    have := valuation_algebraMap_le_one hπ e.se.dn
    rw [hε, ← exp_zero, exp_le_exp] at this; omega
  have hf := valuation_of_denom hπ hsd.1 (hnot hsd hfd0) hδ hδ0
  have hg := valuation_of_denom hπ hse.1 (hnot hse hgd0) hε hε0
  -- `g = y·(Dy/y + f)` and `ν(Dy/y) = exp 1`
  have hgy : g = y * ((Δ η) y / y + f) := by rw [← hy]; field_simp
  have hL : ν ((Δ η) y / y) = exp 1 := valuation_logDeriv_eq hπ hπn hy0 hey (by omega)
  -- the pole order of `Dy/y + f`
  set m : ℤ := if δ ≤ 1 then 1 else δ with hm
  have hLf : ν ((Δ η) y / y + f) = exp m := by
    rcases lt_trichotomy δ 1 with hδ1 | hδ1 | hδ1
    · -- no pole of `f`
      have h0 : δ = 0 := by omega
      have hfv := hf.2 h0
      have : ν f < ν ((Δ η) y / y) := by
        rw [hL]; exact hfv.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)
      rw [Valuation.map_add_eq_of_lt_left _ this, hL, hm]
      simp only [show δ ≤ 1 by omega, ↓reduceIte]
    · -- a simple pole of `f`: weak normality
      rw [hm]
      simp only [show δ ≤ 1 by omega, ↓reduceIte]
      have hfv : ν f = exp 1 := by rw [hf.1 (by omega), hδ1]
      -- `f.denom = π·w` with `π ∤ w`
      have hπdn : π ∣ e.sd.dn := by
        rw [← valuation_algebraMap_lt_one_iff hπ, hδ, hδ1, ← exp_zero, exp_lt_exp]; norm_num
      obtain ⟨m', hm'⟩ := hπdn
      have hπm : ¬ π ∣ m' := by
        rintro ⟨m'', rfl⟩
        have h2 : ν (φ e.sd.dn) ≤ exp (-2) := by
          rw [hm', show π * (π * m'') = π ^ 2 * m'' by ring, map_mul, map_mul, map_pow, map_pow,
            valuation_algebraMap_self]
          calc exp (-1 : ℤ) ^ 2 * ν (φ m'') ≤ exp (-1 : ℤ) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (valuation_algebraMap_le_one hπ _) zero_le
            _ = exp (-2) := by rw [mul_one, ← exp_nsmul]; rfl
        rw [hδ, hδ1, exp_le_exp] at h2; omega
      set w := e.sd.ds * m' with hw
      have hdw : f.denom = π * w := by rw [hsd.1, hm', hw]; ring
      have hπw : ¬ π ∣ w := by
        rw [hw]; intro h
        rcases hπ.prime.dvd_or_dvd h with h | h
        · exact hnot hsd hfd0 h
        · exact hπm h
      have hπ0 : π ≠ 0 := hπ.ne_zero
      -- weak normality at `π`, residue `n`
      have hnpos : 0 < n.toNat := by omega
      have hwn' := hwn π hπ hπn (fun h2 => hπw (by
          rw [hdw, pow_two] at h2; exact (mul_dvd_mul_iff_left hπ0).mp h2))
        (hdw ▸ dvd_mul_right π w) n.toNat hnpos
      rw [hdw, mul_div_cancel_left₀ _ hπ0] at hwn'
      have hpole := valuation_sub_logDeriv_le_one_iff hπ η f.num f.denom w hdw hπw (n.toNat : k)
      have hnot' : ¬ π ∣ f.num - C (n.toNat : k) * (𝒟 η) f.denom := by
        intro h
        apply hwn'
        have : f.num - C (n.toNat : k) * (𝒟 η) π * w =
            (f.num - C (n.toNat : k) * (𝒟 η) f.denom) + π * (C (n.toNat : k) * (𝒟 η) w) := by
          rw [hdw, implicitDeriv_mul]; ring
        rw [this]
        exact dvd_add h (dvd_mul_right _ _)
      have hcast : algebraMap k (RatFunc k) (n.toNat : k) = ((n : ℤ) : RatFunc k) := by
        rw [map_natCast]; exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n))
      rw [RatFunc.num_div_denom, hcast] at hpole
      -- `ν(f − n·Dπ/π) = exp 1`
      have hB : ν (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) = exp 1 := by
        have hgt : 1 < ν (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) := by
          by_contra h; push Not at h; exact hnot' (hpole.mp h)
        have hle : ν (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) ≤ exp 1 := by
          refine (Valuation.map_sub _ _ _).trans (max_le (le_of_eq hfv) ?_)
          rw [map_mul, valuation_intCast hπ (by omega), one_mul, valuation_deriv_div_self hπ hπn]
        have hne : f - (n : RatFunc k) * ((Δ η) (φ π) / φ π) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hgt; exact absurd hgt (not_lt.mpr zero_le)
        obtain ⟨j, hj⟩ := exists_valuation_eq_exp hπ hne
        rw [hj, ← exp_zero, exp_lt_exp] at hgt
        rw [hj, exp_le_exp] at hle
        rw [hj]; congr 1; omega
      -- `Dy/y + f = (Dy/y − ey·Dπ/π) + (f − n·Dπ/π)`
      have hA := valuation_logDeriv_sub_le_one hπ η hy0 hey
      have hsplit : (Δ η) y / y + f = ((Δ η) y / y - (ey : RatFunc k) * ((Δ η) (φ π) / φ π)) +
          (f - (n : RatFunc k) * ((Δ η) (φ π) / φ π)) := by
        rw [hn]; push_cast; ring
      rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by
        rw [hB]; exact hA.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)), hB]
    · -- a pole of order `δ ≥ 2`
      have hfv := hf.1 (by omega)
      have : ν ((Δ η) y / y) < ν f := by rw [hL, hfv, exp_lt_exp]; omega
      rw [Valuation.map_add_eq_of_lt_right _ this, hfv, hm]
      simp only [show ¬ δ ≤ 1 by omega, ↓reduceIte]
  -- so `g` has a pole of order `n + m`
  have hgv : ν g = exp (n + m) := by
    rw [hgy, map_mul, hey, hLf, ← exp_add, hn]
  have hεpos : 0 < ε := by
    by_contra h0
    have := hg.2 (by omega)
    rw [hgv, ← exp_zero, exp_le_exp] at this
    have : 1 ≤ m := by rw [hm]; split_ifs <;> omega
    omega
  have hεeq : ε = n + m := exp_injective ((hg.1 hεpos).symm.trans hgv)
  -- the orders of the gcds
  have hv1 : ν (φ e.c₁.g) = exp (-(ε - 1)) := by
    rw [valuation_gcd hπ hc1, hε, valuation_implicitDeriv_poly hπ hπn hen0 hε hεpos]
    exact max_eq_right (exp_le_exp.mpr (by omega))
  have hv0 : ν (φ e.c₀.g) = exp (-δ) := by
    rw [valuation_gcd hπ hc0, hδ, hε]
    have : 1 ≤ m := by rw [hm]; split_ifs <;> omega
    have : δ ≤ m := by rw [hm]; split_ifs <;> omega
    exact max_eq_left (exp_le_exp.mpr (by omega))
  have hc00 : e.c₀.g ≠ 0 := by
    intro h0; rw [hc0.1, h0, zero_mul] at hdn0; exact hdn0 rfl
  set μ : ℤ := max (δ - 1) 0 with hμ
  have hv2 : ν (φ e.c₂.g) = exp (-μ) := by
    rw [valuation_gcd hπ hc2, hv0]
    by_cases hδpos : 0 < δ
    · rw [valuation_implicitDeriv_poly hπ hπn hc00 hv0 hδpos,
        max_eq_right (exp_le_exp.mpr (by omega : -δ ≤ -(δ - 1))), hμ,
        max_eq_left (by omega : (0 : ℤ) ≤ δ - 1)]
    · have h0 : δ = 0 := by omega
      rw [h0, neg_zero, exp_zero, hμ, h0]
      simp only [zero_sub, Int.reduceNeg, max_eq_right (by norm_num : (-1 : ℤ) ≤ 0), neg_zero,
        exp_zero]
      exact max_eq_left (valuation_algebraMap_le_one hπ _)
  have hc20 : e.c₂.g ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at hv2; exact exp_ne_zero hv2.symm
  -- `ν h = exp(−(ε − 1 − μ)) = exp(−n)`
  have hvh : ν (φ e.h) = exp (-n) := by
    have h1 : ν (φ e.c₁.g) = ν (φ e.h) * ν (φ e.c₂.g) := by rw [hh, map_mul, map_mul]
    rw [hv1, hv2] at h1
    rw [eq_div_of_mul_eq exp_ne_zero h1.symm, ← exp_sub]
    congr 1
    rw [hεeq, hμ, hm]
    split_ifs with h <;> omega
  rw [map_mul, hey, hvh, ← exp_add, hn]
  simp

omit [CharZero k] in
/-- Under a passing check, `h ≠ 0` and `d_n ≠ 0`. -/
theorem NormalDenomEv.h_ne_zero {η : k[X]} {f g : RatFunc k} {e : NormalDenomEv k}
    (he : e.Check η f g) : e.h ≠ 0 ∧ e.sd.dn ≠ 0 := by
  obtain ⟨hsd, hse, -, hc1, -, hh⟩ := he
  have hgd0 : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hen0 : e.se.dn ≠ 0 := by rintro h0; rw [hse.1, h0, mul_zero] at hgd0; exact hgd0 rfl
  refine ⟨fun h0 => ?_, fun h0 => by rw [hsd.1, h0, mul_zero] at hfd0; exact hfd0 rfl⟩
  rw [h0, zero_mul] at hh
  rw [hc1.1, hh, zero_mul] at hen0
  exact hen0 rfl

omit [CharZero k] in
/-- The algebra of Cor. 6.1.1(i): for `q = y·h`, the two equations are equivalent. -/
theorem normalDenom_eq_iff (η : k[X]) (f g y : RatFunc k) {d h : k[X]} (hd : d ≠ 0)
    (hh : h ≠ 0) :
    (Δ η) y + f * y = g ↔ φ (d * h) * (Δ η) (y * φ h) +
      (φ (d * h) * f - φ (d * (𝒟 η) h)) * (y * φ h) = φ (d * h ^ 2) * g := by
  have hd' : φ d ≠ 0 := RatFunc.algebraMap_ne_zero hd
  have hh' : φ h ≠ 0 := RatFunc.algebraMap_ne_zero hh
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, monomialDerivation_algebraMap_eq_implicitDeriv]
  simp only [map_mul, map_pow]
  constructor
  · intro H; rw [← H]; ring
  · intro H
    have : φ d * φ h ^ 2 * ((Δ η) y + f * y) = φ d * φ h ^ 2 * g := by
      rw [← H]; ring
    exact mul_left_cancel₀ (mul_ne_zero hd' (pow_ne_zero 2 hh')) this

/-- **Cor. 6.1.1(i) (p.185), the next problem** (exact stage): with `f` weakly normalized,
`Dy + f·y = g` is solvable in `k(t)` iff `d_n h·Dq + (d_n h f − d_n Dh)·q = d_n h² g` is solvable
in `k⟨t⟩`, with `q = y·h`. -/
theorem normalDenom_next (η : k[X]) (f g : RatFunc k) (hwn : IsWeaklyNormalized η f)
    (e : NormalDenomEv k) (he : e.Check η f g) :
    RdeSolvable η f g ↔ RdeSolvableSpecial η (e.sd.dn * e.h)
      (φ (e.sd.dn * e.h) * f - φ (e.sd.dn * (𝒟 η) e.h)) (φ (e.sd.dn * e.h ^ 2) * g) := by
  obtain ⟨hh0, hd0⟩ := NormalDenomEv.h_ne_zero he
  have hh' : φ e.h ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y * φ e.h, ?_, (normalDenom_eq_iff η f g y hd0 hh0).mp hy⟩
    apply isSpecialPoly_of_irreducible_factors
    intro π hπ hπd
    by_contra hns
    have hπn : IsNormalPoly η π := by
      by_contra hnn; exact hns (isSpecialPoly_of_irreducible_of_not_normal hπ hnn)
    exact (valuation_le_one_iff hπ _).mp (valuation_mul_h_le_one η f g hwn e he y hy hπ hπn) hπd
  · rintro ⟨q, -, hq⟩
    refine ⟨q / φ e.h, (normalDenom_eq_iff η f g _ hd0 hh0).mpr ?_⟩
    rwa [div_mul_cancel₀ _ hh']

/-- **Cor. 6.1.1(ii) (p.185), the "no" exit.** `hwn` is kept as signed off; the review argues
it is not needed, and the proof here does use it, through `normalDenom_next`. -/
theorem normalDenom_no (η : k[X]) (f g : RatFunc k) (hwn : IsWeaklyNormalized η f)
    (e : NormalDenomEv k) (he : e.Check η f g) (hnd : ¬ e.se.dn ∣ e.sd.dn * e.h ^ 2) :
    ¬ RdeSolvable η f g := by
  intro hsol
  obtain ⟨q, hq, hqe⟩ := (normalDenom_next η f g hwn e he).mp hsol
  have he' := he
  obtain ⟨hsd, hse, -, -, -, -⟩ := he'
  apply hnd
  set M := e.sd.dn * e.h ^ 2
  have hgd0 : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hen0 : e.se.dn ≠ 0 := by rintro h0; rw [hse.1, h0, mul_zero] at hgd0; exact hgd0 rfl
  have hen' : φ e.se.dn ≠ 0 := RatFunc.algebraMap_ne_zero hen0
  -- `φ M / φ e_n` has no pole: it is a polynomial
  have hpoly : ∀ (π : k[X]) (hπ : Irreducible π), valuationAt hπ (φ M / φ e.se.dn) ≤ 1 := by
    intro π hπ
    by_cases hπe : π ∣ e.se.dn
    swap
    · rw [map_div₀, (valuation_algebraMap_eq_one_iff hπ _).mpr hπe, div_one]
      exact valuation_algebraMap_le_one hπ _
    have hπn : IsNormalPoly η π := (SplitEv.sound hse).1 π hπ hπe
    set ν := valuationAt hπ
    -- `π ∤ e_s` and `π ∤ d_s`
    have hnot : ∀ {sp : SplitEv k} {d : k[X]}, sp.Check η d → d ≠ 0 → ¬ π ∣ sp.ds := by
      intro sp d hsp hd0 hdiv
      have hds0 : sp.ds ≠ 0 := by rintro h0; rw [hsp.1, h0, zero_mul] at hd0; exact hd0 rfl
      exact not_isSpecialPoly_of_normal hπ hπn ((SplitEv.sound hsp).2.of_dvd hds0 hdiv)
    obtain ⟨ε, hε⟩ := exists_valuation_eq_exp hπ hen'
    have hε0 : 0 < ε := by
      have := (valuation_algebraMap_lt_one_iff hπ _).mpr hπe
      rw [hε, ← exp_zero, exp_lt_exp] at this; omega
    have hgv : ν g = exp ε := (valuation_of_denom hπ hse.1 (hnot hse hgd0) hε hε0.le).1 hε0
    -- the left side has no pole at `π`
    have hqv : ν q ≤ 1 := by
      rw [valuation_le_one_iff hπ]
      intro hπq
      have hs : IsSpecialPoly η π := hq.of_dvd (RatFunc.denom_ne_zero q) hπq
      exact not_isSpecialPoly_of_normal hπ hπn hs
    have hdnf : ν (φ e.sd.dn * f) ≤ 1 := by
      have hdn0 : e.sd.dn ≠ 0 := by rintro h0; rw [hsd.1, h0, mul_zero] at hfd0; exact hfd0 rfl
      obtain ⟨δ, hδ⟩ := exists_valuation_eq_exp hπ (RatFunc.algebraMap_ne_zero hdn0)
      have hδ0 : 0 ≤ δ := by
        have := valuation_algebraMap_le_one hπ e.sd.dn
        rw [hδ, ← exp_zero, exp_le_exp] at this; omega
      have hf := valuation_of_denom hπ hsd.1 (hnot hsd hfd0) hδ hδ0
      rw [map_mul, hδ]
      rcases eq_or_lt_of_le hδ0 with h0 | h0
      · rw [← h0, neg_zero, exp_zero, one_mul]; exact hf.2 h0.symm
      · rw [hf.1 h0, ← exp_add, neg_add_cancel, exp_zero]
    have hlhs : ν (φ M * g) ≤ 1 := by
      rw [← hqe]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact mul_le_one' (valuation_algebraMap_le_one hπ _) (valuation_deriv_le_one hπ η hqv)
      · rw [map_mul]
        refine mul_le_one' ((Valuation.map_sub _ _ _).trans (max_le ?_ ?_)) hqv
        · calc ν (φ (e.sd.dn * e.h) * f) = ν (φ e.h) * ν (φ e.sd.dn * f) := by
                simp only [map_mul]; ac_rfl
            _ ≤ 1 := mul_le_one' (valuation_algebraMap_le_one hπ _) hdnf
        · exact valuation_algebraMap_le_one hπ _
    rw [map_mul, hgv] at hlhs
    rw [map_div₀, hε, div_eq_mul_inv, ← exp_neg, neg_neg]
    exact hlhs
  obtain hP := eq_algebraMap_num_of_valuation_le_one hpoly
  have : φ M = φ e.se.dn * φ (φ M / φ e.se.dn).num := by rw [← hP, mul_div_cancel₀ _ hen']
  refine ⟨(φ M / φ e.se.dn).num, IsFractionRing.injective k[X] (RatFunc k) ?_⟩
  rw [map_mul (algebraMap k[X] (RatFunc k)) e.se.dn]
  exact this

end Risch.Rde
