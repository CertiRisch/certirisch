import Risch.Rde.Basic
import Risch.Monomial.ResidueCriterion

/-!
# Weak normalization (Bronstein Thm 6.1.1, p.182; WeakNormalizer, p.183), witness-passing

ADR 0005, P8; signed off 2026-11-02.

* `weakNorm_iff`: for **any** `q ≠ 0`, `Dy + f·y = g ⇔ Dz + (f − Dq/q)·z = q·g`.
* The **weak-normality check** (review 1 of P8, H-2) computes everything from `f` and the
  witnesses:
  - the splitting of `den f`;
  - `d₁` (the simple normal part, `(d_n/g₁)/g₂`);
  - `a` from `f = a/d₁ + b/c`;
  - `r = res_t(d₁, a − z·Dd₁)` (`weakNormRes`, equal to S24's `monoRTResultant`);
  - the squarefree part of `r`, and the "no positive integer root" witness on it.

  `weakNormCheck_sound`: a passing check proves `IsWeaklyNormalized η f`. A residue `n` at a
  simple normal pole `p` makes `p` a common factor of `d₁` and `a − n·Dd₁`, so `r(n) = 0`. Then
  `n` is a root of the squarefree part, which `NoPosIntRootEv.sound` excludes.
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

omit [CharZero k] in
/-- **Thm 6.1.1 (p.182)**, for **any** `q ≠ 0`: `Dy + f·y = g ⇔ Dz + (f − Dq/q)·z = q·g`, with
`z = q·y`. -/
theorem weakNorm_iff (η : k[X]) (f g : RatFunc k) (q : k[X]) (hq : q ≠ 0) :
    RdeSolvable η f g ↔ RdeSolvable η (f - (Δ η) (φ q) / φ q) (φ q * g) := by
  have hq' : φ q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨φ q * y, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hy]
    field_simp
    ring
  · rintro ⟨z, hz⟩
    refine ⟨z / φ q, ?_⟩
    apply mul_left_cancel₀ hq'
    rw [← hz, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

/-- The weak-normality witnesses (signed off). -/
structure WeakNormEv (k : Type*) [Field k] where
  sp : SplitEv k
  g1 : GcdEv k
  g2 : GcdEv k
  c : k[X]
  a : k[X]
  b : k[X]
  rs : GcdEv k
  np : NoPosIntRootEv k

/-- `r(z) = res_t(d₁, a − z·D d₁) ∈ k[z]`, computed. -/
noncomputable def weakNormRes (η a d₁ : k[X]) : k[X] :=
  resultant (d₁.map C) (a.map C - Polynomial.C X * ((𝒟 η) d₁).map C)

omit [CharZero k] in
/-- `weakNormRes` is S24's resultant (P5). -/
theorem weakNormRes_eq (η a d₁ : k[X]) : weakNormRes η a d₁ = monoRTResultant η a d₁ := by
  rw [weakNormRes, monoRTResultant, natDegree_map]

def WeakNormEv.Check (η : k[X]) (f : RatFunc k) (e : WeakNormEv k) : Prop :=
  e.sp.Check η f.denom ∧ e.g1.Check e.sp.dn ((𝒟 η) e.sp.dn) ∧ e.g2.Check e.g1.qa e.g1.g ∧
    f.denom = e.g2.qa * e.c ∧ f.num = e.a * e.c + e.b * e.g2.qa ∧
    e.rs.Check (weakNormRes η e.a e.g2.qa) (derivative (weakNormRes η e.a e.g2.qa)) ∧
    e.np.Check e.rs.qa

/-! ## Lemmas -/

omit [CharZero k] in
/-- An irreducible normal polynomial is not special. -/
theorem not_isSpecialPoly_of_normal {η p : k[X]} (hp : Irreducible p) (hn : IsNormalPoly η p) :
    ¬ IsSpecialPoly η p := fun hs =>
  hp.not_isUnit (hn.isUnit_of_dvd' (dvd_refl p) hs)

omit [CharZero k] in
/-- If `p` is irreducible and normal with `p ∣ m′` exactly once (`m′ = p·m`, `p ∤ m`), then
`p ∤ D m′`. -/
theorem not_dvd_implicitDeriv_of_simple {η p m : k[X]} (hp : Irreducible p)
    (hn : IsNormalPoly η p) (hm : ¬ p ∣ m) : ¬ p ∣ (𝒟 η) (p * m) := by
  intro h
  rw [implicitDeriv_mul] at h
  have h2 : p ∣ m * (𝒟 η) p := by
    have := dvd_sub h (dvd_mul_right p ((𝒟 η) m))
    simpa [mul_comm] using this
  rcases hp.prime.dvd_or_dvd h2 with h3 | h3
  · exact hm h3
  · exact hp.not_isUnit (hn.isUnit_of_dvd' (dvd_refl p) h3)

omit [Differential k] in
/-- A root of `r ≠ 0` is a root of its squarefree part `r/gcd(r, r′)` (characteristic 0). -/
theorem eval_sqfreePart_eq_zero {r : k[X]} (hr : r ≠ 0) {e : GcdEv k}
    (he : e.Check r (derivative r)) {x : k} (hx : r.eval x = 0) : e.qa.eval x = 0 := by
  obtain ⟨h1, h2, -⟩ := he
  have hg0 : e.g ≠ 0 := by rintro h0; rw [h0, zero_mul] at h1; exact hr h1
  have hqa0 : e.qa ≠ 0 := by rintro h0; rw [h0, mul_zero] at h1; exact hr h1
  have hroot : r.IsRoot x := hx
  have hmul := rootMultiplicity_mul (x := x) (h1 ▸ hr : e.g * e.qa ≠ 0)
  rw [← h1] at hmul
  have hpos : 0 < r.rootMultiplicity x := (rootMultiplicity_pos hr).mpr hroot
  have hder := derivative_rootMultiplicity_of_root hroot
  -- `g ∣ r′` bounds the multiplicity of `x` in `g` by that in `r′`
  have hle : e.g.rootMultiplicity x ≤ (derivative r).rootMultiplicity x := by
    by_cases hd : derivative r = 0
    · exfalso
      have := derivative_eq_zero.mp hd
      rw [eq_C_of_natDegree_eq_zero this, eval_C] at hx
      rw [eq_C_of_natDegree_eq_zero this, hx, C_0] at hr
      exact hr rfl
    · exact rootMultiplicity_le_rootMultiplicity_of_dvd hd ⟨e.qb, h2⟩ x
  have : 0 < e.qa.rootMultiplicity x := by omega
  exact ((rootMultiplicity_pos hqa0).mp this)

/-! ## Soundness -/

/-- The structural part of `WeakNormEv.Check`: all but the no-positive-integer-root witness
(E2-c, for the witness over `K₀`). -/
def WeakNormEv.CheckCore (η : k[X]) (f : RatFunc k) (e : WeakNormEv k) : Prop :=
  e.sp.Check η f.denom ∧ e.g1.Check e.sp.dn ((𝒟 η) e.sp.dn) ∧ e.g2.Check e.g1.qa e.g1.g ∧
    f.denom = e.g2.qa * e.c ∧ f.num = e.a * e.c + e.b * e.g2.qa ∧
    e.rs.Check (weakNormRes η e.a e.g2.qa) (derivative (weakNormRes η e.a e.g2.qa))

/-- **The weak-normality stage is sound** given the structural part of the check and no positive
integer root of the squarefree part (`weakNormCheck_sound` split in place, E2-c). -/
theorem weakNormCheck_sound_of (η : k[X]) (f : RatFunc k) (e : WeakNormEv k)
    (h : e.CheckCore η f) (hnp : ∀ n : ℕ, 0 < n → e.rs.qa.eval (n : k) ≠ 0) :
    IsWeaklyNormalized η f := by
  obtain ⟨hsp, hg1, hg2, hden, hnum, hrs⟩ := h
  intro p hp hpn hp2 hpd n hn hres
  have hsp' := SplitEv.sound hsp
  obtain ⟨hd, -, -, -, -⟩ := hsp
  obtain ⟨hg1a, hg1b, -⟩ := hg1
  obtain ⟨hg2a, hg2b, hg2st⟩ := hg2
  set d₁ := e.g2.qa
  have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  -- `p ∣ d_n`: not in `d_s`, which is special
  have hpdn : p ∣ e.sp.dn := by
    rw [hd] at hpd
    rcases hp.prime.dvd_or_dvd hpd with h1 | h1
    · exfalso
      have hds0 : e.sp.ds ≠ 0 := by rintro h0; rw [hd, h0, zero_mul] at hden0; exact hden0 rfl
      exact not_isSpecialPoly_of_normal hp hpn (hsp'.2.of_dvd hds0 h1)
    · exact h1
  -- `p` divides `d_n` exactly once
  obtain ⟨m, hm⟩ := hpdn
  have hpm : ¬ p ∣ m := by
    rintro ⟨m', rfl⟩
    exact hp2 (hd ▸ ⟨e.sp.ds * m', by rw [hm]; ring⟩)
  -- `p ∤ g₁` (as `g₁ ∣ D d_n`), so `p ∣ d*`, `p ∤ g₂`, and `p ∣ d₁`
  have hpg1 : ¬ p ∣ e.g1.g := fun h1 =>
    not_dvd_implicitDeriv_of_simple hp hpn hpm (hm ▸ hg1b ▸ dvd_mul_of_dvd_left h1 _)
  have hpds : p ∣ e.g1.qa := by
    have : p ∣ e.g1.g * e.g1.qa := hg1a ▸ hm ▸ dvd_mul_right p m
    exact (hp.prime.dvd_or_dvd this).resolve_left hpg1
  have hpg2 : ¬ p ∣ e.g2.g := fun h1 => hpg1 (hg2b ▸ dvd_mul_of_dvd_left h1 _)
  have hpd1 : p ∣ d₁ := (hp.prime.dvd_or_dvd (hg2a ▸ hpds)).resolve_left hpg2
  -- `p ∤ c`
  obtain ⟨e₁, he₁⟩ := hpd1
  have hpc : ¬ p ∣ e.c := by
    rintro ⟨c', hc'⟩
    exact hp2 ⟨e₁ * c', by rw [hden, he₁, hc']; ring⟩
  -- the residue condition becomes `p ∣ a − n·D d₁`
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdiv : f.denom / p = e₁ * e.c := by
    rw [hden, he₁, mul_assoc, mul_div_cancel_left₀ _ hp0]
  rw [hdiv, hnum, he₁] at hres
  have hA : p ∣ e.a - C (n : k) * (𝒟 η) d₁ := by
    have h1 : p ∣ e.c * (e.a - C (n : k) * (𝒟 η) p * e₁) := by
      have := dvd_sub hres (dvd_mul_of_dvd_left (dvd_refl p) (e.b * e₁))
      convert this using 1
      ring
    have h2 := (hp.prime.dvd_or_dvd h1).resolve_left hpc
    have h3 : (𝒟 η) d₁ = (𝒟 η) p * e₁ + p * (𝒟 η) e₁ := by
      rw [he₁, implicitDeriv_mul]; ring
    rw [h3]
    have := dvd_sub h2 (dvd_mul_of_dvd_left (dvd_refl p) (C (n : k) * (𝒟 η) e₁))
    convert this using 1
    ring
  -- so `r(n) = 0`
  have hcop : IsCoprime e.a d₁ := by
    have hc := RatFunc.isCoprime_num_denom f
    rw [hnum, hden] at hc
    have h1 : IsCoprime (e.a * e.c + e.b * d₁) d₁ := hc.of_mul_right_left
    have h2 : IsCoprime (e.a * e.c) d₁ := by
      have := h1.add_mul_right_left (-e.b)
      simpa using this
    exact h2.of_mul_left_left
  have hd₁0 : d₁ ≠ 0 := by rintro h0; rw [hden, h0, zero_mul] at hden0; exact hden0 rfl
  have hr0 : weakNormRes η e.a d₁ ≠ 0 := by
    rw [weakNormRes_eq]; exact monoRTResultant_ne_zero η hcop
  have hrn : (weakNormRes η e.a d₁).eval (n : k) = 0 := by
    rw [weakNormRes_eq, eval_monoRTResultant]
    have hle : (e.a - C (n : k) * (𝒟 η) d₁).natDegree ≤ (rtPoly η e.a d₁).natDegree := by
      have : (rtPoly η e.a d₁).map (evalRingHom (n : k)) = e.a - C (n : k) * (𝒟 η) d₁ := by
        have hid : (evalRingHom (n : k)).comp (C : k →+* k[X]) = RingHom.id k := by ext; simp
        rw [rtPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, hid,
          Polynomial.map_id, Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_C,
          coe_evalRingHom, eval_X]
      rw [← this]
      exact natDegree_map_le
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    rw [hj, resultant_add_right_deg _ _ _ _ j le_rfl]
    have hz : resultant d₁ (e.a - C (n : k) * (𝒟 η) d₁) = 0 := by
      rw [resultant_eq_zero_iff]
      refine ⟨Or.inl hd₁0, fun hc => ?_⟩
      exact hp.not_isUnit (hc.isUnit_of_dvd' (he₁ ▸ dvd_mul_right p e₁) hA)
    rw [hz, mul_zero]
  -- a positive-integer root of the squarefree part, excluded by the witness
  have hsq := eval_sqfreePart_eq_zero hr0 hrs hrn
  exact hnp n hn hsq

/-- **The weak-normality stage is sound** for any passing witness. -/
theorem weakNormCheck_sound (η : k[X]) (f : RatFunc k) (e : WeakNormEv k)
    (h : e.Check η f) : IsWeaklyNormalized η f := by
  obtain ⟨hsp, hg1, hg2, hden, hnum, hrs, hnp⟩ := h
  exact weakNormCheck_sound_of η f e ⟨hsp, hg1, hg2, hden, hnum, hrs⟩
    fun n hn => NoPosIntRootEv.sound e.np hnp n hn

end Risch.Rde
