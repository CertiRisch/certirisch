import Risch.Rde.LimInt
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# The limited-integration path: the polynomial stages (ADR 0005, P9; signed off 2026-11-02)

* `paramSpecial_prim`: the special part, primitive case, with rational `gᵢ` (p.220; P9 review 2,
  H-1). Exact, `T (c, p) = (c, φ p)`.
* `linearConstraints_sound`: LinearConstraints (Lemma 7.1.1, p.223). Exact, with the constraint
  `Σ cᵢ rᵢ = 0`.
* `divGcd_sound`: divide by `g = gcd(a, b)` (p.231). Exact, with the constraint `Σ cᵢ tᵢ = 0`.
* `parSpde_sound`: one parametric SPDE step (Thm 7.1.2, p.230). Bounded, with
  `T (c, p) = (c, a·p + Σ cᵢ rᵢ)`.
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

omit [CharZero k] in
/-- `D(Σ cᵢ·rᵢ) = Σ cᵢ·Drᵢ` for constant `cᵢ`. -/
theorem implicitDeriv_sum_const (η : k[X]) {m : ℕ} (c : Fin m → k) (hc : IsConstVec c)
    (r : Fin m → k[X]) : (𝒟 η) (∑ i, C (c i) * r i) = ∑ i, C (c i) * (𝒟 η) (r i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [implicitDeriv_mul, Differential.implicitDeriv_C, hc i, C_0, mul_zero, add_zero]

omit [CharZero k] [Differential k] in
/-- A constant combination of polynomials of degree `< deg d` has degree `< deg d`. -/
theorem degree_sum_C_mul_lt {m : ℕ} (c : Fin m → k) (r : Fin m → k[X]) {d : k[X]}
    (hr : ∀ i, r i = 0 ∨ (r i).natDegree < d.natDegree) (hd : 0 < d.natDegree) :
    (∑ i, C (c i) * r i).degree < d.degree := by
  have hd0 : d ≠ 0 := ne_zero_of_natDegree_gt hd
  have hbot : (⊥ : WithBot ℕ) < d.degree := by
    rw [degree_eq_natDegree hd0]; exact WithBot.bot_lt_coe _
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff hbot]
  intro i _
  refine (show (C (c i) * r i).degree ≤ (r i).degree by
    rw [← smul_eq_C_mul]; exact degree_smul_le _ _).trans_lt ?_
  rcases hr i with h0 | hlt
  · rw [h0, degree_zero]; exact hbot
  · refine (degree_le_natDegree).trans_lt ?_
    rw [degree_eq_natDegree hd0]; exact_mod_cast hlt

omit [CharZero k] [Differential k] in
/-- If `d ∣ S` and `deg S < deg d`, then `S = 0`. -/
theorem eq_zero_of_dvd_degree_lt' {d S : k[X]} (h : d ∣ S) (hlt : S.degree < d.degree) : S = 0 :=
  eq_zero_of_dvd_of_degree_lt h hlt

/-! ## The special part, primitive case, rational `gᵢ` -/

omit [CharZero k] in
/-- **The parametric special part, primitive case (p.220), with rational `gᵢ`.** -/
theorem paramSpecial_prim (η a : k[X]) (b : k[X]) {m : ℕ} (g : Fin m → RatFunc k)
    (hsp : ∀ p : k[X], IsSpecialPoly η p → p ≠ 0 → p.natDegree = 0) :
    PSound (fun x : (Fin m → k) × RatFunc k => ParamRdeSolSpecial η a (φ b) g x.1 x.2)
      (fun x : (Fin m → k) × k[X] => PolyParamRdeSolR η a b g x.1 x.2)
      (fun x => (x.1, φ x.2)) := by
  rintro ⟨c, q⟩
  constructor
  · rintro ⟨hc, hq, he⟩
    have hq' := eq_algebraMap_num_of_denom_eq_one (denom_eq_one_of_special hsp hq)
    refine ⟨(c, q.num), ⟨hc, ?_⟩, by simp [← hq']⟩
    rw [← hq']; exact he
  · rintro ⟨⟨c', p⟩, ⟨hc, he⟩, hT⟩
    simp only [Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨hc, by rw [HasSpecialDenom, denom_algebraMap_eq_one]; exact one_dvd _, he⟩

/-! ## LinearConstraints (Lemma 7.1.1, p.223) -/

omit [CharZero k] in
/-- **LinearConstraints (Lemma 7.1.1, p.223).** A common denominator `d` (quotients checked) and the
computed division `numᵢ·qdᵢ = d·qᵢ + rᵢ` (`deg rᵢ < deg d`) make the right sides polynomial, with
the constraint `Σ cᵢ rᵢ = 0`. -/
theorem linearConstraints_sound (η a b : k[X]) {m : ℕ} (g : Fin m → RatFunc k) (d : k[X])
    (hd : d ≠ 0) (qd : Fin m → k[X]) (hqd : ∀ i, d = (g i).denom * qd i)
    (q r : Fin m → k[X]) (hdiv : ∀ i, (g i).num * qd i = d * q i + r i)
    (hr : ∀ i, r i = 0 ∨ (r i).natDegree < d.natDegree) (c : Fin m → k) (p : k[X]) :
    (IsConstVec c ∧ φ a * (Δ η) (φ p) + φ b * φ p = ∑ i, algebraMap k (RatFunc k) (c i) * g i ↔
      IsConstVec c ∧ ∑ i, C (c i) * r i = 0 ∧ a * (𝒟 η) p + b * p = ∑ i, C (c i) * q i) := by
  have hd' : φ d ≠ 0 := RatFunc.algebraMap_ne_zero hd
  -- `gᵢ = qᵢ + rᵢ/d`
  have hg : ∀ i, g i = φ (q i) + φ (r i) / φ d := by
    intro i
    have hqd0 : qd i ≠ 0 := by rintro h0; rw [hqd i, h0, mul_zero] at hd; exact hd rfl
    have hqd' : φ (qd i) ≠ 0 := RatFunc.algebraMap_ne_zero hqd0
    have hden : φ (g i).denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have E1 := congrArg φ (hdiv i)
    have E2 := congrArg φ (hqd i)
    simp only [map_add, map_mul] at E1 E2
    conv_lhs => rw [← RatFunc.num_div_denom (g i)]
    rw [show φ (q i) + φ (r i) / φ d = (φ (q i) * φ d + φ (r i)) / φ d by
      rw [add_div, mul_div_cancel_right₀ _ hd'], div_eq_div_iff hden hd']
    linear_combination φ (g i).denom * E1 + φ (g i).num * E2
  set S := ∑ i, C (c i) * r i
  set P := a * (𝒟 η) p + b * p
  set Q := ∑ i, C (c i) * q i
  have hrhs : ∑ i, algebraMap k (RatFunc k) (c i) * g i = φ Q + φ S / φ d := by
    simp only [hg, Q, S, map_sum, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlhs : φ a * (Δ η) (φ p) + φ b * φ p = φ P := by
    rw [monomialDerivation_algebraMap_eq_implicitDeriv]; simp only [P, map_add, map_mul]
  rw [hlhs, hrhs]
  constructor
  · rintro ⟨hc, he⟩
    -- `d·(P − Q) = S` with `deg S < deg d`
    have hdS : d * (P - Q) = S := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [map_mul, map_sub, he]; field_simp; ring
    have hS : S = 0 := by
      by_cases hd0 : d.natDegree = 0
      · have : ∀ i, r i = 0 := fun i => (hr i).resolve_right (by omega)
        simp only [S, this, mul_zero, Finset.sum_const_zero]
      · exact eq_zero_of_dvd_degree_lt' ⟨_, hdS.symm⟩
          (degree_sum_C_mul_lt c r hr (Nat.pos_of_ne_zero hd0))
    refine ⟨hc, hS, ?_⟩
    rw [hS, mul_eq_zero] at hdS
    exact sub_eq_zero.mp (hdS.resolve_left hd)
  · rintro ⟨hc, hS, he⟩
    exact ⟨hc, by rw [he, hS, map_zero, zero_div, add_zero]⟩

/-! ## Divide by `gcd(a, b)` (p.231) -/

omit [CharZero k] in
/-- **The divide-by-`g` stage.** -/
theorem divGcd_sound (η a b : k[X]) (ha : a ≠ 0) (G : GcdEv k) (hG : G.Check a b) {m : ℕ}
    (q sq tq : Fin m → k[X]) (hq : ∀ i, q i = G.g * sq i + tq i)
    (ht : ∀ i, tq i = 0 ∨ (tq i).natDegree < G.g.natDegree) (n : ℤ) (c : Fin m → k) (p : k[X]) :
    PolyParamRdeSol η a b q n c p ↔
      ∑ i, C (c i) * tq i = 0 ∧ PolyParamRdeSol η G.qa G.qb sq n c p := by
  obtain ⟨h1, h2, -⟩ := hG
  have hg0 : G.g ≠ 0 := by rintro h0; rw [h1, h0, zero_mul] at ha; exact ha rfl
  have hsum : ∑ i, C (c i) * q i = G.g * ∑ i, C (c i) * sq i + ∑ i, C (c i) * tq i := by
    simp only [hq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hlhs : a * (𝒟 η) p + b * p = G.g * (G.qa * (𝒟 η) p + G.qb * p) := by rw [h1, h2]; ring
  constructor
  · rintro ⟨hc, hpn, he⟩
    rw [hlhs, hsum] at he
    have hdT : G.g * (G.qa * (𝒟 η) p + G.qb * p - ∑ i, C (c i) * sq i) = ∑ i, C (c i) * tq i := by
      linear_combination he
    have hT : ∑ i, C (c i) * tq i = 0 := by
      by_cases hgd : G.g.natDegree = 0
      · have : ∀ i, tq i = 0 := fun i => (ht i).resolve_right (by omega)
        simp only [this, mul_zero, Finset.sum_const_zero]
      · exact eq_zero_of_dvd_degree_lt' ⟨_, hdT.symm⟩
          (degree_sum_C_mul_lt c tq ht (Nat.pos_of_ne_zero hgd))
    refine ⟨hT, hc, hpn, ?_⟩
    rw [hT, mul_eq_zero] at hdT
    exact sub_eq_zero.mp (hdT.resolve_left hg0)
  · rintro ⟨hT, hc, hpn, he⟩
    exact ⟨hc, hpn, by rw [hlhs, hsum, he, hT, add_zero]⟩

/-! ## One parametric SPDE step (Thm 7.1.2, p.230) -/

omit [CharZero k] in
/-- **Parametric SPDE step (Thm 7.1.2, p.230; ParSPDE, p.231)**, bounded, with
`T (c, p) = (c, a·p + Σ cᵢ rᵢ)`. -/
theorem parSpde_sound (η a b : k[X]) (ha : 0 < a.natDegree) (s t : k[X])
    (hst : s * a + t * b = 1) {m : ℕ} (q r z : Fin m → k[X])
    (hqr : ∀ i, q i = a * z i + b * r i) (hr : ∀ i, r i = 0 ∨ (r i).natDegree < a.natDegree)
    (n : ℤ) :
    PSoundBounded (fun x : (Fin m → k) × k[X] => PolyParamRdeSol η a b q n x.1 x.2)
      (fun x => ∃ n', PolyParamRdeSol η a b q n' x.1 x.2)
      (fun x : (Fin m → k) × k[X] =>
        PolyParamRdeSol η a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i)) (n - a.natDegree) x.1 x.2)
      (fun x => ∃ n', PolyParamRdeSol η a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i)) n' x.1 x.2)
      (fun x => (x.1, a * x.2 + ∑ i, C (x.1 i) * r i)) := by
  have ha0 : a ≠ 0 := ne_zero_of_natDegree_gt ha
  -- the right sides, split
  have hQ : ∀ c : Fin m → k, ∑ i, C (c i) * q i =
      a * ∑ i, C (c i) * z i + b * ∑ i, C (c i) * r i := fun c => by
    simp only [hqr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have hZ : ∀ c : Fin m → k, IsConstVec c → ∑ i, C (c i) * (z i - (𝒟 η) (r i)) =
      ∑ i, C (c i) * z i - (𝒟 η) (∑ i, C (c i) * r i) := fun c hc => by
    rw [implicitDeriv_sum_const η c hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the algebra of Thm 7.1.2: for `q₀ = a·p + R`, the two equations are equivalent
  have key : ∀ (c : Fin m → k), IsConstVec c → ∀ p : k[X],
      (a * (𝒟 η) (a * p + ∑ i, C (c i) * r i) + b * (a * p + ∑ i, C (c i) * r i) =
        ∑ i, C (c i) * q i ↔
      a * (𝒟 η) p + (b + (𝒟 η) a) * p = ∑ i, C (c i) * (z i - (𝒟 η) (r i))) := by
    intro c hc p
    rw [hQ c, hZ c hc, map_add, implicitDeriv_mul]
    constructor
    · intro H; apply mul_left_cancel₀ ha0; linear_combination H
    · intro H; linear_combination a * H
  refine ⟨?_, ?_⟩
  · rintro ⟨c, q₀⟩ ⟨hc, hqn, he⟩
    dsimp only at hc hqn he ⊢
    -- `a ∣ q₀ − R` (coprime), and the degree drops by `deg a`
    set R := ∑ i, C (c i) * r i
    have hdiv : a ∣ q₀ - R := by
      have hcop : IsCoprime a b := ⟨s, t, hst⟩
      refine hcop.dvd_of_dvd_mul_left ⟨∑ i, C (c i) * z i - (𝒟 η) q₀, ?_⟩
      have := he
      rw [hQ c] at this
      linear_combination this
    obtain ⟨p, hp⟩ := hdiv
    have hq₀ : q₀ = a * p + R := by linear_combination hp
    refine ⟨(c, p), ⟨hc, ?_, (key c hc p).mp (hq₀ ▸ he)⟩, by rw [hq₀]⟩
    have hRlt : R.degree < a.degree := degree_sum_C_mul_lt c r hr ha
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · right
      show (p.natDegree : ℤ) ≤ n - a.natDegree
      have hap : (a * p).natDegree = a.natDegree + p.natDegree := natDegree_mul ha0 hp0
      have hlt : R.degree < (a * p).degree := by
        refine hRlt.trans_le ?_
        rw [degree_mul, degree_eq_natDegree ha0, degree_eq_natDegree hp0]
        exact_mod_cast Nat.le_add_right _ _
      have hqd : q₀.natDegree = (a * p).natDegree := by
        rw [hq₀, natDegree_add_eq_left_of_degree_lt hlt]
      rcases hqn with h0 | hqn
      · exfalso
        rw [h0] at hq₀
        have : (a * p).degree = (-R).degree := by rw [eq_neg_of_add_eq_zero_left hq₀.symm]
        rw [degree_neg] at this
        exact absurd (this ▸ hlt) (lt_irrefl _)
      · omega
  · rintro ⟨c, p⟩ ⟨n', hc, -, he⟩
    dsimp only at hc he ⊢
    exact ⟨(a * p + ∑ i, C (c i) * r i).natDegree, hc, Or.inr le_rfl, (key c hc p).mpr he⟩

/-! ## The limited-integration bound (Cor. 7.2.1(ii), p.247), primitive case -/

omit [CharZero k] in
/-- For a primitive monomial, `deg 𝒟x ≤ deg x`. -/
theorem degree_implicitDeriv_C_le (η₀ : k) (x : k[X]) : ((𝒟 (C η₀)) x).degree ≤ x.degree := by
  rw [degree_le_iff_coeff_zero]
  intro j hj
  rw [coeff_implicitDeriv_C, coeff_eq_zero_of_degree_lt hj,
    coeff_eq_zero_of_degree_lt (hj.trans (by exact_mod_cast Nat.lt_succ_self j))]
  simp

/-- **The leading terms of `𝒟P`** (primitive, `η₀` not a derivative): for `deg P = e ≥ 1`,
`𝒟P ≠ 0` and `deg 𝒟P ≥ e − 1`. If the top coefficient `a` of `P` is a constant and the
coefficient of `t^{e−1}` in `𝒟P` vanished, `η₀ = (−P_{e−1}/(e·a))′`. -/
theorem implicitDeriv_C_natDegree_ge (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (P : k[X]) (hP : P ≠ 0)
    (he : 1 ≤ P.natDegree) :
    (𝒟 (C η₀)) P ≠ 0 ∧ P.natDegree - 1 ≤ ((𝒟 (C η₀)) P).natDegree := by
  set e := P.natDegree
  have ha : P.coeff e ≠ 0 := leadingCoeff_ne_zero.mpr hP
  by_cases ha' : (P.coeff e)′ = 0
  · have hc : ((𝒟 (C η₀)) P).coeff (e - 1) ≠ 0 := by
      rw [coeff_implicitDeriv_C, show e - 1 + 1 = e by omega]
      intro h0
      have hne : (P.coeff e * ((e - 1 : ℕ) + 1 : k)) ≠ 0 := mul_ne_zero ha (by
        rw [show ((e - 1 : ℕ) : k) + 1 = (e : k) by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel he]]
        exact_mod_cast (by omega : e ≠ 0))
      set w := P.coeff e * ((e - 1 : ℕ) + 1 : k)
      have hw : w′ = 0 := by
        simp only [w, Derivation.leibniz, ha', smul_eq_mul]
        simp
      have hwinv : (w⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hw, smul_zero]
      apply hη₀ (-(P.coeff (e - 1)) * w⁻¹)
      rw [Derivation.leibniz, hwinv, smul_zero, zero_add, smul_eq_mul, map_neg]
      field_simp
      linear_combination -h0
    exact ⟨fun h0 => hc (by rw [h0, coeff_zero]), le_natDegree_of_ne_zero hc⟩
  · have hc : ((𝒟 (C η₀)) P).coeff e ≠ 0 := by
      rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self e)]
      simpa using ha'
    exact ⟨fun h0 => hc (by rw [h0, coeff_zero]), (Nat.sub_le _ _).trans (le_natDegree_of_ne_zero hc)⟩

omit [CharZero k] [Differential k] in
/-- A constant combination of elements of `intDegree ≤ B` is `0` or has `intDegree ≤ B`. -/
theorem intDegree_sum_le {m : ℕ} (c : Fin m → k) (g : Fin m → RatFunc k) (B : ℤ)
    (hg : ∀ i, g i ≠ 0 → (g i).intDegree ≤ B) :
    (∑ i, algebraMap k (RatFunc k) (c i) * g i) = 0 ∨
      (∑ i, algebraMap k (RatFunc k) (c i) * g i).intDegree ≤ B := by
  have key : ∀ s : Finset (Fin m), (∑ i ∈ s, algebraMap k (RatFunc k) (c i) * g i) = 0 ∨
      (∑ i ∈ s, algebraMap k (RatFunc k) (c i) * g i).intDegree ≤ B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      set y := ∑ i ∈ s, algebraMap k (RatFunc k) (c i) * g i
      set x := algebraMap k (RatFunc k) (c j) * g j
      have hx : x = 0 ∨ x.intDegree ≤ B := by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have hc : algebraMap k (RatFunc k) (c j) ≠ 0 := left_ne_zero_of_mul hx0
          have hgj : g j ≠ 0 := right_ne_zero_of_mul hx0
          rw [RatFunc.intDegree_mul hc hgj, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C, zero_add]
          exact hg j hgj
      by_cases hxy : x + y = 0
      · exact Or.inl hxy
      right
      rcases ih with hy | hy
      · rw [hy, add_zero]; exact hx.resolve_left (fun h0 => hxy (by rw [h0, hy, add_zero]))
      · rcases hx with hx | hx
        · rw [hx, zero_add]; exact hy
        by_cases hy0 : y = 0
        · rw [hy0, add_zero]; exact hx
        exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)
  exact key Finset.univ

/-- **The limited-integration bound (Cor. 7.2.1(ii), p.247; LimitedIntegrateReduce, p.248)**,
primitive case (`δ = 0`, no special polynomials, so `h_s = 1`). Every polynomial solution `p` of
`h·Dp − Dh·p = Σ cᵢ·(h²·gᵢ)` has `deg p ≤ deg h + max(0, 1 − μ)`, where `μ` is **any** lower bound
for `ν∞` of the nonzero `gᵢ`. No oracle.

Proof: write `p = h·P + R` (`deg R < deg h`). Then `h·Dp − Dh·p = h²·DP + (h·DR − Dh·R)`, whose
second part has degree `< 2 deg h`. If `e = deg p − deg h ≥ 1`, `deg DP ≥ e − 1`
(`implicitDeriv_C_natDegree_ge`), so `ν∞(Σ cᵢgᵢ) = −deg DP ≤ 1 − e`; with `ν∞ ≥ μ`, `e ≤ 1 − μ`. -/
theorem limIntBound_sound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (h : k[X]) (hh : h ≠ 0)
    {m : ℕ} (g : Fin m → RatFunc k) (μ : ℤ)
    (hμ : ∀ i, g i ≠ 0 → μ ≤ ((g i).denom.natDegree : ℤ) - (g i).num.natDegree)
    (c : Fin m → k) (p : k[X])
    (hp : PolyParamRdeSolR (C η₀) h (-(𝒟 (C η₀)) h) (fun i => φ (h ^ 2) * g i) c p) :
    p = 0 ∨ (p.natDegree : ℤ) ≤ h.natDegree + max 0 (1 - μ) := by
  obtain ⟨-, he⟩ := hp
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  by_cases hle : p.natDegree ≤ h.natDegree
  · have := le_max_left 0 (1 - μ); omega
  push_neg at hle
  set dh := h.natDegree
  set dp := p.natDegree
  -- the quotient
  set P := p / h
  set R := p % h
  have hpPR : p = h * P + R := (EuclideanDomain.div_add_mod p h).symm
  have hR : R.degree < h.degree := degree_mod_lt p hh
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hpPR
    have : p.degree < h.degree := hpPR ▸ hR
    rw [degree_eq_natDegree hp0, degree_eq_natDegree hh] at this
    exact absurd (by exact_mod_cast this : dp < dh) (by omega)
  have hhP : (h * P).degree = (dh + P.natDegree : ℕ) := by
    rw [degree_mul, degree_eq_natDegree hh, degree_eq_natDegree hP0]; rfl
  have hdp : dp = dh + P.natDegree := by
    have hlt : R.degree < (h * P).degree := by
      refine hR.trans_le ?_
      rw [hhP, degree_eq_natDegree hh]; exact_mod_cast Nat.le_add_right _ _
    have := natDegree_add_eq_left_of_degree_lt hlt
    rw [← hpPR] at this
    rw [show dp = p.natDegree from rfl, this, natDegree_mul hh hP0]
  have he1 : 1 ≤ P.natDegree := by omega
  obtain ⟨hDP0, hDP⟩ := implicitDeriv_C_natDegree_ge η₀ hη₀ P hP0 he1
  -- the numerator `N = h·Dp − Dh·p = h²·DP + NR`
  set NR := h * (𝒟 (C η₀)) R - (𝒟 (C η₀)) h * R
  have hN : h * (𝒟 (C η₀)) p + (-(𝒟 (C η₀)) h) * p = h ^ 2 * (𝒟 (C η₀)) P + NR := by
    rw [hpPR, map_add, implicitDeriv_mul]; ring
  have hhd : h.degree = (dh : WithBot ℕ) := degree_eq_natDegree hh
  have hR' : R.degree < dh := hhd ▸ hR
  have h2dh : (dh : WithBot ℕ) + dh = (2 * dh : ℕ) := by norm_cast; ring
  have hNR : NR.degree < (2 * dh : ℕ) := by
    have h1 : (h * (𝒟 (C η₀)) R).degree < (2 * dh : ℕ) := by
      calc (h * (𝒟 (C η₀)) R).degree ≤ h.degree + ((𝒟 (C η₀)) R).degree := degree_mul_le _ _
        _ ≤ dh + R.degree := by rw [hhd]; gcongr; exact degree_implicitDeriv_C_le η₀ R
        _ < dh + dh := WithBot.add_lt_add_left WithBot.coe_ne_bot hR'
        _ = (2 * dh : ℕ) := h2dh
    have h2 : ((𝒟 (C η₀)) h * R).degree < (2 * dh : ℕ) := by
      calc ((𝒟 (C η₀)) h * R).degree ≤ ((𝒟 (C η₀)) h).degree + R.degree := degree_mul_le _ _
        _ ≤ dh + R.degree := by gcongr; exact hhd ▸ degree_implicitDeriv_C_le η₀ h
        _ < dh + dh := WithBot.add_lt_add_left WithBot.coe_ne_bot hR'
        _ = (2 * dh : ℕ) := h2dh
    exact (degree_sub_le _ _).trans_lt (max_lt h1 h2)
  have hh2 : (h ^ 2 * (𝒟 (C η₀)) P).degree = (2 * dh + ((𝒟 (C η₀)) P).natDegree : ℕ) := by
    rw [degree_mul, degree_pow, hhd, degree_eq_natDegree hDP0]
    norm_cast
  have hsum : (h ^ 2 * (𝒟 (C η₀)) P + NR).degree = (2 * dh + ((𝒟 (C η₀)) P).natDegree : ℕ) := by
    rw [degree_add_eq_left_of_degree_lt (hNR.trans_le (by
      rw [hh2]; exact_mod_cast Nat.le_add_right (2 * dh) _)), hh2]
  have hNdeg := natDegree_eq_of_degree_eq_some hsum
  have hN0 : h ^ 2 * (𝒟 (C η₀)) P + NR ≠ 0 := fun h0 => by
    rw [h0, degree_zero] at hsum; exact WithBot.bot_ne_coe hsum
  -- the right side: `φ(h²)·G`
  set G := ∑ i, algebraMap k (RatFunc k) (c i) * g i
  have hrhs : ∑ i, algebraMap k (RatFunc k) (c i) * (φ (h ^ 2) * g i) = φ (h ^ 2) * G := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hlhs : φ h * (Δ (C η₀)) (φ p) + φ (-(𝒟 (C η₀)) h) * φ p =
      φ (h ^ 2 * (𝒟 (C η₀)) P + NR) := by
    rw [monomialDerivation_algebraMap_eq_implicitDeriv, ← hN]; simp only [map_add, map_mul]
  rw [hlhs, hrhs] at he
  have hh2' : φ (h ^ 2) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ hh)
  have hG : G = φ (h ^ 2 * (𝒟 (C η₀)) P + NR) / φ (h ^ 2) := by rw [he, mul_div_cancel_left₀ _ hh2']
  have hG0 : G ≠ 0 := by
    rw [hG]; exact div_ne_zero (RatFunc.algebraMap_ne_zero hN0) hh2'
  have hGdeg : G.intDegree = ((𝒟 (C η₀)) P).natDegree := by
    rw [hG, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hN0) hh2',
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, hNdeg, natDegree_pow]
    push_cast; ring
  have hGle : G.intDegree ≤ -μ := by
    refine (intDegree_sum_le c g (-μ) fun i hi => ?_).resolve_left hG0
    have := hμ i hi
    simp only [RatFunc.intDegree]; omega
  have := le_max_right 0 (1 - μ)
  omega

end Risch.Rde
