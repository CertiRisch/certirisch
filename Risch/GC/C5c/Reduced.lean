import Risch.GC.C5c.RiemannIneq

/-!
# ADR 0065 C5c-2, L2: principal divisors have degree 0; reduced representatives (§19.7 L2, `exists_reducedC`)

**Degree 0** (`deg_divOf`). If `deg div z = d > 0`, then `ℓ(k·div z) ≥ k·d + 1 − g` by Riemann (L1), while
`y ↦ z^k·y` embeds `L(k·div z)` in `L(0)`; for `k > ℓ(0) + g` that is impossible. For `d < 0` use `1/z`.

**Reduced representatives** (`exists_reducedC`, Hess's maximal-`r` argument as class P's `exists_reducedP`): for a
place `A` and a divisor `D`, the `r` with `L(D − r·A) ≠ 0` are bounded above (degree 0 of principal divisors) and exist
(Riemann); at the largest such `r`, with `z ∈ L(D − r·A)` nonzero, `E = D − r·A + div z` is reduced along `A` and
`D = E + r·A + div(1/z)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

/-! ## Divisors of powers and inverses -/

lemma val_pow (P : K.Place C) (a : FF C) (k : ℕ) : K.Place.val C P (a ^ k) = K.Place.val C P a ^ k := by
  rcases P with v | w
  · exact map_pow _ _ _
  · change w.1.valuation (FF C.atInf) (K.phiInf C (a ^ k)) = (w.1.valuation (FF C.atInf) (K.phiInf C a)) ^ k
    rw [map_pow, map_pow]

/-- A divisor matching the valuations of `a` is `div a`. -/
lemma divOf_eq {a : FF C} (ha : a ≠ 0) {D : K.Divisor C}
    (h : ∀ P, K.Place.val C P a = WithZero.exp (-(D P))) : divOf C a ha = D := by
  ext P
  have := (val_divOf ha P).symm.trans (h P)
  exact neg_inj.1 (WithZero.exp_injective this)

lemma divOf_inv_pow {z : FF C} (hz : z ≠ 0) (k : ℕ) :
    divOf C (z ^ k)⁻¹ (inv_ne_zero (pow_ne_zero k hz)) = -((k : ℤ) • divOf C z hz) := by
  refine divOf_eq _ fun P => ?_
  rw [val_inv, val_pow, val_divOf hz P, Finsupp.neg_apply, Finsupp.smul_apply, neg_neg, ← WithZero.exp_nsmul,
    ← WithZero.exp_neg, smul_eq_mul, nsmul_eq_mul]
  congr 1
  ring

lemma divOf_inv {z : FF C} (hz : z ≠ 0) : divOf C z⁻¹ (inv_ne_zero hz) = -divOf C z hz := by
  refine divOf_eq _ fun P => ?_
  rw [val_inv, val_divOf hz P, Finsupp.neg_apply, neg_neg, ← WithZero.exp_neg, neg_neg]

lemma deg_neg (D : K.Divisor C) : Divisor.deg C (-D) = -Divisor.deg C D := by
  have := deg_sub 0 D
  rwa [zero_sub, deg_zero, zero_sub] at this

lemma deg_nonneg {D : K.Divisor C} (hD : 0 ≤ D) : 0 ≤ Divisor.deg C D := by
  unfold Divisor.deg Finsupp.sum
  exact Finset.sum_nonneg fun P _ => mul_nonneg (hD P) (Nat.cast_nonneg _)

section Accept

variable {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- A nonzero element of `L(D)` when `ℓ(D) ≥ 1`. -/
lemma exists_ne_zero_of_finrank {D : K.Divisor C} (h : 1 ≤ Module.finrank F (K.LSub C D)) :
    ∃ z ∈ K.LSub C D, z ≠ 0 := by
  by_contra hne
  push Not at hne
  have : K.LSub C D = ⊥ := (Submodule.eq_bot_iff _).2 hne
  rw [this, finrank_bot] at h
  omega

lemma deg_divOf_le (hA : AC.checkAccept C B mc Bi mci δ = true) {z : FF C} (hz : z ≠ 0) :
    Divisor.deg C (divOf C z hz) ≤ 0 := by
  by_contra hd
  push Not at hd
  set N := Module.finrank F (K.LSub C 0)
  set k : ℕ := N + genusC δ + 1
  have hw : (z ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k hz)
  have h1 := ell_sub_div_le hA 0 hw
  rw [divOf_inv_pow hz k, zero_sub, neg_neg] at h1
  have h2 := riemannC hA ((k : ℤ) • divOf C z hz)
  rw [deg_zsmul] at h2
  have : (k : ℤ) ≤ k * Divisor.deg C (divOf C z hz) := le_mul_of_one_le_right (by positivity) hd
  have h1' : (Module.finrank F (K.LSub C ((k : ℤ) • divOf C z hz)) : ℤ) ≤ N := by exact_mod_cast h1
  have hk : (k : ℤ) = N + genusC δ + 1 := by push_cast [k]; ring
  nlinarith

/-- **Principal divisors have degree 0** (on an accepted curve). -/
theorem deg_divOf (hA : AC.checkAccept C B mc Bi mci δ = true) {z : FF C} (hz : z ≠ 0) :
    Divisor.deg C (divOf C z hz) = 0 := by
  refine le_antisymm (deg_divOf_le hA hz) ?_
  have := deg_divOf_le hA (inv_ne_zero hz)
  rw [divOf_inv hz, deg_neg] at this
  linarith

/-- A divisor with a nonzero element in its `L` has degree `≥ 0`. -/
lemma deg_nonneg_of_mem (hA : AC.checkAccept C B mc Bi mci δ = true) {X : K.Divisor C} {z : FF C} (hz0 : z ≠ 0)
    (hz : z ∈ K.LSpace C X) : 0 ≤ Divisor.deg C X := by
  have hle : 0 ≤ X + divOf C z hz0 := fun P => by
    have h := hz P
    rw [val_divOf hz0 P, WithZero.exp_le_exp] at h
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    omega
  have := deg_nonneg hle
  rwa [deg_add, deg_divOf hA hz0, add_zero] at this

/-- Every place has degree `≥ 1`. -/
lemma one_le_placeDeg (P : K.Place C) : 1 ≤ placeDeg C P := by
  rcases P with v | w
  · have : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (K.OC C ⧸ v.asIdeal) := Ideal.Quotient.field _
    exact Module.finrank_pos
  · have : w.1.asIdeal.IsMaximal := w.1.isMaximal
    let _ : Field (K.OC C.atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field _
    exact Module.finrank_pos

/-! ## L2 -/

/-- **L2 (`exists_reducedC`).** For a place `A` and a divisor `D`: `D = E + r·A + div a` with `E` reduced along
`A` (`E ≥ 0`, `L(E − A) = 0`). -/
theorem exists_reducedC (hA : AC.checkAccept C B mc Bi mci δ = true) (A : K.Place C) (Dv : K.Divisor C) :
    ∃ (E : K.Divisor C) (r : ℤ) (a : FF C), K.IsReducedAlong C A E ∧
      K.PrincipalRel C Dv (E + r • Finsupp.single A 1) a := by
  classical
  let S : ℤ → Prop := fun r => ∃ z : FF C, z ≠ 0 ∧ z ∈ K.LSpace C (Dv - r • Finsupp.single A 1)
  have hcA : 1 ≤ (placeDeg C A : ℤ) := by exact_mod_cast one_le_placeDeg A
  have hdeg : ∀ r : ℤ, Divisor.deg C (Dv - r • Finsupp.single A 1) = Divisor.deg C Dv - r * placeDeg C A := by
    intro r
    rw [deg_sub, deg_zsmul, deg_single, one_mul]
  -- bounded above
  have hbdd : ∃ b : ℤ, ∀ r, S r → r ≤ b := by
    refine ⟨max 0 (Divisor.deg C Dv), fun r ⟨z, hz0, hz⟩ => ?_⟩
    have h := deg_nonneg_of_mem hA hz0 hz
    rw [hdeg] at h
    rcases le_or_gt r 0 with hr | hr
    · exact hr.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
  -- nonempty
  have hne : ∃ r, S r := by
    set g : ℤ := (genusC δ : ℤ)
    set r₁ : ℤ := -(|Divisor.deg C Dv| + g)
    refine ⟨r₁, ?_⟩
    have hR := riemannC hA (Dv - r₁ • Finsupp.single A 1)
    rw [hdeg] at hR
    have : 1 ≤ Module.finrank F (K.LSub C (Dv - r₁ • Finsupp.single A 1)) := by
      have : 0 ≤ g := Nat.cast_nonneg _
      have h1 := le_abs_self (Divisor.deg C Dv)
      have h2 := neg_abs_le (Divisor.deg C Dv)
      have h3 : -r₁ * (placeDeg C A : ℤ) ≥ -r₁ := by
        have : 0 ≤ -r₁ := by have := abs_nonneg (Divisor.deg C Dv); omega
        nlinarith
      have : (1 : ℤ) ≤ Module.finrank F (K.LSub C (Dv - r₁ • Finsupp.single A 1)) := by linarith
      exact_mod_cast this
    obtain ⟨z, hz, hz0⟩ := exists_ne_zero_of_finrank this
    exact ⟨z, hz0, hz⟩
  obtain ⟨r₀, hr₀, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  obtain ⟨z, hz0, hz⟩ := hr₀
  set divZ := divOf C z hz0
  have hlogz : ∀ q, -divZ q ≤ (Dv - r₀ • Finsupp.single A 1 : K.Divisor C) q := fun q => by
    have h := hz q
    rwa [val_divOf hz0 q, WithZero.exp_le_exp] at h
  refine ⟨Dv - r₀ • Finsupp.single A 1 + divZ, r₀, z⁻¹, ⟨?_, ?_⟩, inv_ne_zero hz0, fun q => ?_⟩
  · -- `E ≥ 0`
    intro q
    have := hlogz q
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    linarith
  · -- `L(E − A) = 0`
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨fun q => ?_, fun w hw => ?_⟩
    · rcases q with v | w' <;> simp [K.Place.val]
    · by_contra hw0
      have hS : S (r₀ + 1) := by
        refine ⟨w * z, mul_ne_zero hw0 hz0, fun q => ?_⟩
        rw [Place.val_mul, val_divOf hz0 q]
        have h1 := hw q
        calc K.Place.val C q w * WithZero.exp (-divZ q)
            ≤ WithZero.exp ((Dv - r₀ • Finsupp.single A 1 + divZ - Finsupp.single A 1 : K.Divisor C) q) *
                WithZero.exp (-divZ q) := by gcongr
          _ = WithZero.exp ((Dv - (r₀ + 1) • Finsupp.single A 1 : K.Divisor C) q) := by
              rw [← WithZero.exp_add]
              congr 1
              simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.smul_apply,
                smul_eq_mul]
              ring
      have := hmax _ hS
      omega
  · -- `D = E + r·A + div(1/z)`
    rw [val_inv, val_divOf hz0 q, ← WithZero.exp_neg]
    congr 1
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
    ring

/-- `PrincipalRel C D E a` says `div a = D − E`. -/
lemma divOf_of_principalRel {D E : K.Divisor C} {a : FF C} (h : K.PrincipalRel C D E a) :
    divOf C a h.1 = D - E :=
  divOf_eq h.1 fun P => by rw [h.2 P, Finsupp.sub_apply, neg_sub]

lemma eq_zero_of_deg_eq_zero {E : K.Divisor C} (hE : 0 ≤ E) (hd : Divisor.deg C E = 0) : E = 0 := by
  classical
  unfold Divisor.deg Finsupp.sum at hd
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => mul_nonneg (hE P) (Nat.cast_nonneg _)).1 hd
  ext P
  by_cases hP : P ∈ E.support
  · have := h P hP
    have hc : (1 : ℤ) ≤ placeDeg C P := by exact_mod_cast one_le_placeDeg P
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · omega
  · exact Finsupp.notMem_support_iff.1 hP

/-- **L2 with the degree bound** (§19.7): for `A` of degree 1 and `deg D = 0`, either `D` is principal, or
`D ∼ E − d·A` with `E ≥ 0` reduced along `A`, `deg E = d` and `1 ≤ d ≤ g`. -/
theorem exists_reducedC_deg (hA : AC.checkAccept C B mc Bi mci δ = true) (A : K.Place C)
    (hA1 : placeDeg C A = 1) (D : K.Divisor C) (hD : Divisor.deg C D = 0) :
    (∃ a, K.PrincipalRel C D 0 a) ∨
      ∃ (E : K.Divisor C) (d : ℕ) (a : FF C), K.IsReducedAlong C A E ∧ 1 ≤ d ∧ d ≤ genusC δ ∧
        Divisor.deg C E = d ∧ K.PrincipalRel C D (E - (d : ℤ) • Finsupp.single A 1) a := by
  obtain ⟨E, r, a, hred, hrel⟩ := exists_reducedC hA A D
  have hdiv := divOf_of_principalRel hrel
  have h0 := deg_divOf hA hrel.1
  rw [hdiv, deg_sub, deg_add, deg_zsmul, deg_single, hA1, hD] at h0
  push_cast at h0
  -- `deg E = −r`
  have hE0 := deg_nonneg hred.1
  rcases eq_or_lt_of_le hE0 with hE | hE
  · left
    have hEz : E = 0 := eq_zero_of_deg_eq_zero hred.1 hE.symm
    have hr : r = 0 := by rw [← hE] at h0; linarith
    refine ⟨a, ?_⟩
    rw [hEz, hr, zero_smul, add_zero] at hrel
    exact hrel
  · right
    refine ⟨E, (-r).toNat, a, hred, by omega, ?_, by omega, ?_⟩
    · -- `d ≤ g`: Riemann on `E − A`, where `L(E − A) = 0`
      have hR := riemannC hA (E - Finsupp.single A 1)
      have hL : K.LSub C (E - Finsupp.single A 1) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z hz
        have : z ∈ K.LSpace C (E - Finsupp.single A 1) := hz
        rw [hred.2] at this
        exact this
      rw [hL, finrank_bot, deg_sub, deg_single, hA1] at hR
      push_cast at hR
      omega
    · have : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
      rw [this, neg_smul, sub_neg_eq_add]
      exact hrel

end Accept

end Risch.GC.C5c
