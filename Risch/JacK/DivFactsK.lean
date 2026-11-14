import Risch.JacK.Defs
import Risch.Jac.DivFacts
import Risch.Jac.Descent

/-!
# ADR 0027 T8, Step B: the divisor facts of `φ = A + B·y` with `div φ = N·X`

In a realization over an algebraically closed `K` (characteristic 0), with `div(A + B·y) = N·X`
(`X = (U, V)` a valid pair, `N ≥ 1`), the polynomial facts T8's disc analysis uses (over `K`):
* **F1** `A² − B²P = κ·U^N`, `κ ≠ 0` (the norm: at every place `q`,
  `ord_q φ + ord_{q.neg} φ = ord_q (A² − B²P)`, and the order at `∞`);
* **F2** `A(α) + B(α)V(α) = 0` at the roots `α` of `U`;
* **F3** `A`, `B` have no common root `α` of `U` with `V(α) ≠ 0` (the other branch's order is `0`).
-/

open Polynomial HahnSeries

namespace Risch.JacK

open Risch Risch.Hyp Risch.Jac Risch.Jac.Padic Risch.Tor.AJ Kinds Places CompPoly

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Differential L]
  [Algebra K L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp K L)

include hc in
lemma y_sq_Pk : R.y ^ 2 = xr R (Pk (C := K) inp) := by
  rw [R.rad, HypRealization.ev_eq, show iota inp.P = Pc (C := K) inp from rfl, Pc_eq' hc]; rfl

include hc in
/-- `phi` at the sign-changed place is `phi` of the conjugate function. -/
lemma phi_neg_AB (q : Place inp K) (A B : K[X]) :
    q.neg.phi hc R (xr R A + xr R B * R.y) = q.phi hc R (xr R A - xr R B * R.y) := by
  have h1 : q.neg.phi hc R (xr R A + xr R B * R.y) =
      Polynomial.aeval q.s A + Polynomial.aeval q.s B * (-q.yp) := by
    rw [map_add, map_mul, phi_xr, phi_xr, Place.phi_y]; rfl
  have h2 : q.phi hc R (xr R A - xr R B * R.y) =
      Polynomial.aeval q.s A - Polynomial.aeval q.s B * q.yp := by
    rw [map_sub, map_mul, phi_xr, phi_xr, Place.phi_y]
  rw [h1, h2]; ring

include hc in
/-- **The norm at a place**: `ord_q φ + ord_{q.neg} φ = ord_q (A² − B²P)`. -/
lemma order_norm (q : Place inp K) {A B : K[X]} (hφ : xr R A + xr R B * R.y ≠ 0)
    (hφ' : xr R A - xr R B * R.y ≠ 0) :
    (q.phi hc R (xr R A + xr R B * R.y)).order + (q.neg.phi hc R (xr R A + xr R B * R.y)).order =
      (q.phi hc R (xr R (A ^ 2 - B ^ 2 * Pk (C := K) inp))).order := by
  rw [phi_neg_AB hc R, ← HahnSeries.order_mul ((_root_.map_ne_zero _).2 hφ) ((_root_.map_ne_zero _).2 hφ'),
    ← map_mul]
  congr 2
  rw [map_sub, map_mul, map_pow, map_pow, ← y_sq_Pk hc R]
  ring

lemma Place.neg_neg' (q : Place inp K) : q.neg.neg = q := by
  cases q; simp [Place.neg]

lemma isUsed_neg {q : Place inp K} (hq : IsUsed hc q) : IsUsed hc q.neg := by
  rcases hq with h | ⟨p, hp, rfl⟩
  · exact Or.inr ⟨q, h, rfl⟩
  · rw [Place.neg_neg']; exact Or.inl hp

omit [IsAlgClosed K] [CharZero K] [Field L] [Differential L] [Algebra K L] in
lemma mpDivC_nonneg (U V : K[X]) (a b : K) : 0 ≤ mpDivC U V (some (a, b)) := by
  simp only [mpDivC]; split_ifs <;> positivity

/-- The order at the place `(α, b)`, `b = V(α)`, of `φ` with `div φ = N·X`. -/
lemma order_at_point {A B U V : K[X]} {N : ℕ}
    (hdiv : HasDivG hc R (xr R A + xr R B * R.y) ((N : ℤ) • mpDivC U V)) {q : Place inp K}
    (hq : IsUsed hc q) {α b : K} (hpt : ptcG q = some (α, b)) :
    (q.phi hc R (xr R A + xr R B * R.y)).order = N * mpDivC U V (some (α, b)) := by
  rw [hdiv.2 q hq, hpt]; simp

include hc in
lemma order_xr_wei {q : Place inp K} {α : K} {G : PowerSeries K} (hK : KWei inp q α G) {u : K[X]}
    (hu : u ≠ 0) : (q.phi hc R (xr R u)).order = 2 * rootMultiplicity α u := by
  have hut : taylor α u ≠ 0 := fun h0 => hu ((taylor_injective α) (by rw [h0, map_zero]))
  rw [phi_xr, hK.2.1, aeval_sq2, aeval_shift, order_sq2 (kap_ne_zero hut), order_kap_taylor hu]

lemma constantCoeff_eq_zero_of_order {H : PowerSeries K} (h : 1 ≤ (ofPowerSeries ℤ K H).order) :
    PowerSeries.constantCoeff H = 0 := by
  have := X_pow_dvd_of_order (N := 1) (by exact_mod_cast h)
  rw [pow_one] at this
  exact PowerSeries.X_dvd_iff.1 this

omit [Field L] [Differential L] [Algebra K L] in
lemma one_le_order_ofPS {H : PowerSeries K} (hH : H ≠ 0) (h0 : PowerSeries.constantCoeff H = 0) :
    1 ≤ (ofPowerSeries ℤ K H).order := by
  obtain ⟨H', rfl⟩ := PowerSeries.X_dvd_iff.2 h0
  have hH' : H' ≠ 0 := by rintro rfl; exact hH (mul_zero _)
  rw [map_mul, HahnSeries.order_mul (by simp [ofPowerSeries_X])
    ((_root_.map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective)).2 hH'), ofPowerSeries_X,
    order_single one_ne_zero]
  have := order_ofPowerSeries_nonneg H'
  linarith

include hc in
/-- **T8's divisor facts** (F1–F3). -/
theorem divisor_factsT8 (hodd : Odd (Pk (C := K) inp).natDegree) {A B U V : K[X]} (hU : U.Monic)
    (hUV : U ∣ Pk (C := K) inp - V ^ 2) {N : ℕ} (hN : 1 ≤ N)
    (hdiv : HasDivG hc R (xr R A + xr R B * R.y) ((N : ℤ) • mpDivC U V)) :
    (∃ κ : K, κ ≠ 0 ∧ A ^ 2 - B ^ 2 * Pk (C := K) inp = C κ * U ^ N) ∧
      (∀ α ∈ U.roots, A.eval α + B.eval α * V.eval α = 0) ∧
      (∀ α ∈ U.roots, V.eval α ≠ 0 → ¬(A.eval α = 0 ∧ B.eval α = 0)) := by
  classical
  set P := Pk (C := K) inp
  set Q := A ^ 2 - B ^ 2 * P with hQdef
  have hφ := hdiv.1
  have hxrQ : (xr R A + xr R B * R.y) * (xr R A - xr R B * R.y) = xr R Q := by
    rw [hQdef, map_sub, map_mul, map_pow, map_pow, ← y_sq_Pk hc R]; ring
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h; push Not at h
    exact hφ (by rw [h.1, h.2]; simp)
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hB : B = 0 := Risch.Jac.Padic.parity hodd (by rw [← hQdef, h0, natDegree_zero])
    have hA : A = 0 := by
      rw [hQdef, hB] at h0; simpa using h0
    rcases hAB with h | h
    · exact h hA
    · exact h hB
  have hφ' : xr R A - xr R B * R.y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hxrQ
    exact hQ0 ((xr_injective R) (hxrQ.symm.trans (map_zero _).symm))
  have hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = P.eval α := by
    intro α hα
    obtain ⟨w, hw⟩ := hUV
    have := congrArg (eval α) hw
    rw [eval_sub, eval_pow, eval_mul, (mem_roots hU.ne_zero).1 hα, zero_mul, sub_eq_zero] at this
    exact this.symm
  -- the multiplicities of `Q`
  have hmult : ∀ α ∈ U.roots, N * rootMultiplicity α U ≤ rootMultiplicity α Q := by
    intro α hα
    have hUα : U.eval α = 0 := (mem_roots hU.ne_zero).1 hα
    by_cases hP : P.eval α = 0
    · have hV : V.eval α = 0 := by
        have := hroot α hα; rw [hP] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
      have hK : KWei inp (place2 hc α hP) α _ := ⟨hP, rfl, rfl, sqrtPS_constantCoeff _ _⟩
      have hq : IsUsed hc (place2 hc α hP) := Or.inl (Or.inr (Or.inl ⟨α, hP, rfl⟩))
      have hn := order_norm hc R (place2 hc α hP) hφ hφ'
      rw [order_at_point hc R hdiv hq (ptcG_wei hK),
        order_at_point hc R hdiv (isUsed_neg hc hq) (ptcG_wei (kwei_neg hK)),
        order_xr_wei hc R hK hQ0] at hn
      simp only [mpDivC, hUα, hV, and_self, if_true] at hn
      push_cast at hn
      omega
    · have hb := hroot α hα
      obtain ⟨q, G, hq, hK, hG0⟩ := exists_ord_place hc hP hb
      have hn := order_norm hc R q hφ hφ'
      rw [order_at_point hc R hdiv hq (by rw [ptcG_ord hK, hG0]), order_xr_ord hc R hK hQ0] at hn
      have hneg := mpDivC_nonneg U V α (-(V.eval α))
      have hneg' := hdiv.2 _ (isUsed_neg hc hq)
      have hpt : ptcG q.neg = some (α, -(V.eval α)) := by
        rw [ptcG_ord (kord_neg hK), map_neg, hG0]
      rw [hpt] at hneg'
      simp only [Pi.smul_apply, smul_eq_mul] at hneg'
      rw [hneg'] at hn
      have hfirst : mpDivC U V (some (α, V.eval α)) = rootMultiplicity α U := by
        simp [mpDivC, hUα]
      rw [hfirst] at hn
      have : (0 : ℤ) ≤ N * mpDivC U V (some (α, -(V.eval α))) := by positivity
      zify
      linarith
  -- F1
  have hdegQ : Q.natDegree = N * U.natDegree := by
    have hK3 : KInf inp (place3 (C := K) hc) _ := ⟨rfl, rfl, sqrtPS_constantCoeff _ _⟩
    have hu3 : IsUsed hc (place3 (C := K) hc) := Or.inl (Or.inr (Or.inr (Or.inl ⟨hodd, rfl⟩)))
    have h1 := hdiv.2 _ hu3
    rw [order_inf_AB hc R hodd hAB, ptcG_inf hK3] at h1
    simp only [Pi.smul_apply, mpDivC, smul_eq_mul] at h1
    push_cast at h1
    have : (Q.natDegree : ℤ) = N * U.natDegree := by linarith
    exact_mod_cast this
  have hdvd : U ^ N ∣ Q := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hU.ne_zero) hQ0, roots_pow,
      Multiset.le_iff_count]
    intro α
    rw [Multiset.count_nsmul, count_roots, count_roots]
    by_cases hα : α ∈ U.roots
    · exact hmult α hα
    · rw [rootMultiplicity_eq_zero (fun h => hα ((mem_roots hU.ne_zero).2 h)), mul_zero]
      exact Nat.zero_le _
  obtain ⟨S, hS⟩ := hdvd
  have hS0 : S ≠ 0 := by rintro rfl; rw [mul_zero] at hS; exact hQ0 hS
  have hSdeg : S.natDegree = 0 := by
    have := congrArg natDegree hS
    rw [natDegree_mul (pow_ne_zero _ hU.ne_zero) hS0, natDegree_pow, hdegQ] at this
    exact Nat.le_zero.1 (by linarith)
  refine ⟨⟨S.coeff 0, fun h0 => hS0 (by rw [eq_C_of_natDegree_eq_zero hSdeg, h0, C_0]), ?_⟩, ?_, ?_⟩
  · rw [hS, mul_comm, ← eq_C_of_natDegree_eq_zero hSdeg]
  · -- F2
    intro α hα
    have hUα : U.eval α = 0 := (mem_roots hU.ne_zero).1 hα
    have hm : 1 ≤ rootMultiplicity α U := (rootMultiplicity_pos hU.ne_zero).2 hUα
    by_cases hP : P.eval α = 0
    · have hV : V.eval α = 0 := by
        have := hroot α hα; rw [hP] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [hV, mul_zero, add_zero]
      by_contra hA
      have hK : KWei inp (place2 hc α hP) α _ := ⟨hP, rfl, rfl, sqrtPS_constantCoeff _ _⟩
      have hq : IsUsed hc (place2 hc α hP) := Or.inl (Or.inr (Or.inl ⟨α, hP, rfl⟩))
      have ho := order_at_point hc R hdiv hq (ptcG_wei hK)
      simp only [mpDivC, hUα, hV, and_self, if_true] at ho
      -- `ord(xr A) = 0`, `ord(xr B · y) ≥ 1`
      have hA0 : A ≠ 0 := by rintro rfl; exact hA (eval_zero)
      have hoA : ((place2 hc α hP).phi hc R (xr R A)).order = 0 := by
        rw [order_xr_wei hc R hK hA0, rootMultiplicity_eq_zero hA]; simp
      have hphi : (place2 hc α hP).phi hc R (xr R A + xr R B * R.y) =
          (place2 hc α hP).phi hc R (xr R A) + (place2 hc α hP).phi hc R (xr R B) *
            (place2 hc α hP).yp := by
        rw [map_add, map_mul, Place.phi_y]
      have hAne : (place2 hc α hP).phi hc R (xr R A) ≠ 0 :=
        (_root_.map_ne_zero _).2 (fun h0 => hA0 ((xr_injective R) (h0.trans (map_zero _).symm)))
      have hsum : ((place2 hc α hP).phi hc R (xr R A + xr R B * R.y)).order = 0 := by
        rw [hphi]
        by_cases hB0 : B = 0
        · rw [hB0, map_zero, map_zero, zero_mul, add_zero, hoA]
        have hBne : (place2 hc α hP).phi hc R (xr R B) ≠ 0 :=
          (_root_.map_ne_zero _).2 (fun h0 => hB0 ((xr_injective R) (h0.trans (map_zero _).symm)))
        have hY0 : (place2 hc α hP).yp ≠ 0 := by
          rw [hK.2.2.1]; exact mul_ne_zero T_ne_zero ((_root_.map_ne_zero _).mpr
            (ofPS_ne_zero hK.2.2.2))
        have hoBy : 1 ≤ ((place2 hc α hP).phi hc R (xr R B) * (place2 hc α hP).yp).order := by
          rw [HahnSeries.order_mul hBne hY0, order_xr_wei hc R hK hB0, hK.2.2.1,
            order_T_sq2 hK.2.2.2]
          push_cast; omega
        rw [order_add_of_ne hAne (mul_ne_zero hBne hY0) (by rw [hoA]; omega), hoA]
        exact min_eq_left (by omega)
      rw [hsum] at ho
      have : (1 : ℤ) ≤ N * rootMultiplicity α U := by
        have := Nat.mul_le_mul hN hm; push_cast; exact_mod_cast this
      linarith
    · have hb := hroot α hα
      obtain ⟨q, G, hq, hK, hG0⟩ := exists_ord_place hc hP hb
      have ho := order_at_point hc R hdiv hq (by rw [ptcG_ord hK, hG0])
      have hfirst : mpDivC U V (some (α, V.eval α)) = rootMultiplicity α U := by
        simp [mpDivC, hUα]
      rw [hfirst, phi_AB hc R hK] at ho
      have hge : 1 ≤ (ofPowerSeries ℤ K (sh α A + sh α B * G)).order := by
        rw [ho]
        have := Nat.mul_le_mul hN hm; push_cast; exact_mod_cast this
      have h0 := constantCoeff_eq_zero_of_order hge
      rw [map_add, map_mul, constantCoeff_sh, constantCoeff_sh, hG0] at h0
      exact h0
  · -- F3
    intro α hα hV ⟨hA, hB⟩
    have hP : P.eval α ≠ 0 := by rw [← hroot α hα]; exact pow_ne_zero 2 hV
    have hb : (-(V.eval α)) ^ 2 = P.eval α := by rw [neg_sq]; exact hroot α hα
    obtain ⟨q, G, hq, hK, hG0⟩ := exists_ord_place hc hP hb
    have ho := hdiv.2 q hq
    rw [ptcG_ord hK, hG0] at ho
    have hne : V.eval α ≠ -(V.eval α) := fun h => hV (by linear_combination h / 2)
    simp only [Pi.smul_apply, mpDivC, hne, and_false, if_false, smul_eq_mul, mul_zero] at ho
    rw [phi_AB hc R hK] at ho
    have hc0 : PowerSeries.constantCoeff (sh α A + sh α B * G) = 0 := by
      rw [map_add, map_mul, constantCoeff_sh, constantCoeff_sh, hA, hB, zero_mul, add_zero]
    have hne0 : sh α A + sh α B * G ≠ 0 := by
      intro h0; apply hφ
      apply (q.phi hc R).injective
      rw [phi_AB hc R hK, h0, map_zero, map_zero]
    have hord := one_le_order_ofPS hne0 hc0
    rw [ho] at hord
    exact absurd hord (by norm_num)

end Risch.JacK
