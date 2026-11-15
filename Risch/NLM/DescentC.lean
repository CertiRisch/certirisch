import Risch.NLM.Descent
import Risch.Hyp.Checks

/-!
# ADR 0028 stage X4b (part 4): X-S4 over `C(x)` (X-S7's per-exit transfer)

`descent_coeffs`: if `C(x)` coefficients `V`, `c₀ ∈ C`, `W` satisfy the chain's equations `E_m`
(data in `ℚ(x)`), so do `ℚ(x)` coefficients. Normalize `V₀ = 0` (absorbed into `W`); with `D` the
product of the denominators of `α`, `β` and the `F_m`, every `V_m` has denominator a power of `D`
by ascending induction and the pole lemma (`pole_InR`), and so does `W` (`E₀`); then `Λ`
(`Risch/NLM/Descent.lean`) maps the equations to `ℚ(x)`. `chain_no_coeffs_C`: with X-S4's core
(`chain_no_coeffs`), the chain's `notElementary` excludes `C(x)` solutions too.
-/

namespace Risch.NLM.Core

open Polynomial Risch Risch.Hyp Risch.G0

universe u

section Bridge

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

local notation "κ" => ratFuncMap (algebraMap ℚ C)
local notation "ιQ" => algebraMap ℚ[X] (RatFunc ℚ)

lemma iota_eq_kappa (g : Lvl 0) : iota (C := C) g = κ (toR0 g) := by
  have h : (iota (C := C)) = (ratFuncMap (algebraMap ℚ C)).comp toR0 := by
    apply ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0)
    · intro q; simp
    · rintro s ⟨i, rfl⟩
      simp only [Lvl.gens, LvlK.gens]
      rw [RingHom.comp_apply, show (LvlK.x 0 : Lvl 0) = Lvl.x 0 from rfl, iota_x, toR0_x]
      rw [← RatFunc.algebraMap_X (K := ℚ), ratFuncMap_algebraMap, Polynomial.map_X,
        RatFunc.algebraMap_X]
  rw [h, RingHom.comp_apply]

/-- `q` has denominator dividing `D`: `q = Q/D`. -/
lemma InRq_of_denom_dvd {D : ℚ[X]} (hD : D ≠ 0) {q : RatFunc ℚ} (h : q.denom ∣ D) : InRq D q := by
  obtain ⟨R, hR⟩ := h
  refine ⟨q.num * R, 1, ?_⟩
  have hR0 : R ≠ 0 := by rintro rfl; rw [mul_zero] at hR; exact hD hR
  rw [pow_one, hR, map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hR0),
    RatFunc.num_div_denom]

lemma InRq_const (D : ℚ[X]) (c : ℚ) : InRq D (c : RatFunc ℚ) :=
  ⟨Polynomial.C c, 0, by simp [RatFunc.algebraMap_C]⟩

lemma InRq_smul_const {D : ℚ[X]} {q : RatFunc ℚ} (c : ℚ) (hq : InRq D q) :
    InRq D ((c : RatFunc ℚ) * q) := by
  obtain ⟨Q, N, rfl⟩ := hq
  refine ⟨Polynomial.C c * Q, N, ?_⟩
  rw [map_mul, RatFunc.algebraMap_C, mul_div_assoc]; simp

lemma InR_zero (D : ℚ[X]) : InR (C := C) D 0 := ⟨0, 0, by simp⟩

lemma LamR_zero (lam : C →ₗ[ℚ] ℚ) {D : ℚ[X]} (hD : D ≠ 0) : LamR lam D (0 : RatFunc C) = 0 := by
  rw [lamR_eq lam hD (P := 0) (N := 0) (by simp)]
  have : lamP lam (0 : C[X]) = 0 := by ext k; simp
  rw [this]; simp

end Bridge

section DescentThm

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

local notation "κ" => ratFuncMap (algebraMap ℚ C)

/-- **The descent of the coefficient equations** (X-S7, review L-2): if `C(x)` coefficients
`V`, `c₀ ∈ C`, `W` satisfy the chain's equations `E_m` (data `α`, `β`, `F_m ∈ ℚ(x)`), so do some
`ℚ(x)` coefficients `V′`, `c′ ∈ ℚ`, `W′`. -/
theorem descent_coeffs (α β : Lvl 0) (n : ℕ) (hn : 0 < n) (Fc : ℤ → Lvl 0) (A' B' : ℤ)
    (hFc : ∀ m, m ∉ Finset.Icc A' B' → Fc m = 0) (V : ℤ → RatFunc C) (A B : ℤ)
    (hV : ∀ m, m ∉ Finset.Icc A B → V m = 0) (c₀ : C) (W : RatFunc C)
    (hE : ∀ m : ℤ, ratDeriv (V m) + iota ((m : Lvl 0) * α) * V m +
      iota (((m - n : ℤ) : Lvl 0) * β) * V (m - n) +
      (if m = 0 then W + RatFunc.C c₀ * iota α else 0) +
      (if m = n then RatFunc.C c₀ * iota β else 0) = iota (Fc m)) :
    ∃ (V' : ℤ → Lvl 0) (c' : ℚ) (W' : Lvl 0), (∀ m, m ∉ Finset.Icc A B → V' m = 0) ∧
      ∀ m, dcoef α β n V' m + (if m = 0 then W' + (c' : Lvl 0) * α else 0) +
        (if m = n then (c' : Lvl 0) * β else 0) = Fc m := by
  classical
  obtain ⟨lam, hlam⟩ := exists_lam (C := C)
  set D : ℚ[X] := (toR0 α).denom * (toR0 β).denom *
    ∏ m ∈ Finset.Icc A' B', (toR0 (Fc m)).denom with hDdef
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (RatFunc.denom_ne_zero _) (RatFunc.denom_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr fun m _ => RatFunc.denom_ne_zero _)
  have hRα : InRq D (toR0 α) :=
    InRq_of_denom_dvd hD (Dvd.dvd.mul_right (dvd_mul_right _ _) _)
  have hRβ : InRq D (toR0 β) :=
    InRq_of_denom_dvd hD (Dvd.dvd.mul_right (dvd_mul_left _ _) _)
  have hRF : ∀ m, InRq D (toR0 (Fc m)) := by
    intro m
    by_cases hm : m ∈ Finset.Icc A' B'
    · exact InRq_of_denom_dvd hD (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm) _)
    · rw [hFc m hm, map_zero]; exact ⟨0, 0, by simp⟩
  -- normalize `V₀ = 0`
  set Vt : ℤ → RatFunc C := fun m => if m = 0 then 0 else V m with hVt
  set Wt := W + ratDeriv (V 0)
  have hEt : ∀ m : ℤ, ratDeriv (Vt m) + κ (toR0 ((m : Lvl 0) * α)) * Vt m +
      κ (toR0 (((m - n : ℤ) : Lvl 0) * β)) * Vt (m - n) +
      (if m = 0 then Wt + RatFunc.C c₀ * κ (toR0 α) else 0) +
      (if m = n then RatFunc.C c₀ * κ (toR0 β) else 0) = κ (toR0 (Fc m)) := by
    intro m
    have h := hE m
    simp only [iota_eq_kappa] at h
    have rd0 : ratDeriv (0 : RatFunc C) = 0 := by
      change ratDerivation (0 : RatFunc C) = 0; exact map_zero _
    have k0 : ∀ g : Lvl 0, κ (toR0 (((0 : ℤ) : Lvl 0) * g)) = 0 := by
      intro g; rw [Int.cast_zero, zero_mul, map_zero, map_zero]
    by_cases h0 : m = 0
    · subst h0
      have hn0 : (0 : ℤ) ≠ n := by omega
      have e1 : Vt 0 = 0 := by simp [hVt]
      have e2 : Vt (0 - n) = V (0 - n) := by
        simp only [hVt]; rw [if_neg (by omega)]
      rw [if_pos rfl, if_neg hn0] at h ⊢
      rw [e1, e2, rd0, k0, mul_zero]
      rw [k0, zero_mul] at h
      simp only [Wt] at *
      linear_combination h
    · have e1 : Vt m = V m := by simp only [hVt]; rw [if_neg h0]
      rw [if_neg h0] at h ⊢
      rw [e1]
      by_cases hmn : m - n = 0
      · have e2 : Vt (m - n) = 0 := by simp only [hVt]; rw [if_pos hmn]
        rw [e2, hmn, k0, mul_zero]
        rw [hmn, k0, zero_mul] at h
        exact h
      · have e2 : Vt (m - n) = V (m - n) := by simp only [hVt]; rw [if_neg hmn]
        rw [e2]; exact h
  -- membership in `R`
  have hInRq_m : ∀ (c : ℤ) (g : Lvl 0), InRq D (toR0 g) → InRq D (toR0 ((c : Lvl 0) * g)) := by
    intro c g hg
    rw [map_mul, map_intCast]
    have := InRq_smul_const (c : ℚ) hg
    simpa using this
  have hmem : ∀ t : ℕ, ∀ m : ℤ, m < A + t → InR D (Vt m) := by
    intro t
    induction t with
    | zero =>
      intro m hm
      have : Vt m = 0 := by
        simp only [hVt]; split_ifs
        · rfl
        · exact hV m (fun h' => by have := (Finset.mem_Icc.mp h').1; push_cast at hm; omega)
      rw [this]; exact InR_zero D
    | succ t ih =>
      intro m hm
      by_cases hm' : m < A + t
      · exact ih m hm'
      by_cases h0 : m = 0
      · have : Vt m = 0 := by simp [hVt, h0]
        rw [this]; exact InR_zero D
      have hprev := ih (m - n) (by push_cast at hm hm' ⊢; omega)
      have hf := (InR_kappa lam hlam hD (hInRq_m m α hRα)).1
      have hg1 := (InR_kmul lam hD (InRq_smul_const (-1) (hInRq_m (m - n) β hRβ)) hprev).1
      have hg2 := (InR_kappa lam hlam hD (hRF m)).1
      have hg3 : InR D (-(if m = n then RatFunc.C c₀ * κ (toR0 β) else 0)) := by
        split_ifs
        · have := (InR_Ckappa lam (-c₀) hD hRβ).1
          rwa [map_neg, neg_mul] at this
        · rw [neg_zero]; exact InR_zero D
      have hg := (InR_add lam hD (InR_add lam hD hg2 hg1).1 hg3).1
      refine pole_InR hD hf hg ?_
      have h := hEt m
      rw [if_neg h0] at h
      have e : κ (((-1 : ℚ) : RatFunc ℚ) * toR0 (((m - n : ℤ) : Lvl 0) * β)) * Vt (m - n) =
          -(κ (toR0 (((m - n : ℤ) : Lvl 0) * β)) * Vt (m - n)) := by
        rw [map_mul, map_ratCast]; push_cast; ring
      rw [e]
      linear_combination h
  have hInR : ∀ m, InR D (Vt m) := fun m => hmem (m - A + 1).toNat m (by omega)
  have hVt0 : Vt 0 = 0 := by simp [hVt]
  -- `W̃ ∈ R`, from `E₀`
  have hWt : InR D Wt := by
    have h := hEt 0
    rw [if_pos rfl, if_neg (show (0 : ℤ) ≠ n by omega), hVt0] at h
    have e : Wt = κ (toR0 (Fc 0)) + κ (((-1 : ℚ) : RatFunc ℚ) *
        toR0 (((0 - n : ℤ) : Lvl 0) * β)) * Vt (0 - n) + RatFunc.C (-c₀) * κ (toR0 α) := by
      rw [map_mul, map_ratCast, map_neg, ← h,
        show ratDeriv (0 : RatFunc C) = 0 from by
          change ratDerivation (0 : RatFunc C) = 0; exact map_zero _]
      push_cast; ring
    rw [e]
    exact (InR_add lam hD (InR_add lam hD (InR_kappa lam hlam hD (hRF 0)).1
      (InR_kmul lam hD (InRq_smul_const (-1) (hInRq_m (0 - n) β hRβ)) (hInR _)).1).1
      (InR_Ckappa lam (-c₀) hD hRα).1).1
  -- apply `Λ`
  have hΛ : ∀ m : ℤ, ratDeriv (LamR lam D (Vt m)) + toR0 ((m : Lvl 0) * α) * LamR lam D (Vt m) +
      toR0 (((m - n : ℤ) : Lvl 0) * β) * LamR lam D (Vt (m - n)) +
      (if m = 0 then LamR lam D Wt + RatFunc.C (lam c₀) * toR0 α else 0) +
      (if m = n then RatFunc.C (lam c₀) * toR0 β else 0) = toR0 (Fc m) := by
    intro m
    have h := congrArg (LamR lam D) (hEt m)
    have m1 := InR_deriv lam hD (hInR m)
    have m2 := InR_kmul lam hD (hInRq_m m α hRα) (hInR m)
    have m3 := InR_kmul lam hD (hInRq_m (m - n) β hRβ) (hInR (m - n))
    have m4 : InR D (if m = 0 then Wt + RatFunc.C c₀ * κ (toR0 α) else 0) ∧
        LamR lam D (if m = 0 then Wt + RatFunc.C c₀ * κ (toR0 α) else 0) =
          if m = 0 then LamR lam D Wt + RatFunc.C (lam c₀) * toR0 α else 0 := by
      split_ifs
      · have hc := InR_Ckappa lam c₀ hD hRα
        obtain ⟨a1, a2⟩ := InR_add lam hD hWt hc.1
        exact ⟨a1, by rw [a2, hc.2]⟩
      · exact ⟨InR_zero D, LamR_zero lam hD⟩
    have m5 : InR D (if m = n then RatFunc.C c₀ * κ (toR0 β) else 0) ∧
        LamR lam D (if m = n then RatFunc.C c₀ * κ (toR0 β) else 0) =
          if m = n then RatFunc.C (lam c₀) * toR0 β else 0 := by
      split_ifs
      · exact InR_Ckappa lam c₀ hD hRβ
      · exact ⟨InR_zero D, LamR_zero lam hD⟩
    obtain ⟨s12, l12⟩ := InR_add lam hD m1.1 m2.1
    obtain ⟨s123, l123⟩ := InR_add lam hD s12 m3.1
    obtain ⟨s1234, l1234⟩ := InR_add lam hD s123 m4.1
    obtain ⟨-, l12345⟩ := InR_add lam hD s1234 m5.1
    rw [l12345, l1234, l123, l12, m1.2, m2.2, m3.2, m4.2, m5.2,
      (InR_kappa lam hlam hD (hRF m)).2] at h
    exact h
  -- back to `ℚ(x)` (`Lvl 0`)
  let toL : RatFunc ℚ → Lvl 0 := fun g => Frac.toRFEquiv.symm g
  have htoL : ∀ g, toR0 (toL g) = g := fun g => Frac.toRFEquiv.apply_symm_apply g
  refine ⟨fun m => toL (LamR lam D (Vt m)), lam c₀, toL (LamR lam D Wt), ?_, ?_⟩
  · intro m hm
    have : Vt m = 0 := by
      simp only [hVt]; split_ifs
      · rfl
      · exact hV m hm
    show toL (LamR lam D (Vt m)) = 0
    rw [this, LamR_zero lam hD]
    exact map_zero _
  · intro m
    apply Frac.toRF_injective
    show toR0 _ = toR0 (Fc m)
    have hC : ∀ q : ℚ, RatFunc.C q = (q : RatFunc ℚ) := fun q => eq_ratCast RatFunc.C q
    rw [← hΛ m]
    have hD0 : ∀ g : Lvl 0, toR0 (Tower.base.D g) = ratDeriv (toR0 g) := toR0_D0
    simp only [dcoef, map_add, map_mul, hD0, htoL, map_intCast, map_ratCast, hC]
    split_ifs <;> simp only [map_add, map_mul, map_ratCast, htoL, add_zero, map_zero]

end DescentThm

end Risch.NLM.Core

namespace Risch.NLM

open Risch Risch.Build Risch.Exp Risch.Hyp Core

universe v

/-- **X-S4 over `C(x)`** (X-S7's per-exit transfer, review L-2): if the chain answers
`notElementary`, no `C(x)` coefficients `V`, `c₀ ∈ C`, `W` satisfy the equations `E_m`
(by `descent_coeffs` and `chain_no_coeffs`). -/
theorem chain_no_coeffs_C {C : Type v} [Field C] [IsAlgClosed C] [CharZero C] (e : Expr)
    (P : G0XProblem) (hP : toG0X e = some P) {j : ℕ} {m : ℤ}
    (h : chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m)
    (V : ℤ → RatFunc C) (A B : ℤ) (hV : ∀ k, k ∉ Finset.Icc A B → V k = 0) (c₀ : C)
    (W : RatFunc C)
    (hE : ∀ m' : ℤ, ratDeriv (V m') + iota ((m' : Lvl 0) * alphaOf P) * V m' +
      iota (((m' - P.n : ℤ) : Lvl 0) * betaOf P) * V (m' - P.n) +
      (if m' = 0 then W + RatFunc.C c₀ * iota (alphaOf P) else 0) +
      (if m' = P.n then RatFunc.C c₀ * iota (betaOf P) else 0) = iota (coeffAt P.F m')) :
    False := by
  have hn : 0 < P.n := by have := (toG0X_spec hP).2.1; omega
  obtain ⟨V', c', W', hV', hc⟩ := descent_coeffs (alphaOf P) (betaOf P) P.n hn (coeffAt P.F)
    (-(tPow P.F : ℤ)) ((P.F.1.num.natDegree : ℤ) - tPow P.F) (fun k hk => coeffAt_out hk)
    V A B hV c₀ W hE
  exact chain_no_coeffs e P hP h V' A B hV' c' W' hc

end Risch.NLM
