import Risch.TB.NL.NestPure
import Risch.TB.NL.SatL
import Risch.TB.L5b

/-!
# ADR 0063 step 2: purity for products of pieces at every level

`Yᴺ = γ · Π embK(pv pcⱼ)^{aⱼ}` in the model `MO ℂ n`, with monic pieces `pcⱼ` over `K₀` at levels
`≤ n`, forces at every level and every monic irreducible `q`: `N ∣ Σⱼ aⱼ · cnt_q(modelⱼ)`, the model
polynomials taken at their own level (`flat_pure`). By induction on `n`: `level_pure` at the top level
(the top pieces are polynomials in its variable; the others are constants there).
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB.L5

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] (κ : K₀ →+* ℂ)

/-- A piece's model polynomial at level `0` (`1` for pieces at other levels). -/
noncomputable def mp0 : Piece K₀ → ℂ[X]
  | ⟨0, a⟩ => (tp (show Poly K₀ from a)).map κ
  | _ => 1

/-- A piece's model polynomial at level `ℓ + 1` (`1` for pieces at other levels). -/
noncomputable def mpS (ℓ : ℕ) : Piece K₀ → (MO ℂ ℓ)[X]
  | ⟨j + 1, a⟩ => if h : j = ℓ then (tp (show Poly (LvlK K₀ ℓ) from h ▸ a)).map (S2.embK ℂ κ ℓ) else 1
  | _ => 1

theorem embK_ofP_succ (n : ℕ) (p : Poly (LvlK K₀ n)) :
    S2.embK ℂ κ (n + 1) (Frac.ofP p) =
      (algebraMap (MO ℂ n)[X] (RatFunc (MO ℂ n)) ((tp p).map (S2.embK ℂ κ n)) : RatFunc (MO ℂ n)) := by
  change ratFuncMap (S2.embK ℂ κ n) (Frac.toRF (Frac.ofP p)) = _
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, ratFuncMap_algebraMap]

theorem emb_pv_low (n : ℕ) (pc : Piece K₀) (h : pc.1 ≤ n) :
    S2.embK ℂ κ (n + 1) (pv (n + 1) pc) = RatFunc.C (S2.embK ℂ κ n (pv n pc)) := by
  rw [pv_up pc h, embK_up]

theorem emb_pv_top (n : ℕ) (a : Poly (LvlK K₀ n)) :
    S2.embK ℂ κ (n + 1) (pv (n + 1) (⟨n + 1, a⟩ : Piece K₀)) =
      (algebraMap (MO ℂ n)[X] (RatFunc (MO ℂ n)) (mpS κ n ⟨n + 1, a⟩) : RatFunc (MO ℂ n)) := by
  rw [pv_self_succ, embK_ofP_succ]
  simp [mpS]; rfl

theorem emb_pv_zero (a : Poly K₀) :
    S2.embK ℂ κ 0 (pv 0 (⟨0, a⟩ : Piece K₀)) =
      (algebraMap ℂ[X] (RatFunc ℂ) (mp0 κ ⟨0, a⟩) : RatFunc ℂ) := by
  rw [pv_self_zero, embK_ofP]; rfl

theorem emb_pv_lev0 (pc : Piece K₀) (h : pc.1 ≤ 0) :
    S2.embK ℂ κ 0 (pv 0 pc) = (algebraMap ℂ[X] (RatFunc ℂ) (mp0 κ pc) : RatFunc ℂ) := by
  rcases pc with ⟨_ | j, a⟩
  · exact emb_pv_zero κ a
  · exact absurd h (by simp)

theorem mpS_ne (ℓ : ℕ) (pc : Piece K₀) (h : pc.1 ≠ ℓ + 1) : mpS κ ℓ pc = 1 := by
  rcases pc with ⟨_ | j, a⟩
  · rfl
  · simp only [mpS]; rw [dif_neg (fun h' => h (by simp [h']))]

theorem mp0_ne (pc : Piece K₀) (h : pc.1 ≠ 0) : mp0 κ pc = 1 := by
  rcases pc with ⟨_ | j, a⟩
  · exact absurd rfl h
  · rfl

/-- The constant piece `1`. -/
def onePc : Piece K₀ := ⟨0, (1 : Poly K₀)⟩

theorem pv_onePc : ∀ n : ℕ, pv n (onePc : Piece K₀) = 1
  | 0 => by
    show pv 0 (⟨0, (1 : Poly K₀)⟩ : Piece K₀) = 1
    rw [pv_self_zero]; exact Frac.ofP_one
  | n + 1 => by rw [pv_up _ (Nat.zero_le n), pv_onePc n, map_one]

open Classical in
/-- **Purity for products of pieces at every level.** -/
theorem flat_pure {N : ℕ} (hN : N ≠ 0) : ∀ (n : ℕ) {k : ℕ} (pc : Fin k → Piece K₀) (a : Fin k → ℤ)
    (Y : MO ℂ n) (γ : ℂ), γ ≠ 0 → (∀ j, (pc j).1 ≤ n) → (∀ j, pv n (pc j) ≠ 0) →
    (∀ j, (mp0 κ (pc j)).Monic) → (∀ j ℓ, (mpS κ ℓ (pc j)).Monic) →
    Y ^ N = algebraMap ℂ (MO ℂ n) γ * ∏ j, S2.embK ℂ κ n (pv n (pc j)) ^ a j →
    (∀ q : ℂ[X], Irreducible q → q.Monic → (N : ℤ) ∣ ∑ j, a j * cnt q (mp0 κ (pc j))) ∧
    (∀ ℓ (q : (MO ℂ ℓ)[X]), Irreducible q → q.Monic → (N : ℤ) ∣ ∑ j, a j * cnt q (mpS κ ℓ (pc j)))
  | 0, k, pc, a, Y, γ, hγ, hlev, hnz, hm0, hmS, h => by
    have hY : (show RatFunc ℂ from Y) ^ N = RatFunc.C γ *
        (algebraMap ℂ[X] (RatFunc ℂ) X) ^ (0 : ℤ) *
        ∏ j, (algebraMap ℂ[X] (RatFunc ℂ) (mp0 κ (pc j))) ^ a j := by
      rw [zpow_zero, mul_one]
      refine h.trans ?_
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [emb_pv_lev0 κ (pc j) (hlev j)]; rfl
    refine ⟨fun q hq hqm => ?_, fun ℓ q hq hqm => ?_⟩
    · have := (level_pure hN (fun j => mp0 κ (pc j)) hm0 a 0 hγ _ hY).1 q hq hqm
      simpa using this
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mpS_ne κ ℓ (pc j) (by have := hlev j; omega), cnt_one, mul_zero]
  | n + 1, k, pc, a, Y, γ, hγ, hlev, hnz, hm0, hmS, h => by
    set top : Fin k → Prop := fun j => (pc j).1 = n + 1
    set L : Fin k → MO ℂ n := fun j => if top j then 1 else S2.embK ℂ κ n (pv n (pc j))
    set pc' : Fin k → Piece K₀ := fun j => if top j then onePc else pc j
    have hlow : ∀ j, ¬ top j → (pc j).1 ≤ n := fun j hj => by have := hlev j; simp only [top] at hj; omega
    have hsplit : ∀ j, S2.embK ℂ κ (n + 1) (pv (n + 1) (pc j)) =
        (algebraMap (MO ℂ n)[X] (RatFunc (MO ℂ n)) (mpS κ n (pc j)) : RatFunc (MO ℂ n)) *
          RatFunc.C (L j) := by
      intro j
      by_cases hj : top j
      · simp only [L, if_pos hj, map_one, mul_one]
        rcases hpc : pc j with ⟨l, b⟩
        have hl : l = n + 1 := by simp only [top, hpc] at hj; exact hj
        subst hl
        exact emb_pv_top κ n b
      · simp only [L, if_neg hj]
        rw [mpS_ne κ n (pc j) hj, map_one, one_mul, emb_pv_low κ n (pc j) (hlow j hj)]
    have hL0 : ∀ j, L j ≠ 0 := by
      intro j
      by_cases hj : top j
      · simp [L, hj]
      · simp only [L, if_neg hj]
        refine (map_ne_zero_iff _ (S2.embK ℂ κ n).injective).mpr fun h0 => hnz j ?_
        rw [pv_up _ (hlow j hj), h0, map_zero]
    set A : MO ℂ n := algebraMap ℂ (MO ℂ n) γ * ∏ j, L j ^ a j
    have hA : A ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr hγ)
      (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hL0 j))
    have hY : (show RatFunc (MO ℂ n) from Y) ^ N = RatFunc.C A *
        (algebraMap (MO ℂ n)[X] (RatFunc (MO ℂ n)) X) ^ (0 : ℤ) *
        ∏ j, (algebraMap (MO ℂ n)[X] (RatFunc (MO ℂ n)) (mpS κ n (pc j))) ^ a j := by
      rw [zpow_zero, mul_one]
      refine h.trans ?_
      simp only [hsplit, mul_zpow, Finset.prod_mul_distrib, A, map_mul, map_prod, map_zpow₀]
      rw [show algebraMap ℂ (MO ℂ (n + 1)) γ = RatFunc.C (algebraMap ℂ (MO ℂ n) γ) from rfl]
      have key : ∀ (c : RatFunc (MO ℂ n)) (f g : Fin k → RatFunc (MO ℂ n)),
          c * ∏ j, (f j * g j) ^ a j = (c * ∏ j, g j ^ a j) * ∏ j, f j ^ a j := by
        intro c f g; simp only [mul_zpow, Finset.prod_mul_distrib]; ring
      exact key _ _ _
    obtain ⟨htop, a', ha'⟩ := level_pure hN (fun j => mpS κ n (pc j)) (fun j => hmS j n) a 0 hA _ hY
    have hrec := flat_pure hN n pc' a a' γ hγ (fun j => by
        by_cases hj : top j
        · simp [pc', hj, onePc]
        · simp only [pc', if_neg hj]; exact hlow j hj)
      (fun j => by
        by_cases hj : top j
        · simp only [pc', if_pos hj, pv_onePc]; exact one_ne_zero
        · simp only [pc', if_neg hj]
          intro h0; exact hnz j (by rw [pv_up _ (hlow j hj), h0, map_zero]))
      (fun j => by
        by_cases hj : top j
        · simp only [pc', if_pos hj]
          show ((tp (1 : Poly K₀)).map κ).Monic
          rw [CPolynomial.toPoly_one, Polynomial.map_one]; exact Polynomial.monic_one
        · simp only [pc', if_neg hj]; exact hm0 j)
      (fun j ℓ => by
        by_cases hj : top j
        · simp only [pc', if_pos hj]; exact Polynomial.monic_one
        · simp only [pc', if_neg hj]; exact hmS j ℓ)
      (by
        rw [ha']
        simp only [A]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : top j
        · simp only [L, pc', if_pos hj, pv_onePc, map_one]
        · simp only [L, pc', if_neg hj])
    have h0eq : ∀ j, mp0 κ (pc' j) = mp0 κ (pc j) := by
      intro j
      by_cases hj : top j
      · simp only [pc', if_pos hj]; rw [mp0_ne κ (pc j) (by simp only [top] at hj; omega)]
        show (tp (1 : Poly K₀)).map κ = 1
        rw [CPolynomial.toPoly_one, Polynomial.map_one]
      · simp only [pc', if_neg hj]
    have hSeq : ∀ ℓ, ℓ ≠ n → ∀ j, mpS κ ℓ (pc' j) = mpS κ ℓ (pc j) := by
      intro ℓ hℓ j
      by_cases hj : top j
      · simp only [pc', if_pos hj]
        rw [mpS_ne κ ℓ (pc j) (by simp only [top] at hj; omega)]; rfl
      · simp only [pc', if_neg hj]
    refine ⟨fun q hq hqm => ?_, fun ℓ q hq hqm => ?_⟩
    · have := hrec.1 q hq hqm; simpa [h0eq] using this
    · by_cases hℓ : ℓ = n
      · subst hℓ
        have := htop q hq hqm; simpa using this
      · have := hrec.2 ℓ q hq hqm; simpa [hSeq ℓ hℓ] using this

end Risch.TB.NL
