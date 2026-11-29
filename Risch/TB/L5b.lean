import Risch.TB.SatW

/-!
# ADR 0055 stage 2b-ii-a′: L5 at an exp node

In class, at a pass state of the walk, an exp node whose argument's derivative is in the span with
coordinates `r` has every `r` integral as soon as its unsplit coordinates are (`l5`): otherwise the
exp value would be algebraic over `F_p` (a radical product), hence in `F_p` (`ChainTrans`), hence in
the model, where purity (`l5_model`) and (Sat) make every coordinate integral.
-/

namespace Risch.TB.L5

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.PM Risch.TB.Sat Risch.TB.SF CompPoly Polynomial
open Risch.M2I Risch.PF Risch.Run Risch.FF Risch.Analytic

local notation "tp" => CPolynomial.toPoly

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K}

/-- A level element whose image is a constant is a constant. -/
theorem const_desc : ∀ (n : ℕ) (z : LvlK K₀ n) (e : K), LvlK.mapRH φ n z = LvlK.cst n e →
    ∃ d, z = LvlK.cst n d
  | 0, z, e, h => by
    by_cases he : e = 0
    · subst he; rw [map_zero] at h
      exact ⟨0, by rw [map_zero]; exact (map_eq_zero_iff _ (LvlK.mapRH φ 0).injective).mp h⟩
    obtain ⟨a₀, hz, -⟩ := frac_desc (ψ := φ) (show Frac K₀ from z) he (k := 0)
      (by rw [zpow_zero, mul_one]; exact h)
    exact ⟨a₀, by rw [hz, zpow_zero, mul_one]; rfl⟩
  | n + 1, z, e, h => by
    by_cases he : e = 0
    · subst he; rw [map_zero] at h
      exact ⟨0, by rw [map_zero]; exact (map_eq_zero_iff _ (LvlK.mapRH φ (n + 1)).injective).mp h⟩
    have he' : LvlK.cst n e ≠ 0 := (_root_.map_ne_zero _).mpr he
    obtain ⟨z', hz, hz'⟩ := frac_desc (ψ := LvlK.mapRH φ n) (show Frac (LvlK K₀ n) from z) he' (k := 0)
      (by rw [zpow_zero, mul_one]; exact h)
    obtain ⟨d, rfl⟩ := const_desc n z' e hz'
    exact ⟨d, by rw [hz, zpow_zero, mul_one]; rfl⟩

theorem embK_ofP (κ : K₀ →+* ℂ) (p : Poly K₀) :
    embK ℂ κ 0 (Frac.ofP p) = algebraMap ℂ[X] (RatFunc ℂ) ((tp p).map κ) := by
  change ratFuncMap κ (Frac.toRF (Frac.ofP p)) = _
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, ratFuncMap_algebraMap]

theorem isExpAt_unlift : ∀ {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n}, TLift φ T₀ T →
    ∀ {j : ℕ}, IsExpAt T j → IsExpAt T₀ j
  | _, _, _, .base, _, h => h
  | _, _, _, .log _ _ _ hT _, _, h => isExpAt_unlift hT h
  | _, _, _, .exp _ hT _, _, h => by
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (isExpAt_unlift hT h)

section Pow

variable {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- A common denominator: `aⱼ = N·rⱼ` integral. -/
theorem common_den {n : ℕ} (r : Fin n → ℚ) : ∃ N : ℕ, N ≠ 0 ∧ ∃ a : Fin n → ℤ, ∀ j, (a j : ℚ) = N * r j := by
  refine ⟨∏ j, (r j).den, Finset.prod_ne_zero_iff.mpr fun j _ => (r j).den_nz,
    fun j => (((∏ i, (r i).den) / (r j).den : ℕ) : ℤ) * (r j).num, fun j => ?_⟩
  have hd : (r j).den ∣ ∏ i, (r i).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hN : ((∏ i, (r i).den : ℕ) : ℚ) = (((∏ i, (r i).den) / (r j).den : ℕ) : ℚ) * (r j).den := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  rw [hN, mul_assoc, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

/-- **The exp value is a radical product** (L5's first step): from `D v = Σ rⱼ wⱼ`, the actual
`ŷ = E(b̂)` satisfies `ŷᴺ = γ · Π φ₀(radⱼ)^{N rⱼ}`. -/
theorem l5_pow (hι : Function.Injective φ) {s : StC K} (I : RI φ κ'' S e₀ s) {p : ℕ} {b₀ : ExprK K₀}
    (hn₀ : e₀.subterms[p]? = some (.exp b₀))
    (hsh : (sfShape b₀).1 = .P ∨ (sfShape b₀).1 = .S ∨ (sfShape b₀).1 = .C)
    {v : LvlK K s.n} (hg : s.get (posOf (e₀.mapC φ).subterms (b₀.mapC φ)) = some v) {r : Fin s.n → ℚ}
    (hr : spanQS s.T.w (s.T.D v) = some r) (hdA : b₀.eval κ'' S (X z₀) ∈ S.A) {N : ℕ} (hN : N ≠ 0)
    {a : Fin s.n → ℤ} (ha : ∀ j, (a j : ℚ) = N * r j) :
    ∃ γ : ℂ, γ ≠ 0 ∧ S.E (b₀.eval κ'' S (X z₀)) ^ N = cc z₀ γ * ∏ j, I.φ₀ (I.T₀.rad j) ^ a j := by
  obtain ⟨h₁, -, -⟩ := I.child hι hn₀ (by simp [ExprK.children]) hg
  obtain ⟨v₀, c₁, γ₁, hv₀, he⟩ := h₁.Sv hsh
  -- the derivative identity over `K₀`
  have hD0 : I.T₀.D v₀ = combQK r I.T₀.w := by
    apply (LvlK.mapRH φ s.n).injective
    rw [I.lift.D, mapRH_combQK]
    have := (spanQS_spec s.T.w (s.T.D v)).1 r hr
    rw [hv₀, Derivation.map_add, Risch.StructureK.D_cst, add_zero] at this
    rw [← this]
    congr 1; funext j; exact I.lift.w j
  have hρ : ∀ j, I.φ₀ (I.T₀.rad j) ≠ 0 := fun j =>
    (_root_.map_ne_zero I.φ₀).mpr (TowerK.rad_specS I.T₀ j).1
  have hy0 : S.E (b₀.eval κ'' S (X z₀)) ≠ 0 := S.P_ne_zero _ (S.E_mem _ hdA)
  obtain ⟨γ, hγ⟩ := pow_eq_const_mul_zprod a (fun j => I.φ₀ (I.T₀.rad j)) hρ hN (y := S.E _) (by
    rw [S.deriv_E _ hdA, he, Derivation.map_add, cc_deriv, add_zero, ← I.hD, hD0]
    congr 1
    unfold combQK
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_ratCast, ha j]
    obtain ⟨h0, hDr⟩ := TowerK.rad_specS I.T₀ j
    have hw : I.T₀.w j = I.T₀.D (I.T₀.rad j) / I.T₀.rad j := by rw [hDr, mul_div_cancel_right₀ _ h0]
    rw [hw, map_div₀, I.hD]
    push_cast
    field_simp)
  refine ⟨γ, fun h0 => ?_, hγ⟩
  rw [h0] at hγ
  simp only [cc, map_zero, zero_mul] at hγ
  exact hy0 (pow_eq_zero_iff hN |>.mp hγ)

end Pow

section Main

variable {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- The split radicals' model images: `d · P` with `P` the piece's separable `κ`-image. -/
theorem split_model (κ : K₀ →+* ℂ) {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (hT : TLift φ T₀ T)
    (j : Fin n) {a : Poly K} (hq : QK φ a) {c : K} (hc : c ≠ 0)
    (hr : T.rad j = LvlK.cst n c * upZ n (Frac.ofP a)) :
    ∃ P : ℂ[X], (∃ d : ℂ, d ≠ 0 ∧
      embK ℂ κ n (T₀.rad j) = ιM n (RatFunc.C d * algebraMap ℂ[X] (RatFunc ℂ) P)) ∧
      P.Separable ∧ P ≠ 0 ∧ ∀ α, P.IsRoot α ↔ α ∈ rsK φ κ a := by
  obtain ⟨a₀, rfl, hsq, ha0⟩ := hq
  obtain ⟨k, hk0, hk⟩ := hT.rad
  have ha0' : a₀ ≠ 0 := fun h => ha0 (by rw [h]; exact CPolynomial.toPoly_zero)
  set u₀ := upZ n (Frac.ofP a₀) with hu₀
  have hu0 : u₀ ≠ 0 := (_root_.map_ne_zero _).mpr (Frac.ofP_ne_zero ha0')
  have hmu : LvlK.mapRH φ n u₀ = upZ n (Frac.ofP (polyMapF φ a₀)) := by
    rw [hu₀]; erw [mapRH_upZ]; congr 1; exact frac_mapF_ofP φ a₀
  have hmu0 : LvlK.mapRH φ n u₀ ≠ 0 := (_root_.map_ne_zero _).mpr hu0
  have hck : LvlK.cst n (k j) ≠ 0 := (_root_.map_ne_zero _).mpr (hk0 j)
  have h1 : LvlK.mapRH φ n (T₀.rad j / u₀) = LvlK.cst n (c / k j) := by
    have e := hk j
    rw [hr, ← hmu] at e
    rw [map_div₀, map_div₀, div_eq_div_iff hmu0 hck, mul_comm _ (LvlK.cst n (k j)), ← e]
  obtain ⟨d, hd⟩ := const_desc n _ _ h1
  have hrad : T₀.rad j = LvlK.cst n d * u₀ := by
    rw [← hd, div_mul_cancel₀ _ hu0]
  have hd0 : d ≠ 0 := fun h0 => (TowerK.rad_specS T₀ j).1 (by rw [hrad, h0, map_zero, zero_mul])
  refine ⟨(tp a₀).map κ, ⟨κ d, (_root_.map_ne_zero _).mpr hd0, ?_⟩,
    (PerfectField.separable_iff_squarefree.mpr hsq).map,
    (Polynomial.map_ne_zero_iff κ.injective).mpr ha0, fun α => ?_⟩
  · rw [hrad, map_mul, embK_cst, hu₀]
    erw [embK_upZ]
    rw [embK_ofP, algebraMap_eq_ιM, ← map_mul]
  · rw [rsK_map, mem_rs₀ ha0]

end Main

end Risch.TB.L5
