import Risch.AlgC.M4.P6.ResNZ

/-!
# ADR 0062 P6 (C, item (e)): the difference of two principal divisors is principal (`prinP_sub`)

The plane `prinK3_sub`. With `F·u + B₂·v = Res_y(F, B₂)` (Mathlib's `exists_mul_add_mul_eq_C_resultant`, `Res ≠ 0` by
`resultant_ne_zero_of_lt`), `b₁/q₁ ÷ b₂/q₂ = (b₁·v·q₂ mod F)/(q₁·Res)`: on the curve `ord(v) = ord(Res) − ord(b₂)`
(`ordP_mulRed`), and every order is finite.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

section Mod

variable {E : Type} [Field E]

lemma modF_congr (n : ℕ) (F A A' : E[X][X]) (hmon : F.Monic) (h : F ∣ A - A') : modF n F A = modF n F A' := by
  funext k; rw [modF, modF, modByMonic_eq_of_dvd_sub hmon h]

lemma modF_C (n : ℕ) (hn : 1 ≤ n) (F : E[X][X]) (hmon : F.Monic) (hdeg : F.natDegree = n) (c : E[X]) :
    modF n F (Polynomial.C c) = Risch.G5.cstK n c := by
  have hF1 : F ≠ 1 := fun h => by rw [h, natDegree_one] at hdeg; omega
  have hlt : (Polynomial.C c).degree < F.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    exact (degree_C_le).trans_lt (by exact_mod_cast hn)
  funext k
  rw [modF, (modByMonic_eq_self_iff hmon).2 hlt, coeff_C, Risch.G5.cstK]

lemma natDegree_bivOfVec_lt (n : ℕ) (hn : 1 ≤ n) (b : Fin n → E[X]) : (bivOfVec b).natDegree < n := by
  have : (bivOfVec b).natDegree ≤ n - 1 := by
    rw [bivOfVec]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_monomial_le _).trans ?_
    have := k.2; omega
  omega

end Mod

variable {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L]

lemma mulRed_cstK (n : ℕ) (hn : 1 ≤ n) (F : L[X][X]) (hmon : F.Monic) (hdeg : F.natDegree = n) (a c : L[X]) :
    mulRed n F (Risch.G5.cstK n a) (Risch.G5.cstK n c) = Risch.G5.cstK n (a * c) := by
  rw [mulRed, bivOfVec_cstK n hn, bivOfVec_cstK n hn, ← map_mul, modF_C n hn F hmon hdeg]

/-- **The difference of two principal divisors is principal on P.** -/
theorem prinP_sub (n : ℕ) (hn : 1 ≤ n) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hmon : F.Monic) (hdeg : F.natDegree = n) (hsm : SmoothProjP n F) (hsep : (topF n F).Separable)
    {D₁ D₂ : PtK3 L →₀ ℤ} {b₁ b₂ : Fin n → L[X]} {q₁ q₂ : L[X]}
    (h₁ : PrinP n F D₁ b₁ q₁) (h₂ : PrinP n F D₂ b₂ q₂) :
    ∃ (b : Fin n → L[X]) (q : L[X]), PrinP n F (D₁ - D₂) b q := by
  classical
  obtain ⟨hq₁, hs₁, he₁⟩ := h₁
  obtain ⟨hq₂, hs₂, he₂⟩ := h₂
  have hcfin : ∀ c : L[X], c ≠ 0 → ∀ P, onCurveP n F P → ordP n F (Risch.G5.cstK n c) P ≠ ⊤ :=
    fun c hc P hP => ordP_ne_top n F hsh hmon hdeg hsm hsep _ (resultant_cstK n F hn c hc) P hP
  -- a point on the curve, and `B₂ ≠ 0`
  obtain ⟨η₀, hη₀⟩ := IsAlgClosed.exists_root (F.map (evalRingHom 0)) (by
    rw [degree_eq_natDegree (hmon.map _).ne_zero, hmon.natDegree_map, hdeg]; exact_mod_cast (by omega))
  have hP₀ : onCurveP n F (.inl (0, η₀)) := hη₀
  set B₂ := bivOfVec b₂ with hB₂def
  have hB₂ : B₂ ≠ 0 := by
    intro h0
    have h := he₂ _ hP₀
    have hl : ordP n F b₂ (.inl (0, η₀)) = ⊤ := by
      show Risch.G5.ofENat (ordAff F (bivOfVec b₂) 0 η₀) = ⊤
      rw [← hB₂def, h0, ordAff]
      simp [evalSerL]; rfl
    rw [hl] at h
    exact (WithTop.add_ne_top.2 ⟨hcfin q₂ hq₂ _ hP₀, WithTop.coe_ne_top⟩) h.symm
  have hR₂ := resultant_ne_zero_of_lt n hn F hsh hsm hmon hdeg B₂ hB₂ (natDegree_bivOfVec_lt n hn b₂)
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant F B₂ (m := F.natDegree) (n := B₂.natDegree)
    le_rfl le_rfl (Or.inl (by omega))
  set R₂ := resultant F B₂
  set w := modF n F v
  have hbw : mulRed n F b₂ w = Risch.G5.cstK n R₂ := by
    rw [mulRed, ← modF_C n hn F hmon hdeg R₂]
    refine modF_congr n F _ _ hmon ⟨-u - B₂ * (v /ₘ F), ?_⟩
    rw [bivOfVec_modF n hn F v hmon hdeg, ← hB₂def, show Polynomial.C R₂ = F * u + B₂ * v from huv.symm]
    have hd := modByMonic_add_div v F
    linear_combination B₂ * hd
  refine ⟨mulRed n F (mulRed n F b₁ w) (Risch.G5.cstK n q₂), q₁ * R₂, mul_ne_zero hq₁ hR₂, fun P hP => ?_,
    fun P hP => ?_⟩
  · rw [Finsupp.sub_apply] at hP
    by_cases h1 : D₁ P = 0
    · exact hs₂ P (by rw [h1] at hP; omega)
    · exact hs₁ P h1
  · have e1 := ordP_mulRed n hn F hsh hmon hdeg hsm hsep (mulRed n F b₁ w) (Risch.G5.cstK n q₂) P hP
    have e2 := ordP_mulRed n hn F hsh hmon hdeg hsm hsep b₁ w P hP
    have e3 := ordP_mulRed n hn F hsh hmon hdeg hsm hsep b₂ w P hP
    rw [hbw] at e3
    have e4 := ordP_mulRed n hn F hsh hmon hdeg hsm hsep (Risch.G5.cstK n q₁) (Risch.G5.cstK n R₂) P hP
    rw [mulRed_cstK n hn F hmon hdeg] at e4
    have f1 := he₁ P hP
    have f2 := he₂ P hP
    obtain ⟨a₁, ha₁⟩ := WithTop.ne_top_iff_exists.1 (hcfin q₁ hq₁ P hP)
    obtain ⟨a₂, ha₂⟩ := WithTop.ne_top_iff_exists.1 (hcfin q₂ hq₂ P hP)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hcfin R₂ hR₂ P hP)
    have hwfin : ordP n F w P ≠ ⊤ := fun h => by
      rw [h, WithTop.add_top] at e3; exact WithTop.coe_ne_top (hr.trans e3)
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hwfin
    rw [← ha₁] at f1 e4
    rw [← ha₂] at f2 e1
    rw [← hr] at e3 e4
    rw [← hc] at e2 e3
    rw [f1] at e2
    rw [f2] at e3
    rw [e2] at e1
    rw [e1, e4, Finsupp.sub_apply]
    norm_cast at e3 ⊢
    omega

end Risch.AlgC.M4.P6
