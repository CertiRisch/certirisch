import Risch.TB.Spec2

/-!
# ADR 0055, stage 1: TB-S2, the specialization theorem

With a descent and without witness generators, at the actual values, the tower over `K₀` has a
differential embedding sending the top value over `K₀` to `e₀`'s evaluation. The embedding `ρ` is
built over the regular tower `T₀` with ADR 0018's K10 (`extend_stepK`), each generator sent to the
value TB-S2a's specialization gives the walk's generator; it agrees with that specialization
through `mapF ι` on every element (`ρ` is injective, so every denominator's value is a unit of the
local subring). The steps match by `towEq`, whose `w`s are compared through `mapF` commuting with
the derivations (`TowerK.mapF_D`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod map_zcomb map_zprod)
open scoped Differential
open Polynomial

universe u

set_option linter.unusedSectionVars false

/-! ## The coefficient map commutes with the derivations -/

section MapDeriv

variable {A B : Type} [Field A] [Field B]

/-- On `RatFunc`: the coefficient map of a derivation-compatible hom commutes with the monomial
derivations. -/
theorem ratFuncMap_monomialDeriv [Differential A] [Differential B] (φ : A →+* B)
    (hφ : ∀ a, φ a′ = (φ a)′) (w : RatFunc A) (f : RatFunc A) :
    ratFuncMap φ (monomialDeriv w f) = monomialDeriv (ratFuncMap φ w) (ratFuncMap φ f) := by
  have hmc : ∀ p : A[X], (Differential.mapCoeffs p).map φ = Differential.mapCoeffs (p.map φ) := by
    intro p; ext i; simp [Differential.coeff_mapCoeffs, hφ]
  have hpd : ∀ p : A[X], ratFuncMap φ (monomialPolyDeriv w p) =
      monomialPolyDeriv (ratFuncMap φ w) (p.map φ) := by
    intro p
    simp only [monomialPolyDeriv, map_add, map_mul, ratFuncMap_algebraMap, hmc,
      Polynomial.derivative_map]
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    have hq' : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq
    rw [monomialDeriv_mk, RatFunc.mk_eq_div, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap,
      ← RatFunc.mk_eq_div, monomialDeriv_mk, monomialDerivAux, monomialDerivAux]
    simp only [map_div₀, map_sub, map_mul, map_pow, ratFuncMap_algebraMap, hpd]

/-- On `Frac`. -/
theorem Frac.mapF_derivation [DecidableEq A] [DecidableEq B] [Differential A] [Differential B]
    (φ : A →+* B) (hφ : ∀ a, φ a′ = (φ a)′) (tp : Poly A) (tp' : Poly B)
    (htp : Frac.tpRF tp' = ratFuncMap φ (Frac.tpRF tp)) (f : Frac A) :
    Frac.mapF φ (Frac.derivation tp f) = Frac.derivation tp' (Frac.mapF φ f) :=
  Frac.toRF_injective (by
    rw [Frac.toRF_mapF, Frac.toRF_derivation, Frac.toRF_derivation, Frac.toRF_mapF,
      ratFuncMap_monomialDeriv φ hφ, htp])

end MapDeriv

section TowerMap

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

/-- `LvlK.mapF` as a ring hom. -/
noncomputable def LvlK.mapRH (φ : K →+* K') : (n : ℕ) → LvlK K n →+* LvlK K' n
  | 0 => Frac.mapRingHom φ
  | n + 1 => Frac.mapRingHom (LvlK.mapRH φ n)

theorem LvlK.mapRH_coe (φ : K →+* K') : ∀ n, ⇑(LvlK.mapRH φ n) = LvlK.mapF φ n
  | 0 => rfl
  | n + 1 => by
    show Frac.mapF (LvlK.mapRH φ n) = Frac.mapF (LvlK.mapF φ n)
    rw [LvlK.mapRH_coe φ n]

theorem LvlK.mapF_injective (φ : K →+* K') (n : ℕ) : Function.Injective (LvlK.mapF φ n) := by
  rw [← LvlK.mapRH_coe]; exact (LvlK.mapRH φ n).injective

theorem LvlK.mapF_up (φ : K →+* K') (n : ℕ) (a : LvlK K n) :
    LvlK.mapF φ (n + 1) (LvlK.up a) = LvlK.up (LvlK.mapF φ n a) := by
  show Frac.mapF (LvlK.mapF φ n) (Frac.C a) = Frac.C (LvlK.mapF φ n a)
  rw [← LvlK.mapRH_coe]; exact Frac.mapF_C _ a

theorem LvlK.mapF_t (φ : K →+* K') (n : ℕ) : LvlK.mapF φ (n + 1) (LvlK.t n) = LvlK.t n := by
  show Frac.mapF (LvlK.mapF φ n) Frac.X = Frac.X
  rw [← LvlK.mapRH_coe]; exact Frac.mapF_X _

theorem TowerK.mapF_log (φ : K →+* K') {n : ℕ} (T : TowerK K n) (u : LvlK K n) (hu : u ≠ 0) :
    TowerK.mapF φ (T.snoc (.log u hu)) =
      (TowerK.mapF φ T).snoc (.log (LvlK.mapF φ n u)
        (fun h => hu (LvlK.mapF_injective φ n (h.trans (by rw [← LvlK.mapRH_coe, map_zero]))))) := by
  have hne : LvlK.mapF φ n u ≠ 0 := fun h =>
    hu (LvlK.mapF_injective φ n (h.trans (by rw [← LvlK.mapRH_coe, map_zero])))
  simp only [TowerK.mapF, dif_neg hne]

/-- **The coefficient map commutes with the tower's derivation** (as a ring hom). -/
theorem TowerK.mapRH_D (φ : K →+* K') : ∀ {n : ℕ} (T : TowerK K n) (a : LvlK K n),
    LvlK.mapRH φ n (T.D a) = (TowerK.mapF φ T).D (LvlK.mapRH φ n a)
  | 0, .base, a => by
    let _ : Differential K := ⟨0⟩
    let _ : Differential K' := ⟨0⟩
    show Frac.mapF φ (Frac.derivation (CompPoly.CPolynomial.C 1) a) =
      Frac.derivation (CompPoly.CPolynomial.C 1) (Frac.mapF φ a)
    refine Frac.mapF_derivation φ (fun c => ?_) _ _ ?_ a
    · show φ ((0 : Derivation ℤ K K) c) = (0 : Derivation ℤ K' K') (φ c)
      simp
    · simp [Frac.tpRF, ratFuncMap_algebraMap]
  | _, .snoc T (.log u hu), a => by
    rw [TowerK.mapF_log]
    let _ : Differential (LvlK K _) := ⟨T.D⟩
    let _ : Differential (LvlK K' _) := ⟨(TowerK.mapF φ T).D⟩
    have hφ : ∀ b, LvlK.mapRH φ _ b′ = (LvlK.mapRH φ _ b)′ := fun b => TowerK.mapRH_D φ T b
    show Frac.mapF (LvlK.mapRH φ _) _ = _
    refine Frac.mapF_derivation (LvlK.mapRH φ _) hφ _ _ ?_ a
    simp only [Frac.tpRF, CompPoly.CPolynomial.C_toPoly, ratFuncMap_algebraMap, Polynomial.map_C,
      map_div₀]
    rw [TowerK.mapRH_D φ T u, ← congrFun (LvlK.mapRH_coe φ _) u]
  | _, .snoc T (.exp b), a => by
    let _ : Differential (LvlK K _) := ⟨T.D⟩
    let _ : Differential (LvlK K' _) := ⟨(TowerK.mapF φ T).D⟩
    have hφ : ∀ c, LvlK.mapRH φ _ c′ = (LvlK.mapRH φ _ c)′ := fun c => TowerK.mapRH_D φ T c
    show Frac.mapF (LvlK.mapRH φ _) _ = _
    refine Frac.mapF_derivation (LvlK.mapRH φ _) hφ _ _ ?_ a
    simp only [Frac.tpRF, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
      CompPoly.CPolynomial.X_toPoly, ratFuncMap_algebraMap, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X]
    rw [TowerK.mapRH_D φ T b, ← congrFun (LvlK.mapRH_coe φ _) b]

theorem TowerK.mapF_D (φ : K →+* K') {n : ℕ} (T : TowerK K n) (a : LvlK K n) :
    LvlK.mapF φ n (T.D a) = (TowerK.mapF φ T).D (LvlK.mapF φ n a) := by
  rw [← LvlK.mapRH_coe]; exact TowerK.mapRH_D φ T a

end TowerMap

/-! ## Fractions and the tower's steps under the coefficient map -/

section FracRep

variable {A : Type} [Field A] [DecidableEq A]

theorem Frac.ofP_eval₂ (p : Poly A) : Frac.ofP p = p.toPoly.eval₂ Frac.C Frac.X := by
  apply Frac.toRF_injective
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, ← Frac.toRFHom_apply, Polynomial.hom_eval₂]
  conv_lhs => rw [← Polynomial.eval₂_C_X (p := p.toPoly), Polynomial.hom_eval₂]
  congr 1
  · ext c; simp [RatFunc.algebraMap_C]
  · simp [RatFunc.algebraMap_X]

theorem Frac.eq_ofP_div (f : Frac A) : f = Frac.ofP f.1.num / Frac.ofP f.1.den := by
  apply Frac.toRF_injective
  rw [Frac.toRF_div, Frac.toRF_ofP, Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, RatFn.toRatFunc_ofPoly]
  rfl

theorem Frac.ofP_den_ne_zero (f : Frac A) : Frac.ofP f.1.den ≠ 0 := by
  intro h
  have := congrArg Frac.toRF h
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, Frac.toRF_zero] at this
  exact RatFn.ι_ne_zero f.1.den_ne_zero this

end FracRep

section Steps

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

theorem TowerK.mapF_w (φ : K →+* K') : ∀ {n : ℕ} (T : TowerK K n) (j : Fin n),
    (TowerK.mapF φ T).w j = LvlK.mapF φ n (T.w j)
  | 0, .base, j => Fin.elim0 j
  | _, .snoc T (.log u hu), j => by
    rw [TowerK.mapF_log]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.w, Fin.lastCases_last]
      rw [LvlK.mapF_up, ← TowerK.mapF_D]
      congr 1
      simp only [← LvlK.mapRH_coe, map_div₀]
    · simp only [TowerK.w, Fin.lastCases_castSucc]
      rw [LvlK.mapF_up, TowerK.mapF_w φ T i]
  | _, .snoc T (.exp b), j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.mapF, TowerK.w, Fin.lastCases_last]
      rw [LvlK.mapF_up, TowerK.mapF_D]
    · simp only [TowerK.mapF, TowerK.w, Fin.lastCases_castSucc]
      rw [LvlK.mapF_up, TowerK.mapF_w φ T i]

theorem stepKinds_snoc_log {n : ℕ} (T : TowerK K' n) (u : LvlK K' n) (hu : u ≠ 0) :
    stepKinds (T.snoc (.log u hu)) = stepKinds T ++ [false] := rfl

theorem stepKinds_snoc_exp {n : ℕ} (T : TowerK K' n) (b : LvlK K' n) :
    stepKinds (T.snoc (.exp b)) = stepKinds T ++ [true] := rfl

theorem towEq_spec {n : ℕ} {T₀ T : TowerK K' n} (h : towEq T₀ T = true) :
    stepKinds T₀ = stepKinds T ∧ ∀ j, T₀.w j = T.w j := by
  unfold towEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun j => congrFun (List.ofFn_injective h.2) j⟩

end Steps

/-! ## A field hom and a partial hom agree where they agree on the generators -/

section Agree

open LocalSpecF

variable {Fd : Type} [Field Fd] {D : Derivation ℤ Fd Fd} {L : Type u} [Field L] [Differential L]
variable {A : Type} [Field A] [DecidableEq A]

/-- If a ring hom `G` into `P`'s field and a field hom `ρ` agree (through `P`) on `Frac A`'s
constants and its variable, they agree on every element, and `G` lands in `P.A` (`ρ` is injective,
so every denominator's value is a unit of the local `P.A`). -/
theorem frac_agree (P : Const.LocalSpec D L) (G : Frac A →+* Fd) (ρ : Frac A →+* L)
    (hC : ∀ c, G (Frac.C c) ∈ P.A ∧ F P (G (Frac.C c)) = ρ (Frac.C c))
    (hX : G Frac.X ∈ P.A ∧ F P (G Frac.X) = ρ Frac.X) :
    ∀ a, G a ∈ P.A ∧ F P (G a) = ρ a := by
  have hpoly : ∀ q : A[X], G (q.eval₂ Frac.C Frac.X) ∈ P.A ∧
      F P (G (q.eval₂ Frac.C Frac.X)) = ρ (q.eval₂ Frac.C Frac.X) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.eval₂_add, map_add, map_add]
      exact ⟨P.A.add_mem hp.1 hq.1, by rw [F_add hp.1 hq.1, hp.2, hq.2]⟩
    | monomial n c =>
      rw [Polynomial.eval₂_monomial, map_mul, map_mul, map_pow, map_pow]
      obtain ⟨hc, hcv⟩ := hC c
      obtain ⟨hx, hxv⟩ := hX
      obtain ⟨hxn, hxnv⟩ := LocalSpecF.pow_mem hx n
      exact ⟨P.A.mul_mem hc hxn, by rw [F_mul hc hxn, hcv, hxnv, hxv]⟩
  intro a
  rw [Frac.eq_ofP_div a, Frac.ofP_eval₂, Frac.ofP_eval₂, map_div₀, map_div₀]
  obtain ⟨hn, hnv⟩ := hpoly a.1.num.toPoly
  obtain ⟨hd, hdv⟩ := hpoly a.1.den.toPoly
  have hd0 : ρ (a.1.den.toPoly.eval₂ Frac.C Frac.X) ≠ 0 := by
    rw [← Frac.ofP_eval₂]; exact (map_ne_zero ρ).mpr (Frac.ofP_den_ne_zero a)
  obtain ⟨hi, hiv⟩ := inv_mem hd (by rw [hdv]; exact hd0)
  rw [div_eq_mul_inv]
  exact ⟨P.A.mul_mem hn hi, by rw [F_mul hn hi, hiv, hnv, hdv, div_eq_mul_inv]⟩

end Agree

/-! ## The embedding over the descended tower -/

section Descend

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K]
variable {L : Type u} [Field L] [Differential L]

/-- **Level by level**: over a regular tower `T₀` over `K₀` whose image under `mapF ι` has the walk
tower's steps (`towEq`), with a lift of the walk's level `j` into its top level compatible with the
derivations, a differential embedding `ρ` of `T₀`'s level `j` exists that agrees with the walk's
local specialization through `mapF ι` and the lift. -/
theorem descend (ιh : K₀ →+* K) {N : ℕ} {Ttop : TowerK K N} (P : Const.LocalSpec Ttop.D L)
    (κ'' : K₀ →+* L) (hκc : ∀ c, (κ'' c)′ = 0) (X : L) (hX : X′ = 1)
    (hxR : LvlK.x N ∈ P.A ∧ F P (LvlK.x N) = X)
    (hcR : ∀ c₀, LvlK.cst N (ιh c₀) ∈ P.A ∧ F P (LvlK.cst N (ιh c₀)) = κ'' c₀) :
    ∀ {j : ℕ} (T₀ : TowerK K₀ j) (T : TowerK K j) (lift : LvlK K j →+* LvlK K N),
      stepKinds (TowerK.mapF ιh T₀) = stepKinds T → (∀ i, (TowerK.mapF ιh T₀).w i = T.w i) →
      IsRegularTowerK T₀ → (∀ a, lift (T.D a) = Ttop.D (lift a)) →
      lift (LvlK.x j) = LvlK.x N → (∀ c, lift (LvlK.cst j c) = LvlK.cst N c) →
      (∀ i, lift (T.theta i) ∈ P.A ∧ lift (T.rad i) ∈ P.A ∧ F P (lift (T.rad i)) ≠ 0) →
      ∃ ρ : LvlK K₀ j →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧ ρ (LvlK.x j) = X ∧
        (∀ c, ρ (LvlK.cst j c) = κ'' c) ∧
        ∀ a, lift (LvlK.mapF ιh j a) ∈ P.A ∧ F P (lift (LvlK.mapF ιh j a)) = ρ a
  | 0, .base, .base, lift, _, _, _, _, hx, hc, _ => by
    obtain ⟨ρ, hD, hxρ, hcρ⟩ := exists_baseC κ'' hκc X hX
    refine ⟨ρ, hD, hxρ, hcρ, fun a => ?_⟩
    have key := frac_agree (A := K₀) P (lift.comp (LvlK.mapRH ιh 0)) ρ (fun c => ?_) ?_ a
    · change lift (LvlK.mapRH ιh 0 a) ∈ P.A ∧ F P (lift (LvlK.mapRH ιh 0 a)) = ρ a at key
      rw [congrFun (LvlK.mapRH_coe ιh 0) a] at key; exact key
    · show lift (Frac.mapF ιh (Frac.C c)) ∈ P.A ∧ F P (lift (Frac.mapF ιh (Frac.C c))) = ρ (Frac.C c)
      rw [show Frac.mapF ιh (Frac.C c) = Frac.C (ιh c) from Frac.mapF_C ιh c]
      have := hc (ιh c)
      change lift (LvlK.cst 0 (ιh c)) ∈ P.A ∧ F P (lift (LvlK.cst 0 (ιh c))) = ρ (LvlK.cst 0 c)
      rw [this, hcρ]; exact hcR c
    · show lift (Frac.mapF ιh Frac.X) ∈ P.A ∧ F P (lift (Frac.mapF ιh Frac.X)) = ρ Frac.X
      rw [Frac.mapF_X]
      change lift (LvlK.x 0) ∈ P.A ∧ F P (lift (LvlK.x 0)) = ρ (LvlK.x 0)
      rw [hx, hxρ]; exact hxR
  | j + 1, .snoc T₀' s₀, .snoc T' s, lift, hk, hw, hreg, hD, hx, hc, hgen => by
    set lift' : LvlK K j →+* LvlK K N := lift.comp LvlK.up with hlift'
    -- the prefix pair
    have hmapw : ∀ i : Fin j, (TowerK.mapF ιh T₀').w i = T'.w i := by
      intro i
      have h1 := hw i.castSucc
      rw [TowerK.mapF_w] at h1
      rw [TowerK.mapF_w]
      cases s₀ <;> cases s <;>
        simp only [TowerK.w, Fin.lastCases_castSucc, LvlK.mapF_up] at h1 <;>
        exact LvlK.up_injective h1
    have hkinds : stepKinds (TowerK.mapF ιh T₀') = stepKinds T' ∧
        ((∃ u₀ h₀ u h, s₀ = .log u₀ h₀ ∧ s = .log u h) ∨ (∃ b₀ b, s₀ = .exp b₀ ∧ s = .exp b)) := by
      cases s₀ with
      | log u₀ h₀ =>
        rw [TowerK.mapF_log] at hk
        cases s with
        | log u h =>
          simp only [stepKinds] at hk
          exact ⟨(List.append_inj' hk rfl).1, Or.inl ⟨u₀, h₀, u, h, rfl, rfl⟩⟩
        | exp b =>
          simp only [stepKinds] at hk
          have := (List.append_inj' hk rfl).2; simp at this
      | exp b₀ =>
        cases s with
        | log u h =>
          simp only [TowerK.mapF, stepKinds] at hk
          have := (List.append_inj' hk rfl).2; simp at this
        | exp b =>
          simp only [TowerK.mapF, stepKinds] at hk
          exact ⟨(List.append_inj' hk rfl).1, Or.inr ⟨b₀, b, rfl, rfl⟩⟩
    obtain ⟨hk', hcase⟩ := hkinds
    have hreg' : IsRegularTowerK T₀' := IsRegularTowerK.of_snoc hreg
    have hD' : ∀ a, lift' (T'.D a) = Ttop.D (lift' a) := fun a => by
      rw [hlift', RingHom.comp_apply, RingHom.comp_apply, ← TowerK.D_up T' s a, hD]
    have hx' : lift' (LvlK.x j) = LvlK.x N := hx
    have hc' : ∀ c, lift' (LvlK.cst j c) = LvlK.cst N c := fun c => hc c
    have hgen' : ∀ i, lift' (T'.theta i) ∈ P.A ∧ lift' (T'.rad i) ∈ P.A ∧
        F P (lift' (T'.rad i)) ≠ 0 := by
      intro i
      have := hgen i.castSucc
      rw [thetaK_castSucc, radK_castSucc] at this
      exact this
    obtain ⟨ρ', hDρ', hxρ', hcρ', hag'⟩ :=
      descend ιh P κ'' hκc X hX hxR hcR T₀' T' lift' hk' hmapw hreg' hD' hx' hc' hgen'
    -- `ρ` extends `ρ'` by the generator's value; it agrees with the walk on the new level
    have finish : ∀ (st₀ : StepK K₀ j) (hreg₀ : IsRegularTowerK (T₀'.snoc st₀)) (y : L),
        lift (LvlK.t j) ∈ P.A → F P (lift (LvlK.t j)) = y → StepLawK T₀' ρ' st₀ y →
        ∃ ρ : LvlK K₀ (j + 1) →+* L, (∀ a, ρ ((T₀'.snoc st₀).D a) = (ρ a)′) ∧
          ρ (LvlK.x (j + 1)) = X ∧ (∀ c, ρ (LvlK.cst (j + 1) c) = κ'' c) ∧
          ∀ a, lift (LvlK.mapF ιh (j + 1) a) ∈ P.A ∧ F P (lift (LvlK.mapF ιh (j + 1) a)) = ρ a := by
      intro st₀ hreg₀ y ht hty hlaw
      obtain ⟨ρ, hDρ, hup, htρ⟩ := extend_stepK T₀' st₀ hreg₀ ρ' hDρ' y hlaw
      refine ⟨ρ, hDρ, ?_, fun c => ?_, fun a => ?_⟩
      · change ρ (LvlK.up (LvlK.x j)) = X; rw [hup, hxρ']
      · change ρ (LvlK.up (LvlK.cst j c)) = κ'' c; rw [hup, hcρ']
      · have key := frac_agree (A := LvlK K₀ j) P (lift.comp (LvlK.mapRH ιh (j + 1))) ρ
          (fun c => ?_) ?_ a
        · change lift (LvlK.mapRH ιh (j + 1) a) ∈ P.A ∧
            F P (lift (LvlK.mapRH ιh (j + 1) a)) = ρ a at key
          rw [congrFun (LvlK.mapRH_coe ιh (j + 1)) a] at key; exact key
        · change lift (Frac.mapF (LvlK.mapRH ιh j) (Frac.C c)) ∈ P.A ∧
            F P (lift (Frac.mapF (LvlK.mapRH ιh j) (Frac.C c))) = ρ (Frac.C c)
          rw [Frac.mapF_C]
          have := hag' c
          rw [← congrFun (LvlK.mapRH_coe ιh j) c] at this
          change lift (LvlK.up (LvlK.mapRH ιh j c)) ∈ P.A ∧
            F P (lift (LvlK.up (LvlK.mapRH ιh j c))) = ρ (LvlK.up c)
          rw [hup]; exact this
        · change lift (Frac.mapF (LvlK.mapRH ιh j) Frac.X) ∈ P.A ∧
            F P (lift (Frac.mapF (LvlK.mapRH ιh j) Frac.X)) = ρ Frac.X
          rw [Frac.mapF_X]
          change lift (LvlK.t j) ∈ P.A ∧ F P (lift (LvlK.t j)) = ρ (LvlK.t j)
          rw [htρ]; exact ⟨ht, hty⟩
    rcases hcase with ⟨u₀, h₀, u, h, rfl, rfl⟩ | ⟨b₀, b, rfl, rfl⟩
    · have ht : lift (LvlK.t j) ∈ P.A := by
        have := (hgen (Fin.last j)).1; simpa [TowerK.theta] using this
      have hwlast := hw (Fin.last j)
      rw [TowerK.mapF_w] at hwlast
      simp only [TowerK.w, Fin.lastCases_last, LvlK.mapF_up] at hwlast
      have hDt : Ttop.D (lift (LvlK.t j)) = lift' (LvlK.mapF ιh j (T₀'.D u₀ / u₀)) := by
        rw [← hD, TowerK.D_log_t, ← hwlast]; rfl
      refine finish _ hreg _ ht rfl ?_
      change (F P (lift (LvlK.t j)))′ = ρ' (T₀'.D u₀) / ρ' u₀
      rw [← F_deriv ht, hDt, (hag' _).2, map_div₀]
    · have ht : lift (LvlK.t j) ∈ P.A := by
        have := (hgen (Fin.last j)).2.1; simpa [TowerK.rad] using this
      have ht0 : F P (lift (LvlK.t j)) ≠ 0 := by
        have := (hgen (Fin.last j)).2.2; simpa [TowerK.rad] using this
      have hwlast := hw (Fin.last j)
      rw [TowerK.mapF_w] at hwlast
      simp only [TowerK.w, Fin.lastCases_last, LvlK.mapF_up] at hwlast
      have hDt : Ttop.D (lift (LvlK.t j)) = lift' (LvlK.mapF ιh j (T₀'.D b₀)) * lift (LvlK.t j) := by
        rw [← hD, TowerK.D_exp_t, map_mul, ← hwlast]; rfl
      refine finish _ hreg _ ht rfl ⟨ht0, ?_⟩
      rw [← F_deriv ht, hDt, F_mul (hag' _).1 ht, (hag' _).2]

end Descend

section GenTop

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K]

/-- The generators lifted to the top level depend only on the level. -/
theorem genTop_mapF (ιh : K₀ →+* K) : ∀ {n : ℕ} (T₀ : TowerK K₀ n) (T : TowerK K n) (j : Fin n),
    LvlK.mapF ιh n (genTop T₀ j) = genTop T j
  | 0, .base, .base, j => Fin.elim0 j
  | n + 1, .snoc T₀ s₀, .snoc T s, j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [genTop, Fin.lastCases_last]; exact LvlK.mapF_t ιh n
    · simp only [genTop, Fin.lastCases_castSucc]
      rw [LvlK.mapF_up, genTop_mapF ιh T₀ T i]

end GenTop

/-! ## TB-S2 -/

section S2

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- TB-S2 with the subterms' values in the field `ρ`'s image generates over `C` (for TB-S3). -/
theorem repOfC_specialize_full (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)
    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)
    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
    (hW : c.hasW = false)
    {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧
      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧
      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X ∧
      ∀ p < e₀.subterms.length, (e₀.subterms.getD p .x).eval ((algebraMap C L).comp κ) S X ∈
        (IntermediateField.adjoin C (Set.range ρ)).toSubfield := by
  obtain ⟨hιi, P0, hP0ι, -, ⟨I⟩⟩ := walk_specInv ι J σ e₀ c o h hW κ hconst S X hX hLD s hs hA hdef
  obtain ⟨htow, htop, hreg⟩ := repOfC_ok_some h hd
  obtain ⟨-, -, st, -, -, v, dsc, hv, ho⟩ := repOfC_ok_walk h
  have hcov := repOfC_covers h hW
  have htopmem : ((e₀.mapC ι).subterms.length - 1, o.top) ∈ o.vals := by
    subst ho; exact StC.mem_val_of_get hv
  subst hι
  obtain ⟨hk, hwq⟩ := towEq_spec htow
  refine ⟨hreg, ?_⟩
  obtain ⟨ρ, hD, hx, hc, hag⟩ := descend ιh (Ttop := o.T) I.P ((algebraMap C L).comp κ)
    (fun c => hconst _) X hX I.hx
    (fun c₀ => by
      obtain ⟨h1, h2⟩ := I.hc (ιh c₀) (hP0ι c₀).1
      exact ⟨h1, h2.trans (hP0ι c₀).2⟩)
    T₀ o.T (RingHom.id _) hk hwq hreg (fun a => rfl) rfl (fun c => rfl)
    (fun i => ⟨(I.hθ i).1, (I.hθ i).2.1, I.rad_ne_zero i⟩)
  refine ⟨ρ, hD, hx, hc, ?_, fun p hp => ?_⟩
  · rw [← (hag top₀).2]
    change F I.P (LvlK.mapF ιh o.n top₀) = _
    rw [htop]
    obtain ⟨-, hvF⟩ := I.hval _ htopmem
    rw [hvF, subterms_mapC hιi, List.length_map, getD_of_getElem?K (ExprK.getElem?_subterms_last e₀)]
  · obtain ⟨w, hw⟩ := hcov p (by rw [subterms_mapC hιi, List.length_map]; exact hp)
    obtain ⟨-, hwF⟩ := I.hval _ hw
    rw [← hwF]
    refine (Subfield.closure_le.mpr ?_) (I.hfv _ hw)
    rintro y (⟨a, rfl⟩ | rfl | ⟨j, rfl⟩)
    · exact (IntermediateField.adjoin C (Set.range ρ)).algebraMap_mem a
    · rw [← hx]; exact IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    · change F I.P (genTop o.T j) ∈ _
      rw [← genTop_mapF ιh T₀ o.T j]
      have := (hag (genTop T₀ j)).2
      rw [RingHom.id_apply] at this
      rw [this]
      exact IntermediateField.subset_adjoin C _ ⟨_, rfl⟩

set_option linter.unusedVariables false in
/-- **TB-S2 (v3). The specialization theorem (D2).** With a descent and without witness generators,
at the actual values: for every reading `κ` of `K₀` and every structure where `e₀` is defined, with
the ledger's data defined, the symbols' values `s` and `CertInA`, the tower over `K₀` has a
differential embedding sending the top value over `K₀` to `e₀`'s evaluation. No hypothesis on the
symbols' values (no `SpecDefined`: TB-S2a). -/
theorem repOfC_specialize (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)
    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)
    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
    (hW : c.hasW = false)
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hA : CertInA ι σ c o κ s S)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧
      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧
      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X := by
  obtain ⟨hreg, ρ, hD, hx, hc, htop, -⟩ := repOfC_specialize_full ι ιh hι J σ e₀ c o h T₀ top₀ hd hW
    κ hconst S X hX hLD s hs hA hdef
  exact ⟨hreg, ρ, hD, hx, hc, htop⟩

end S2

end Risch.TB
