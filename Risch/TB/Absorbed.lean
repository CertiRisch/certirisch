import Risch.TB.Guard
import Risch.TB.Spec2

/-!
# ADR 0055, stage 2: TB-S7 (`absorbed_nonvacuous`), on the positivity witness

The lead's decisions (2026-11-27): TB-S7 is stage 2's, proved on the positivity witness (the
input's `log a` node and an odd `n`, read in the input expression). Parts:

* `exists_psi`: `CertInA`'s specialization exists over `FQ` for any symbol values (the symbols are
  algebraically independent over `K₀`: `symEval_injective`);
* `witness_pos`: a checked witness makes `κ b₀` a positive real wherever the input is defined in
  `cS r` at real parameters (`P` is a multiplicative group without `−1`);
* `absorbed_nonvacuous` (TB-S7, the signed-off text).
-/

namespace Risch.TB

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

section Psi
open Risch Risch.FF Risch.M2I MvPolynomial



/-- The variables' equivalence: `Fin J ⊕ Fin (k+1) ≃ Fin (k+J+1)`, `inl j ↦ k+1+j`, `inr i ↦ i`. -/
def symEquiv (k J : ℕ) : Fin J ⊕ Fin (k + 1) ≃ Fin (k + J + 1) :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (by omega)))

theorem symEquiv_inl (k J : ℕ) (j : Fin J) : (symEquiv k J (Sum.inl j) : ℕ) = k + 1 + j := by
  simp [symEquiv]

theorem symEquiv_inr (k J : ℕ) (i : Fin (k + 1)) : (symEquiv k J (Sum.inr i) : ℕ) = i := by
  simp [symEquiv]

theorem symEquiv_comp_inr (k J : ℕ) :
    (symEquiv k J ∘ Sum.inr) = Fin.castLE (by omega : k + 1 ≤ k + J + 1) := by
  funext i; ext; simp [symEquiv_inr]

/-- The lift of `ℤ[c₀,…,c_k]` into the big fraction field. -/
noncomputable def liftR (k J : ℕ) :
    MvPolynomial (Fin (k + 1)) ℤ →+* FractionRing (MvPolynomial (Fin (k + J + 1)) ℤ) :=
  (algebraMap _ _).comp (rename (R := ℤ) (Fin.castLE (by omega : k + 1 ≤ k + J + 1))).toRingHom

/-- The symbols in the big fraction field. -/
noncomputable def newV (k J : ℕ) (j : Fin J) : FractionRing (MvPolynomial (Fin (k + J + 1)) ℤ) :=
  algebraMap (MvPolynomial (Fin (k + J + 1)) ℤ) _ (X (symEquiv k J (Sum.inl j)))

theorem eval₂_liftR_newV (k J : ℕ) :
    (eval₂Hom (liftR k J) (newV k J) : MvPolynomial (Fin J) (MvPolynomial (Fin (k + 1)) ℤ) →+* _) =
      (algebraMap (MvPolynomial (Fin (k + J + 1)) ℤ) _).comp ((rename (R := ℤ) (symEquiv k J)).toRingHom.comp
        (sumAlgEquiv ℤ (Fin J) (Fin (k + 1))).symm.toAlgHom.toRingHom) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply]
    have h1 : (sumAlgEquiv ℤ (Fin J) (Fin (k + 1))).symm (C r) = rename Sum.inr r := by
      apply (sumAlgEquiv ℤ (Fin J) (Fin (k + 1))).injective
      rw [AlgEquiv.apply_symm_apply]
      have := congrArg (fun f => f r) (sumAlgEquiv_comp_rename_inr (R := ℤ) (S₁ := Fin J) (S₂ := Fin (k + 1)))
      simpa using this.symm
    show liftR k J r = algebraMap (MvPolynomial (Fin (k + J + 1)) ℤ) _
      (rename (symEquiv k J) ((sumAlgEquiv ℤ (Fin J) (Fin (k + 1))).symm (C r)))
    rw [h1, rename_rename, symEquiv_comp_inr]
    rfl
  · intro j
    simp [newV]

theorem eval₂_liftR_injective (k J : ℕ) :
    Function.Injective (eval₂Hom (liftR k J) (newV k J)) := by
  rw [eval₂_liftR_newV]
  exact (IsFractionRing.injective _ _).comp
    ((rename_injective _ (symEquiv k J).injective).comp (sumAlgEquiv ℤ _ _).symm.injective)

/-- **The symbols are algebraically independent over `K₀`'s fraction field.** -/
theorem eval₂_liftFrac_injective (k J : ℕ) :
    Function.Injective (eval₂Hom (FQL.liftFrac (k := k) J) (newV k J)) := by
  let _ : Algebra (MvPolynomial (Fin (k + 1)) ℤ) (FractionRing (MvPolynomial (Fin (k + J + 1)) ℤ)) :=
    (liftR k J).toAlgebra
  let _ : Algebra (FractionRing (MvPolynomial (Fin (k + 1)) ℤ))
      (FractionRing (MvPolynomial (Fin (k + J + 1)) ℤ)) := (FQL.liftFrac (k := k) J).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (k + 1)) ℤ) (FractionRing (MvPolynomial (Fin (k + 1)) ℤ))
      (FractionRing (MvPolynomial (Fin (k + J + 1)) ℤ)) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      show liftR k J r = FQL.liftFrac J (algebraMap _ _ r)
      rw [FQL.liftFrac, IsFractionRing.lift_algebraMap]
      rfl
  have : Algebra.IsAlgebraic (MvPolynomial (Fin (k + 1)) ℤ)
      (FractionRing (MvPolynomial (Fin (k + 1)) ℤ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have h0 : AlgebraicIndependent (MvPolynomial (Fin (k + 1)) ℤ) (newV k J) := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q h
    rw [aeval_def, aeval_def] at h
    exact eval₂_liftR_injective k J h
  have h1 := h0.extendScalars (FractionRing (MvPolynomial (Fin (k + 1)) ℤ))
  rw [algebraicIndependent_iff_injective_aeval] at h1
  intro p q h
  apply h1
  rw [aeval_def, aeval_def]
  exact h

theorem toFrac_fvar (n : ℕ) (i : Fin (n + 1)) :
    FQ.toFrac (FQ.fvar n i) = algebraMap (MvPolynomial (Fin (n + 1)) ℤ) _ (X i) := by
  rw [FQ.fvar, FQ.toFrac_mk, FQpair.value, FQpair.ι, FQpair.ι]
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  simp [denK, SP.den, SP.den.denT, FQpair.pone, hi]

theorem symsFQ_length (k J : ℕ) : (symsFQ k J).length = J := by simp [symsFQ]

theorem toFrac_syms (k J : ℕ) (j : Fin J) :
    FQ.toFrac ((symsFQ k J).getD j 0) = newV k J j := by
  have hj : k + 1 + (j : ℕ) < k + J + 1 := by omega
  have h1 : (symsFQ k J).getD j 0 = FQ.fvar (k + J) ⟨k + 1 + j, hj⟩ := by
    simp [symsFQ]; rw [dif_pos (by omega)]
  rw [h1, toFrac_fvar, newV]
  congr 2

/-- `ι` as a ring hom. -/
noncomputable def liftHom (k J : ℕ) : FQ k →+* FQ (k + J) where
  toFun := FQL.liftFn J
  map_one' := (FQL.liftFn_hom J).1
  map_mul' := (FQL.liftFn_hom J).2.1
  map_zero' := (FQL.liftFn_hom J).2.2.1
  map_add' := (FQL.liftFn_hom J).2.2.2

/-- Polynomials in the symbols over `K₀`, evaluated in `K'`. -/
noncomputable def symEval (k J : ℕ) : MvPolynomial (Fin J) (FQ k) →+* FQ (k + J) :=
  eval₂Hom (liftHom k J) fun j => (symsFQ k J).getD j 0

theorem symEval_injective (k J : ℕ) : Function.Injective (symEval k J) := by
  have hc : (FQ.toFracHom (k := k + J)).comp (symEval k J) =
      (eval₂Hom (FQL.liftFrac (k := k) J) (newV k J)).comp (MvPolynomial.map FQ.toFracHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [symEval, liftHom, FQ.toFracHom, FQL.toFrac_liftFn]
    · intro j
      simp only [symEval, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X, map_X]
      exact toFrac_syms k J j
  intro p q h
  have h2 := congrArg (FQ.toFracHom (k := k + J)) h
  have h3 : ((eval₂Hom (FQL.liftFrac (k := k) J) (newV k J)).comp (MvPolynomial.map FQ.toFracHom)) p =
      ((eval₂Hom (FQL.liftFrac (k := k) J) (newV k J)).comp (MvPolynomial.map FQ.toFracHom)) q := by
    rw [← hc]; exact h2
  exact MvPolynomial.map_injective _ FQ.toFrac_injective (eval₂_liftFrac_injective k J h3)

/-- The subring the symbols generate over `K₀` is `symEval`'s range. -/
theorem closure_eq_range (k J : ℕ) :
    Subring.closure (Set.range (FQL.liftFn (k := k) J) ∪ {y | y ∈ symsFQ k J}) =
      (symEval k J).range := by
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · exact ⟨C c, by simp [symEval, liftHom]⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have hiJ : i < J := by simpa [symsFQ_length] using hi
      refine ⟨X ⟨i, hiJ⟩, ?_⟩
      simp only [symEval, coe_eval₂Hom, eval₂_X]
      exact List.getD_eq_getElem _ _ hi
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C c => exact Subring.subset_closure (Or.inl ⟨c, by simp [symEval, liftHom]⟩)
    | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine Subring.mul_mem _ hp (Subring.subset_closure (Or.inr ?_))
      simp only [symEval, coe_eval₂Hom, eval₂_X]
      show (symsFQ k J).getD j 0 ∈ symsFQ k J
      rw [List.getD_eq_getElem _ _ (by simp [symsFQ_length])]
      exact List.getElem_mem _

/-- **`CertInA`'s specialization exists over `FQ`**: on the subring the symbols generate over `K₀`,
a ring hom reading `K₀` by `κ` and the `i`-th symbol as `sᵢ`, for any values `s`. -/
theorem exists_psi (k J : ℕ) {C : Type*} [CommRing C] (κ : FQ k →+* C) (s : List C) :
    ∃ ψ : Subring.closure (Set.range (FQL.liftFn (k := k) J) ∪ {y | y ∈ symsFQ k J}) →+* C,
      (∀ c₀ (h : FQL.liftFn J c₀ ∈ Subring.closure (Set.range (FQL.liftFn (k := k) J) ∪
          {y | y ∈ symsFQ k J})), ψ ⟨FQL.liftFn J c₀, h⟩ = κ c₀) ∧
      (∀ i < (symsFQ k J).length, ∀ h : (symsFQ k J).getD i 0 ∈ Subring.closure
          (Set.range (FQL.liftFn (k := k) J) ∪ {y | y ∈ symsFQ k J}),
        ψ ⟨(symsFQ k J).getD i 0, h⟩ = s.getD i 0) := by
  set Z := Subring.closure (Set.range (FQL.liftFn (k := k) J) ∪ {y | y ∈ symsFQ k J})
  have hZ := closure_eq_range k J
  let e : MvPolynomial (Fin J) (FQ k) ≃+* (symEval k J).range :=
    RingEquiv.ofBijective (symEval k J).rangeRestrict
      ⟨fun p q h => symEval_injective k J (congrArg Subtype.val h), (symEval k J).rangeRestrict_surjective⟩
  let Ψ : MvPolynomial (Fin J) (FQ k) →+* C := eval₂Hom κ fun j => s.getD j 0
  refine ⟨Ψ.comp (e.symm.toRingHom.comp (RingEquiv.subringCongr hZ).toRingHom), ?_, ?_⟩
  · intro c₀ h
    have : e.symm ⟨FQL.liftFn J c₀, hZ ▸ h⟩ = MvPolynomial.C c₀ := by
      rw [RingEquiv.symm_apply_eq]; apply Subtype.ext
      show FQL.liftFn J c₀ = symEval k J (MvPolynomial.C c₀)
      simp [symEval, liftHom]
    simp only [RingHom.coe_comp, Function.comp_apply]
    erw [this]; simp [Ψ]
  · intro i hi h
    have hiJ : i < J := by simpa [symsFQ_length] using hi
    have : e.symm ⟨(symsFQ k J).getD i 0, hZ ▸ h⟩ = X ⟨i, hiJ⟩ := by
      rw [RingEquiv.symm_apply_eq]; apply Subtype.ext
      show (symsFQ k J).getD i 0 = symEval k J (X ⟨i, hiJ⟩)
      simp only [symEval, coe_eval₂Hom, eval₂_X]
    simp only [RingHom.coe_comp, Function.comp_apply]
    erw [this]; simp [Ψ]

end Psi

section Pos
open Risch Risch.FF Risch.M2I Risch.Analytic
open Risch.Build (ExpLog)



theorem cS_E_real (r y : ℝ) :
    (cS r).E (algebraMap ℂ (M (r : ℂ)) (y : ℂ)) = algebraMap ℂ (M (r : ℂ)) (Real.exp y : ℂ) := by
  have hm := cS_real r y
  have h1 : algebraMap ℂ (M (r : ℂ)) (y : ℂ) =
      mk (r : ℂ) (fun _ => (y : ℂ)) (analyticAt_const (v := (y : ℂ))).meromorphicAt := rfl
  show Ec r _ = _
  rw [h1, Ec_mk analyticAt_const (h1 ▸ hm)]
  rw [show algebraMap ℂ (M (r : ℂ)) (Real.exp y : ℂ) =
      mk (r : ℂ) (fun _ => (Real.exp y : ℂ)) (analyticAt_const (v := (Real.exp y : ℂ))).meromorphicAt from rfl]
  congr 1
  funext z; simp [Complex.ofReal_exp]

/-- A positive real constant lies in `P`. -/
theorem cS_pos_mem_P (r y : ℝ) (hy : 0 < y) : algebraMap ℂ (M (r : ℂ)) (y : ℂ) ∈ (cS r).P := by
  have := (cS r).E_mem _ (cS_real r (Real.log y))
  rwa [cS_E_real, Real.exp_log hy] at this

/-- `Lg` of a positive real constant is its real logarithm. -/
theorem cS_Lg_pos (r y : ℝ) (hy : 0 < y) :
    (cS r).Lg (algebraMap ℂ (M (r : ℂ)) (y : ℂ)) = algebraMap ℂ (M (r : ℂ)) (Real.log y : ℂ) := by
  have h := (cS r).Lg_E _ (cS_real r (Real.log y))
  rwa [cS_E_real, Real.exp_log hy] at h

section Flat

variable {K : Type} [Field K] [DecidableEq K] {L : Type u} [Field L] [Differential L]

theorem list_prod_zpow (l : List L) (z : ℤ) : l.prod ^ z = (l.map (· ^ z)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, mul_zpow, ih]

theorem list_prod_inv (l : List L) : l.prod⁻¹ = (l.map (·⁻¹)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, mul_inv, ih, mul_comm]

/-- `flatP` is a factorization of the value. -/
theorem flatP_eval (σ' : K →+* L) (S : ExpLog L) (X : L) (a : ExprK K) :
    a.eval σ' S X = σ' (flatP a).1 * ((flatP a).2.map fun tk => tk.1.eval σ' S X ^ tk.2).prod := by
  induction a with
  | cst c => simp [flatP, ExprK.eval]
  | mul a b iha ihb =>
    simp only [flatP, ExprK.eval, map_mul, List.map_append, List.prod_append]
    rw [iha, ihb]; ring
  | inv a ih =>
    simp only [flatP, ExprK.eval, map_inv₀, List.map_map]
    rw [ih, mul_inv, list_prod_inv, List.map_map]
    congr 2; apply List.map_congr_left; intro tk _; simp [zpow_neg]
  | zpow a z ih =>
    simp only [flatP, ExprK.eval, map_zpow₀, List.map_map]
    rw [ih, mul_zpow, list_prod_zpow, List.map_map]
    congr 2; apply List.map_congr_left; intro tk _; simp [zpow_mul]
  | neg a ih =>
    simp only [flatP, ExprK.eval, map_neg]
    rw [ih]; ring
  | x => simp [flatP, ExprK.eval]
  | add a b _ _ => simp [flatP, ExprK.eval]
  | exp a _ => simp [flatP, ExprK.eval]
  | log a _ => simp [flatP, ExprK.eval]

/-- `flatP`'s atoms are defined where the expression is. -/
theorem flatP_defined (σ' : K →+* L) (S : ExpLog L) (X : L) (a : ExprK K) (h : a.Defined σ' S X) :
    ∀ tk ∈ (flatP a).2, tk.1.Defined σ' S X := by
  induction a with
  | cst c => simp [flatP]
  | mul a b iha ihb =>
    intro tk htk
    simp only [flatP, List.mem_append] at htk
    rcases htk with htk | htk
    · exact iha h.1 tk htk
    · exact ihb h.2 tk htk
  | inv a ih =>
    intro tk htk
    simp only [flatP, List.mem_map] at htk
    obtain ⟨t, ht, rfl⟩ := htk
    exact ih h.1 t ht
  | zpow a z ih =>
    intro tk htk
    simp only [flatP, List.mem_map] at htk
    obtain ⟨t, ht, rfl⟩ := htk
    exact ih h.1 t ht
  | neg a ih => exact ih h
  | x => intro tk htk; simp [flatP] at htk; subst htk; exact h
  | add a b _ _ => intro tk htk; simp [flatP] at htk; subst htk; exact h
  | exp a _ => intro tk htk; simp [flatP] at htk; subst htk; exact h
  | log a _ => intro tk htk; simp [flatP] at htk; subst htk; exact h

end Flat

section MapFlat

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]

theorem flatP_mapC (φ : K₀ →+* K) (a : ExprK K₀) :
    flatP (a.mapC φ) = (φ (flatP a).1, (flatP a).2.map fun tk => (tk.1.mapC φ, tk.2)) := by
  induction a with
  | cst c => simp [flatP, ExprK.mapC]
  | mul a b iha ihb => simp [flatP, ExprK.mapC, iha, ihb]
  | inv a ih => simp [flatP, ExprK.mapC, ih, Function.comp_def]
  | zpow a z ih => simp [flatP, ExprK.mapC, ih, Function.comp_def]
  | neg a ih => simp [flatP, ExprK.mapC, ih]
  | x => simp [flatP, ExprK.mapC]
  | add a b _ _ => simp [flatP, ExprK.mapC]
  | exp a _ => simp [flatP, ExprK.mapC]
  | log a _ => simp [flatP, ExprK.mapC]

end MapFlat

section PGroup

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L)

theorem one_mem_P : (1 : L) ∈ S.P := by
  have := S.E_mem 0 S.A.zero_mem; rwa [S.E_zero] at this

theorem inv_mem_P {p : L} (hp : p ∈ S.P) : p⁻¹ ∈ S.P := by
  have := S.div_mem_P (one_mem_P S) hp; rwa [one_div] at this

theorem mul_mem_P {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : p * q ∈ S.P := by
  have := S.div_mem_P hp (inv_mem_P S hq); rwa [div_inv_eq_mul] at this

theorem npow_mem_P {p : L} (hp : p ∈ S.P) : ∀ n : ℕ, p ^ n ∈ S.P
  | 0 => by simpa using one_mem_P S
  | n + 1 => by rw [pow_succ]; exact mul_mem_P S (npow_mem_P hp n) hp

theorem zpow_mem_P {p : L} (hp : p ∈ S.P) (z : ℤ) : p ^ z ∈ S.P := by
  cases z with
  | ofNat n => simpa using npow_mem_P S hp n
  | negSucc n => rw [zpow_negSucc]; exact inv_mem_P S (npow_mem_P S hp _)

theorem prod_mem_P (l : List L) (h : ∀ p ∈ l, p ∈ S.P) : l.prod ∈ S.P := by
  induction l with
  | nil => simpa using one_mem_P S
  | cons a l ih =>
    rw [List.prod_cons]
    exact mul_mem_P S (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

end PGroup

section Witness

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]

theorem defined_of_mem {L : Type u} [Field L] [Differential L] {σ' : K₀ →+* L} {S : ExpLog L} {X : L}
    {e s : ExprK K₀} (h : e.Defined σ' S X) (hs : s ∈ e.subterms) : s.Defined σ' S X := by
  rw [ExprK.defined_iff] at h ⊢
  intro t ht
  exact h t (ExprK.mem_subterms.mpr
    (ExprK.allSub_trans (ExprK.mem_subterms.mp ht) (ExprK.mem_subterms.mp hs)))

theorem posAtom_cases {sub : List (ExprK K)} {t : ExprK K} (h : posAtom sub t = true) :
    (∃ u, t = .exp u) ∨ ExprK.log t ∈ sub := by
  cases t <;> simp_all [posAtom, List.contains_iff_mem]

/-- **The positivity witness's meaning** (stage 2, for TB-S7): a checked witness for `ι b₀` on the
input makes `κ b₀` a positive real wherever the input is defined in `cS r` at real parameters. -/
theorem witness_pos (φ : K₀ →+* K) (κ : K₀ →+* ℂ) (hκ : RealK κ) (r : ℝ) (e₀ : ExprK K₀)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (b₀ : K₀) (hb : b₀ ≠ 0) (w : ℕ × ℤ × ℚ)
    (hw : posWitOK (e₀.mapC φ).subterms (φ b₀) w = true) :
    0 < (κ b₀).re ∧ κ b₀ = ((κ b₀).re : ℂ) := by
  set σ' := (algebraMap ℂ (M (r : ℂ))).comp κ
  have hre : κ b₀ = ((κ b₀).re : ℂ) := Complex.ext (by simp) (by simp [hκ b₀])
  refine ⟨?_, hre⟩
  unfold posWitOK at hw
  rw [subterms_mapC φ.injective, List.getElem?_map] at hw
  cases hp : e₀.subterms[w.1]? with
  | none => simp [hp] at hw
  | some s₀ =>
  cases s₀ with
  | log a₀ =>
    simp only [hp, Option.map_some, ExprK.mapC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true, flatP_mapC, List.mem_map] at hw
    obtain ⟨⟨⟨hodd, hq⟩, hat⟩, hC⟩ := hw
    have hC0 : (flatP a₀).1 = (w.2.2 : K₀) * b₀ ^ w.2.1 := by
      apply φ.injective; rw [hC, map_mul, map_ratCast, map_zpow₀]
    have hlog : ExprK.log a₀ ∈ e₀.subterms := List.mem_of_getElem? hp
    have hP : a₀.eval σ' (cS r) (X (r : ℂ)) ∈ (cS r).P :=
      (ExprK.defined_iff _ _ _ e₀).mp hdef _ hlog
    have hda : a₀.Defined σ' (cS r) (X (r : ℂ)) := (defined_of_mem hdef hlog).1
    have hatP : ∀ tk ∈ (flatP a₀).2, tk.1.eval σ' (cS r) (X (r : ℂ)) ∈ (cS r).P := by
      intro tk htk
      have h1 := hat (tk.1.mapC φ, tk.2) ⟨tk, htk, rfl⟩
      rcases posAtom_cases h1 with ⟨u, hu⟩ | hl
      · cases ht : tk.1 with
        | exp u₀ =>
          have hd := flatP_defined σ' (cS r) (X (r : ℂ)) a₀ hda tk htk
          rw [ht] at hd
          exact (cS r).E_mem _ hd.2
        | _ => rw [ht] at hu; simp [ExprK.mapC] at hu
      · rw [List.mem_map] at hl
        obtain ⟨s, hs, hseq⟩ := hl
        have : s = ExprK.log tk.1 := ExprK.mapC_injective φ.injective (by rw [hseq]; rfl)
        subst this
        exact (ExprK.defined_iff _ _ _ e₀).mp hdef _ hs
    have hprod : ((flatP a₀).2.map fun tk => tk.1.eval σ' (cS r) (X (r : ℂ)) ^ tk.2).prod ∈ (cS r).P :=
      prod_mem_P _ _ fun p hp => by
        obtain ⟨tk, htk, rfl⟩ := List.mem_map.mp hp
        exact zpow_mem_P _ (hatP tk htk) _
    have hCP : σ' (flatP a₀).1 ∈ (cS r).P := by
      have he := flatP_eval σ' (cS r) (X (r : ℂ)) a₀
      have hne := (cS r).P_ne_zero _ hprod
      have : σ' (flatP a₀).1 = a₀.eval σ' (cS r) (X (r : ℂ)) *
          (((flatP a₀).2.map fun tk => tk.1.eval σ' (cS r) (X (r : ℂ)) ^ tk.2).prod)⁻¹ := by
        rw [he, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [this]; exact mul_mem_P _ hP (inv_mem_P _ hprod)
    set y := (κ b₀).re
    have hy0 : y ≠ 0 := by
      intro h0
      have : κ b₀ = 0 := by rw [hre, h0]; simp
      exact hb (by simpa using (map_eq_zero κ).mp this)
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · exfalso
      have hodd' : Odd w.2.1 := Int.odd_iff.mpr (by simpa using hodd)
      set v : ℝ := (w.2.2 : ℝ) * y ^ w.2.1
      have hv : v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hq) ((hodd'.zpow_neg_iff).mpr hneg)
      have hvP : algebraMap ℂ (M (r : ℂ)) (v : ℂ) ∈ (cS r).P := by
        have : σ' (flatP a₀).1 = algebraMap ℂ (M (r : ℂ)) (v : ℂ) := by
          simp only [σ', RingHom.coe_comp, Function.comp_apply, hC0, map_mul, map_ratCast,
            map_zpow₀, v]
          rw [hre]; push_cast; rfl
        rw [← this]; exact hCP
      have hmP := cS_pos_mem_P r (-v) (by linarith)
      have := (cS r).div_mem_P hvP hmP
      have hvne : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne
      rw [← map_div₀, Complex.ofReal_neg, div_neg, div_self hvne, map_neg, map_one] at this
      exact (cS r).neg_one_not_mem_P this
    · exact hpos
  | _ => simp [hp, ExprK.mapC] at hw

end Witness

end Pos

section Ext
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I



variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- Every shift of the walk is `0` (an exp step) or some `genL` visit's shift. -/
theorem walk_sh {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {vs : List (ℕ × AnnC K)}
    (hW : ∀ pa ∈ vs, ∀ u h, pa.2 ≠ .genW u h) {st : StC K} (hw : walkC σ L sub vs = .ok st) :
    ∀ y ∈ st.sh, y = 0 ∨ ∃ pa ∈ vs, pa.2 = .genL y := by
  refine walkC_induction' (fun s => ∀ y ∈ s.sh, y = 0 ∨ ∃ pa ∈ vs, pa.2 = .genL y)
    (fun y hy => by simp [StC.init] at hy) ?_ hW hw
  intro s p a s' hmem _ hv ih
  cases hv with
  | genL b vb hv0 h _ _ =>
    intro y hy
    simp only [StC.push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ih y hy
    · exact .inr ⟨_, hmem, rfl⟩
  | genE =>
    intro y hy
    simp only [StC.push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact ih y hy
    · exact .inl rfl
  | _ => exact ih

/-- The checker's facts on a certificate with a descent. -/
theorem repOfC_ok_descent {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) {T₀ : TowerK K₀ o.n} {top₀ : LvlK K₀ o.n}
    (hd : o.descent = some (T₀, top₀)) :
    σ.length = J ∧ ledgerOK J c.ledger = true ∧ o.ledger = c.ledger ∧
    (∃ st, walkC σ c.ledger e.subterms c.visit = .ok st ∧ o.sh = st.sh) ∧
    ∃ d, c.descent = some d ∧ c.ledger = d.ledger₀.map (LedgerE.map ι) ∧
      (∃ hs, shiftsOK ι J σ hs d.shifts₀ = true ∧ ∀ pa ∈ c.visit, ∀ y, pa.2 = .genL y → y ∈ hs) ∧
      posOK e.subterms c.ledger d.posW = true := by
  unfold repOfC at h
  by_cases h1 : σ.length = J
  swap; · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2 : ledgerOK J c.ledger = true
  swap; · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2' : exactOK c.ledger c.visit = true
  swap; · simp [h1, h2, h2', throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  cases hw : walkC σ c.ledger e.subterms c.visit with
  | error m => simp [h1, h2, h2', hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  | ok s =>
    by_cases h3 : s.val.length = e.subterms.length
    swap; · simp [h1, h2, h2', hw, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    cases hv : s.get (e.subterms.length - 1) with
    | none => simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    | some v =>
      simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure, StC.getE] at h
      split at h
      · split_ifs at h; cases h; simp at hd
      · rename_i d hdc
        split_ifs at h with hn h4 h5 h6 h7 h8 h9
        cases h
        refine ⟨h1, h2, rfl, ⟨s, rfl, rfl⟩, d, hdc, by simpa using h6,
          ⟨_, by simpa using h7, fun pa hpa y hy => List.mem_filterMap.mpr ⟨pa, hpa, by rw [hy]⟩⟩,
          by simpa using h9⟩

/-- Each checked shift is `ι h₀` or `ι h₀ · σᵢ` with `i < J`. -/
theorem shiftsOK_mem {ι : K₀ → K} {J : ℕ} {σ : List K} {hs : List K} {ws : List (K₀ × Option ℕ)}
    (h : shiftsOK ι J σ hs ws = true) :
    ∀ y ∈ hs, ∃ h₀, y = ι h₀ ∨ ∃ i < J, y = ι h₀ * σ.getD i 0 := by
  unfold shiftsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, hall⟩ := h
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hj' : j < ws.length := hl ▸ hj
  have hz : (hs[j], ws[j]) ∈ hs.zip ws := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hj, hj'], by simp⟩
  have := hall _ hz
  refine ⟨ws[j].1, ?_⟩
  cases hw : ws[j].2 with
  | none => rw [hw] at this; exact .inl (by simpa using this)
  | some i =>
    rw [hw] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact .inr ⟨i, this.1, this.2⟩

end Ext

section S7

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.Analytic
open Risch.Build (ExpLog)

set_option hygiene false in
local notation "ιF" => FQL.liftFn (k := k) J
set_option hygiene false in
local notation "ZZ" => Subring.closure (Set.range (FQL.liftFn (k := k) J) ∪ {y | y ∈ symsFQ k J})

/-- TB-S7 for `J` symbols. -/
theorem absorbed_core (k J : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (c : RepCertC (FQ k) (FQ (k + J))) (hW : c.hasW = false) (o : RepOutC (FQ k) (FQ (k + J)))
    (h : repOfC (FQL.liftFn J) J (symsFQ k J) (e₀.mapC (FQL.liftFn J)) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :
    LedgerDefined (FQL.liftFn J) o.ledger κ (cS r) ∧
      ∃ s, LedgerValues (FQL.liftFn J) J o.ledger κ (cS r) s ∧
        CertInA (FQL.liftFn J) (symsFQ k J) c o κ s (cS r) := by
  have hιFinj : Function.Injective ιF := (liftHom k J).injective
  have hre : ∀ x, κ x = ((κ x).re : ℂ) := fun x => Complex.ext (by simp) (by simp [hκ x])
  have hκne : ∀ x, x ≠ 0 → (κ x).re ≠ 0 := by
    intro x hx h0
    have : κ x = 0 := by rw [hre x, h0]; simp
    exact hx ((map_eq_zero κ).mp this)
  obtain ⟨hσl, hLok, hoL, ⟨st, hw, hsh⟩, d, hdc, hL0, ⟨hs, hsOK, hsmem⟩, hpos⟩ :=
    repOfC_ok_descent h hd
  -- entries of the checked ledger, from the descent's ledger over `K₀`
  have hent : ∀ (i : ℕ) (ent₀ : LedgerE (FQ k)), d.ledger₀[i]? = some ent₀ →
      c.ledger[i]? = some (ent₀.map ιF) := by
    intro i ent₀ hi; rw [hL0, List.getElem?_map, hi]; rfl
  have hnz : ∀ (i j : ℕ) (c₀ b₀ : FQ k) (ab : Bool), d.ledger₀[i]? = some (.logK j c₀ b₀ ab) → c₀ ≠ 0 ∧ b₀ ≠ 0 := by
    intro i j c₀ b₀ ab hi
    have hci := hent _ _ hi
    unfold ledgerOK at hLok
    simp only [Bool.and_eq_true, List.all_eq_true] at hLok
    have := hLok.2 (LedgerE.map ιF (.logK j c₀ b₀ ab), i) (List.mem_zipIdx_iff_getElem?.mpr hci)
    simp only [LedgerE.map, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    refine ⟨fun h0 => this.1.2 (by rw [h0]; exact (FQL.liftFn_hom J).2.2.1),
      fun h0 => this.2 (by rw [h0]; exact (FQL.liftFn_hom J).2.2.1)⟩
  have hexact : ∀ (i j : ℕ) (c₀ b₀ : FQ k), d.ledger₀[i]? = some (.logK j c₀ b₀ false) → 0 < (κ b₀).re := by
    intro i j c₀ b₀ hi
    have hci := hent _ _ hi
    have hlt : i < c.ledger.length := (List.getElem?_eq_some_iff.mp hci).1
    unfold posOK at hpos
    simp only [List.all_eq_true, List.mem_range] at hpos
    have hp := hpos i hlt
    rw [hci] at hp
    exact (witness_pos (liftHom k J) κ hκ r e₀ hdef b₀ (hnz _ _ _ _ _ hi).2 _ hp).1
  -- the symbols' values
  let sv : ℕ → ℝ := fun i => match d.ledger₀[i]? with
    | some (.logK _ c₀ b₀ _) => Real.log (κ b₀).re / (κ c₀).re
    | some (.expK _ a₀) => Real.exp (κ a₀).re
    | none => 0
  let s : List ℂ := (List.range J).map fun i => (sv i : ℂ)
  have hsl : s.length = J := by simp [s]
  have hsget : ∀ i < J, s.getD i 0 = (sv i : ℂ) := by
    intro i hi; simp [s, List.getD_eq_getElem?_getD, hi]
  have hsreal : ∀ i, ∃ t : ℝ, s.getD i 0 = t := by
    intro i
    by_cases hi : i < J
    · exact ⟨_, hsget i hi⟩
    · exact ⟨0, by simp [List.getD_eq_getElem?_getD, hsl, hi]⟩
  refine ⟨?_, s, ?_, ?_⟩
  · -- LedgerDefined
    intro ent hent'
    rw [hoL, hL0] at hent'
    obtain ⟨ent₀, hmem0, rfl⟩ := List.mem_map.mp hent'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem0
    cases ent₀ with
    | logK j c₀ b₀ ab =>
      obtain ⟨hc0, hb0⟩ := hnz _ _ _ _ _ hi
      refine ⟨c₀, b₀, rfl, rfl, (map_ne_zero κ).mpr hc0, ?_⟩
      cases ab with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        rw [hre b₀]; exact cS_pos_mem_P r _ (hexact _ _ _ _ hi)
      | true =>
        simp only [ite_true]
        rw [hre b₀, ← map_pow, ← Complex.ofReal_pow]
        have := hκne b₀ hb0
        exact cS_pos_mem_P r _ (by positivity)
    | expK j a₀ => exact ⟨a₀, rfl⟩
  · -- LedgerValues
    refine ⟨hsl, fun i hi => ?_⟩
    rw [hoL, hL0, List.getElem?_map]
    cases h0 : d.ledger₀[i]? with
    | none =>
      simp only [Option.map_none]
      rw [hsget i hi]; simp [sv, h0]
    | some ent₀ =>
      cases ent₀ with
      | logK j c₀ b₀ ab =>
        simp only [Option.map_some, LedgerE.map]
        intro c₀' b₀' hc hb
        obtain rfl := hιFinj hc
        obtain rfl := hιFinj hb
        have hx := hκne _ (hnz _ _ _ _ _ h0).1
        have hsv : sv i = Real.log (κ b₀').re / (κ c₀').re := by simp [sv, h0]
        rw [hsget i hi, hsv]
        cases ab with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hy := hexact _ _ _ _ h0
          rw [hre b₀', cS_Lg_pos r _ hy, hre c₀', ← map_mul]
          simp only [Complex.ofReal_re]
          congr 1; push_cast
          have hx' : ((κ c₀').re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
          field_simp
        | true =>
          simp only [ite_true]
          have hy : (κ b₀').re ≠ 0 := hκne _ (hnz _ _ _ _ _ h0).2
          rw [hre b₀', ← map_pow, ← Complex.ofReal_pow, cS_Lg_pos r _ (by positivity), hre c₀',
            ← map_ofNat (algebraMap ℂ (M (r : ℂ))) 2, ← map_mul, ← map_mul, Real.log_pow]
          simp only [Complex.ofReal_re]
          congr 1; push_cast
          have hx' : ((κ c₀').re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
          field_simp
      | expK j a₀ =>
        simp only [Option.map_some, LedgerE.map]
        intro a₀' ha
        obtain rfl := hιFinj ha
        have hsv : sv i = Real.exp (κ a₀').re := by simp [sv, h0]
        rw [hsget i hi, hsv, hre a₀', cS_E_real]
        simp only [Complex.ofReal_re]
  · -- CertInA
    obtain ⟨ψ, hψ1, hψ2⟩ := exists_psi k J κ s
    have hιFZ : ∀ c₀, ιF c₀ ∈ ZZ := fun c₀ => Subring.subset_closure (Or.inl ⟨c₀, rfl⟩)
    have hσZ : ∀ i, (symsFQ k J).getD i 0 ∈ ZZ := by
      intro i
      by_cases hi : i < (symsFQ k J).length
      · rw [List.getD_eq_getElem _ _ hi]
        exact Subring.subset_closure (Or.inr (List.getElem_mem hi))
      · rw [List.getD_eq_default _ _ (by omega)]; exact (ZZ).zero_mem
    have hψιF : ∀ c₀ (h : ιF c₀ ∈ ZZ), ∃ t : ℝ, ψ ⟨ιF c₀, h⟩ = t :=
      fun c₀ h => ⟨(κ c₀).re, by rw [hψ1]; exact hre c₀⟩
    have hψσ : ∀ i (h : (symsFQ k J).getD i 0 ∈ ZZ), ∃ t : ℝ, ψ ⟨(symsFQ k J).getD i 0, h⟩ = t := by
      intro i h
      by_cases hi : i < (symsFQ k J).length
      · rw [hψ2 i hi h]; exact hsreal i
      · have h0 : (symsFQ k J).getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
        refine ⟨0, ?_⟩
        have : (⟨(symsFQ k J).getD i 0, h⟩ : ZZ) = 0 := Subtype.ext h0
        rw [this, map_zero]; simp
    have hmul : ∀ c₀ i, ιF c₀ * (symsFQ k J).getD i 0 ∈ ZZ ∧
        ∀ h, ∃ t : ℝ, ψ ⟨ιF c₀ * (symsFQ k J).getD i 0, h⟩ = t := by
      intro c₀ i
      refine ⟨(ZZ).mul_mem (hιFZ c₀) (hσZ i), fun h => ?_⟩
      obtain ⟨t₁, ht₁⟩ := hψιF c₀ (hιFZ c₀)
      obtain ⟨t₂, ht₂⟩ := hψσ i (hσZ i)
      refine ⟨t₁ * t₂, ?_⟩
      have : (⟨ιF c₀ * (symsFQ k J).getD i 0, h⟩ : ZZ) = ⟨ιF c₀, hιFZ c₀⟩ * ⟨_, hσZ i⟩ := rfl
      rw [this, map_mul, ht₁, ht₂]; push_cast; rfl
    refine ⟨ψ, hψ1, hψ2, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · rw [hsh] at hy
        have hW' : ∀ pa ∈ c.visit, ∀ u h, pa.2 ≠ .genW u h := by
          intro pa hpa u h' heq
          have : c.hasW = true := List.any_eq_true.mpr ⟨pa, hpa, by rw [heq]⟩
          rw [hW] at this; cases this
        rcases walk_sh hW' hw y hy with rfl | ⟨pa, hpa, hpy⟩
        · have h00 : algebraMap ℂ (M (r : ℂ)) (ψ ⟨0, (ZZ).zero_mem⟩) ∈ (cS r).A := by
            rw [show (⟨0, (ZZ).zero_mem⟩ : ZZ) = 0 from rfl, map_zero, map_zero]
            exact (cS r).A.zero_mem
          exact ⟨(ZZ).zero_mem, h00⟩
        · obtain ⟨h₀, rfl | ⟨i, -, rfl⟩⟩ := shiftsOK_mem hsOK y (hsmem pa hpa y hpy)
          · obtain ⟨t, ht⟩ := hψιF h₀ (hιFZ h₀)
            exact ⟨hιFZ h₀, by rw [ht]; exact cS_real r t⟩
          · obtain ⟨hZ, hr⟩ := hmul h₀ i
            obtain ⟨t, ht⟩ := hr hZ
            exact ⟨hZ, by rw [ht]; exact cS_real r t⟩
      · rw [hoL, hL0, List.map_map] at hy
        obtain ⟨ent₀, -, rfl⟩ := List.mem_map.mp hy
        cases ent₀ with
        | logK j c₀ b₀ ab =>
          obtain ⟨hZ, hr⟩ := hmul c₀ j
          obtain ⟨t, ht⟩ := hr hZ
          exact ⟨hZ, by simp only [Function.comp_apply, LedgerE.map, LedgerE.a]; rw [ht]; exact cS_real r t⟩
        | expK j a₀ =>
          obtain ⟨t, ht⟩ := hψιF a₀ (hιFZ a₀)
          exact ⟨hιFZ a₀, by simp only [Function.comp_apply, LedgerE.map, LedgerE.a]; rw [ht]; exact cS_real r t⟩
    · intro pa _ d' cv q m _ a ha
      rcases Nat.eq_zero_or_pos d' with h0 | hpos'
      · subst h0; simp only [Nat.cast_zero, div_zero]; exact (cS r).A.zero_mem
      · exact cS_div r d' hpos' a ha

open Risch.Analytic in
/-- **TB-S7 (v3; stage 2, proved on the positivity witness). Non-vacuity (checklist item 10)** for
absorbed certificates without witness generators: in ADR 0040's `cS r`, at real parameter values
where `e₀` is defined, every hypothesis of `ranAbs` holds. `LedgerDefined` from the positivity
witness (exact entries) and the squares (absolute ones); `s` from the ledger; `CertInA`: `ψ` exists
as the symbols are fresh variables (`exists_psi`), the shifts and exponents are real at real
parameter values, so in `Ac` (anchor `0`), and `cS_div` for the scales. -/
theorem absorbed_nonvacuous (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hW : c.hasW = false)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :
    LedgerDefined (cfFQ rep k (nEL e₀)).ι o.ledger κ (cS r) ∧
      ∃ s, LedgerValues (cfFQ rep k (nEL e₀)).ι (nEL e₀) o.ledger κ (cS r) s ∧
        CertInA (cfFQ rep k (nEL e₀)).ι (cfFQ rep k (nEL e₀)).σ c o κ s (cS r) :=
  absorbed_core k (nEL e₀) e₀ κ r hκ hdef c hW o h T₀ top₀ hd

end S7

end Risch.TB
