import Risch.GC.C5c.RedRank

/-!
# ADR 0065 C5c-3, S5: `deg redPlace P ≤ deg P` (§19.24, review H-2), part (a): coordinates on `L(m·x_∞)`

`L(m·x_∞)` has the basis `x^a·wⱼ` (`a + δⱼ ≤ m`, `spanFam`). A coefficient vector `e` gives `Σ e_k·(x^a wⱼ) = LamF (uOf e)`,
and when `e` is `p`-integral its reduction is `LamK (uOf e) = Σ ē_k·(x̄^a w̄ⱼ)` (`LamF_uOf`, `LamK_uOf`).
-/

set_option linter.unusedSectionVars false

-- `LSub`'s `ℚ`-structure on `FF C` comes through `RatFunc.instAlgebraOfPolynomial`; make it the one synthesized here
attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B : OrderBasis ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

variable (C) in
/-- The coordinate vector `e` read as polynomial coefficients: `uⱼ = Σ_a e_{(j,a)}·X^a`. -/
noncomputable def uOf (δ : List ℤ) (m : ℕ) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) : Fin C.n → ℚ[X] :=
  fun j => ∑ a : Fin (lenN C δ m j), Polynomial.C (e ⟨j, a⟩) * X ^ (a : ℕ)

lemma IntP_uOf (m : ℕ) {e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ} (he : ∀ k, e k ∈ Zq q) (j : Fin C.n) :
    IntP q (uOf C δ m e j) :=
  IntP_sum _ _ fun a _ => fun i => by
    rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact he _
    · exact (Zq q).zero_mem

lemma algebraMap_C_rat (r : ℚ) : algebraMap ℚ[X] (FF C) (Polynomial.C r) = (r : FF C) :=
  eq_ratCast ((algebraMap ℚ[X] (FF C)).comp Polynomial.C) r

/-- `Σ e_k·(x^a wⱼ) = LamF (uOf e)`. -/
lemma LamF_uOf (m : ℕ) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) :
    ∑ k, (e k : FF C) * spanFam C B δ m k = LamF C B (uOf C δ m e) := by
  rw [LamF, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [uOf, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spanFam, map_mul, map_pow, ← xF_eq_algebraMap (C := C), algebraMap_C_rat, mul_assoc]

variable (C) in
/-- The reduced family `x̄^a·w̄ⱼ`, on `C`'s index set. -/
noncomputable def famK (hn : (redCurve q C).n = C.n) (m : ℕ) :
    (Σ j : Fin C.n, Fin (lenN C δ m j)) → FF Cb :=
  fun p => xF Cb ^ (p.2 : ℕ) * (redBasis q B).elemR Cb (finCongr hn.symm p.1)

lemma redK_C_mul_X_pow (r : ℚ) (a : ℕ) :
    redK q (Polynomial.C r * X ^ a) = Polynomial.C (algebraMap (ZMod q) (Kbar q) ((r : ℚ) : ZMod q)) * X ^ a := by
  ext i
  rw [coeff_redK, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp

/-- `LamK (uOf e) = Σ ē_k·(x̄^a w̄ⱼ)` for `p`-integral `e`. -/
lemma LamK_uOf (hn : (redCurve q C).n = C.n) (m : ℕ) {e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ}
    (he : ∀ k, e k ∈ Zq q) :
    LamK C Cb (redBasis q B) (uOf C δ m e) =
      ∑ k, algebraMap (ZMod q) (Kbar q) ((e k : ℚ) : ZMod q) • famK q C (B := B) hn m k := by
  rw [LamK_eq hn, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmono : ∀ a : Fin (lenN C δ m j), IntP q (Polynomial.C (e ⟨j, a⟩) * X ^ (a : ℕ)) := fun a i => by
    rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact he _
    · exact (Zq q).zero_mem
  rw [uOf, redK_sum _ _ fun a _ => hmono a, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [redK_C_mul_X_pow, famK, Algebra.smul_def, map_mul, map_pow, ← xF_eq_algebraMap (C := Cb),
    show algebraMap (Kbar q)[X] (FF Cb) (Polynomial.C (algebraMap (ZMod q) (Kbar q) ((e ⟨j, a⟩ : ℚ) : ZMod q))) =
      algebraMap (Kbar q) (FF Cb) (algebraMap (ZMod q) (Kbar q) ((e ⟨j, a⟩ : ℚ) : ZMod q)) from
    (IsScalarTower.algebraMap_apply (Kbar q) (Kbar q)[X] (FF Cb) _).symm, mul_assoc]

/-! ## Part (b): reductions bound `ℓ` from below -/

section Count

variable {Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ}

/-- The reduced family is independent over `𝔽̄_p`. -/
lemma famK_indep {mc' mci' : MaxCert (Kbar q)} {Bi' : OrderBasis (Kbar q)}
    (hA' : AC.checkAccept Cb (redBasis q B) mc' Bi' mci' δ = true) (hn : (redCurve q C).n = C.n) (m : ℕ) :
    LinearIndependent (Kbar q) (famK q C (B := B) (δ := δ) hn m) := by
  let N : Fin (redCurve q C).n → ℕ := fun j' => lenN C δ m (finCongr hn j')
  have hI := indep_xpow_elem hA' N
  let σ : (Σ j : Fin C.n, Fin (lenN C δ m j)) → (Σ j' : Fin (redCurve q C).n, Fin (N j')) :=
    fun p => ⟨finCongr hn.symm p.1, Fin.cast (by simp [N]) p.2⟩
  have hσ : Function.Injective σ := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ h
    simp only [σ, Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : j = j' := (finCongr hn.symm).injective h1
    subst hj
    simp only [heq_eq_eq, Fin.cast_inj] at h2
    rw [h2]
  have := hI.comp σ hσ
  convert this using 1
  funext p
  rfl

/-- **Part (b).** If every `p`-integral point of `L_C(D)` (with `D ≤ m·x_∞`) reduces into `L_{C̄}(E)`, then
`ℓ(D) ≤ ℓ(E)`. -/
theorem ell_le_of_red (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (m : ℕ) (D : K.Divisor C) (hD : D ≤ m • xInf C) (E : K.Divisor Cb)
    (hred : ∀ e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ, (∀ k, e k ∈ Zq q) →
      LamF C B (uOf C δ m e) ∈ K.LSpace C D → LamK C Cb (redBasis q B) (uOf C δ m e) ∈ K.LSpace Cb E) :
    Module.finrank ℚ (K.LSub C D) ≤ Module.finrank (Kbar q) (K.LSub Cb E) := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have := finiteDimensional_LSub hA' E
  set ι := (Σ j : Fin C.n, Fin (lenN C δ m j))
  -- the basis `x^a·wⱼ` of `L(m·x_∞)`, in `LSub`'s own `ℚ`-structure
  have hli := indep_xpow_elem hA (lenN C δ m)
  set bas := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (LSub_xInf_eq_span hA m).symm)
  have hbas : ∀ k, ((bas k : K.LSub C (m • xInf C)) : FF C) = spanFam C B δ m k := fun k => by
    rw [Module.Basis.map_apply]
    change (((Module.Basis.span hli) k : Submodule.span ℚ _) : FF C) = _
    rw [Module.Basis.span_apply]
    rfl
  have hle : K.LSub C D ≤ K.LSub C (m • xInf C) := LSub_mono hD
  set S := (K.LSub C D).comap (K.LSub C (m • xInf C)).subtype
  have hS : Module.finrank ℚ S = Module.finrank ℚ (K.LSub C D) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  set Φ := bas.repr.trans (Finsupp.linearEquivFunOnFinite ℚ ℚ ι)
  set W : Submodule ℚ (ι → ℚ) := S.map Φ.toLinearMap
  have hW : Module.finrank ℚ W = Module.finrank ℚ (K.LSub C D) := by
    rw [← hS]; exact (Submodule.equivMapOfInjective Φ.toLinearMap Φ.injective S).finrank_eq.symm
  -- integral points with independent reductions
  obtain ⟨e, heW, heZ, hli'⟩ := exists_indep_reduction q W
  have hmem : ∀ i, LamF C B (uOf C δ m (e i)) ∈ K.LSpace C D := fun i => by
    obtain ⟨y, hyS, hy⟩ := heW i
    have hyval : ((y : FF C)) = ∑ k, (e i k : FF C) * spanFam C B δ m k := by
      have h1 := bas.sum_repr y
      have h2 : ∀ k, bas.repr y k = e i k := fun k => by rw [← hy]; rfl
      rw [← h1]
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, hbas, h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, eq_ratCast (algebraMap ℚ (FF C))]
    rw [← LamF_uOf, ← hyval]
    exact hyS
  let v : Fin (Module.finrank ℚ W) → K.LSub Cb E := fun i =>
    ⟨LamK C Cb (redBasis q B) (uOf C δ m (e i)), hred (e i) (heZ i) (hmem i)⟩
  have hext := linearIndependent_extend (L := Kbar q) hli'
  have hfam := famK_indep q (B := B) (δ := δ) hA' hn m
  have hvli : LinearIndependent (Kbar q) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∑ k, (∑ i, g i * algebraMap (ZMod q) (Kbar q) ((e i k : ℚ) : ZMod q)) • famK q C (B := B) hn m k = 0 := by
      have := congrArg Subtype.val hg
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, v, LamK_uOf q hn m (heZ _),
        ZeroMemClass.coe_zero, Finset.smul_sum, smul_smul] at this
      rw [Finset.sum_comm] at this
      simpa only [Finset.sum_smul] using this
    have hk := fun k => (Fintype.linearIndependent_iff.1 hfam) _ h0 k
    refine (Fintype.linearIndependent_iff.1 hext) g ?_
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk k
  have := hvli.fintype_card_le_finrank
  rw [Fintype.card_fin, hW] at this
  exact this

end Count

end Risch.GC.C5c
