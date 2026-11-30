import Risch.AlgC.M1.ResProd

/-!
# ADR 0054 stage P5 (M1⁰): the residue polynomial `R(Z)` of the `y^{≥1}` part (M1-D14)

`R(Z) = res_x(D, res_y(yⁿ − T, Z·D′ − G))` for the Hermite remainder `G/D` (up to the order of the
resultants' arguments, a sign; Trager pp. 56–58). `rMath` is the Mathlib object; over `Ck` it is
`lc(D)^B·∏_{D(α)=0} ∏_{βⁿ=T(α)} (D′(α)·Z − G(α, β))` (`rMath_map`).
-/

namespace Risch.AlgC.M1

open Polynomial

section DetBound

variable {R : Type*} [CommRing R]

/-- A determinant's degree is at most the sum of the columns' degree bounds. -/
lemma natDegree_det_le_sum_col {k : ℕ} (M : Matrix (Fin k) (Fin k) R[X]) (b : Fin k → ℕ)
    (hb : ∀ i j, (M i j).natDegree ≤ b j) : M.det.natDegree ≤ ∑ j, b j := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => hb _ _

/-- **The degree of a resultant over `R[X]`**, from the coefficients' degrees. -/
lemma natDegree_resultant_le (f g : (R[X])[X]) (m n df dg : ℕ) (hf : ∀ i, (f.coeff i).natDegree ≤ df)
    (hg : ∀ i, (g.coeff i).natDegree ≤ dg) : (resultant f g m n).natDegree ≤ m * dg + n * df := by
  rw [resultant]
  have h := natDegree_det_le_sum_col (sylvester f g m n)
    (fun j => Fin.addCases (fun _ => dg) (fun _ => df) j) (fun i j => by
      refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact hg _
        · simp
      · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact hf _
        · simp)
  refine h.trans (le_of_eq ?_)
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, mul_comm]

end DetBound

section RMath

variable {K : Type*} [Field K]

/-- `yⁿ − T(x)` over `K[Z][x]`. -/
noncomputable def fY (n : ℕ) (T : K[X]) : (K[X][X])[X] := X ^ n - Polynomial.C (T.map Polynomial.C)

/-- `Z·D′(x) − Σ_{k<n} cₖ(x)·yᵏ` over `K[Z][x]`. -/
noncomputable def gY (n : ℕ) (D : K[X]) (c : ℕ → K[X]) : (K[X][X])[X] :=
  Polynomial.C (Polynomial.C X * (derivative D).map Polynomial.C) -
    ∑ k ∈ Finset.range n, Polynomial.C ((c k).map Polynomial.C) * X ^ k

/-- The `x`-degree bound of `res_y`. -/
def degB (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) : ℕ :=
  n * ((Finset.range n).sup (fun k => (c k).natDegree) ⊔ D.natDegree) + (n - 1) * T.natDegree

/-- `res_y(yⁿ − T, Z·D′ − G) ∈ K[Z][x]`. -/
noncomputable def hMath (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) : K[X][X] :=
  resultant (fY n T) (gY n D c) n (n - 1)

/-- **`R(Z) = res_x(D, res_y(yⁿ − T, Z·D′ − G)) ∈ K[Z]`.** -/
noncomputable def rMath (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) : K[X] :=
  resultant (D.map Polynomial.C) (hMath n T D c) D.natDegree (degB n T D c)

lemma coeff_fY (n : ℕ) (T : K[X]) (i : ℕ) :
    (fY n T).coeff i = (if i = n then 1 else 0) - (if i = 0 then T.map Polynomial.C else 0) := by
  simp [fY, coeff_X_pow, coeff_C]

lemma coeff_gY (n : ℕ) (D : K[X]) (c : ℕ → K[X]) (i : ℕ) :
    (gY n D c).coeff i = (if i = 0 then Polynomial.C X * (derivative D).map Polynomial.C else 0) -
      (if i < n then (c i).map Polynomial.C else 0) := by
  simp only [gY, coeff_sub, coeff_C, finset_sum_coeff, coeff_C_mul_X_pow]
  congr 1
  by_cases hi : i < n
  · rw [Finset.sum_eq_single i (fun k _ hk => if_neg (Ne.symm hk)) (fun h => absurd (Finset.mem_range.2 hi) h),
      if_pos rfl, if_pos hi]
  · rw [Finset.sum_eq_zero (fun k hk => if_neg (fun (h : i = k) => hi (h ▸ Finset.mem_range.1 hk))), if_neg hi]

lemma natDegree_hMath_le (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) :
    (hMath n T D c).natDegree ≤ degB n T D c := by
  refine (natDegree_resultant_le _ _ n (n - 1) T.natDegree
    ((Finset.range n).sup (fun k => (c k).natDegree) ⊔ D.natDegree) ?_ ?_).trans (le_of_eq (by rw [degB]))
  · intro i
    rw [coeff_fY]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs <;> simp [natDegree_map_eq_of_injective Polynomial.C_injective]
  · intro i
    rw [coeff_gY]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_map_eq_of_injective Polynomial.C_injective]
        exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans le_sup_right)
      · simp
    · split_ifs with hi
      · rw [natDegree_map_eq_of_injective Polynomial.C_injective]
        exact le_sup_of_le_left (Finset.le_sup (f := fun k => (c k).natDegree) (Finset.mem_range.2 hi))
      · simp

end RMath

section Prod

variable {K Ck : Type*} [Field K] [Field Ck] [IsAlgClosed Ck] (φ : K →+* Ck)

/-- `G(α, β) = Σ_{k<n} cₖ(α)·βᵏ` over `Ck`. -/
noncomputable def gAt (n : ℕ) (c : ℕ → K[X]) (α β : Ck) : Ck :=
  ∑ k ∈ Finset.range n, ((c k).map φ).eval α * β ^ k

/-- The pairs `(−G(α,β), −D′(α))` over the points `D(α) = 0`, `βⁿ = T(α)`. -/
noncomputable def ptsPairs (n : ℕ) (T D : K[X]) (c : ℕ → K[X]) : Multiset (Ck × Ck) :=
  (D.map φ).roots.bind fun α => ((X ^ n - Polynomial.C ((T.map φ).eval α) : Ck[X]).roots).map fun β =>
    (-gAt φ n c α β, -(derivative (D.map φ)).eval α)

/-- The inner resultant at `x = α`: `∏_{βⁿ=T(α)} (D′(α)·Z − G(α, β))`. -/
lemma hMath_eval (n : ℕ) (hn : 0 < n) (T D : K[X]) (c : ℕ → K[X]) (α : Ck) :
    ((hMath n T D c).map (mapRingHom φ)).eval (Polynomial.C α) =
      (((X ^ n - Polynomial.C ((T.map φ).eval α) : Ck[X]).roots).map fun β =>
        Polynomial.C (-gAt φ n c α β) - X * Polynomial.C (-(derivative (D.map φ)).eval α)).prod := by
  set Θ : K[X][X] →+* Ck[X] := (evalRingHom (Polynomial.C α)).comp (mapRingHom (mapRingHom φ))
  have hΘ : ∀ p : K[X], Θ (p.map Polynomial.C) = Polynomial.C ((p.map φ).eval α) := fun p => by
    simp only [Θ, RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom, Polynomial.map_map]
    rw [show (mapRingHom φ).comp Polynomial.C = Polynomial.C.comp φ from by ext <;> simp,
      ← Polynomial.map_map, eval_map, eval₂_hom]
  rw [show ((hMath n T D c).map (mapRingHom φ)).eval (Polynomial.C α) = Θ (hMath n T D c) from rfl, hMath,
    ← resultant_map_map]
  have hf : (fY n T).map Θ = X ^ n - Polynomial.C (Polynomial.C ((T.map φ).eval α)) := by
    rw [fY, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hΘ]
  have hg : (gY n D c).map Θ = Polynomial.C (X * Polynomial.C ((derivative (D.map φ)).eval α)) -
      ∑ k ∈ Finset.range n, Polynomial.C (Polynomial.C (((c k).map φ).eval α)) * X ^ k := by
    rw [gY, Polynomial.map_sub, map_C, Polynomial.map_sum, map_mul, hΘ]
    have h1 : Θ (Polynomial.C X) = X := by simp [Θ]
    rw [h1, ← derivative_map]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, map_C, hΘ, Polynomial.map_pow, map_X]
  rw [hf, hg]
  set F : Ck[X][X] := X ^ n - Polynomial.C (Polynomial.C ((T.map φ).eval α))
  have hFm : F.Monic := monic_X_pow_sub_C _ (by omega)
  have hFd : F.natDegree = n := natDegree_X_pow_sub_C
  have hsp0 : (X ^ n - Polynomial.C ((T.map φ).eval α) : Ck[X]).Splits := IsAlgClosed.splits _
  have hFeq : F = (X ^ n - Polynomial.C ((T.map φ).eval α) : Ck[X]).map Polynomial.C := by
    simp [F, Polynomial.map_sub]
  have hsp : F.Splits := by rw [hFeq]; exact hsp0.map _
  have hgdeg : (Polynomial.C (X * Polynomial.C ((derivative (D.map φ)).eval α)) -
      ∑ k ∈ Finset.range n, Polynomial.C (Polynomial.C (((c k).map φ).eval α)) * X ^ k : Ck[X][X]).natDegree ≤
      n - 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]; have := Finset.mem_range.1 hk; omega
  have hres := resultant_eq_prod_eval F _ (n - 1) hgdeg hsp
  rw [hFd] at hres
  rw [hres, hFm.leadingCoeff, one_pow, one_mul, hFeq,
    hsp0.roots_map_of_injective Polynomial.C_injective, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp, eval_sub, eval_C, eval_finset_sum, eval_mul, eval_pow, eval_X, gAt, map_neg,
    map_sum, map_mul, map_pow]
  ring

/-- **`R(Z)` as a product** over the points `(α, β)`, `D(α) = 0`, `βⁿ = T(α)`. -/
lemma rMath_map (n : ℕ) (hn : 0 < n) (T D : K[X]) (c : ℕ → K[X]) :
    (rMath n T D c).map φ = Polynomial.C ((D.map φ).leadingCoeff ^ degB n T D c) *
      ((ptsPairs φ n T D c).map fun ab => Polynomial.C ab.1 - X * Polynomial.C ab.2).prod := by
  set ψ : K[X] →+* Ck[X] := mapRingHom φ
  rw [show (rMath n T D c).map φ = ψ (rMath n T D c) from rfl, rMath, ← resultant_map_map]
  have hf : (D.map Polynomial.C).map ψ = (D.map φ).map Polynomial.C := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext <;> simp [ψ]
  rw [hf]
  have hdeg : ((D.map φ).map (Polynomial.C : Ck →+* Ck[X])).natDegree = D.natDegree := by
    rw [natDegree_map_eq_of_injective (Polynomial.C_injective), natDegree_map]
  have hsplit : ((D.map φ).map (Polynomial.C : Ck →+* Ck[X])).Splits := (IsAlgClosed.splits _).map _
  have hg : ((hMath n T D c).map ψ).natDegree ≤ degB n T D c :=
    natDegree_map_le.trans (natDegree_hMath_le n T D c)
  have hres := resultant_eq_prod_eval _ _ _ hg hsplit
  rw [hdeg] at hres
  rw [hres, leadingCoeff_map_of_injective Polynomial.C_injective,
    (IsAlgClosed.splits (D.map φ)).roots_map_of_injective Polynomial.C_injective, Multiset.map_map, map_pow,
    ptsPairs, Multiset.map_bind, Multiset.prod_bind]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [Function.comp, hMath_eval φ n hn T D c α, Multiset.map_map]
  rfl

/-- **`R(Z)` is a monomial iff `G` vanishes at every point over the roots of `D`** (`D` squarefree). -/
lemma rMath_isMono_iff (n : ℕ) (hn : 0 < n) (T D : K[X]) (c : ℕ → K[X]) (hD0 : D ≠ 0)
    (hDs : (D.map φ).Separable) :
    IsMono (rMath n T D c) ↔ ∀ α ∈ (D.map φ).roots, ∀ β ∈ ((X ^ n - Polynomial.C ((T.map φ).eval α) : Ck[X]).roots),
      gAt φ n c α β = 0 := by
  rw [← isMono_map_iff φ, rMath_map φ n hn T D c]
  have hlc : (D.map φ).leadingCoeff ^ degB n T D c ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.2 ((Polynomial.map_ne_zero_iff φ.injective).2 hD0))
  rw [isMono_prod_iff _ hlc]
  · simp only [ptsPairs, Multiset.mem_bind, Multiset.mem_map, neg_eq_zero]
    constructor
    · intro h α hα β hβ
      exact neg_eq_zero.1 (h _ ⟨α, hα, β, hβ, rfl⟩)
    · rintro h _ ⟨α, hα, β, hβ, rfl⟩
      exact neg_eq_zero.2 (h α hα β hβ)
  · simp only [ptsPairs, Multiset.mem_bind, Multiset.mem_map]
    rintro _ ⟨α, hα, β, -, rfl⟩
    rw [neg_ne_zero]
    have hr := (mem_roots ((Polynomial.map_ne_zero_iff φ.injective).2 hD0)).1 hα
    have := hDs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hr)
    rwa [coe_aeval_eq_eval] at this

/-- **The Rothstein–Trager polynomial is a monomial iff `A` vanishes at the roots of `D`.** -/
lemma rt_isMono_iff (A D : K[X]) (hAD : A.natDegree < D.natDegree) (hDs : (D.map φ).Separable) :
    IsMono (Risch.rtResultantMath A D) ↔ ∀ α ∈ (D.map φ).roots, (A.map φ).eval α = 0 := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hAD
  rw [← isMono_map_iff φ, rtResultantMath_map φ A D hAD]
  have hlc : (D.map φ).leadingCoeff ^ (D.natDegree - 1) ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.2 ((Polynomial.map_ne_zero_iff φ.injective).2 hD0))
  have h := isMono_prod_iff _ hlc ((D.map φ).roots.map fun α => ((A.map φ).eval α, (derivative (D.map φ)).eval α))
    (by
      simp only [Multiset.mem_map]
      rintro _ ⟨α, hα, rfl⟩
      have hr := (mem_roots ((Polynomial.map_ne_zero_iff φ.injective).2 hD0)).1 hα
      have := hDs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hr)
      rwa [coe_aeval_eq_eval] at this)
  rw [Multiset.map_map] at h
  erw [h]
  simp only [Multiset.mem_map]
  constructor
  · intro h α hα; exact h _ ⟨α, hα, rfl⟩
  · rintro h _ ⟨α, hα, rfl⟩; exact h α hα

end Prod

end Risch.AlgC.M1
