import Risch.GC.C5c.RiemannSpan

/-!
# ADR 0065 C5c-2, L1c: the reverse inclusion `L(m·(x)_∞) ⊆ span_F {x^a·w_j : a + δ_j ≤ m}` (§19.7)

An element `z` of `L(m·(x)_∞)` has no finite poles, so it lies in `OC = ⊕ F[x]·w_j` (C1's global maximality): `z =
Σ c_j·w_j`. At infinity `t^m·φ(z)` has no poles over `t` (that is the condition at the places at infinity) and none
away from `t` (there `1/t` is a unit and the `Bi_j` are integral), so it is integral over `F[t]`; C1's coordinate
argument at `t` (`local_mem`, `Bi_j = t^{δ_j}·φ(w_j)`, `deg_bound`) then gives `deg c_j + δ_j ≤ m`.

Consequence: `L(m·(x)_∞)` is finite-dimensional over `F`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

local notation "κ" => algebraMap (Polynomial F) (RatFunc F)
local notation "tp" => CPolynomial.toPoly

section Accept

variable {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

lemma accept_p (hA : AC.checkAccept C B mc Bi mci δ = true) : mci.p = pXK := by
  unfold AC.checkAccept at hA; simp only [Bool.and_eq_true, beq_iff_eq] at hA; exact hA.1.1.1.1.1.1.2

/-- `φ(w_j) = t^{−δ_j}·Bi_j`, with GC/K's `phiInf`. -/
lemma phiInf_elem (hA : AC.checkAccept C B mc Bi mci δ = true) (j : Fin C.n) :
    K.phiInf C (B.elemR C j) =
      algebraMap (RatFunc F) (FF C.atInf) ((RatFunc.X : RatFunc F) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j := by
  rw [AC.delta_elem C B Bi j _ (accept_delta hA j) (accept_den hA j) (accept_deni hA j), ← mul_assoc, ← map_mul,
    ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, map_one, one_mul]
  exact RingHom.congr_fun (phiInf_eq_AC C) _

/-- **The coordinate bound at infinity** (C4b's `coord_bound`, over any `F`, with GC/K's `phiInf`): if
`t^k·φ(Σ a_j w_j)` is integral over `F[t]`, then `deg a_j + δ_j ≤ k` for every `a_j ≠ 0`. -/
theorem coord_boundF (hA : AC.checkAccept C B mc Bi mci δ = true) (a : Fin C.n → Polynomial F) (k : ℕ)
    (hz : IsIntegral (Polynomial F) (xF C.atInf ^ k * K.phiInf C (∑ j : Fin C.n, a j • B.elemR C j))) :
    ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ k := by
  classical
  have hloc := accept_checkMaxAt_inf hA
  have hp := accept_p hA
  have hfI := KR.checkMaxAt_basis hloc
  have hsmulI : ∀ (c : Polynomial F) (x : FF C.atInf), c • x = algebraMap (RatFunc F) (FF C.atInf) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (FF C.atInf)]
  have hsmulF : ∀ (c : Polynomial F) (x : FF C), c • x = algebraMap (RatFunc F) (FF C) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (FF C)]
  have hxk : xF C.atInf ^ k = algebraMap (RatFunc F) (FF C.atInf) ((RatFunc.X : RatFunc F) ^ k) := by
    rw [map_pow]; rfl
  set z := xF C.atInf ^ k * K.phiInf C (∑ j : Fin C.n, a j • B.elemR C j)
  obtain ⟨hwmem, hw0⟩ := AC.local_mem hloc hp z hz
  obtain ⟨cI, hcI⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial F)).1 hwmem
  set r : Fin C.n → RatFunc F := fun j =>
    κ (tp mci.w) * K.sigK (κ (a j)) * (RatFunc.X : RatFunc F) ^ (-(δ.getD j 0 - (k : ℤ)))
  have h1 : algebraMap (Polynomial F) (FF C.atInf) (tp mci.w) * z =
      ∑ j : Fin C.n, algebraMap (RatFunc F) (FF C.atInf) (r j) * Bi.elemR C.atInf j := by
    simp only [z, hxk, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulF, map_mul, K.phiInf_algebraMap, phiInf_elem hA j,
      IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (FF C.atInf)]
    have hX : (RatFunc.X : RatFunc F) ^ (-(δ.getD j 0 - (k : ℤ))) =
        (RatFunc.X : RatFunc F) ^ k * (RatFunc.X : RatFunc F) ^ (-(δ.getD j 0)) := by
      rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]; ring_nf
    simp only [r, hX, map_mul]
    ring
  have h2 : (∑ j : Fin C.n, cI j • Bi.elemR C.atInf j) =
      ∑ j : Fin C.n, algebraMap (RatFunc F) (FF C.atInf) (κ (cI j)) * Bi.elemR C.atInf j :=
    Finset.sum_congr rfl fun j _ => hsmulI _ _
  have hexp : ∑ j : Fin C.n, (r j - κ (cI j)) • Bi.elemR C.atInf j = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← h1, ← h2]
    exact sub_eq_zero.2 hcI.symm
  have hli : LinearIndependent (RatFunc F) (fun j : Fin C.n => Bi.elemR C.atInf j) := by
    have := (KR.bK hfI).linearIndependent
    rwa [show ⇑(KR.bK hfI) = fun j => Bi.elemR C.atInf j from funext fun j => by
      rw [KR.bK_apply, KR.bv_eq_elem hfI]] at this
  have hcoef : ∀ j : Fin C.n, κ (cI j) = r j := fun j =>
    (sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ hexp j)).symm
  intro j hj
  have := AC.deg_bound hj hw0 (hcoef j)
  linarith

end Accept

/-! ## Valuations at the primes of `OC C.atInf` away from `t` -/

/-- Away from `t`, `t` is a unit: its valuation is `1`. -/
lemma val_xF_atInf_of_not_mem (v : HeightOneSpectrum (K.OC C.atInf))
    (hv : algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X ∉ v.asIdeal) :
    v.valuation (FF C.atInf) (xF C.atInf) = 1 := by
  rw [xF_atInf_eq C, IsScalarTower.algebraMap_apply (Polynomial F) (K.OC C.atInf) (FF C.atInf),
    HeightOneSpectrum.valuation_of_algebraMap]
  exact le_antisymm (v.intValuation_le_one _) (not_lt.1 fun h => hv ((v.intValuation_lt_one_iff_mem _).1 h))

/-- Constants have valuation `≤ 1`. -/
lemma val_const_le_one (v : HeightOneSpectrum (K.OC C.atInf)) (a : F) :
    v.valuation (FF C.atInf) (algebraMap F (FF C.atInf) a) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply F (Polynomial F) (FF C.atInf),
    IsScalarTower.algebraMap_apply (Polynomial F) (K.OC C.atInf) (FF C.atInf)]
  exact v.valuation_le_one _

/-- Away from `t`, `φ(c(x)) = c(1/t)` has valuation `≤ 1`. -/
lemma val_phi_poly_le (v : HeightOneSpectrum (K.OC C.atInf))
    (hv : algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X ∉ v.asIdeal) (c : Polynomial F) :
    v.valuation (FF C.atInf) (K.phiInf C (algebraMap (Polynomial F) (FF C) c)) ≤ 1 := by
  rw [c.as_sum_range_C_mul_X_pow, map_sum, map_sum]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, ← xF_eq_algebraMap (C := C), K.phiInf_xF, Polynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply, K.phiInf_const, map_mul, map_pow, map_inv₀, val_xF_atInf_of_not_mem v hv,
    inv_one, one_pow, mul_one]
  exact val_const_le_one v _

/-! ## The reverse inclusion -/

section Rev

variable {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- An element of `FF` with valuation `≤ 1` at every height-one prime of `OC` is integral. -/
lemma isIntegral_of_val_le_one {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
    {z : FF D} (h : ∀ v : HeightOneSpectrum (K.OC D), v.valuation (FF D) z ≤ 1) : IsIntegral (Polynomial F) z := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D) z h
  exact y.2

/-- **L1c, the reverse inclusion.** An element of `L(m·(x)_∞)` is `Σ c_j·w_j` with `deg c_j + δ_j ≤ m`. -/
theorem LSpace_xInf_coords (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) {z : FF C}
    (hz : z ∈ K.LSpace C (m • xInf C)) :
    ∃ c : Fin C.n → Polynomial F, z = ∑ j, c j • B.elemR C j ∧
      ∀ j, c j ≠ 0 → ((c j).natDegree : ℤ) + δ.getD j 0 ≤ m := by
  classical
  -- finite places: `z` is integral, so it is in the span of `B`
  have hint : IsIntegral (Polynomial F) z := isIntegral_of_val_le_one fun v => by
    have := hz (.inl v)
    rwa [Finsupp.smul_apply, xInf_inl, smul_zero, WithZero.exp_zero] at this
  have hspan : z ∈ B.spanR C := by
    rw [KR.span_eq_integralClosure_red' C B mc (accept_checkMax hA)]; exact hint
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial F)).1 hspan
  refine ⟨c, hc.symm, ?_⟩
  -- at infinity: `t^m·φ(z)` is integral
  apply coord_boundF hA c m
  rw [hc]
  refine isIntegral_of_val_le_one fun v => ?_
  rw [map_mul, map_pow]
  by_cases ht : algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X ∈ v.asIdeal
  · let w : K.InfPlace C := ⟨v, ht⟩
    have h := hz (.inr w)
    rw [Finsupp.smul_apply, xInf_inr, nsmul_eq_mul] at h
    change v.valuation (FF C.atInf) (K.phiInf C z) ≤ _ at h
    rw [show v = w.1 from rfl, val_xF_atInf C w]
    calc WithZero.exp (-(eInf C w : ℤ)) ^ m * w.1.valuation (FF C.atInf) (K.phiInf C z)
        ≤ WithZero.exp (-(eInf C w : ℤ)) ^ m * WithZero.exp ((m : ℤ) * (eInf C w : ℤ)) := by gcongr
      _ = 1 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
        congr 1; simp only [nsmul_eq_mul]; ring
  · rw [val_xF_atInf_of_not_mem v ht, one_pow, one_mul, ← hc, map_sum]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, phiInf_elem hA j, map_mul, map_zpow₀, map_zpow₀]
    have hX : v.valuation (FF C.atInf) (algebraMap (RatFunc F) (FF C.atInf) RatFunc.X) = 1 := by
      rw [← val_xF_atInf_of_not_mem v ht]; rfl
    rw [hX, one_zpow, one_mul]
    calc _ ≤ (1 : WithZero (Multiplicative ℤ)) * 1 := by
          gcongr
          · exact val_phi_poly_le v ht _
          · exact val_le_one_of_isIntegral v (isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA) j)
      _ = 1 := one_mul 1

end Rev

/-! ## `L(m·(x)_∞)` is the span; its dimension; the count `n·m + 1 − g` -/

section Count

variable {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

variable (C) in
/-- The number of powers of `x` that `w_j` takes in `L(m·(x)_∞)`: `m − δ_j + 1` (or `0`). -/
def lenN (δ : List ℤ) (m : ℕ) (j : Fin C.n) : ℕ := ((m : ℤ) - δ.getD j 0 + 1).toNat

variable (C) in
/-- The family `x^a·w_j`, `a < lenN j`. -/
noncomputable def spanFam (B : OrderBasis F) (δ : List ℤ) (m : ℕ) :
    (Σ j : Fin C.n, Fin (lenN C δ m j)) → FF C := fun p => xF C ^ (p.2 : ℕ) * B.elemR C p.1

/-- `c • w = Σ_i c_i • (x^i·w)` in the `F`-module. -/
lemma polySmul_eq (c : Polynomial F) (w : FF C) :
    c • w = ∑ i ∈ Finset.range (c.natDegree + 1), c.coeff i • (xF C ^ i * w) := by
  conv_lhs => rw [c.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, ← xF_eq_algebraMap (C := C), Polynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply, mul_assoc]

/-- **L1c.** `L(m·(x)_∞)` is the `F`-span of the `x^a·w_j` with `a + δ_j ≤ m`. -/
theorem LSub_xInf_eq_span (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) :
    K.LSub C (m • xInf C) = Submodule.span F (Set.range (spanFam C B δ m)) := by
  refine le_antisymm (fun z hz => ?_) ?_
  · obtain ⟨c, rfl, hdeg⟩ := LSpace_xInf_coords hA m hz
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hcj : c j = 0
    · rw [hcj, zero_smul]; exact Submodule.zero_mem _
    have hd := hdeg j hcj
    rw [polySmul_eq]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i < lenN C δ m j := by
      rw [Finset.mem_range] at hi
      unfold lenN; rw [Int.lt_toNat]; omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, ⟨i, hi'⟩⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, a⟩, rfl⟩
    refine xpow_elem_mem hA j a m ?_
    have := a.2
    unfold lenN at this; rw [Int.lt_toNat] at this; omega

/-- **L1c.** `L(m·(x)_∞)` is finite-dimensional. -/
theorem finiteDimensional_LSub_xInf (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) :
    FiniteDimensional F (K.LSub C (m • xInf C)) := by
  rw [LSub_xInf_eq_span hA m]
  exact FiniteDimensional.span_of_finite F (Set.finite_range _)

/-- **L1c.** `ℓ(m·(x)_∞) = Σ_j lenN_j`. -/
theorem finrank_LSub_xInf (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) :
    Module.finrank F (K.LSub C (m • xInf C)) = ∑ j, lenN C δ m j := by
  have hli : LinearIndependent F (spanFam C B δ m) := indep_xpow_elem hA _
  rw [LSub_xInf_eq_span hA m, finrank_span_eq_card hli, Fintype.card_sigma]
  simp

lemma accept_delta_facts (hA : AC.checkAccept C B mc Bi mci δ = true) :
    δ.length = C.n ∧ δ.getD 0 1 = 0 ∧ ∀ i < C.n, i = 0 ∨ 1 ≤ δ.getD i 0 := by
  unfold AC.checkAccept at hA
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hA
  exact ⟨hA.1.1.1.1.1.2, hA.1.1.1.1.2, hA.1.1.1.2⟩

lemma sum_range_getD (L : List ℤ) : ∑ i ∈ Finset.range L.length, L.getD i 0 = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, add_comm]

lemma sum_toNat_sub_one (L : List ℤ) (h : ∀ d ∈ L, 1 ≤ d) :
    (((L.map fun d => (d - 1).toNat).sum : ℕ) : ℤ) = L.sum - L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (List.mem_cons_self ..)
    have := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons] at this ⊢
    omega

/-- `Σ_j δ_j = g + n − 1` (`δ_0 = 0`, `δ_i ≥ 1`). -/
lemma sum_delta (hA : AC.checkAccept C B mc Bi mci δ = true) :
    ∑ j : Fin C.n, δ.getD j 0 = (genusC δ : ℤ) + C.n - 1 := by
  obtain ⟨hlen, h0, hi⟩ := accept_delta_facts hA
  rw [Fin.sum_univ_eq_sum_range (fun i => δ.getD i 0), ← hlen, sum_range_getD]
  rcases δ with _ | ⟨a, L⟩
  · simp at h0
  · simp only [List.getD_cons_zero] at h0
    have hL : ∀ d ∈ L, 1 ≤ d := by
      intro d hd
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hd
      have := (hi (i + 1) (by rw [← hlen]; simp; omega)).resolve_left (by omega)
      rwa [List.getD_cons_succ, List.getD_eq_getElem _ _ hi'] at this
    rw [genusC, List.drop_one, List.tail_cons, sum_toNat_sub_one L hL, List.sum_cons, h0, List.length_cons]
    push_cast; ring

/-- **L1c.** `ℓ(m·(x)_∞) ≥ n·m + 1 − g` for every `m`. -/
theorem ell_xInf (hA : AC.checkAccept C B mc Bi mci δ = true) (m : ℕ) :
    (C.n * m + 1 - genusC δ : ℤ) ≤ Module.finrank F (K.LSub C (m • xInf C)) := by
  rw [finrank_LSub_xInf hA m]
  have h : ∀ j : Fin C.n, ((m : ℤ) - δ.getD j 0 + 1) ≤ (lenN C δ m j : ℤ) := fun j => Int.self_le_toNat _
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
  push_cast at hs ⊢
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_delta hA] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  linarith

end Count

end Risch.GC.C5c
