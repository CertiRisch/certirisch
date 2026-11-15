import Risch.GCInt.Fam
import Risch.GCInt.ResInf
import Risch.Hyp.Units

/-!
# ADR 0032 stage GI3: "no zeros or poles at the family ⇒ constant", the generic algebra

`coeff_minpoly_mem` (generic): `n = [L : K]` distinct embeddings `σᵢ : L → F` agreeing on `K` (as
`τ`) make `τ(minpoly_K w)` split, with roots among the `σᵢ(w)`. So a subring of `F` containing every
`σᵢ(w)` contains every `τ`-coefficient of `minpoly_K w`. (The `σᵢ` with one value at `w` agree on
`K⟮w⟯`, so there are at most `[L : K⟮w⟯]` of them: `w` takes at least `deg minpoly` values.)
-/

set_option linter.unusedSectionVars false

open Polynomial Module

namespace Risch.GCInt

/-- **Embeddings bound the minimal polynomial.** -/
theorem coeff_minpoly_mem {K L F : Type*} [Field K] [Field L] [Field F] [Algebra K L]
    [FiniteDimensional K L] (τ : K →+* F) (σ : Fin (finrank K L) → (L →+* F))
    (hσ : Function.Injective σ) (hτ : ∀ i, (σ i).comp (algebraMap K L) = τ) (S : Subring F) (w : L)
    (hw : ∀ i, σ i w ∈ S) (k : ℕ) : τ ((minpoly K w).coeff k) ∈ S := by
  classical
  letI : Algebra K F := τ.toAlgebra
  have hint : IsIntegral K w := .of_finite K w
  set m := minpoly K w with hm
  have hmon : m.Monic := minpoly.monic hint
  set E := IntermediateField.adjoin K ({w} : Set L)
  set V : Finset F := Finset.univ.image fun i => σ i w
  -- every `σᵢ(w)` is a root of `τ(m)`
  have hroot : ∀ i, (m.map τ).IsRoot (σ i w) := by
    intro i
    rw [IsRoot, eval_map, ← hτ i, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  -- the `K`-algebra homs
  let σ' : Fin (finrank K L) → (L →ₐ[K] F) := fun i =>
    { σ i with commutes' := fun a => RingHom.congr_fun (hτ i) a }
  -- a fiber has at most `[L : E]` elements
  have hfib : ∀ v ∈ V, (Finset.univ.filter fun i => σ i w = v).card ≤ finrank E L := by
    intro v hv
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hv
    let φ : E →ₐ[K] F := (σ' i₀).comp (IsScalarTower.toAlgHom K E L)
    letI : Algebra E F := φ.toRingHom.toAlgebra
    have hres : ∀ j, σ j w = σ i₀ w → (σ' j).comp (IsScalarTower.toAlgHom K E L) = φ := by
      intro j hj
      refine IntermediateField.algHom_ext_of_eq_adjoin K rfl fun x hx => ?_
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact hj
    let g : (Finset.univ.filter fun i => σ i w = σ i₀ w) → (L →ₐ[E] F) := fun j =>
      { σ j.1 with
        commutes' := fun e => by
          have := AlgHom.congr_fun (hres j.1 (Finset.mem_filter.1 j.2).2) e
          exact this }
    have hg : Function.Injective g := by
      intro a b hab
      exact Subtype.ext (hσ (RingHom.ext fun z => AlgHom.congr_fun hab z))
    have : Finite (L →ₐ[E] F) := Finite.algHom E L F
    calc (Finset.univ.filter fun i => σ i w = σ i₀ w).card
        = Nat.card (Finset.univ.filter fun i => σ i w = σ i₀ w) := (Nat.card_eq_finsetCard _).symm
      _ ≤ Nat.card (L →ₐ[E] F) := Nat.card_le_card_of_injective g hg
      _ ≤ finrank E L := card_algHom_le_finrank E L F
  have hcount : finrank K L ≤ V.card * finrank E L := by
    calc finrank K L = (Finset.univ : Finset (Fin (finrank K L))).card := by simp
      _ = ∑ v ∈ V, (Finset.univ.filter fun i => σ i w = v).card :=
          Finset.card_eq_sum_card_image (fun i => σ i w) Finset.univ
      _ ≤ ∑ v ∈ V, finrank E L := Finset.sum_le_sum hfib
      _ = V.card * finrank E L := by simp
  have htower : finrank K E * finrank E L = finrank K L := Module.finrank_mul_finrank K E L
  have hd : finrank K E = m.natDegree := IntermediateField.adjoin.finrank hint
  have hEL : 0 < finrank E L := Module.finrank_pos
  have hVd : m.natDegree ≤ V.card := by
    rw [← hd]
    exact Nat.le_of_mul_le_mul_right (htower ▸ hcount) hEL
  -- `τ(m)` has its roots in `V`
  have hm0 : m.map τ ≠ 0 := (hmon.map τ).ne_zero
  have hsub : V.val ≤ (m.map τ).roots := by
    rw [Multiset.le_iff_subset V.nodup]
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_val ▸ hv)
    exact (mem_roots hm0).2 (hroot i)
  have hdeg : (m.map τ).natDegree = m.natDegree := hmon.natDegree_map τ
  have hcardle : (m.map τ).roots.card ≤ V.val.card := by
    rw [← hdeg] at hVd; exact (card_roots' _).trans hVd
  have hrootsV : (m.map τ).roots = V.val := (Multiset.eq_of_le_of_card_le hsub hcardle).symm
  have hcard : (m.map τ).roots.card = (m.map τ).natDegree :=
    le_antisymm (card_roots' _) (by rw [hrootsV, hdeg]; exact hVd)
  have heq := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [(hmon.map τ).leadingCoeff, C_1, one_mul] at heq
  -- so its coefficients lie in `S`
  have hl : m.map τ ∈ Polynomial.lifts S.subtype := by
    rw [← heq]
    refine Subsemiring.multiset_prod_mem _ _ fun p hp => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
    rw [hrootsV] at hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_val ▸ hr)
    exact ⟨X - C ⟨σ i w, hw i⟩, by simp⟩
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).1 hl k
  rw [coeff_map] at ha
  rw [← ha]; exact a.2

/-! ## Substitutions `t ↦ λ s^k` of Laurent series -/

section Subst

variable {K : Type*} [Field K]

/-- The coefficient rescaling `t ↦ λ t` (`λ ≠ 0`), a ring hom (the localization lift of
`PowerSeries.rescale`). -/
noncomputable def lres (l : K) (hl : l ≠ 0) : LaurentSeries K →+* LaurentSeries K :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PowerSeries K)) (S := LaurentSeries K)
    (g := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.rescale l)) (by
      rintro ⟨_, n, rfl⟩
      refine IsUnit.mk0 _ ?_
      rw [RingHom.comp_apply, map_pow, map_pow, PowerSeries.rescale_X, map_mul,
        HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
      refine pow_ne_zero _ (mul_ne_zero ?_ (HahnSeries.single_ne_zero one_ne_zero))
      rw [HahnSeries.C_apply]; exact HahnSeries.single_ne_zero hl)

lemma lres_coe (l : K) (hl : l ≠ 0) (F : PowerSeries K) :
    lres l hl (HahnSeries.ofPowerSeries ℤ K F) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale l F) := by
  rw [← LaurentSeries.coe_algebraMap, lres, IsLocalization.lift_eq]; rfl

lemma lres_single (l : K) (hl : l ≠ 0) (o : ℤ) :
    lres l hl (HahnSeries.single o 1) = HahnSeries.single o (l ^ o) := by
  have hpos : ∀ m : ℕ, lres l hl (HahnSeries.single (m : ℤ) 1) = HahnSeries.single (m : ℤ) (l ^ m) := by
    intro m
    rw [← HahnSeries.ofPowerSeries_X_pow, lres_coe, map_pow, PowerSeries.rescale_X, mul_pow,
      map_mul, ← map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  rcases Int.eq_nat_or_neg o with ⟨m, rfl | rfl⟩
  · rw [hpos, zpow_natCast]
  · have h1 : (HahnSeries.single (-(m : ℤ)) (1 : K) : LaurentSeries K) =
        (HahnSeries.single (m : ℤ) 1)⁻¹ := by
      rw [single_inv' _ one_ne_zero, inv_one]
    rw [h1, map_inv₀, hpos, single_inv' _ (pow_ne_zero _ hl), zpow_neg, zpow_natCast]

/-- **The coefficients of the rescaling:** `(f(λt))ₙ = λⁿ fₙ`. -/
lemma lres_coeff (l : K) (hl : l ≠ 0) (f : LaurentSeries K) (n : ℤ) :
    (lres l hl f).coeff n = l ^ n * f.coeff n := by
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  conv_rhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart f]
  rw [map_mul, lres_single, lres_coe, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    one_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with h
  · simp
  · rw [PowerSeries.coeff_rescale, ← mul_assoc, ← zpow_natCast, Int.natAbs_of_nonneg (by omega),
      ← zpow_add₀ hl]
    congr 2; ring

lemma lres_single' (l : K) (hl : l ≠ 0) (e : ℤ) (c : K) :
    lres l hl (HahnSeries.single e c) = HahnSeries.single e (l ^ e * c) := by
  ext n
  rw [lres_coeff]
  by_cases h : n = e
  · subst h; simp
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, mul_zero]

lemma mulLeft_strictMono {k : ℕ} (hk : 0 < k) (g g' : ℤ) :
    AddMonoidHom.mulLeft (k : ℤ) g ≤ AddMonoidHom.mulLeft (k : ℤ) g' ↔ g ≤ g' := by
  simp only [AddMonoidHom.coe_mulLeft]
  exact mul_le_mul_iff_of_pos_left (by exact_mod_cast hk)

lemma mulLeft_injective {k : ℕ} (hk : 0 < k) : Function.Injective (AddMonoidHom.mulLeft (k : ℤ)) :=
  fun a b h => by
    simp only [AddMonoidHom.coe_mulLeft] at h
    exact mul_left_cancel₀ (by exact_mod_cast hk.ne') h

/-- The exponent scaling `t ↦ s^k` (`k ≥ 1`), a ring hom. -/
noncomputable def lpow (k : ℕ) (hk : 0 < k) : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (k : ℤ)) (mulLeft_injective hk) (mulLeft_strictMono hk)

lemma lpow_coeff_mul (k : ℕ) (hk : 0 < k) (f : LaurentSeries K) (n : ℤ) :
    (lpow k hk f).coeff (k * n) = f.coeff n := by
  rw [lpow, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_coeff (a := n)

lemma lpow_coeff_of_not_dvd (k : ℕ) (hk : 0 < k) (f : LaurentSeries K) {m : ℤ} (hm : ¬ (k : ℤ) ∣ m) :
    (lpow k hk f).coeff m = 0 := by
  rw [lpow, HahnSeries.embDomainRingHom_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨n, rfl⟩
  exact hm ⟨n, rfl⟩

/-- **The substitution `t ↦ λ s^k`.** -/
noncomputable def lsub (l : K) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) : LaurentSeries K →+* LaurentSeries K :=
  (lpow k hk).comp (lres l hl)

lemma lsub_coeff_mul (l : K) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (f : LaurentSeries K) (n : ℤ) :
    (lsub l hl k hk f).coeff (k * n) = l ^ n * f.coeff n := by
  rw [lsub, RingHom.comp_apply, lpow_coeff_mul, lres_coeff]

lemma lsub_coeff_of_not_dvd (l : K) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (f : LaurentSeries K) {m : ℤ}
    (hm : ¬ (k : ℤ) ∣ m) : (lsub l hl k hk f).coeff m = 0 := by
  rw [lsub, RingHom.comp_apply, lpow_coeff_of_not_dvd _ _ _ hm]

lemma lsub_single (l : K) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (e : ℤ) (c : K) :
    lsub l hl k hk (HahnSeries.single e c) = HahnSeries.single ((k : ℤ) * e) (l ^ e * c) := by
  rw [lsub, RingHom.comp_apply, lres_single', lpow, HahnSeries.embDomainRingHom_apply,
    HahnSeries.embDomain_single]
  rfl

/-- **Orders scale by `k`.** -/
lemma order_lsub (l : K) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) {f : LaurentSeries K} (hf : f ≠ 0) :
    (lsub l hl k hk f).order = k * f.order := by
  have hc : (lsub l hl k hk f).coeff (k * f.order) ≠ 0 := by
    rw [lsub_coeff_mul]
    exact mul_ne_zero (zpow_ne_zero _ hl) (HahnSeries.coeff_order_eq_zero.not.mpr hf)
  have hne : lsub l hl k hk f ≠ 0 := fun h => hc (by rw [h]; rfl)
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_
  by_contra hlt
  push Not at hlt
  have h1 := HahnSeries.coeff_order_eq_zero.not.mpr hne
  by_cases hd : (k : ℤ) ∣ (lsub l hl k hk f).order
  · obtain ⟨n, hn⟩ := hd
    rw [hn, lsub_coeff_mul, HahnSeries.coeff_eq_zero_of_lt_order (x := f) (i := n) ?_, mul_zero] at h1
    · exact h1 rfl
    · rw [hn] at hlt
      by_contra hge; push Not at hge
      have : (k : ℤ) * f.order ≤ k * n := mul_le_mul_of_nonneg_left hge (by positivity)
      omega
  · exact h1 (lsub_coeff_of_not_dvd l hl k hk f hd)

lemma NN_lsub_iff {Ck : Type*} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (l : Ck) (hl : l ≠ 0) (k : ℕ)
    (hk : 0 < k) (f : LaurentSeries Ck) : NN (lsub l hl k hk f) ↔ NN f := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  have hne : lsub l hl k hk f ≠ 0 := (_root_.map_ne_zero _).2 hf
  unfold NN
  rw [order_lsub l hl k hk hf]
  simp only [hf, hne, false_or]
  constructor
  · intro h; by_contra hlt; push Not at hlt
    have : (k : ℤ) * f.order < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hk) hlt
    omega
  · intro h; positivity

end Subst

/-! ## The closing step: embeddings at every `α` and at `∞` ⇒ `w ∈ Ck` -/

section Closing

open Risch.Hyp
open scoped Differential

variable {Ck : Type*} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- The pole-free Laurent series, as a subring. -/
def NNsub : Subring (LaurentSeries Ck) where
  carrier := {f | NN f}
  mul_mem' := NN_mul
  one_mem' := by
    show NN 1; rw [← map_one (algebraMap Ck (LaurentSeries Ck))]; exact NN_algebraMap 1
  add_mem' := NN_add
  zero_mem' := Or.inl rfl
  neg_mem' {f} hf := by
    rcases hf with h | h
    · exact Or.inl (by rw [h, neg_zero])
    · exact Or.inr (by rw [HahnSeries.order_neg]; exact h)

universe u

variable {inp : GInput} {L : Type u} {Ck' : Type u} [Field Ck'] [IsAlgClosed Ck'] [CharZero Ck']
  [Field L] [Differential L] [Algebra Ck' L] [CharZero L] (R : GReal inp Ck' L)

/-- `τ_α : Ck(x) → Ck((s))`, `x ↦ α + sᵏ` (`lsub 1 k ∘ (x ↦ α + t)`). -/
noncomputable def GReal.τfin (α : Ck') (k : ℕ) (hk : 0 < k) : R.Kx →+* LaurentSeries Ck' :=
  (lsub 1 one_ne_zero k hk).comp ((expand _ (isTransc_shift α)).comp R.eψ.symm.toRingHom)

/-- `τ_∞ : Ck(x) → Ck((s))`, `x ↦ s⁻ᵏ` (`lsub 1 k ∘ (x ↦ t⁻¹)`). -/
noncomputable def GReal.τinf (k : ℕ) (hk : 0 < k) : R.Kx →+* LaurentSeries Ck' :=
  (lsub 1 one_ne_zero k hk).comp ((expand T⁻¹ isTransc_inv).comp R.eψ.symm.toRingHom)

/-- `n` distinct embeddings over a given `τ`, pole-free at `w`. -/
def GReal.EmbOver (τ : R.Kx →+* LaurentSeries Ck') (w : L) : Prop :=
  ∃ σ : Fin inp.C.n → (L →+* LaurentSeries Ck'), Function.Injective σ ∧
    (∀ i, (σ i).comp (algebraMap R.Kx L) = τ) ∧ ∀ i, NN (σ i w)

/-- **The closing step.** Embeddings over every `τ_α` and over `τ_∞`, pole-free at `w`, put `w` in
`Ck`. -/
theorem GReal.mem_range_of_embeddings (w : L)
    (hfin : ∀ α : Ck', ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α k hk) w)
    (hinf : ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τinf k hk) w) :
    w ∈ (algebraMap Ck' L).range := by
  have hfd : FiniteDimensional R.Kx L := by
    refine Module.finite_of_finrank_pos ?_
    rw [R.deg]; exact Nat.pos_of_ne_zero fun h0 => by
      have := R.minpoly_y; have h1 := R.fK_natDegree
      rw [h0] at h1
      have h2 := minpoly.natDegree_pos R.y_isIntegral
      rw [this, h1] at h2; omega
  -- every coefficient of `minpoly w` is a constant
  have hcoef : ∀ j, ∃ c : Ck', (minpoly R.Kx w).coeff j = R.eψ (RatFunc.C c) := by
    intro j
    set a := (minpoly R.Kx w).coeff j
    set r := R.eψ.symm a
    obtain ⟨c, hc⟩ := ratFunc_const r
      (fun α hr => by
        obtain ⟨k, hk, σ, hσ, hτ, hw⟩ := hfin α
        have h := coeff_minpoly_mem (R.τfin α k hk) (fun i => σ (Fin.cast R.deg i))
          (hσ.comp (Fin.cast_injective R.deg)) (fun i => hτ _) NNsub w (fun i => hw _) j
        have h' : NN (lsub 1 one_ne_zero k hk (expand _ (isTransc_shift α) r)) := h
        rw [NN_lsub_iff] at h'
        exact h'.resolve_left ((_root_.map_ne_zero _).2 hr))
      (fun hr => by
        obtain ⟨k, hk, σ, hσ, hτ, hw⟩ := hinf
        have h := coeff_minpoly_mem (R.τinf k hk) (fun i => σ (Fin.cast R.deg i))
          (hσ.comp (Fin.cast_injective R.deg)) (fun i => hτ _) NNsub w (fun i => hw _) j
        have h' : NN (lsub 1 one_ne_zero k hk (expand T⁻¹ isTransc_inv r)) := h
        rw [NN_lsub_iff] at h'
        exact h'.resolve_left ((_root_.map_ne_zero _).2 hr))
    exact ⟨c, by rw [← hc, RingEquiv.apply_symm_apply]⟩
  -- so `minpoly w` comes from `Ck[X]`, which splits
  have hint : IsIntegral R.Kx w := .of_finite R.Kx w
  set m := minpoly R.Kx w
  have hm0 : m ≠ 0 := minpoly.ne_zero hint
  have hι : ∀ c : Ck', R.eψ (RatFunc.C c) = algebraMap Ck' R.Kx c := fun c =>
    Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl)
  have hlift : m ∈ Polynomial.lifts (algebraMap Ck' R.Kx) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := hcoef n
    exact ⟨c, by rw [hc, hι]⟩
  obtain ⟨m₀, hm₀⟩ := (Polynomial.mem_lifts m).mp hlift
  have hm₀0 : m₀ ≠ 0 := by rintro rfl; rw [Polynomial.map_zero] at hm₀; exact hm0 hm₀.symm
  apply (IsAlgClosed.splits m₀).mem_range_of_isRoot hm₀0
  rw [Polynomial.IsRoot, show algebraMap Ck' L = (algebraMap R.Kx L).comp (algebraMap Ck' R.Kx) from
    (IsScalarTower.algebraMap_eq _ _ _), ← Polynomial.map_map, hm₀, Polynomial.eval_map_algebraMap]
  exact minpoly.aeval R.Kx w

end Closing

end Risch.GCInt
