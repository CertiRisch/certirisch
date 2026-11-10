import Risch.Structure.CC.Bridge
import Risch.Tower.Uniqueness

/-!
# CC_9_3_1: CC, the tower version (induction up the levels)

`lvl j = C(x, θ_{<j})`. `cc_level j`: CC's conclusion for `U`, `v` in `lvl j`, with coefficients `r`
vanishing at levels `≥ j`. Base `lvl 0 = ⊥⟮x⟯` (`bridge_prim`, `θ′ = 1`); a log level
(`bridge_prim`, `θ′ = Da/a`) splits on whether `c₁` is a `ℚ`-combination of the `γₖ` (rescale and
recurse) or not (recurse on `cons (−c₁) γ`, then `θ − Σ r·ϑ` is a constant: `htr` fails); an exp
level (`bridge_exp`) shifts `v` by `(Σ γₖ·mₖ)·b` and recurses.
-/

namespace Risch.CC

open Polynomial
open scoped Differential

/-- The field generated over `C` by `x` and the generators below `i`. -/
abbrev below {C L : Type*} [Field C] [Field L] [Algebra C L] {n : ℕ} (x : L) (θ : Fin n → L)
    (i : Fin n) : IntermediateField C L :=
  IntermediateField.adjoin C (insert x (θ '' {j | j < i}))

section Tower

variable {C L : Type*} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]

/-- `logDeriv (yᵐ) = m·logDeriv y`. -/
lemma logDeriv_zpow' {y : L} (hy : y ≠ 0) (m : ℤ) :
    Differential.logDeriv (y ^ m) = (m : L) * Differential.logDeriv y := by
  rcases m with m | m
  · simp [Differential.logDeriv_pow]
  · rw [zpow_negSucc]
    simp only [Differential.logDeriv, Derivation.leibniz_inv, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    field_simp
    push_cast
    ring

/-- A rational constant has derivative `0`. -/
lemma deriv_ratCast' [CharZero L] (q : ℚ) : ((q : L))′ = 0 := derivation_ratCast _ q

variable {n : ℕ} (x : L) (θ a : Fin n → L) (exp : Fin n → Bool)

/-- The level `C(x, θ_{<j})`. -/
abbrev lvl (j : ℕ) : IntermediateField C L :=
  IntermediateField.adjoin C (insert x (θ '' {i | i.val < j}))

/-- `wᵢ = Dϑᵢ`. -/
abbrev wv (i : Fin n) : L := if exp i then (a i)′ else Differential.logDeriv (a i)

/-- `ϑᵢ`: `θᵢ` (log) or `aᵢ` (exp). -/
abbrev tv (i : Fin n) : L := if exp i then a i else θ i

lemma lvl_mono {i j : ℕ} (h : i ≤ j) : lvl (C := C) x θ i ≤ lvl x θ j :=
  IntermediateField.adjoin_le_iff.mpr ((Set.insert_subset_insert
    (Set.image_mono (s := {k : Fin n | k.val < i}) (t := {k : Fin n | k.val < j})
      fun k (hk : k.val < i) => show k.val < j by omega)).trans
      (IntermediateField.subset_adjoin _ _))

lemma x_mem_lvl (j : ℕ) : x ∈ lvl (C := C) x θ j :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

lemma theta_mem_lvl {j : ℕ} {i : Fin n} (h : i.val < j) : θ i ∈ lvl (C := C) x θ j :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, h, rfl⟩)

lemma below_eq_lvl (i : Fin n) : below (C := C) x θ i = lvl x θ i.val := rfl

/-- Every level is closed under `D`. -/
lemma lvl_stable (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hx : x′ = 1)
    (ha : ∀ i, a i ∈ below (C := C) x θ i)
    (hstep : ∀ i, if exp i then θ i ≠ 0 ∧ (θ i)′ = (a i)′ * θ i
      else a i ≠ 0 ∧ (θ i)′ = Differential.logDeriv (a i)) :
    ∀ j, ∀ y ∈ lvl (C := C) x θ j, y′ ∈ lvl (C := C) x θ j := by
  letI : Differential C := ⟨0⟩
  haveI : DifferentialAlgebra C L := ⟨fun c => by
    rw [hconst]; exact (map_zero (algebraMap C L)).symm⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  apply adjoin_deriv_mem
  intro y hy
  rcases hy with rfl | ⟨i, hi, rfl⟩
  · rw [hx]; exact one_mem _
  · have hi' : i.val < j := hi
    have hai : a i ∈ lvl (C := C) x θ i.val := ha i
    have hai' := IH i.val hi' (a i) hai
    have := hstep i
    split_ifs at this
    · rw [this.2]
      exact mul_mem (lvl_mono x θ hi'.le hai') (theta_mem_lvl x θ hi')
    · rw [this.2]
      exact div_mem (lvl_mono x θ hi'.le hai') (lvl_mono x θ hi'.le hai)

/-- `lvl (j+1) ⊆ (lvl j)⟮θⱼ⟯`. -/
lemma lvl_succ_le (i₀ : Fin n) :
    lvl (C := C) x θ (i₀.val + 1) ≤
      (IntermediateField.adjoin (lvl (C := C) x θ i₀.val) {θ i₀}).restrictScalars C := by
  refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
  rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
  rcases hy with h | ⟨i, hi, rfl⟩
  · rw [h]
    exact IntermediateField.algebraMap_mem _ (⟨x, x_mem_lvl x θ _⟩ : lvl (C := C) x θ i₀.val)
  · have hi' : i.val < i₀.val + 1 := hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · exact IntermediateField.algebraMap_mem _ (⟨θ i, theta_mem_lvl x θ h⟩ : lvl (C := C) x θ i₀.val)
    · have : i = i₀ := Fin.ext h
      subst this
      exact IntermediateField.subset_adjoin _ _ rfl

/-- CC's conclusion at level `j` (coefficients vanish at levels `≥ j`). -/
def CCAt (j : ℕ) : Prop :=
  ∀ (s : ℕ) (γ : Fin s → C), LinearIndependent ℚ γ → ∀ (U : Fin s → L), (∀ k, U k ≠ 0) →
    (∀ k, U k ∈ lvl (C := C) x θ j) → ∀ v ∈ lvl (C := C) x θ j,
    v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k) →
    ∃ (r : Fin s → Fin n → ℚ) (c : C), (∀ k i, j ≤ i.val → r k i = 0) ∧
      (∀ k, Differential.logDeriv (U k) = ∑ i, ((r k i : ℚ) : L) * wv a exp i) ∧
      v = ∑ k, algebraMap C L (γ k) * ∑ i, ((r k i : ℚ) : L) * tv θ a exp i + algebraMap C L c

omit [CharZero C] in
lemma bot_stable (hconst : ∀ c : C, (algebraMap C L c)′ = 0) :
    ∀ y ∈ (⊥ : IntermediateField C L), y′ ∈ (⊥ : IntermediateField C L) := by
  intro y hy
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy
  rw [hconst]; exact zero_mem _

/-- **The base `lvl 0 = C(x)`.** -/
lemma ccAt_zero (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (hx : x′ = 1)
    (hxtr : Transcendental C x) : CCAt (C := C) x θ a exp 0 := by
  intro s γ hγ U hU hUm v hvm hv
  have hB := bot_stable hconst
  have htr : Transcendental (⊥ : IntermediateField C L) x := fun h =>
    hxtr (h.restrictScalars C)
  have hle : lvl (C := C) x θ 0 ≤
      (IntermediateField.adjoin (⊥ : IntermediateField C L) {x}).restrictScalars C := by
    refine IntermediateField.adjoin_le_iff.mpr fun y hy => ?_
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rcases hy with h | ⟨i, hi, -⟩
    · rw [h]; exact IntermediateField.subset_adjoin _ _ rfl
    · exact absurd hi (Nat.not_lt_zero _)
  have mem : ∀ y ∈ lvl (C := C) x θ 0, y ∈ IntermediateField.adjoin (⊥ : IntermediateField C L) {x} :=
    fun y hy => (IntermediateField.mem_restrictScalars C).mp (hle hy)
  obtain ⟨hUB, c₁, v₀, hv₀B, hvv, hD⟩ := bridge_prim hC ⊥ hB x 1 (one_mem _) hx htr γ hγ U
    (fun k => mem _ (hUm k)) hU v (mem _ hvm) hv
  have hconstB : ∀ y ∈ (⊥ : IntermediateField C L), y′ = 0 := fun y hy => by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy; exact hconst c
  have hlog0 : ∀ k, Differential.logDeriv (U k) = 0 := fun k => by
    simp [Differential.logDeriv, hconstB _ (hUB k)]
  obtain ⟨c₀, hc₀⟩ := IntermediateField.mem_bot.mp hv₀B
  have hc1 : algebraMap C L c₁ = 0 := by
    simpa [hlog0, hconstB _ hv₀B] using hD
  refine ⟨0, c₀, fun _ _ _ => rfl, fun k => by simp [hlog0], ?_⟩
  rw [hvv, hc1, ← hc₀]
  simp

/-- `(rᵢ + [i = i₀]·q)`, summed against `fᵢ`. -/
lemma sum_add_single [CharZero L] (i₀ : Fin n) (r : Fin n → ℚ) (q : ℚ) (f : Fin n → L) :
    ∑ i, (((r i + if i = i₀ then q else 0 : ℚ)) : L) * f i =
      ∑ i, ((r i : ℚ) : L) * f i + (q : L) * f i₀ := by
  have h : ∀ i, (((r i + if i = i₀ then q else 0 : ℚ)) : L) * f i =
      ((r i : ℚ) : L) * f i + if i = i₀ then (q : L) * f i else 0 := by
    intro i; split_ifs <;> push_cast <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **An exp level.** -/
lemma ccAt_succ_exp [CharZero L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (hx : x′ = 1)
    (ha : ∀ i, a i ∈ below (C := C) x θ i)
    (hstep : ∀ i, if exp i then θ i ≠ 0 ∧ (θ i)′ = (a i)′ * θ i
      else a i ≠ 0 ∧ (θ i)′ = Differential.logDeriv (a i))
    (htr : ∀ i, Transcendental (below (C := C) x θ i) (θ i))
    (i₀ : Fin n) (hexp : exp i₀ = true) (IH : CCAt (C := C) x θ a exp i₀.val) :
    CCAt (C := C) x θ a exp (i₀.val + 1) := by
  intro s γ hγ U hU hUm v hvm hv
  have hB := lvl_stable x θ a exp hconst hx ha hstep i₀.val
  have mem : ∀ y ∈ lvl (C := C) x θ (i₀.val + 1),
      y ∈ IntermediateField.adjoin (lvl (C := C) x θ i₀.val) {θ i₀} :=
    fun y hy => (IntermediateField.mem_restrictScalars C).mp (lvl_succ_le x θ i₀ hy)
  have hs := hstep i₀
  rw [if_pos hexp] at hs
  obtain ⟨hθ0, hθ⟩ := hs
  have hb : a i₀ ∈ lvl (C := C) x θ i₀.val := ha i₀
  obtain ⟨lam, m, hlam, hvB, hv'⟩ := bridge_exp hC _ hB (θ i₀) (a i₀) hb hθ (htr i₀) γ hγ U
    (fun k => mem _ (hUm k)) hU v (mem _ hvm) hv
  set S := ∑ k, algebraMap C L (γ k) * (m k : L) with hSdef
  have hSB : S ∈ lvl (C := C) x θ i₀.val :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _ _) (intCast_mem _ _)
  have hS' : S′ = 0 := by
    rw [hSdef, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Derivation.leibniz, hconst, Derivation.map_intCast]
    simp
  have hv₁' : (v - S * a i₀)′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (lam k) := by
    rw [Derivation.map_sub, Derivation.leibniz, hS', hv']
    simp only [smul_eq_mul]
    ring
  obtain ⟨r', c, hsupp, hlog, hv1⟩ := IH s γ hγ lam (fun k => (hlam k).2.1) (fun k => (hlam k).1)
    (v - S * a i₀) (sub_mem hvB (mul_mem hSB hb)) hv₁'
  have hw : wv a exp i₀ = (a i₀)′ := by simp [wv, hexp]
  have ht : tv θ a exp i₀ = a i₀ := by simp [tv, hexp]
  refine ⟨fun k i => r' k i + if i = i₀ then (m k : ℚ) else 0, c, fun k i hi => ?_,
    fun k => ?_, ?_⟩
  · have hne : i ≠ i₀ := fun h => by subst h; omega
    simp [hsupp k i (by omega), hne]
  · rw [sum_add_single, ← hlog k, hw, (hlam k).2.2,
      Differential.logDeriv_mul _ _ (hlam k).2.1 (zpow_ne_zero _ hθ0), logDeriv_zpow' hθ0]
    have : Differential.logDeriv (θ i₀) = (a i₀)′ := by
      rw [Differential.logDeriv, hθ]; field_simp
    rw [this]
    push_cast
    ring
  · have hvS : v = (v - S * a i₀) + S * a i₀ := by ring
    rw [hvS, hv1, hSdef]
    simp only [sum_add_single, ht, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    push_cast
    rw [Finset.sum_congr rfl fun k _ => (by ring : algebraMap C L (γ k) * (((m k : ℤ) : L) * a i₀) =
      a i₀ * algebraMap C L (γ k) * ((m k : ℤ) : L))]
    ring_nf
    try (congr 1; exact Finset.sum_congr rfl fun k _ => by ring)

omit [CharZero C] in
/-- `Dϑᵢ = wᵢ`. -/
lemma tv_deriv (hstep : ∀ i, if exp i then θ i ≠ 0 ∧ (θ i)′ = (a i)′ * θ i
      else a i ≠ 0 ∧ (θ i)′ = Differential.logDeriv (a i)) (i : Fin n) :
    (tv θ a exp i)′ = wv a exp i := by
  have := hstep i
  unfold tv wv
  split_ifs at this ⊢
  · rfl
  · exact this.2

/-- **A log level.** -/
lemma ccAt_succ_log [CharZero L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (hx : x′ = 1)
    (ha : ∀ i, a i ∈ below (C := C) x θ i)
    (hstep : ∀ i, if exp i then θ i ≠ 0 ∧ (θ i)′ = (a i)′ * θ i
      else a i ≠ 0 ∧ (θ i)′ = Differential.logDeriv (a i))
    (htr : ∀ i, Transcendental (below (C := C) x θ i) (θ i))
    (i₀ : Fin n) (hexp : exp i₀ = false) (IH : CCAt (C := C) x θ a exp i₀.val) :
    CCAt (C := C) x θ a exp (i₀.val + 1) := by
  intro s γ hγ U hU hUm v hvm hv
  have hB := lvl_stable x θ a exp hconst hx ha hstep i₀.val
  have mem : ∀ y ∈ lvl (C := C) x θ (i₀.val + 1),
      y ∈ IntermediateField.adjoin (lvl (C := C) x θ i₀.val) {θ i₀} :=
    fun y hy => (IntermediateField.mem_restrictScalars C).mp (lvl_succ_le x θ i₀ hy)
  have hs := hstep i₀
  rw [if_neg (by simp [hexp])] at hs
  obtain ⟨ha0, hθ⟩ := hs
  have hamem : a i₀ ∈ lvl (C := C) x θ i₀.val := ha i₀
  have hη : Differential.logDeriv (a i₀) ∈ lvl (C := C) x θ i₀.val := div_mem (hB _ hamem) hamem
  obtain ⟨hUB, c₁, v₀, hv₀B, hvv, hD⟩ := bridge_prim hC _ hB (θ i₀) _ hη hθ (htr i₀) γ hγ U
    (fun k => mem _ (hUm k)) hU v (mem _ hvm) hv
  have hw : wv a exp i₀ = Differential.logDeriv (a i₀) := by simp [wv, hexp]
  have ht : tv θ a exp i₀ = θ i₀ := by simp [tv, hexp]
  by_cases hspan : c₁ ∈ Submodule.span ℚ (Set.range γ)
  · -- `c₁ = Σ qₖ·γₖ`: rescale by the denominators and recurse
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hspan
    have hdC : ∀ k, ((q k).den : C) ≠ 0 := fun k => by exact_mod_cast (q k).den_nz
    have hdL : ∀ k, ((q k).den : L) ≠ 0 := fun k => by exact_mod_cast (q k).den_nz
    set γ' : Fin s → C := fun k => ((q k).den : C)⁻¹ * γ k with hγ'def
    set U' : Fin s → L := fun k => U k ^ (q k).den * a i₀ ^ (-(q k).num) with hU'def
    have hγ' : LinearIndependent ℚ γ' := by
      rw [Fintype.linearIndependent_iff] at hγ ⊢
      intro g hg k
      have h0 := hγ (fun k => g k / (q k).den) (by
        rw [← hg]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Rat.smul_def, hγ'def]
        push_cast
        field_simp [hdC k]) k
      simpa [(q k).den_nz] using h0
    have hU'0 : ∀ k, U' k ≠ 0 := fun k =>
      mul_ne_zero (pow_ne_zero _ (hU k)) (zpow_ne_zero _ ha0)
    have hU'B : ∀ k, U' k ∈ lvl (C := C) x θ i₀.val := fun k =>
      mul_mem (pow_mem (hUB k) _) (zpow_mem hamem _)
    have hlogU' : ∀ k, Differential.logDeriv (U' k) =
        ((q k).den : L) * Differential.logDeriv (U k) -
          ((q k).num : L) * Differential.logDeriv (a i₀) := fun k => by
      rw [hU'def, Differential.logDeriv_mul _ _ (pow_ne_zero _ (hU k)) (zpow_ne_zero _ ha0),
        Differential.logDeriv_pow, logDeriv_zpow' ha0]
      push_cast; ring
    have hc₁ : algebraMap C L c₁ = ∑ k, ((q k : ℚ) : L) * algebraMap C L (γ k) := by
      rw [← hq, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Rat.smul_def, map_mul, map_ratCast]
    have hqL : ∀ k, ((q k : ℚ) : L) = ((q k).num : L) / ((q k).den : L) := fun k => Rat.cast_def _
    have hv₀' : v₀′ = ∑ k, algebraMap C L (γ' k) * Differential.logDeriv (U' k) := by
      have e1 : v₀′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k) -
          algebraMap C L c₁ * Differential.logDeriv (a i₀) := by rw [← hD]; ring
      rw [e1, hc₁, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlogU', hγ'def, map_mul, map_inv₀, map_natCast, hqL]
      field_simp
    obtain ⟨r', c', hsupp, hlog, hv1⟩ := IH s γ' hγ' U' hU'0 hU'B v₀ hv₀B hv₀'
    refine ⟨fun k i => r' k i / (q k).den + if i = i₀ then q k else 0, c', fun k i hi => ?_,
      fun k => ?_, ?_⟩
    · have hne : i ≠ i₀ := fun h => by subst h; omega
      simp [hsupp k i (by omega), hne]
    · rw [sum_add_single, hw]
      have e2 : Differential.logDeriv (U k) =
          (Differential.logDeriv (U' k) + ((q k).num : L) * Differential.logDeriv (a i₀)) /
            ((q k).den : L) := by
        rw [hlogU']; field_simp; ring
      rw [e2, hlog k, hqL]
      push_cast
      rw [add_div, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    · rw [hvv, hv1, hc₁]
      simp only [sum_add_single, ht, hγ'def, map_mul, map_inv₀, map_natCast, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      push_cast
      have e1 : ∑ k, ∑ i, (((q k).den : L))⁻¹ * algebraMap C L (γ k) *
            (((r' k i : ℚ) : L) * tv θ a exp i) =
          ∑ k, ∑ i, algebraMap C L (γ k) *
            (((r' k i : ℚ) : L) / ((q k).den : L) * tv θ a exp i) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ k, ((q k : ℚ) : L) * algebraMap C L (γ k) * θ i₀ =
          ∑ k, algebraMap C L (γ k) * (((q k : ℚ) : L) * θ i₀) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [e1, e2]
      ring
  · -- `c₁` independent of the `γₖ`: impossible (`θ` would lie in the level below)
    exfalso
    have hγ'' : LinearIndependent ℚ (Fin.cons (-c₁) γ : Fin (s + 1) → C) :=
      linearIndependent_finCons.mpr ⟨hγ, fun h => hspan (by simpa using neg_mem h)⟩
    obtain ⟨r'', c'', hsupp, hlog, -⟩ := IH (s + 1) (Fin.cons (-c₁) γ) hγ''
      (Fin.cons (a i₀) U) (fun k => Fin.cases ha0 hU k) (fun k => Fin.cases hamem hUB k) v₀ hv₀B
      (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, map_neg]
        rw [← hD]; ring)
    have h0 := hlog 0
    simp only [Fin.cons_zero] at h0
    set z := θ i₀ - ∑ i, ((r'' 0 i : ℚ) : L) * tv θ a exp i with hzdef
    have hz' : z′ = 0 := by
      rw [hzdef, Derivation.map_sub, map_sum, hθ, h0, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, deriv_ratCast', tv_deriv θ a exp hstep, smul_zero, add_zero,
        smul_eq_mul]
    obtain ⟨c, hc⟩ := hC z hz'
    have hsumB : ∑ i, ((r'' 0 i : ℚ) : L) * tv θ a exp i ∈ lvl (C := C) x θ i₀.val := by
      refine sum_mem fun i _ => ?_
      by_cases hi : i.val < i₀.val
      · refine mul_mem (SubfieldClass.ratCast_mem _ _) ?_
        unfold tv
        split_ifs
        · exact lvl_mono x θ hi.le (ha i)
        · exact theta_mem_lvl x θ hi
      · rw [hsupp 0 i (by omega)]; simp
    have hθB : θ i₀ ∈ lvl (C := C) x θ i₀.val := by
      have : θ i₀ = z + ∑ i, ((r'' 0 i : ℚ) : L) * tv θ a exp i := by rw [hzdef]; ring
      rw [this, ← hc]
      exact add_mem (IntermediateField.algebraMap_mem _ c) hsumB
    exact htr i₀ (isAlgebraic_algebraMap (⟨θ i₀, hθB⟩ : lvl (C := C) x θ i₀.val))

/-- **CC.** `exp i` says whether step `i` is an exp step (`Dθᵢ = Daᵢ·θᵢ`) or a log step
(`Dθᵢ = Daᵢ/aᵢ`). -/
theorem cc_tower {C L : Type*} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    {n : ℕ} (x : L) (hx : x′ = 1) (hxtr : Transcendental C x)
    (θ a : Fin n → L) (exp : Fin n → Bool)
    (ha : ∀ i, a i ∈ below (C := C) x θ i)
    (hstep : ∀ i, if exp i then θ i ≠ 0 ∧ (θ i)′ = (a i)′ * θ i
      else a i ≠ 0 ∧ (θ i)′ = Differential.logDeriv (a i))
    (htr : ∀ i, Transcendental (below (C := C) x θ i) (θ i))
    (hgen : IntermediateField.adjoin C (insert x (Set.range θ)) = ⊤)
    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L) (hU : ∀ k, U k ≠ 0)
    (v : L) (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :
    ∃ (r : Fin s → Fin n → ℚ) (c : C),
      (∀ k, Differential.logDeriv (U k) =
        ∑ i, ((r k i : ℚ) : L) * (if exp i then (a i)′ else Differential.logDeriv (a i))) ∧
      v = ∑ k, algebraMap C L (γ k) *
          ∑ i, ((r k i : ℚ) : L) * (if exp i then a i else θ i) + algebraMap C L c := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hall : ∀ j ≤ n, CCAt (C := C) x θ a exp j := by
    intro j
    induction j with
    | zero => exact fun _ => ccAt_zero x θ a exp hconst hC hx hxtr
    | succ j ih =>
      intro hj
      let i₀ : Fin n := ⟨j, by omega⟩
      cases h : exp i₀
      · exact ccAt_succ_log x θ a exp hconst hC hx ha hstep htr i₀ h (ih (by omega))
      · exact ccAt_succ_exp x θ a exp hconst hC hx ha hstep htr i₀ h (ih (by omega))
  have htop : lvl (C := C) x θ n = ⊤ := by
    have hset : θ '' {i : Fin n | i.val < n} = Set.range θ := by
      ext y
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
    unfold lvl
    rw [hset, hgen]
  have hmem : ∀ y : L, y ∈ lvl (C := C) x θ n := fun y => by rw [htop]; trivial
  obtain ⟨r, c, -, hlog, hv'⟩ := hall n le_rfl s γ hγ U hU (fun k => hmem _) v (hmem _) hv
  exact ⟨r, c, hlog, hv'⟩

end Tower

end Risch.CC
