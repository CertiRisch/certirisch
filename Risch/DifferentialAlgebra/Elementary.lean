import Risch.Monomial.Liouville
import Risch.DifferentialAlgebra.Restrict

/-!
# Elementary extensions and Liouville's theorem (ADR 0004, S7, T10)

Definitions (formal-spec §3.1–§3.2, verbatim): `IsElementaryOver`,
`ElementaryTower`, `HasElementaryIntegral`.

**H4** (`liouville`; Rosenlicht 1972 §5, p.968; Bronstein SI-I Thm 5.5.1,
p.142) by induction on the tower (ADR 0004 D6): rebase at `F₁ = F⟮t₁⟯`
(`ElementaryTower.tail`), apply the inductive hypothesis to `L` over `F₁`,
and combine with `IsLiouville.trans`. The step `F → F₁`:

* `t₁` algebraic: `F₁` is finite-dimensional and gets **only Mathlib's
  instances**; `isLiouville_of_finiteDimensional`;
* `t₁` transcendental: then it is a logarithm or an exponential, `F₁` gets
  `restrictDifferential` through `letI`, and H3 applies (no new constants
  in `F₁` comes from `ContainConstants F L`).

The case split happens before the `letI` (the `letI` pitfall, D6).
-/

namespace Risch

open scoped Differential

universe u

/-- `t` is elementary over the intermediate field `K` (Bronstein Def. 5.1.3). -/
def IsElementaryOver {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Differential L] (K : IntermediateField F L) (t : L) : Prop :=
  IsAlgebraic K t ∨
    (∃ u : K, u ≠ 0 ∧ t′ = Differential.logDeriv (u : L)) ∨
    (t ≠ 0 ∧ ∃ u : K, Differential.logDeriv t = (u : L)′)

/-- A finite elementary tower `F = K₀ ⊆ K₁ ⊆ ⋯ ⊆ Kₙ = L`. It carries data
(the generators), so it is a `Type`; existence is `Nonempty`. -/
structure ElementaryTower (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Differential L] where
  n : ℕ
  gen : Fin n → L
  elementary : ∀ i, IsElementaryOver
    (IntermediateField.adjoin F (gen '' Set.Iio i)) (gen i)
  top : IntermediateField.adjoin F (Set.range gen) = ⊤

/-- `f ∈ F` has an **elementary integral**: some elementary extension `L` of
`F` with the same constants contains `g` with `g′ = f` (Rosenlicht 1972 §5,
p.968; formal-spec §3.2). `L` lives in the universe of `F`. -/
def HasElementaryIntegral (F : Type u) [Field F] [Differential F]
    (f : F) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra F L)
    (_ : DifferentialAlgebra F L) (_ : Differential.ContainConstants F L),
    Nonempty (ElementaryTower F L) ∧ ∃ g : L, g′ = algebraMap F L f

/-- **S8.** `f ∈ F` has an elementary integral in some elementary extension
of `F`, possibly with new constants (Bronstein Def. 5.1.4, p.133; ADR 0004).
`HasElementaryIntegral` (S7) without `ContainConstants`. -/
def HasElementaryIntegralAnyConstants (F : Type u) [Field F] [Differential F]
    (f : F) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra F L)
    (_ : DifferentialAlgebra F L),
    Nonempty (ElementaryTower F L) ∧ ∃ g : L, g′ = algebraMap F L f

/-- S7 implies S8. -/
theorem HasElementaryIntegral.anyConstants {F : Type u} [Field F] [Differential F] {f : F}
    (h : HasElementaryIntegral F f) : HasElementaryIntegralAnyConstants F f := by
  obtain ⟨L, i₁, i₂, i₃, i₄, -, hT, hg⟩ := h
  exact ⟨L, i₁, i₂, i₃, i₄, hT, hg⟩

section Mono

variable {F₁ F₂ L : Type*} [Field F₁] [Field F₂] [Field L] [Algebra F₁ L] [Algebra F₂ L]
  [Differential L]

/-- Elementary over a smaller field ⇒ elementary over a larger one (the bases
may differ). -/
lemma IsElementaryOver.mono {K₁ : IntermediateField F₁ L} {K₂ : IntermediateField F₂ L}
    (h : (K₁ : Set L) ⊆ K₂) {t : L} (ht : IsElementaryOver K₁ t) : IsElementaryOver K₂ t := by
  let φ : K₁ →+* K₂ :=
    { toFun := fun x => ⟨x, h x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : ∀ x, ((φ x : K₂) : L) = x := fun _ => rfl
  rcases ht with ⟨p, hp0, hpt⟩ | ⟨u, hu, hut⟩ | ⟨ht0, u, hut⟩
  · refine Or.inl ⟨p.map φ, (Polynomial.map_ne_zero_iff
      (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy : _))).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert hpt using 1
    rw [Polynomial.aeval_def]
    rfl
  · exact Or.inr (Or.inl ⟨φ u, fun h0 => hu (Subtype.ext (congrArg Subtype.val h0 : _)), hut⟩)
  · exact Or.inr (Or.inr ⟨ht0, φ u, hut⟩)

end Mono

section Tail

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Differential L]

/-- **D6, tail of a tower**: the generators after the first form an
elementary tower over `F⟮t₁⟯`. -/
theorem ElementaryTower.tail (T : ElementaryTower F L) (h0 : 0 < T.n) :
    ∃ T' : ElementaryTower (IntermediateField.adjoin F {T.gen ⟨0, h0⟩}) L,
      ∃ h : T'.n + 1 = T.n, ∀ i : Fin T'.n, T'.gen i = T.gen (Fin.cast h i.succ) := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = T.n := ⟨T.n - 1, by omega⟩
  set F₁ := IntermediateField.adjoin F {T.gen ⟨0, h0⟩}
  let g : Fin n → L := fun i => T.gen (Fin.cast hn i.succ)
  have hg0 : T.gen ⟨0, h0⟩ ∈ F₁ := IntermediateField.mem_adjoin_simple_self F _
  -- the `j`-th generator lies in `F₁⟮g '' S⟯` when `j = 0` or `j = i + 1`, `i ∈ S`
  have hmem : ∀ (S : Set (Fin n)) (j : Fin T.n), (j.val = 0 ∨ ∃ i ∈ S, j.val = i.val + 1) →
      T.gen j ∈ IntermediateField.adjoin F₁ (g '' S) := by
    rintro S j (hj | ⟨i, hi, hj⟩)
    · have : j = ⟨0, h0⟩ := Fin.ext hj
      subst this
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F₁ (g '' S))
        (⟨T.gen ⟨0, h0⟩, hg0⟩ : F₁)
    · have : j = Fin.cast hn i.succ := Fin.ext (by simp [hj])
      subst this
      exact IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
  refine ⟨⟨n, g, fun i => ?_, ?_⟩, hn, fun i => rfl⟩
  · -- `gen (i+1)` is elementary over `F⟮gen '' Iio (i+1)⟯ ⊆ F₁⟮g '' Iio i⟯`
    refine (T.elementary (Fin.cast hn i.succ)).mono ?_
    have hle : IntermediateField.adjoin F (T.gen '' Set.Iio (Fin.cast hn i.succ)) ≤
        (IntermediateField.adjoin F₁ (g '' Set.Iio i)).restrictScalars F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, hj, rfl⟩
      refine hmem (Set.Iio i) j ?_
      have hj' : j.val < i.val + 1 := by
        rw [Set.mem_Iio, Fin.lt_def] at hj
        simpa using hj
      have hjlt := j.2
      rcases Nat.eq_zero_or_pos j.val with h | h
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.val - 1, by omega⟩, ?_, by simp only; omega⟩
        rw [Set.mem_Iio, Fin.lt_def]
        simp only
        omega
    exact fun x hx => hle hx
  · -- `F₁⟮g⟯ = ⊤`
    rw [← Set.image_univ, ← IntermediateField.restrictScalars_eq_top_iff (K := F), eq_top_iff,
      ← T.top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine hmem Set.univ j ?_
    have hjlt := j.2
    rcases Nat.eq_zero_or_pos j.val with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨j.val - 1, by omega⟩, Set.mem_univ _, by simp only; omega⟩

end Tail

end Risch

namespace Risch

open scoped Differential

universe u

section Liouville

/-- Algebraic over `⊥` means algebraic over `F`. (Stated for a general `F`:
at `F = ℚ`, instance search would give `Algebra ℚ ↥⊥` by
`DivisionRing.toRatAlgebra`.) -/
lemma isAlgebraic_of_isAlgebraic_bot {F L : Type*} [Field F] [Field L] [Algebra F L] {x : L}
    (h : IsAlgebraic (⊥ : IntermediateField F L) x) : IsAlgebraic F x :=
  h.restrictScalars F

/-- `F⟮α⟯` is generated by `α` (as an extension of `F`). -/
lemma adjoin_adjoinSimple_gen_eq_top {F L : Type*} [Field F] [Field L] [Algebra F L] (α : L) :
    IntermediateField.adjoin F {IntermediateField.AdjoinSimple.gen F α} = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  rfl

/-- Constants of an intermediate field `B` (with a derivation compatible with
`L`'s) lie in `F` if those of `L` do. -/
lemma containConstants_of_le {F L : Type*} [Field F] [Field L] [Algebra F L] [Differential L]
    [Differential.ContainConstants F L] (B : IntermediateField F L) [Differential B]
    [DifferentialAlgebra B L] : Differential.ContainConstants F B where
  mem_range_of_deriv_eq_zero {x} hx := by
    have h : (algebraMap B L x)′ = 0 := by rw [deriv_algebraMap, hx, map_zero]
    obtain ⟨f, hf⟩ := mem_range_of_deriv_eq_zero F h
    exact ⟨f, Subtype.ext hf⟩

/-- Constants of `L` in `F` stay in `F⟮…⟯ ⊇ F`. -/
lemma containConstants_top {F L : Type*} [Field F] [Field L] [Algebra F L] [Differential L]
    [Differential.ContainConstants F L] (B : IntermediateField F L) :
    Differential.ContainConstants B L where
  mem_range_of_deriv_eq_zero {x} hx := by
    obtain ⟨f, hf⟩ := mem_range_of_deriv_eq_zero F hx
    exact ⟨algebraMap F B f, by rw [← hf]; rfl⟩

/-- The induction behind H4: an elementary extension with no new constants
is Liouville. -/
theorem isLiouville_of_elementaryTower : ∀ (n : ℕ) {F L : Type u} [Field F] [Field L]
    [Differential F] [Differential L] [Algebra F L] [DifferentialAlgebra F L] [CharZero F]
    [Differential.ContainConstants F L] (T : ElementaryTower F L), T.n = n → IsLiouville F L := by
  intro n
  induction n with
  | zero =>
    intro F L _ _ _ _ _ _ _ _ T hT
    have hrange : Set.range T.gen = ∅ := by
      rw [Set.range_eq_empty_iff]
      rw [hT]
      exact Fin.isEmpty'
    have htop := T.top
    rw [hrange, IntermediateField.adjoin_empty] at htop
    have : FiniteDimensional F L :=
      Module.finite_of_finrank_eq_succ (IntermediateField.bot_eq_top_iff_finrank_eq_one.mp htop)
    exact isLiouville_of_finiteDimensional
  | succ n ih =>
    intro F L _ _ _ _ _ _ _ _ T hT
    classical
    have h0 : 0 < T.n := by omega
    set t₁ := T.gen ⟨0, h0⟩
    set F₁ := IntermediateField.adjoin F {t₁}
    obtain ⟨T', hT', -⟩ := T.tail h0
    have hT'n : T'.n = n := by omega
    have : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F L)
    have : CharZero F₁ := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F F₁)
    have : Differential.ContainConstants F₁ L := containConstants_top F₁
    have helem := T.elementary ⟨0, h0⟩
    have hIio : T.gen '' Set.Iio ⟨0, h0⟩ = ∅ := by
      ext x
      simp [Fin.lt_def]
    rw [hIio, IntermediateField.adjoin_empty] at helem
    by_cases halg : IsAlgebraic F t₁
    · -- algebraic step: Mathlib's instances on the finite-dimensional `F₁`
      have : FiniteDimensional F F₁ := IntermediateField.adjoin.finiteDimensional halg.isIntegral
      have h1 : IsLiouville F₁ L := ih T' hT'n
      have h2 : IsLiouville F F₁ := isLiouville_of_finiteDimensional
      have : Differential.ContainConstants F F₁ := containConstants_of_le F₁
      exact IsLiouville.trans F F₁ h2 h1
    · -- transcendental step: a logarithm or an exponential
      have htr : Transcendental F t₁ := halg
      have hlogexp : (∃ b : F, b ≠ 0 ∧ t₁′ = algebraMap F L (Differential.logDeriv b)) ∨
          (t₁ ≠ 0 ∧ ∃ b : F, Differential.logDeriv t₁ = algebraMap F L b′) := by
        rcases helem with hal | ⟨u, hu, hut⟩ | ⟨ht0, u, hut⟩
        · exact absurd (isAlgebraic_of_isAlgebraic_bot hal) halg
        · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp u.2
          refine Or.inl ⟨b, fun h => hu (Subtype.ext (by rw [← hb, h, map_zero]; rfl)), ?_⟩
          rw [hut, ← hb, Differential.logDeriv_algebraMap]
        · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp u.2
          exact Or.inr ⟨ht0, b, by rw [hut, ← hb, deriv_algebraMap]⟩
      have hd : t₁′ ∈ F₁ := by
        rcases hlogexp with ⟨b, -, hb⟩ | ⟨ht0, b, hb⟩
        · rw [hb]
          exact IntermediateField.algebraMap_mem _ _
        · have : t₁′ = t₁ * algebraMap F L b′ := by
            rw [← hb, Differential.logDeriv, mul_div_cancel₀ _ ht0]
          rw [this]
          exact mul_mem (IntermediateField.mem_adjoin_simple_self F t₁)
            (IntermediateField.algebraMap_mem _ _)
      have hB : ∀ x ∈ F₁, x′ ∈ F₁ :=
        adjoin_deriv_mem {t₁} fun s hs => by rw [Set.mem_singleton_iff.mp hs]; exact hd
      let : Differential F₁ := restrictDifferential F₁ hB
      have : DifferentialAlgebra F F₁ := differentialAlgebra_restrict F₁ hB
      have : DifferentialAlgebra F₁ L := differentialAlgebra_restrict_top F₁ hB
      have h1 : IsLiouville F₁ L := ih T' hT'n
      -- H3 for `t₁` as an element of `F₁`
      set g := IntermediateField.AdjoinSimple.gen F t₁
      have hgL : (g : L) = t₁ := rfl
      have hderiv : ∀ x : F₁, ((x′ : F₁) : L) = (x : L)′ := fun _ => rfl
      have h2 : IsLiouville F F₁ := by
        refine isLiouville_of_isElementaryMonomial g ⟨⟨?_, ?_⟩, ?_⟩
          (adjoin_adjoinSimple_gen_eq_top t₁)
        · intro hg
          exact halg (IntermediateField.isAlgebraic_iff.mp hg)
        · intro y _ hy
          have : ((y : F₁) : L)′ = 0 := by rw [← hderiv, hy]; rfl
          obtain ⟨f, hf⟩ := mem_range_of_deriv_eq_zero F this
          exact ⟨f, Subtype.ext hf⟩
        · rcases hlogexp with ⟨b, hb0, hb⟩ | ⟨ht0, b, hb⟩
          · exact Or.inl ⟨b, hb0, Subtype.ext (by rw [hderiv, hgL, hb]; rfl)⟩
          · refine Or.inr ⟨fun h => ht0 (by rw [← hgL, h]; rfl), b, Subtype.ext ?_⟩
            change ((g′ / g : F₁) : L) = _
            rw [IntermediateField.coe_div, hderiv, hgL, ← Differential.logDeriv, hb]
            rfl
      have : Differential.ContainConstants F F₁ := containConstants_of_le F₁
      exact IsLiouville.trans F F₁ h2 h1

/-- The empty tower: a derivative has an elementary integral (`L = F`). -/
theorem hasElementaryIntegral_of_eq_deriv {F : Type u} [Field F] [Differential F] {f v : F}
    (h : v′ = f) : HasElementaryIntegral F f := by
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun {x} _ => ⟨x, rfl⟩⟩, ⟨⟨0, Fin.elim0, fun i => i.elim0, ?_⟩⟩, v, by simpa using h⟩
  rw [Set.range_eq_empty, IntermediateField.adjoin_empty,
    IntermediateField.bot_eq_top_iff_finrank_eq_one, Module.finrank_self]

/-- **H4 Liouville** (Rosenlicht 1972 §5, p.968; Bronstein Thm 5.5.1, p.142). -/
theorem liouville {F : Type u} [Field F] [CharZero F] [Differential F] {f : F}
    (h : HasElementaryIntegral F f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′ := by
  obtain ⟨L, _, _, _, _, _, ⟨T⟩, g, hg⟩ := h
  have hL := isLiouville_of_elementaryTower T.n T rfl
  exact hL.isLiouville f Empty Empty.elim (fun e => e.elim) Empty.elim g (by simp [hg])

end Liouville

end Risch
