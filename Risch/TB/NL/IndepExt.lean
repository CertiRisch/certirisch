import Risch.TB.Absorbed
import Risch.TB.RebaseLawful
import Risch.TB.NL.Idx

/-!
# ADR 0063 S4-S0, the direction the headlines use: `LedgerIndep → IndepRun`

The headline hypothesis `LedgerIndep` gives values `s` of the used symbols, algebraically independent
over `κ(FQ k)`, under which every extension `κ'` of `κ` reads pass 1's ledgers consistently. It
remains to show that such a `κ'` exists on all of `FQ (k + J)`:

* the parameters' values `κ cᵢ` are algebraically independent over `ℚ` (`fvar_algIndep`, `κ`
  injective), and with them the used symbols' values (`sumElim_of_tower`);
* that family extends to a transcendence basis `B` of `ℂ` over `ℚ`, and `B` minus the family is
  infinite (were it finite, `ℂ` would be algebraic over a countable ring, hence countable); the
  unused symbols take distinct values there;
* `Risch.FF.evalFQ_exists` gives `κ'`, and it extends `κ` because ring homs out of `FQ k` agree once they
  agree on the parameters (`FQ.ringHom_ext`).

The converse (`IndepRun → LedgerIndep`) needs pass 1's ledgers to involve only used symbols, a walk
invariant (stage 4.3).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I MvPolynomial

set_option linter.unusedSectionVars false

/-- The parameters of `FQ n` are algebraically independent over `ℚ`. -/
theorem fvar_algIndep (n : ℕ) : AlgebraicIndependent ℚ (FQ.fvar n) := by
  have hZ : AlgebraicIndependent ℤ
      (fun i : Fin (n + 1) => algebraMap (MvPolynomial (Fin (n + 1)) ℤ) (FQpair.Fk n) (X i)) :=
    (MvPolynomial.algebraicIndependent_X (Fin (n + 1)) ℤ).map'
      (f := IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin (n + 1)) ℤ) (FQpair.Fk n))
      (IsFractionRing.injective _ _)
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ) (A := FQpair.Fk n) fun z =>
      (eq_intCast _ z).trans ((map_intCast (algebraMap ℚ (FQpair.Fk n)) z).symm.trans
        (congrArg _ (eq_intCast _ z).symm))
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hQ : AlgebraicIndependent ℚ
      (fun i : Fin (n + 1) => algebraMap (MvPolynomial (Fin (n + 1)) ℤ) (FQpair.Fk n) (X i)) :=
    hZ.extendScalars ℚ
  refine AlgebraicIndependent.of_comp (FQ.toFracHom (k := n)).toRatAlgHom ?_
  convert hQ using 1
  funext i
  exact toFrac_fvar n i

/-- **Ring homs out of `FQ n` into a field agree once they agree on the parameters.** -/
theorem FQ_ringHom_ext {n : ℕ} {C : Type*} [Field C] (f g : FQ n →+* C)
    (h : ∀ i, f (FQ.fvar n i) = g (FQ.fvar n i)) : f = g := by
  set P := MvPolynomial (Fin (n + 1)) ℤ
  let e : P →+* FQ n := eval₂Hom (Int.castRingHom (FQ n)) (FQ.fvar n)
  have hfe : f.comp e = g.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro i; simpa [e] using h i
  have hte : (FQ.toFracHom (k := n)).comp e = algebraMap P (FQpair.Fk n) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, e, coe_eval₂Hom, eval₂_X]
      exact toFrac_fvar n i
  ext x
  obtain ⟨p, q, hq, hx⟩ := IsFractionRing.div_surjective (A := P) (FQ.toFrac x)
  have hq0 : algebraMap P (FQpair.Fk n) q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hteq : ∀ y, FQ.toFrac (e y) = algebraMap P (FQpair.Fk n) y := fun y =>
    congrArg (fun φ : P →+* FQpair.Fk n => φ y) hte
  have heq0 : e q ≠ 0 := by
    intro h0; apply hq0; rw [← hteq, h0]; exact FQ.toFrac_zero
  have hxe : x = e p / e q := by
    apply FQ.toFrac_injective
    rw [← hx, ← hteq, ← hteq]
    exact (map_div₀ (FQ.toFracHom (k := n)) (e p) (e q)).symm
  have h1 : f (e p) = g (e p) := congrArg (fun φ : P →+* C => φ p) hfe
  have h2 : f (e q) = g (e q) := congrArg (fun φ : P →+* C => φ q) hfe
  rw [hxe, map_div₀, map_div₀, h1, h2]

theorem liftFn_fvar' (k J : ℕ) (i : Fin (k + 1)) :
    FQL.liftFn J (FQ.fvar k i) = FQ.fvar (k + J) ⟨i, by omega⟩ := by
  apply FQ.toFrac_injective
  rw [FQL.toFrac_liftFn, Risch.TB.toFrac_fvar, Risch.TB.toFrac_fvar, FQL.liftFrac,
    IsFractionRing.lift_algebraMap]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_X]
  rfl

/-- A transcendence basis of `ℂ` over `ℚ` minus a finite set is infinite. -/
theorem tb_diff_infinite {B : Set ℂ} (hB : IsTranscendenceBasis ℚ ((↑) : B → ℂ)) {F : Set ℂ}
    (hF : F.Finite) : (B \ F).Infinite := by
  intro hfin
  have hBf : B.Finite := (hfin.union hF).subset (fun y hy => by
    by_cases hyF : y ∈ F
    · exact Or.inr hyF
    · exact Or.inl ⟨hy, hyF⟩)
  have := hB.isAlgebraic
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range ((↑) : B → ℂ))) ℂ
  have h2 := Algebra.cardinalMk_adjoin_le ℚ (Set.range ((↑) : B → ℂ))
  have hs' : Cardinal.mk (Set.range ((↑) : B → ℂ)) ≤ Cardinal.aleph0 :=
    (Set.Finite.subset hBf (by rintro _ ⟨y, rfl⟩; exact y.2)).countable.le_aleph0
  have hq : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0 (α := ℚ)
  have h3 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : B → ℂ))) ≤ Cardinal.aleph0 :=
    h2.trans (max_le (max_le hq hs') le_rfl)
  have h4 : Cardinal.mk ℂ ≤ Cardinal.aleph0 := h1.trans (max_le h3 le_rfl)
  rw [Cardinal.mk_complex] at h4
  exact absurd h4 (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- **The extension.** `κ` and independent values `s` of the symbols in `U` (all below `J`) extend
to a ring hom on `FQ (k + J)`. -/
theorem exists_ext (k J : ℕ) (κ : FQ k →+* ℂ) (U : Set ℕ) (hU : ∀ i ∈ U, i < J) (s : ℕ → ℂ)
    (hs : AlgebraicIndependent κ.fieldRange (fun i : U => s i)) :
    ∃ κ' : FQ (k + J) →+* ℂ, (∀ c, κ' (FQL.liftFn J c) = κ c) ∧
      ∀ i ∈ U, κ' ((symsFQ k J).getD i 0) = s i := by
  classical
  set x : Fin (k + 1) → ℂ := κ ∘ FQ.fvar k with hxdef
  have hx : AlgebraicIndependent ℚ x := (fvar_algIndep k).map' (f := κ.toRatAlgHom) κ.injective
  have hxS : Set.range x ⊆ Set.range (algebraMap κ.fieldRange ℂ) := by
    rintro _ ⟨i, rfl⟩; exact ⟨⟨κ (FQ.fvar k i), ⟨_, rfl⟩⟩, rfl⟩
  have hA : AlgebraicIndependent ℚ (Sum.elim (fun i : U => s i) x) := hx.sumElim_of_tower hxS hs
  set A := Sum.elim (fun i : U => s i) x with hAdef
  have hAinj := hA.injective
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (A := ℂ) hA.to_subtype_range
  have hUfin : U.Finite := (Set.finite_lt_nat J).subset fun i hi => hU i hi
  have hAfin : (Set.range A).Finite := by
    have : Finite U := hUfin.to_subtype
    exact Set.finite_range A
  have hinf := tb_diff_infinite hB hAfin
  let g : ℕ ↪ (B \ Set.range A : Set ℂ) := hinf.natEmbedding
  let t : Fin J → ℂ := fun j => if hj : (j : ℕ) ∈ U then s j else (g j : ℂ)
  have hmemA : ∀ y ∈ Set.range A, y ∈ B := fun y hy => hAB hy
  have hsA : ∀ j (hj : (j : ℕ) ∈ U), s j ∈ Set.range A := fun j hj => ⟨Sum.inl ⟨j, hj⟩, rfl⟩
  have hxA : ∀ i, x i ∈ Set.range A := fun i => ⟨Sum.inr i, rfl⟩
  -- the full family, indexed by `Fin J ⊕ Fin (k + 1)`, lies in `B` injectively
  let F : Fin J ⊕ Fin (k + 1) → ℂ := Sum.elim t x
  have hFB : ∀ z, F z ∈ B := by
    rintro (j | i)
    · show t j ∈ B
      by_cases hj : (j : ℕ) ∈ U
      · simp only [t, hj, ↓reduceDIte]; exact hmemA _ (hsA j hj)
      · simp only [t, hj, ↓reduceDIte]; exact (g j).2.1
    · exact hmemA _ (hxA i)
  have hgA : ∀ m, (g m : ℂ) ∉ Set.range A := fun m => (g m).2.2
  have hFinj : Function.Injective F := by
    rintro (j | i) (j' | i') h
    · simp only [F, Sum.elim_inl] at h
      by_cases hj : (j : ℕ) ∈ U <;> by_cases hj' : (j' : ℕ) ∈ U
      · have h' : s j = s j' := by simpa only [t, hj, hj', ↓reduceDIte] using h
        have := hAinj (a₁ := Sum.inl ⟨j, hj⟩) (a₂ := Sum.inl ⟨j', hj'⟩) h'
        simp only [Sum.inl.injEq, Subtype.mk.injEq] at this
        exact congrArg Sum.inl (Fin.ext this)
      · have h' : s j = (g j' : ℂ) := by simpa only [t, hj, hj', ↓reduceDIte] using h
        exact absurd (h' ▸ hsA j hj) (hgA _)
      · have h' : (g j : ℂ) = s j' := by simpa only [t, hj, hj', ↓reduceDIte] using h
        exact absurd (h'.symm ▸ hsA j' hj') (hgA _)
      · have h' : (g j : ℂ) = (g j' : ℂ) := by simpa only [t, hj, hj', ↓reduceDIte] using h
        have := g.injective (Subtype.ext h')
        exact congrArg Sum.inl (Fin.ext this)
    · simp only [F, Sum.elim_inl, Sum.elim_inr] at h
      by_cases hj : (j : ℕ) ∈ U
      · have h' : s j = x i' := by simpa only [t, hj, ↓reduceDIte] using h
        have := hAinj (a₁ := Sum.inl ⟨j, hj⟩) (a₂ := Sum.inr i') h'
        cases this
      · have h' : (g j : ℂ) = x i' := by simpa only [t, hj, ↓reduceDIte] using h
        exact absurd (h'.symm ▸ hxA i') (hgA _)
    · simp only [F, Sum.elim_inl, Sum.elim_inr] at h
      by_cases hj : (j' : ℕ) ∈ U
      · have h' : x i = s j' := by simpa only [t, hj, ↓reduceDIte] using h
        have := hAinj (a₁ := Sum.inr i) (a₂ := Sum.inl ⟨j', hj⟩) h'
        cases this
      · have h' : x i = (g j' : ℂ) := by simpa only [t, hj, ↓reduceDIte] using h
        exact absurd (h' ▸ hxA i) (hgA _)
    · simp only [F, Sum.elim_inr] at h
      have := hAinj (a₁ := Sum.inr i) (a₂ := Sum.inr i') h
      exact congrArg Sum.inr (Sum.inr.inj this)
  let F' : Fin J ⊕ Fin (k + 1) → B := fun z => ⟨F z, hFB z⟩
  have hF'inj : Function.Injective F' := fun a b h => hFinj (congrArg Subtype.val h)
  have hFind : AlgebraicIndependent ℚ F := hB.1.comp F' hF'inj
  let γ : Fin (k + J + 1) → ℂ := F ∘ (symEquiv k J).symm
  have hγ : AlgebraicIndependent ℚ γ := hFind.comp _ (symEquiv k J).symm.injective
  obtain ⟨κ', hκ'⟩ := Risch.FF.evalFQ_exists (k + J) γ hγ
  have hsymm_inr : ∀ i : Fin (k + 1), (symEquiv k J).symm ⟨i, by omega⟩ = Sum.inr i := by
    intro i
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (symEquiv_inr k J i).symm
  have hsymm_inl : ∀ j : Fin J, (symEquiv k J).symm ⟨k + 1 + j, by omega⟩ = Sum.inl j := by
    intro j
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (symEquiv_inl k J j).symm
  refine ⟨κ', fun c => ?_, fun i hi => ?_⟩
  · have hext : κ'.comp (liftHom k J) = κ := by
      apply FQ_ringHom_ext
      intro i
      show κ' (FQL.liftFn J (FQ.fvar k i)) = κ (FQ.fvar k i)
      rw [liftFn_fvar', hκ']
      show F ((symEquiv k J).symm ⟨i, _⟩) = κ (FQ.fvar k i)
      rw [hsymm_inr]
      rfl
    exact congrArg (fun φ : FQ k →+* ℂ => φ c) hext
  · have hiJ := hU i hi
    rw [symsFQ_getD k J i hiJ, hκ']
    show F ((symEquiv k J).symm ⟨k + 1 + i, _⟩) = s i
    rw [hsymm_inl ⟨i, hiJ⟩]
    show t ⟨i, hiJ⟩ = s i
    simp only [t, show ((⟨i, hiJ⟩ : Fin J) : ℕ) ∈ U from hi, ↓reduceDIte]

/-- **S4-S0, the direction the headlines use: `LedgerIndep → IndepRun`** (over `FQ`, for every
representative). -/
theorem _root_.Risch.TB.indepRun_of_ledgerIndep (rep : FQRep) {k : ℕ} (e₀ : ExprK (FQ k))
    (κ : FQ k →+* ℂ) (r : ℝ) (h : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r) :
    IndepRun (cfFQ rep k (nEL e₀)) e₀ κ r := by
  obtain ⟨s, hs, hcons⟩ := h
  obtain ⟨κ', h1, h2⟩ := exists_ext k (nEL e₀) κ (usedSyms (cfFQ rep k (nEL e₀)) e₀)
    (fun i hi => usedSyms_lt hi) s hs
  exact ⟨κ', h1, hcons κ' h1 h2⟩

end Risch.TB.NL
