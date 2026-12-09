import Risch.TB.Interface

/-!
# Known debt 27 step 1: a lawful re-basing (`RebaseLawful`), proved for `FQ`

The in-pass re-basing (step 2) maps the builder's whole state through `cf.ops.rebase j d`. Its
proofs use only `RebaseLawful cf`. For `0 < d`, the map
- is a ring hom and injective;
- sends the `j`-th symbol to its `d`-th power;
- fixes the other symbols and the image of `ι`.

`rebaseLawful_cfFQ` proves it for the builder over `FQ k`.
-/

namespace Risch.TB

open Risch Risch.FF

/-- **(known debt 27 step 1) A lawful re-basing.** -/
structure RebaseLawful {K₀ K : Type} [Field K₀] [Field K] (cf : BCfg K₀ K) : Prop where
  /-- each `rebase j d` is a ring hom -/
  hom : ∀ j d, ∃ f : K →+* K, ⇑f = cf.ops.rebase j d
  /-- and injective -/
  inj : ∀ j d, Function.Injective (cf.ops.rebase j d)
  /-- `σⱼ ↦ σⱼᵈ` -/
  self : ∀ j d, j < cf.σ.length → 0 < d → cf.ops.rebase j d (cf.σ.getD j 0) = cf.σ.getD j 0 ^ d
  /-- the other symbols are fixed -/
  other : ∀ i j d, i < cf.σ.length → j < cf.σ.length → i ≠ j →
    cf.ops.rebase j d (cf.σ.getD i 0) = cf.σ.getD i 0
  /-- the image of `ι` is fixed -/
  fixι : ∀ j d (x : K₀), j < cf.σ.length → cf.ops.rebase j d (cf.ι x) = cf.ι x

theorem symsFQ_length (k J : ℕ) : (symsFQ k J).length = J := by simp [symsFQ]

theorem symsFQ_getD (k J i : ℕ) (hi : i < J) :
    (symsFQ k J).getD i 0 = FQ.fvar (k + J) ⟨k + 1 + i, by omega⟩ := by
  simp [symsFQ, List.getD_eq_getElem?_getD, hi, show k + 1 + i ≤ k + J by omega]

theorem cfFQ_rebase (rep : FQRep) (k J j d : ℕ) (x : FQ (k + J)) :
    (cfFQ rep k J).ops.rebase j d x =
      if h : k + 1 + j < k + J + 1 then FQ.rebase ⟨k + 1 + j, h⟩ d x else x := rfl

/-- **The builder's configuration over `FQ k` re-bases lawfully.** -/
theorem rebaseLawful_cfFQ (rep : FQRep) (k J : ℕ) : RebaseLawful (cfFQ rep k J) where
  hom j d := by
    by_cases h : k + 1 + j < k + J + 1
    · exact ⟨FQ.rebaseHom ⟨k + 1 + j, h⟩ d, by
        funext x; rw [cfFQ_rebase, dite_cond_eq_true (eq_true h)]; rfl⟩
    · exact ⟨RingHom.id _, by funext x; rw [cfFQ_rebase, dite_cond_eq_false (eq_false h)]; rfl⟩
  inj j d := by
    by_cases h : k + 1 + j < k + J + 1
    · have : (cfFQ rep k J).ops.rebase j d = FQ.rebase ⟨k + 1 + j, h⟩ d := by
        funext x; rw [cfFQ_rebase, dite_cond_eq_true (eq_true h)]
      rw [this]; exact FQ.rebase_injective _ _
    · have : (cfFQ rep k J).ops.rebase j d = id := by funext x; rw [cfFQ_rebase, dite_cond_eq_false (eq_false h)]; rfl
      rw [this]; exact Function.injective_id
  self j d hj hd := by
    simp only [cfFQ, symsFQ_length] at hj
    have h : k + 1 + j < k + J + 1 := by omega
    rw [cfFQ_rebase, dite_cond_eq_true (eq_true h)]
    show FQ.rebase _ d ((symsFQ k J).getD j 0) = (symsFQ k J).getD j 0 ^ d
    rw [symsFQ_getD k J j hj]
    exact FQ.rebase_fvar_self _ hd
  other i j d hi hj hij := by
    simp only [cfFQ, symsFQ_length] at hi hj
    have h : k + 1 + j < k + J + 1 := by omega
    rw [cfFQ_rebase, dite_cond_eq_true (eq_true h)]
    show FQ.rebase _ d ((symsFQ k J).getD i 0) = (symsFQ k J).getD i 0
    rw [symsFQ_getD k J i hi]
    exact FQ.rebase_fvar_ne _ _ (by intro he; apply hij; have := congrArg Fin.val he; simp at this; omega)
  fixι j d x hj := by
    simp only [cfFQ, symsFQ_length] at hj
    have h : k + 1 + j < k + J + 1 := by omega
    rw [cfFQ_rebase, dite_cond_eq_true (eq_true h)]
    induction x using Quotient.ind with
    | _ x =>
      show Quotient.mk _ (FQpair.rebase _ d (FQL.liftPair J x)) = Quotient.mk _ (FQL.liftPair J x)
      rw [FQpair.rebase_of_varsBelow]
      · exact SP.varsBelow_mono (by simp) x.n.bd
      · exact SP.varsBelow_mono (by simp) x.d.bd

end Risch.TB
