import Risch.AlgC.M3.InfWdeg3
import Risch.AlgC.M3.RedEqK3

/-!
# ADR 0060 stage S4: M3-S7b `inf_val_baseChange`, verbatim

Over `Ck = K̄′`, a point `.inr u` over `w` (`exists_over_inr`) carries the producer's branch, which is a branch
of both `C ⊗ K` (through `K → K′ → Ck`) and `C ⊗ K′`. On `C ⊗ K′` it gives a place `w′` (`branch_overPl_exists`);
the two branch embeddings agree through the base-change map `ιF` (`ffHom_extK`), and each reads its place's
valuation (`branch_overPl`). So `w′` extends `w` unramified (index 1). No `gcd` condition.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open scoped Differential

/-- **M3-S7b.** Every place at infinity of `C` over `K` extends, unramified, to the base change over
`K′ ⊇ K` (e.g. `K′ = K(ζₙ)`, where the places at infinity have degree 1): the valuation of `z ∈ FF C` at
`w` is that of its image at a place `w′` over `w`. So M3-S7's bound at every place over `K′` gives it
at every place over `K` (and conversely), and the `y ↦ ζy` argument runs over `K′`. `ιF` is the
base-change map: `x ↦ x`, `y ↦ y`, and `K → K′` on constants (v3, re-review L-2; v2 let it be any ring
hom). -/
theorem inf_val_baseChange {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] [Algebra K K'] (C₀ : Curve) (hk : kumSqf C₀ = true)
    [Fact (Irreducible (C₀.baseChange K).toPolyK)] [Fact (Irreducible (C₀.baseChange K').toPolyK)]
    (w : Risch.GC.K.InfPlace (C₀.baseChange K)) :
    ∃ (w' : Risch.GC.K.InfPlace (C₀.baseChange K')) (ιF : FF (C₀.baseChange K) →+* FF (C₀.baseChange K')),
      ιF (xF (C₀.baseChange K)) = xF (C₀.baseChange K') ∧ ιF (yF (C₀.baseChange K)) = yF (C₀.baseChange K') ∧
      (∀ c : K, ιF (algebraMap K (FF (C₀.baseChange K)) c) =
        algebraMap K' (FF (C₀.baseChange K')) (algebraMap K K' c)) ∧
      ∀ z, Risch.GC.K.Place.val (C₀.baseChange K') (.inr w') (ιF z) =
        Risch.GC.K.Place.val (C₀.baseChange K) (.inr w) z := by
  classical
  obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hk
  set ι : K →+* K' := algebraMap K K' with hι
  have hfK := Risch.AlgC.M2.cb_superF_bc (K := K) C₀ hf
  have hfK' := Risch.AlgC.M2.cb_superF_bc (K := K') C₀ hf
  have hf0K := superF_ne_zero3 hfK
  have hf0K' := superF_ne_zero3 hfK'
  let _ : CharZero (AlgebraicClosure K') :=
    charZero_of_injective_algebraMap (algebraMap K' (AlgebraicClosure K')).injective
  set τ' : K' →+* AlgebraicClosure K' := algebraMap K' (AlgebraicClosure K') with hτ'
  set τ : K →+* AlgebraicClosure K' := τ'.comp ι with hτ
  have : Fact (Irreducible C₀.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  obtain ⟨ιF, hx, hy, hc⟩ := Risch.AlgC.M2.exists_bcMapK ι (C₀.baseChange K) (C₀.baseChange K')
    (Risch.AlgC.M2.rk_hC ι C₀)
  obtain ⟨u, hu⟩ := exists_over_inr τ hfK w
  have hn : (C₀.baseChange K').n = (C₀.baseChange K).n := rfl
  have hmap : CompPoly.CPolynomial.toPoly (Risch.AlgC.M2.mapP (K := K') f) =
      (CompPoly.CPolynomial.toPoly (Risch.AlgC.M2.mapP (K := K) f)).map ι := by
    rw [← Risch.AlgC.M2.rk_mapP ι f, CompPoly.CPolynomial.toPoly_mapRingHom]
  have hd : (Risch.AlgC.M2.mapP (K := K') f).natDegree = (Risch.AlgC.M2.mapP (K := K) f).natDegree := by
    rw [Risch.AlgC.M2.natDegree_mapRingHom, Risch.AlgC.M2.natDegree_mapRingHom]
  have hRK : (infDatumK1 (C₀.baseChange K').n (CompPoly.CPolynomial.toPoly (Risch.AlgC.M2.mapP (K := K') f))).R.map τ' =
      (infDatumK1 (C₀.baseChange K).n (CompPoly.CPolynomial.toPoly (Risch.AlgC.M2.mapP (K := K) f))).R.map τ := by
    rw [hn, hmap, infDatumK1_R_map, Polynomial.map_map]
  obtain ⟨X, Y, hX, hY', hXo, hzo, hzv, hunif⟩ := branch_at_root hfK' hf0K' τ' u (by rw [hRK]; exact hu.1)
  have hY : Y ^ (C₀.baseChange K).n = (CompPoly.CPolynomial.toPoly (Risch.AlgC.M2.mapP (K := K) f)).eval₂
      ((HahnSeries.C : AlgebraicClosure K' →+* LaurentSeries (AlgebraicClosure K')).comp τ) X := by
    rw [← hn, hY', hmap, Polynomial.eval₂_map, hτ, RingHom.comp_assoc]
  rw [hd] at hXo hzo hzv
  obtain ⟨w', hw'⟩ := branch_overPl_exists hfK' τ' X Y hX hY' u (by rw [hd]; exact hXo) (by rw [hd]; exact hzo)
    (by rw [hd]; exact hzv) hunif
  have e' := branch_overPl hfK' hf0K' τ' X Y hX hY' u (by rw [hd]; exact hXo) (by rw [hd]; exact hzo)
    (by rw [hd]; exact hzv) hunif w' hw'
  have e := branch_overPl hfK hf0K τ X Y hX hY u hXo hzo hzv hunif w hu.2
  have hcomp : (branchEmb hfK' τ' X Y hX hY').comp ιF = branchEmb hfK τ X Y hX hY := by
    refine Risch.AlgC.M2.ffHom_extK (C₀.baseChange K) _ _ ?_ ?_ fun c => ?_
    · rw [RingHom.comp_apply, hx, branchEmb_x, branchEmb_x]
    · rw [RingHom.comp_apply, hy, branchEmb_y, branchEmb_y]
    · have hK1 : ∀ (L : Type) [Field L] [DecidableEq L] [CharZero L] (E : Curve L) [Fact (Irreducible E.toPolyK)]
          (a : L), algebraMap L (FF E) a = algebraMap (Polynomial L) (FF E) (Polynomial.C a) := fun L _ _ _ E _ a => by
        rw [IsScalarTower.algebraMap_apply L (Polynomial L) (FF E), Polynomial.algebraMap_eq]
      rw [RingHom.comp_apply, hc, hK1, hK1, branchEmb_poly, branchEmb_poly, Polynomial.eval₂_C,
        Polynomial.eval₂_C]
      rfl
  refine ⟨w', ιF, hx, hy, hc, fun z => ?_⟩
  by_cases hz : z = 0
  · subst hz; simp [Risch.GC.K.Place.val]
  have hz' : ιF z ≠ 0 := (_root_.map_ne_zero ιF).2 hz
  have h1 := e' (ιF z) hz'
  have h2 := e z hz
  rw [← RingHom.comp_apply, hcomp, h2] at h1
  have hv1 : Risch.GC.K.Place.val (C₀.baseChange K') (.inr w') (ιF z) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 hz')
  have hv2 : Risch.GC.K.Place.val (C₀.baseChange K) (.inr w) z ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 hz)
  rw [← WithZero.exp_log hv1, ← WithZero.exp_log hv2]
  congr 1
  omega

end Risch.AlgC.M3
