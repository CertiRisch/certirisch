import Risch.G0K.Defs
import Risch.G0.Param
import Risch.Const.Quadratic
import Risch.Tower.Uniqueness
import Risch.Tower.Model
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# ADR 0012, stage S3: the parametrization over `K` (ADR 0009's G1, transported)

* `toRK : K(t) → RatFunc K` (`Frac.toRFHom`) and its transfer lemmas: `degXK` is Mathlib's
  degree, `substK` at a non-constant `X` is Mathlib's substitution (`toRK_subst`), and `ofQ` is
  `ratFuncMap (algebraMap ℚ K)` (`toRK_ofQ`).
* `checkParamK_isParam`: a checked witness is an `IsParam` (ADR 0009's, generic in the field).
* `chain_ruleK`: `(ρ g)′ = ρ(g′)·(ρ t)′` for a ring hom `ρ : K(t) → M` that sends `K` to
  constants.
* `checkParamK_sound`: in every realization, `ρ(X) = ev(x)`, `ρ(Y) = y`, and `ρ(X′)·ρ(t)′ = 1`
  (review answer 2's transport `ψ`: `IsParam.realize` with `agree`; K0 for the constants).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.G0K

open Risch Risch.G0 Polynomial
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- Level 0 over `K` as Mathlib's `K(t)`. -/
noncomputable def toRK : LvlK K 0 →+* RatFunc K := Frac.toRFHom

lemma toRK_injective : Function.Injective (toRK (K := K)) := Frac.toRFHom_injective

lemma toRK_apply (g : LvlK K 0) : toRK g = Frac.toRF (show Frac K from g) := rfl

lemma toRK_eq (g : LvlK K 0) :
    toRK g = ι ((show Frac K from g).1.num : K[X]) / ι ((show Frac K from g).1.den : K[X]) := rfl

lemma toRK_num_denom (g : LvlK K 0) :
    (toRK g).num = ((show Frac K from g).1.num : K[X]) ∧
    (toRK g).denom = ((show Frac K from g).1.den : K[X]) := by
  rw [toRK_eq]
  obtain ⟨⟨n, d, hd⟩, hm, hgc⟩ := (show Frac K from g)
  exact num_denom_of_coprime ((CompPoly.CPolynomial.monic_toPoly_iff d).mp hm)
    (Risch.Poly.isCoprime_of_gcdMonic_eq_one hgc)

/-- `degXK` is Mathlib's degree of the rational function. -/
lemma degXK_eq (X : LvlK K 0) :
    degXK X = max (toRK X).num.natDegree (toRK X).denom.natDegree := by
  obtain ⟨h1, h2⟩ := toRK_num_denom X
  rw [h1, h2, degXK, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly]

/-- Positive degree: not a constant. -/
lemma not_const_of_degXK (X : LvlK K 0) (h : 1 ≤ degXK X) : ¬∃ c, toRK X = RatFunc.C c := by
  rintro ⟨c, hc⟩
  rw [degXK_eq, hc, RatFunc.num_C, RatFunc.denom_C, Polynomial.natDegree_C,
    Polynomial.natDegree_one] at h
  simp at h

lemma toRK_const (c : K) : toRK (LvlK.const c : LvlK K 0) = RatFunc.C c := Frac.toRF_C c

lemma toRK_x : toRK (LvlK.x 0 : LvlK K 0) = RatFunc.X := Frac.toRF_X

lemma toRFHom_comp_C : (Frac.toRFHom (K := K)).comp (Frac.C : K →+* Frac K) =
    algebraMap K (RatFunc K) := by
  ext c
  rw [RingHom.comp_apply, RatFunc.algebraMap_eq_C]
  exact Frac.toRF_C c

lemma toRK_eval₂ (p : Poly K) (z : LvlK K 0) :
    toRK (p.eval₂ (Frac.C : K →+* Frac K) z) = aeval (toRK z) (p : K[X]) := by
  change Frac.toRFHom (p.eval₂ (Frac.C : K →+* Frac K) (show Frac K from z)) =
    aeval (Frac.toRFHom (show Frac K from z)) (p : K[X])
  rw [CompPoly.CPolynomial.eval₂_toPoly, aeval_def, Polynomial.hom_eval₂, toRFHom_comp_C]

/-- **The transfer:** `substK` at a non-constant `X` is Mathlib's substitution `x ↦ X`. -/
theorem toRK_subst (X g : LvlK K 0) (hX : 1 ≤ degXK X) :
    toRK (substK X g) = substRF _ (not_const_of_degXK X hX) (toRK g) := by
  rw [toRK_eq g, substRF_div]
  unfold substK
  change Frac.toRFHom (_ / _ : Frac K) = _
  rw [map_div₀]
  exact congrArg₂ (· / ·) (toRK_eval₂ _ X) (toRK_eval₂ _ X)

lemma toRK_eval₂_rat (p : Poly ℚ) :
    toRK (p.eval₂ ((Frac.C : K →+* Frac K).comp (algebraMap ℚ K)) (LvlK.x 0)) =
      ι ((p : ℚ[X]).map (algebraMap ℚ K)) := by
  change Frac.toRFHom (p.eval₂ ((Frac.C : K →+* Frac K).comp (algebraMap ℚ K))
    (Frac.X : Frac K)) = _
  rw [CompPoly.CPolynomial.eval₂_toPoly, Polynomial.hom_eval₂, ← RingHom.comp_assoc,
    toRFHom_comp_C]
  rw [show Frac.toRFHom (Frac.X : Frac K) = RatFunc.X from Frac.toRF_X]
  conv_rhs => rw [← Polynomial.eval₂_C_X (p := (p : ℚ[X]).map (algebraMap ℚ K))]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, RatFunc.algebraMap_X]
  congr 2

/-- `ofQ` is extending the constants `ℚ → K`. -/
theorem toRK_ofQ (a : Lvl 0) :
    toRK (ofQ a : LvlK K 0) = ratFuncMap (algebraMap ℚ K) (toR0 a) := by
  unfold ofQ
  change Frac.toRFHom (_ / _ : Frac K) = _
  rw [map_div₀]
  erw [toRK_eval₂_rat, toRK_eval₂_rat]
  rw [toR0_eq, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]

/-- `checkParamK`'s four clauses. -/
lemma checkParamK_iff {inp : G0KInput K} {w : G0KWitness K} :
    checkParamK inp w = true ↔ 1 ≤ inp.n ∧ w.Y ^ inp.n = substK w.X (ofQ inp.a) ∧
      evalCoordK inp.coord w.X w.Y = LvlK.x 0 ∧ degXK w.X = inp.n := by
  simp [checkParamK, and_assoc]

lemma coordVal_toRK {L : Type*} [CommRing L] (f : RatFunc K →+* L) (cs : List (LvlK K 0))
    (y : L) : coordVal f (cs.map toRK) y = (cs.zipIdx.map fun p => f (toRK p.1) * y ^ p.2).sum := by
  unfold coordVal
  rw [List.zipIdx_map, List.map_map]
  rfl

/-- A checked witness is a parametrization in Mathlib's terms (over `K`). -/
theorem checkParamK_isParam {inp : G0KInput K} {w : G0KWitness K}
    (hc : checkParamK inp w = true) :
    ∃ hu : ¬∃ c, toRK w.X = RatFunc.C c,
      IsParam inp.n (toRK (ofQ inp.a)) (inp.coord.map toRK) (toRK w.X) (toRK w.Y) hu := by
  obtain ⟨hn, hrad, hcoord, hdeg⟩ := checkParamK_iff.mp hc
  have hX : 1 ≤ degXK w.X := hdeg ▸ hn
  refine ⟨not_const_of_degXK w.X hX, hn, ?_, ?_, ?_⟩
  · rw [← map_pow, hrad, toRK_subst _ _ hX]
  · rw [coordVal_toRK, ← toRK_x, ← hcoord, evalCoordK, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [toRK_subst _ _ hX]
  · rw [← degXK_eq, hdeg]

/-- `x′ = 1` and `c′ = 0` on level 0 over `K`. -/
lemma D_x : (TowerK.base : TowerK K 0).D (LvlK.x 0) = 1 := by
  let _ : Differential K := ⟨0⟩
  exact (Frac.derivation_X_of_C (1 : K)).trans (map_one Frac.C)

lemma D_const (c : K) : (TowerK.base : TowerK K 0).D (LvlK.const c) = 0 := by
  let _ : Differential K := ⟨0⟩
  exact (Frac.derivation_C _ c).trans (map_zero Frac.C)

/-- `K(x)` is generated over `K` by `x`. -/
lemma adjoin_x :
    letI : Algebra K (LvlK K 0) := (LvlK.const (K := K)).toAlgebra
    IntermediateField.adjoin K {(LvlK.x 0 : LvlK K 0)} = ⊤ := by
  let _ : Algebra K (LvlK K 0) := (LvlK.const (K := K)).toAlgebra
  let A := IntermediateField.adjoin K {(LvlK.x 0 : LvlK K 0)}
  have h : A.toSubfield = ⊤ := Frac.subfield_eq_top (K := K) A.toSubfield
    (fun k => by
      have : (LvlK.const k : LvlK K 0) ∈ A := A.algebraMap_mem k
      exact this)
    (by
      have : (LvlK.x 0 : LvlK K 0) ∈ A :=
        IntermediateField.subset_adjoin K {(LvlK.x 0 : LvlK K 0)} (Set.mem_singleton _)
      exact this)
  refine eq_top_iff.2 fun a _ => ?_
  have : a ∈ A.toSubfield := h ▸ Subfield.mem_top a
  exact this

/-- **The chain rule on level 0 over `K`**: `(ρ g)′ = ρ(g′)·(ρ t)′` for any ring hom `ρ` that
sends `K` to constants. -/
lemma chain_ruleK {M : Type*} [Field M] [Differential M] (ρ : LvlK K 0 →+* M)
    (hK : ∀ c : K, (ρ (LvlK.const c))′ = 0) (g : LvlK K 0) :
    (ρ g)′ = ρ ((TowerK.base : TowerK K 0).D g) * (ρ (LvlK.x 0))′ := by
  let _ : Algebra K (LvlK K 0) := (LvlK.const (K := K)).toAlgebra
  have h := deriv_eq_of_adjoin (F := K) (S := {(LvlK.x 0 : LvlK K 0)}) adjoin_x ρ
    (fun g => (ρ g)′) (fun g => ρ ((TowerK.base : TowerK K 0).D g) * (ρ (LvlK.x 0))′)
    (fun a b => by simp) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
    (fun a b => by simp [add_mul]) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring)
    (fun c => hK c)
    (fun c => by
      change ρ ((TowerK.base : TowerK K 0).D (LvlK.const c)) * _ = 0
      rw [D_const, map_zero, zero_mul])
    (by
      rintro s rfl
      simp [D_x])
  exact congrFun h g

/-- In characteristic 0, a ring hom from an algebraic `K` lands in the constants (K0). -/
lemma deriv_const_eq_zero [Algebra.IsAlgebraic ℚ K] {M : Type u} [Field M] [CharZero M]
    [Differential M] (ρ : LvlK K 0 →+* M) (c : K) : (ρ (LvlK.const c))′ = 0 :=
  deriv_eq_zero_of_isAlgebraic
    ((Algebra.IsAlgebraic.isAlgebraic c).algHom (ρ.comp LvlK.const).toRatAlgHom)

variable {C L : Type u} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]

/-- **G1 over `K`**: a checked parametrization gives, in every realization, `ρ(X) = ev(x)`,
`ρ(Y) = y`, and `ρ(X′)·ρ(t)′ = 1`. -/
theorem checkParamK_sound [Algebra.IsAlgebraic ℚ K] {inp : G0KInput K} {w : G0KWitness K}
    (hc : checkParamK inp w = true) (R : OrigRealizationK inp C L) :
    R.ρ w.X = R.ev (LvlK.x 0) ∧ R.ρ w.Y = R.y ∧
      R.ρ ((TowerK.base : TowerK K 0).D w.X) * (R.ρ (LvlK.x 0))′ = 1 := by
  obtain ⟨_, h⟩ := checkParamK_isParam hc
  let e : LvlK K 0 ≃+* RatFunc K := Frac.toRFEquiv
  have he : ∀ g, e g = toRK g := fun _ => rfl
  let ev' : RatFunc K →+* L := R.ev.comp e.symm.toRingHom
  let ρ' : RatFunc K →+* L := R.ρ.comp e.symm.toRingHom
  have hev' : ∀ g, ev' (toRK g) = R.ev g := fun g => by simp [ev', ← he]
  have hρ' : ∀ g, ρ' (toRK g) = R.ρ g := fun g => by simp [ρ', ← he]
  have hC : ∀ c, ev' (RatFunc.C c) = ρ' (RatFunc.C c) := fun c => by
    rw [← toRK_const, hev', hρ', R.agree]
  have hy : R.y ^ inp.n = ev' (toRK (ofQ inp.a)) := by rw [hev']; exact R.rad
  have hρX : ρ' RatFunc.X = coordVal ev' (inp.coord.map toRK) R.y := by
    rw [← toRK_x, hρ', R.coord, coordVal_toRK]
    simp only [hev']
  obtain ⟨h1, h2⟩ := h.realize ev' ρ' R.y hC hy hρX
  rw [hρ', ← toRK_x, hev'] at h1
  rw [hρ'] at h2
  refine ⟨h1, h2, ?_⟩
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hx := R.x_deriv
  rw [← h1, chain_ruleK R.ρ (deriv_const_eq_zero R.ρ)] at hx
  exact hx

end Risch.G0K
