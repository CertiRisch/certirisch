import Risch.G5.RiemCore
import Risch.G5.RiemClass
import Risch.G5.RedDS2
import Risch.G5.RedOverPl
import Risch.G5.RedBridge
import Risch.G5.RedPrincipal
import Mathlib.RingTheory.Jacobson.Ring
import Risch.K0.G5Compat


/-!
# G5c milestone 3 (C1d, places): a point over every place, and the pullback of divisors

* `exists_overPl` (review L-5, "a point over every place"): the residue field `OC C / v` is a
  finitely generated `ℚ`-algebra and a field, so finite over `ℚ` (Zariski's lemma,
  `finite_of_finite_type_of_isJacobsonRing`); it embeds in `𝕂` (`IsAlgClosed.lift`), and the images
  of `x`, `y` are a point whose evaluation ideal is `v` (`overPl_of_eq`).

Debt 21 S5: the lemmas with a generic version (`Risch.G5.K`, through `σ = algebraMap ℚ 𝕂`) are
proved from it, through `ptsKσ_eq`, `liftDivK_eq`, `evKσ_eq` and `Risch.K0.G5C.overPlσ_iff`.
`overPl_conj_iff`, `liftDiv_ratK` and `liftDiv_alg` keep their ℚ proofs: their generic versions are
stated over `σp.fieldRange` (`adjoin σp.fieldRange`, `IsIntegral σp.fieldRange`), not `ℚ`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section PointOver

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

open Risch.K0.G5C in
include hf gw hgw in
/-- **A `𝕂`-point over every place.** -/
theorem exists_overPl (v : Place C) : ∃ P : PtK 𝕂, OverPl (p := p) C f v P := by
  obtain ⟨P, hP⟩ := Risch.G5.K.exists_overPlσ C hf ⟨gw.s, gw.t⟩ hgw (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) v
  exact ⟨P, (overPlσ_iff C f v P).1 hP⟩

end PointOver

section Lift

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)

open Classical in
/-- Proof-internal: the `𝕂`-points over a place, each once. -/
noncomputable def ptsK (v : Place C) : PtK 𝕂 →₀ ℤ :=
  if h : {P | OverPl (p := p) C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0

/-- Proof-internal: the pullback of a divisor of `C` to its `𝕂`-points. -/
noncomputable def liftDiv (D : Divisor C) : PtK 𝕂 →₀ ℤ := D.sum fun v m => m • ptsK (p := p) C f v

open Risch.K0.G5C Classical in
/-- `ptsK` is the generic `ptsKσ` at `σ = algebraMap ℚ 𝕂`. -/
theorem ptsKσ_eq (v : Place C) :
    Risch.G5.K.ptsKσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f v = ptsK (p := p) C f v := by
  have hs : {P | Risch.G5.K.OverPlσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f v P} =
      {P | OverPl (p := p) C f v P} := by
    ext P; exact overPlσ_iff C f v P
  unfold Risch.G5.K.ptsKσ ptsK
  exact congrArg (fun S : Set (PtK 𝕂) =>
    (if h : S.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0 : PtK 𝕂 →₀ ℤ)) hs

/-- `liftDiv` is the generic `liftDivK` at `σ = algebraMap ℚ 𝕂`. -/
theorem liftDivK_eq (D : Divisor C) :
    Risch.G5.K.liftDivK (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f D = liftDiv (p := p) C f D := by
  unfold Risch.G5.K.liftDivK liftDiv
  exact Finsupp.sum_congr fun v _ => congrArg (_ • ·) (ptsKσ_eq C f v)

open Risch.K0.G5C Classical in
lemma liftDiv_apply (hfin : ∀ v : Place C, {P : PtK 𝕂 | OverPl (p := p) C f v P}.Finite)
    (D : Divisor C) (P : PtK 𝕂) :
    liftDiv (p := p) C f D P = ∑ v ∈ D.support, D v * (if OverPl (p := p) C f v P then 1 else 0) := by
  have hfin' : ∀ v : Place C,
      {P : PtK 𝕂 | Risch.G5.K.OverPlσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f v P}.Finite :=
    fun v => (congrArg Set.Finite (Set.ext fun P => overPlσ_iff C f v P)).mpr (hfin v)
  rw [← liftDivK_eq, Risch.G5.K.liftDiv_applyσ _ C f hfin' D P]
  exact Finset.sum_congr rfl fun v _ => congrArg (D v * ·) (if_congr (overPlσ_iff C f v P) rfl rfl)

lemma liftDiv_add (D E : Divisor C) : liftDiv (p := p) C f (D + E) = liftDiv C f D + liftDiv C f E :=
  (liftDivK_eq C f (D + E)).symm.trans ((Risch.G5.K.liftDiv_addσ _ C f D E).trans
    (congrArg₂ (· + ·) (liftDivK_eq C f D) (liftDivK_eq C f E)))

lemma liftDiv_zsmul (r : ℤ) (D : Divisor C) : liftDiv (p := p) C f (r • D) = r • liftDiv C f D :=
  (liftDivK_eq C f (r • D)).symm.trans ((Risch.G5.K.liftDiv_zsmulσ _ C f r D).trans
    (congrArg (r • ·) (liftDivK_eq C f D)))

lemma liftDiv_single (v : Place C) : liftDiv (p := p) C f (Finsupp.single v 1) = ptsK C f v :=
  (liftDivK_eq C f _).symm.trans ((Risch.G5.K.liftDiv_singleσ _ C f v).trans (ptsKσ_eq C f v))

end Lift

section LiftProps

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

/-- `evK` is the generic `evKσ` at `σ = algebraMap ℚ 𝕂`. -/
theorem evKσ_eq {n : ℕ} (b : Fin n → ℚ[X]) (ξ η : 𝕂) :
    Risch.G5.K.evKσ (algebraMap ℚ 𝕂) b ξ η = evK (p := p) b ξ η := by
  simp only [Risch.G5.K.evKσ, evK, toKK, eval_map]

/-- The coordinates' expression commutes with `ℚ`-algebra maps. -/
lemma evK_algHom {A : Type*} [Field A] [Algebra ℚ A] (σ : A →ₐ[ℚ] 𝕂) {n : ℕ} (b : Fin n → ℚ[X])
    (x y : A) : evK (p := p) b (σ x) (σ y) =
      σ (∑ k : Fin n, ((b k).map (algebraMap ℚ A)).eval x * y ^ (k : ℕ)) := by
  rw [← evKσ_eq]
  exact Risch.G5.K.evK_algHomK (algebraMap ℚ 𝕂) (σ : A →+* 𝕂) σ.comp_algebraMap b x y

/-- **`OverPl` is invariant under `ℚ`-embeddings of `ℚ(ξ, η)`.** -/
lemma overPl_conj_iff (v : Place C) (ξ η : 𝕂)
    (σ : IntermediateField.adjoin ℚ ({ξ, η} : Set 𝕂) →ₐ[ℚ] 𝕂) :
    OverPl (p := p) C f v (some (σ ⟨ξ, mem_adj_left ℚ ξ η⟩, σ ⟨η, mem_adj_right ℚ ξ η⟩)) ↔
      OverPl (p := p) C f v (some (ξ, η)) := by
  let A := IntermediateField.adjoin ℚ ({ξ, η} : Set 𝕂)
  let ξ' : A := ⟨ξ, mem_adj_left ℚ ξ η⟩
  let η' : A := ⟨η, mem_adj_right ℚ ξ η⟩
  let ι : A →ₐ[ℚ] 𝕂 := IsScalarTower.toAlgHom ℚ A 𝕂
  rcases v with v | w
  · -- both conditions are `σ(e) = 0` resp. `ι(e) = 0` for the same `e ∈ A`
    have hz : ∀ b : Fin C.n → ℚ[X], evK (p := p) b (σ ξ') (σ η') = 0 ↔ evK (p := p) b ξ η = 0 := by
      intro b
      rw [evK_algHom σ b ξ' η', show evK (p := p) b ξ η = evK (p := p) b (ι ξ') (ι η') from rfl,
        evK_algHom ι b ξ' η', map_eq_zero_iff σ σ.injective, map_eq_zero_iff ι ι.injective]
    have hc : (σ η') ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval (σ ξ') ↔
        η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := by
      have e1 : (σ η') ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval (σ ξ') ↔
          η' ^ C.n = ((CPolynomial.toPoly f).map (algebraMap ℚ A)).eval ξ' := by
        rw [toKK, ← algHom_eval_map σ, ← map_pow]; exact σ.injective.eq_iff
      have e2 : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ ↔
          η' ^ C.n = ((CPolynomial.toPoly f).map (algebraMap ℚ A)).eval ξ' := by
        rw [show η = ι η' from rfl, show ξ = ι ξ' from rfl, toKK, ← algHom_eval_map ι, ← map_pow]
        exact ι.injective.eq_iff
      exact e1.trans e2.symm
    simp only [OverPl]
    exact and_congr hc (forall_congr' fun z => forall_congr' fun b => imp_congr_right fun _ =>
      imp_congr_right fun _ => hz b)
  · simp [OverPl]

open Risch.K0.G5C in
include hf gw hgw in
lemma liftDiv_over (hgcd : Nat.gcd C.n f.natDegree = 1) (D : Divisor C) (v : Place C) (P : PtK 𝕂)
    (hP : OverPl (p := p) C f v P) : liftDiv (p := p) C f D P = D v := by
  rw [← liftDivK_eq]
  exact Risch.G5.K.liftDiv_overσ C hf ⟨gw.s, gw.t⟩ hgw _ hgcd D v P ((overPlσ_iff C f v P).2 hP)

set_option linter.unusedSectionVars false in
open Risch.K0.G5C in
include hf gw hgw in
lemma exists_over_of_liftDiv (D : Divisor C) (P : PtK 𝕂) (h : liftDiv (p := p) C f D P ≠ 0) :
    ∃ v, OverPl (p := p) C f v P := by
  obtain ⟨v, hv⟩ := Risch.G5.K.exists_over_of_liftDivσ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f D P
    (by rwa [liftDivK_eq])
  exact ⟨v, (overPlσ_iff C f v P).1 hv⟩

include hf gw hgw in
/-- **The pullback is defined over `ℚ`.** -/
lemma liftDiv_ratK (D : Divisor C) : RatK ℚ (liftDiv (p := p) C f D) := by
  classical
  intro ξ η σ
  rw [liftDiv_apply C f (overPl_finite (p := p) C hf gw hgw) D,
    liftDiv_apply C f (overPl_finite (p := p) C hf gw hgw) D]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [if_congr (overPl_conj_iff C v ξ η σ) rfl rfl]

include hf gw hgw in
/-- **The pullback's affine support is algebraic over `ℚ`.** -/
lemma liftDiv_alg (D : Divisor C) (ξ η : 𝕂) (h : liftDiv (p := p) C f D (some (ξ, η)) ≠ 0) :
    IsIntegral ℚ ξ ∧ IsIntegral ℚ η := by
  obtain ⟨v, hv⟩ := exists_over_of_liftDiv C hf gw hgw D _ h
  rcases v with v | w
  · obtain ⟨hon, hvan⟩ := hv
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hint : IsIntegral ℚ[X] a := Algebra.IsIntegral.isIntegral a
    obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.under_ne_bot_of_integral_mem ha0 ha hint)
    have hπv : algebraMap ℚ[X] (OC C) π ∈ v.asIdeal := hπ
    have hval : Place.val C (.inl v) (algebraMap ℚ[X] (FF C) π) < 1 := by
      show v.valuation (FF C) (algebraMap ℚ[X] (FF C) π) < 1
      rw [IsScalarTower.algebraMap_apply ℚ[X] (OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hπv
    have h0 := hvan _ _ (inR_polyB C π) hval
    have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
    rw [show (∑ k : Fin C.n, (toKK (p := p) (polyB C.n π k)).eval ξ * η ^ (k : ℕ)) =
        evK (p := p) (polyB C.n π) ξ η from rfl, evK_polyB hn] at h0
    have hξ : IsIntegral ℚ ξ := IsAlgebraic.isIntegral ⟨π, hπ0, by rw [aeval_def, ← eval_map]; exact h0⟩
    refine ⟨hξ, IsIntegral.of_pow hn ?_⟩
    rw [hon, toKK, eval_map, ← aeval_def]
    have := (aeval (⟨ξ, hξ⟩ : integralClosure ℚ 𝕂) (CPolynomial.toPoly f)).2
    rw [Polynomial.aeval_subalgebra_coe] at this
    exact (mem_integralClosure_iff ℚ 𝕂).1 this
  · exact absurd hv (by simp [OverPl])

open Risch.K0.G5C in
include hf gw hgw in
/-- The pullback lies on the curve. -/
lemma liftDiv_onCurve (D : Divisor C) (P : PtK 𝕂) (h : liftDiv (p := p) C f D P ≠ 0) :
    onCurveK C.n (toKK (p := p) (CPolynomial.toPoly f)) P := by
  have := Risch.G5.K.liftDiv_onCurveσ C hf ⟨gw.s, gw.t⟩ hgw (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) D P
    (by rwa [liftDivK_eq])
  rwa [toKKσ_eq] at this

open Risch.K0.G5C in
include hf gw hgw in
/-- **A place pulls back to at least one point.** -/
lemma one_le_degK_ptsK (v : Place C) : 1 ≤ degK (ptsK (p := p) C f v) := by
  rw [← ptsKσ_eq]
  exact Risch.G5.K.one_le_degK_ptsKσ C hf ⟨gw.s, gw.t⟩ hgw (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) v

end LiftProps

end Risch.G5
