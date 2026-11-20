import Risch.Hyp.Split
import Risch.Hyp.Field
import Risch.Tower.Uniqueness

/-!
# `psiX`, and v1 on the base tower always answers `integral`

Moved here verbatim from `Risch/NLM/Sound.lean` (ADR 0028 stage X4b, part 2: the `PsiX` section)
and `Risch/G0F/Total.lean` (ADR 0031 F4: `risch_base_integral`), by ADR 0011 amendment A's stage
A-b2, so that the Hyp family's soundness (`Risch/Hyp/Sound.lean` and above) can use
`risch_base_integral` (the even part's certificate `baseInt` always passes v1's check, S-E1).
Full names are kept (`Risch.NLM.Core.*`, `Risch.G0F.risch_base_integral`; lemma-map RISCH-180).

`C(X) → L`, `X ↦ X` (`psiX`; `X` is transcendental over the algebraically closed constants `C`),
with `(ψ g)′ = ψ(dg/dX)`; every `ψ(r)` has a Liouville form in `L` (`hasLF_psiX`: Hermite reduction
and the Rothstein–Trager identity over `C`, as Hyp's `hasLF_psi`); any embedding of `ℚ(x)` with
`x ↦ X` factors through it (`eq_psiX_iota`).
-/

namespace Risch.NLM.Core

open Risch Risch.Hyp Risch.RT Polynomial
open scoped Differential

universe u

section PsiX

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {X : L} (hX : X′ = 1)
include hconst hX

/-- `X` with `X′ = 1` is transcendental over the constants `C` (algebraically closed). -/
lemma X_transcendental : Transcendental C X := by
  intro halg
  have hint : IsIntegral C X := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C X hdeg
  have h := hX
  rw [← hc, hconst] at h
  exact zero_ne_one h

/-- The embedding `C(X) → L`, `X ↦ X`. -/
noncomputable def psiX : RatFunc C →+* L :=
  RatFunc.liftRingHom (Polynomial.aeval X).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact fun h => X_transcendental hconst hX ⟨_, hp, h⟩

lemma psiX_algebraMap (p : C[X]) :
    psiX hconst hX (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval X p := by
  rw [psiX, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma psiX_X : psiX hconst hX RatFunc.X = X := by
  rw [← RatFunc.algebraMap_X, psiX_algebraMap, aeval_X]

lemma psiX_C (c : C) : psiX hconst hX (RatFunc.C c) = algebraMap C L c := by
  rw [← RatFunc.algebraMap_C, psiX_algebraMap, aeval_C]

lemma psiX_deriv (g : RatFunc C) : (psiX hconst hX g)′ = psiX hconst hX (ratDeriv g) := by
  rw [ratFunc_deriv_eq (psiX hconst hX) (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [psiX_C, hconst]), psiX_X, hX, mul_one]

/-- **Every `r ∈ C(X)` has a Liouville form in `L`** (Hyp's `hasLF_psi`, for `psiX`). -/
lemma hasLF_psiX (r : RatFunc C) : HasLF L (psiX hconst hX r) := by
  classical
  obtain ⟨g, h, hr, hsq, -, -⟩ := exists_hermite_aux r.denom r.denom_ne_zero r.num
  rw [RatFunc.num_div_denom] at hr
  set D := h.denom
  have hD0 : D ≠ 0 := h.denom_ne_zero
  set A := h.num % D
  set q := h.num / D
  have hh : h = algebraMap C[X] (RatFunc C) q + algebraMap C[X] (RatFunc C) A /
      algebraMap C[X] (RatFunc C) D := by
    have hDι := RatFunc.algebraMap_ne_zero hD0
    have e := RatFunc.num_div_denom h
    rw [show h.num = D * q + A from (EuclideanDomain.div_add_mod h.num D).symm, map_add,
      map_mul] at e
    rw [← e]
    change _ / algebraMap C[X] (RatFunc C) D = _
    field_simp
  have hlog : ∃ s : Finset C, algebraMap C[X] (RatFunc C) A / algebraMap C[X] (RatFunc C) D =
      ∑ a ∈ s, RatFunc.C a * (algebraMap C[X] (RatFunc C) (derivative (logArg A D a)) /
        algebraMap C[X] (RatFunc C) (logArg A D a)) := by
    by_cases hA0 : A = 0
    · exact ⟨∅, by rw [hA0, map_zero, zero_div, Finset.sum_empty]⟩
    have hdeg : A.natDegree < D.natDegree :=
      natDegree_lt_natDegree hA0 (EuclideanDomain.mod_lt _ hD0)
    have hcop : IsCoprime A D := by
      have := (RatFunc.isCoprime_num_denom h).add_mul_left_left (-(h.num / D))
      rwa [show h.num + D * -(h.num / D) = A by
        show _ = h.num % D
        rw [EuclideanDomain.mod_eq_sub_mul_div]; ring] at this
    have hR0 : rtResultantMath A D ≠ 0 :=
      rtResultantMath_ne_zero hD0 (EuclideanDomain.mod_lt _ hD0) hcop
    refine ⟨(rtResultantMath A D).roots.toFinset, rt_identity hD0 hsq hdeg _ fun r' hr' => ?_⟩
    obtain ⟨a, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C)
      (K := AlgebraicClosure C)).2 r'
    refine ⟨a, ?_, rfl⟩
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply,
      map_eq_zero_iff _ (algebraMap C _).injective, Polynomial.coe_aeval_eq_eval] at hr'
    rw [Multiset.mem_toFinset, mem_roots hR0]
    exact hr'
  obtain ⟨s, hs⟩ := hlog
  obtain ⟨Q, hQ⟩ := exists_derivative_eq q
  have hrr : r = ratDeriv (g + algebraMap C[X] (RatFunc C) Q) +
      ∑ a ∈ s, RatFunc.C a * (ratDeriv (algebraMap C[X] (RatFunc C) (logArg A D a)) /
        algebraMap C[X] (RatFunc C) (logArg A D a)) := by
    rw [hr, hh, hs, ratDeriv_add, ratDeriv_algebraMap, hQ, add_assoc]
    congr 2
    apply Finset.sum_congr rfl; intro a _; rw [ratDeriv_algebraMap]
  set e := s.equivFin
  refine ⟨Fin s.card, inferInstance, fun i => algebraMap C L (e.symm i), fun i => hconst _,
    fun i => psiX hconst hX (algebraMap C[X] (RatFunc C) (logArg A D (e.symm i))),
    psiX hconst hX (g + algebraMap C[X] (RatFunc C) Q), ?_⟩
  rw [hrr, map_add, psiX_deriv, add_comm, map_sum]
  congr 1
  rw [← Finset.sum_coe_sort s]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  simp only [Equiv.symm_apply_apply]
  rw [map_mul, psiX_C, map_div₀, ← psiX_deriv]
  rfl

/-- Any embedding of `ℚ(x)` with `x ↦ X` is `psiX ∘ iota`. -/
lemma eq_psiX_iota (φ : Lvl 0 →+* L) (hφ : φ (Lvl.x 0) = X) (g : Lvl 0) :
    φ g = psiX hconst hX (iota g) := by
  have h : φ = (psiX hconst hX).comp iota := by
    apply ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0)
    · intro q; simp
    · rintro s ⟨i, rfl⟩
      simp [Lvl.gens, LvlK.gens, iota_x, psiX_X]
      exact hφ
  rw [h, RingHom.comp_apply]

end PsiX

end Risch.NLM.Core

namespace Risch.G0F

open Risch Risch.Run Risch.G0
open scoped Differential

/-- **v1 on the base tower always answers `integral`.** -/
lemma risch_base_integral (g : Lvl 0) :
    ∃ ic h, risch Tower.base g = .integral ic h := by
  cases hr : risch Tower.base g with
  | integral ic h => exact ⟨ic, h, rfl⟩
  | unknown r =>
    exact absurd hr (risch_ne_unknown_of_logTower Tower.base trivial g r)
  | invalidTower w =>
    obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
    have hs := risch_sound Tower.base g ρ
    rw [hr] at hs
    exact absurd IsRegularTower.base hs
  | notElementary =>
    obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization Tower.base IsRegularTower.base (AlgebraicClosure ℚ)
    have hs := risch_sound Tower.base g ρ
    rw [hr] at hs
    have : CharZero L :=
      charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) L).injective
    have hX : (ρ.ρ (Lvl.x 0))′ = 1 := by
      rw [← ρ.deriv]; simp
    exfalso
    apply (show ¬ HasElementaryIntegralAnyConstants L (ρ.ρ g) from hs)
    rw [Risch.NLM.Core.eq_psiX_iota ρ.const hX ρ.ρ rfl g]
    exact (Risch.Hyp.hasElementaryIntegral_of_hasLF
      (Risch.NLM.Core.hasLF_psiX ρ.const hX _)).anyConstants

end Risch.G0F
