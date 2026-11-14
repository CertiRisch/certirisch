import Risch.NLM.Kummer
import Risch.Hyp.Split
import Risch.Hyp.Field
import Risch.NLM.Basic

/-!
# ADR 0028 stage X4b (part 2): X-S7's `integral` case

`C(X) → L`, `X ↦ X` (`psiX`; `X` is transcendental over the algebraically closed constants `C`),
with `(ψ g)′ = ψ(dg/dX)`; every `ψ(r)` has a Liouville form in `L` (`hasLF_psiX`: Hermite reduction
and the Rothstein–Trager identity over `C`, as Hyp's `hasLF_psi`); any embedding of `ℚ(x)` with
`x ↦ X` factors through it (`eq_psiX_iota`). So the run's `integral` holds (`integral_holds`):
X-S1's realization, X-S3's identity, and Liouville forms for `v′`, `c₀·ρ(t)′/ρ(t)` and `w`, H8.
X-S7 itself (`runG0X_sound`) also needs the `notElementary` case (next part).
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

namespace Risch.NLM

open Risch Risch.Build Risch.Exp Risch.Hyp Polynomial Core
open scoped Differential

universe u

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **X-S7, the `integral` case**: the run's `integral` holds (X-S1, X-S3, and Liouville forms for
`v′`, `c₀·ρ(t)′/ρ(t)` and `w ∈ ℚ(X)`, H8). -/
theorem integral_holds (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (S : ExpLog L)
    (X : L) (hX : X′ = 1) (hdef : e.Defined S X) {P : G0XProblem} {h : toG0X e = some P}
    {v : Lvl 1} {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w) :
    (G0XResult.integral P h v c₀ w).Holds S X := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap C L).injective
  obtain ⟨ρ, -, hx, hD, hroot, -, hF⟩ := toG0X_sound (C := C) e P h hconst S X hX hdef
  have hc := chain_integral (runG0X_integral_eq hr)
  have hid : e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +
      ρ (Lvl.up w) := by
    rw [rho_ident P ρ hD, hc, hF]
  refine ⟨?_, ρ, hx, hD, hroot, hF, hid⟩
  rw [hid]
  apply hasElementaryIntegral_of_hasLF
  have hv : HasLF L (ρ v)′ :=
    ⟨Fin 0, inferInstance, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ρ v, by simp⟩
  have hlog : HasLF L ((c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0))) :=
    ⟨Fin 1, inferInstance, fun _ => (c₀ : L), fun _ => derivation_ratCast _ c₀,
      fun _ => ρ (Lvl.t 0), 0, by simp⟩
  have hφx : (ρ.comp Lvl.up) (Lvl.x 0) = X := hx
  have hw : HasLF L (ρ (Lvl.up w)) := by
    have := eq_psiX_iota hconst hX (ρ.comp Lvl.up) hφx w
    rw [RingHom.comp_apply] at this
    rw [this]; exact hasLF_psiX hconst hX _
  exact (hv.add hlog).add hw

end Risch.NLM
