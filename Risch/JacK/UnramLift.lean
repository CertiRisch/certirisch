import Risch.JacK.UnramOrd

/-!
# ADR 0027 K6 (F7): lifting a point of the special fibre to an unramified centre

For a monic `U` over `ℚ̄_p` with integral coefficients, the reduction is `∏ (X − ᾱ)` over its roots
(`redP_eq_finRed`, from `newton_poly`), so every root of the reduction of a monic `F ∈ ℤ_p[X]` lifts
to a root of `F` (`exists_root_lift`). With a primitive element of `F_p(ξ, η)`, a point `(ξ, η)` of
`C̄` over `𝓀[𝕂]` lifts to a centre `c` and a branch `Y` over an unramified `𝒪_r` (`exists_centre`).
-/

open Polynomial Valued

namespace Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- **The reduction of a monic integral polynomial is `∏ (X − ᾱ)`.** -/
lemma redP_eq_finRed {U : 𝕂[X]} (hU : U.Monic) (hint : IntPoly U) : redP U = finRed U := by
  have hn := newton_poly (κ := 1) (j0 := U.natDegree) hU (fun j => by rw [one_mul]; exact hint j)
    (by rw [one_mul, hU.coeff_natDegree, norm_one]) (fun j hj => by
      rw [one_mul, coeff_eq_zero_of_natDegree_lt hj, norm_zero]; exact zero_lt_one)
  obtain ⟨hcard, μ, hμ, hcoef⟩ := hn
  have hdeg : (finRed U).natDegree = U.natDegree := by rw [finRed_natDegree, hcard]
  have hμ1 : μ = 1 := by
    have := hcoef U.natDegree
    rw [one_mul, hU.coeff_natDegree, rd_one, ← hdeg, (finRed_monic U).coeff_natDegree,
      mul_one] at this
    exact this.symm
  ext j
  rw [coeff_redP, ← one_mul (U.coeff j), hcoef j, hμ1, one_mul]

/-- **Roots of the reduction lift.** -/
lemma exists_root_lift {F : ℤ_[p][X]} (hF : F.Monic) {ξ : 𝓀[𝕂]}
    (hξ : ((F.map red).map zmodK).eval ξ = 0) : ∃ θ : 𝕂, (F.map ψ).eval θ = 0 ∧ rd θ = ξ := by
  have hint : IntPoly (F.map ψ) := intPoly_map_psi F
  have hm : (F.map ψ).Monic := hF.map ψ
  have hred : redP (F.map ψ) = finRed (F.map ψ) := redP_eq_finRed hm hint
  rw [← redP_map_psi, hred] at hξ
  have hne : finRed (F.map ψ) ≠ 0 := (finRed_monic _).ne_zero
  have hmem : ξ ∈ (finRed (F.map ψ)).roots := (mem_roots hne).2 hξ
  rw [finRed_roots] at hmem
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hmem
  exact ⟨θ, (mem_roots hm.ne_zero).1 (Multiset.mem_filter.1 hθ).1, rfl⟩

lemma red_surjective : Function.Surjective red := fun ζ => ⟨_, lift_zmod ζ⟩

/-- `rd` of a `ℤ_p`-polynomial evaluated at an integral point. -/
lemma rd_eval_map_psi (a : ℤ_[p][X]) {θ : 𝕂} (hθ : ‖θ‖ ≤ 1) :
    rd ((a.map ψ).eval θ) = ((a.map red).map zmodK).eval (rd θ) := by
  rw [rd_eval (intPoly_map_psi a) hθ, redP_map_psi]

/-- **A model for a point of `C̄`**: two algebraic elements `ξ, η` of `𝓀[𝕂]` are polynomials (over
`ℤ_p`, reduced) in `θ̄` for a model `𝒪_r = ℤ_p[θ]` (a primitive element of `F_p(ξ, η)`). -/
theorem exists_gen_point {ξ η : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0) :
    ∃ (r : ℕ) (G : Gen p r) (a b : ℤ_[p][X]),
      rd ((a.map ψ).eval G.θ) = ξ ∧ rd ((b.map ψ).eval G.θ) = η := by
  classical
  let _ : Algebra (ZMod p) 𝓀[𝕂] := (zmodK (p := p)).toAlgebra
  have hev : ∀ (g : (ZMod p)[X]) (x : 𝓀[𝕂]), aeval x g = (g.map zmodK).eval x := fun g x => by
    rw [aeval_def, eval_map]; rfl
  have hint : ∀ x : 𝓀[𝕂], (∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval x = 0) →
      IsIntegral (ZMod p) x := fun x ⟨g, hg, hx⟩ => ⟨g, hg, by rw [← eval_map]; exact hx⟩
  set K' := IntermediateField.adjoin (ZMod p) ({ξ, η} : Set 𝓀[𝕂])
  have : Finite ({ξ, η} : Set 𝓀[𝕂]) := Set.toFinite _
  have : FiniteDimensional (ZMod p) K' := IntermediateField.finiteDimensional_adjoin (by
    intro x hx
    rcases hx with rfl | hx
    · exact hint _ hξ
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hint _ hη)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot (ZMod p) K'
  have hαint : IsIntegral (ZMod p) α := IsIntegral.of_finite (ZMod p) α
  set θb : 𝓀[𝕂] := (α : 𝓀[𝕂])
  have hθbint : IsIntegral (ZMod p) θb := hαint.algebraMap
  set Fb := minpoly (ZMod p) θb
  have hFbm : Fb.Monic := minpoly.monic hθbint
  have hFbirr : Irreducible Fb := minpoly.irreducible hθbint
  obtain ⟨F, hFmap, -, hFm⟩ := lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective red red_surjective Fb) hFbm
  have hFroot : ((F.map red).map zmodK).eval θb = 0 := by
    rw [hFmap, ← hev]; exact minpoly.aeval _ _
  obtain ⟨θ, hθ, hθr⟩ := exists_root_lift hFm hFroot
  let G : Gen p F.natDegree := Gen.ofIrreducible hFm (by rw [hFmap]; exact hFbirr) hθ
  have hGθ : G.θ = θ := rfl
  -- every element of `K'` is a polynomial in `α`
  have hpoly : ∀ x ∈ K', ∃ g : (ZMod p)[X], (g.map zmodK).eval θb = x := by
    intro x hx
    have hx' : (⟨x, hx⟩ : K') ∈ IntermediateField.adjoin (ZMod p) ({α} : Set K') := by rw [hα]; exact IntermediateField.mem_top
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨g, hg⟩ := hx'
    refine ⟨g, ?_⟩
    rw [← hev]
    have := congrArg (fun y : K' => (y : 𝓀[𝕂])) hg
    simp only at this
    rw [← this]
    exact (aeval_algHom_apply (IntermediateField.val K') α g)
  obtain ⟨gξ, hgξ⟩ := hpoly ξ (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
  obtain ⟨gη, hgη⟩ := hpoly η (IntermediateField.subset_adjoin _ _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨a, ha⟩ := Polynomial.map_surjective red red_surjective gξ
  obtain ⟨b, hb⟩ := Polynomial.map_surjective red red_surjective gη
  refine ⟨F.natDegree, G, a, b, ?_, ?_⟩
  · rw [rd_eval_map_psi a G.hθ, ha, hGθ, hθr, hgξ]
  · rw [rd_eval_map_psi b G.hθ, hb, hGθ, hθr, hgη]

/-- `ℤ_p` inside `𝒪_r`. -/
noncomputable def Gen.zp {r : ℕ} (G : Gen p r) : ℤ_[p] →+* G.R where
  toFun z := ⟨ψ z, ⟨_, (G.eval_eq_elt (C z)).symm.trans (by rw [Polynomial.map_C, eval_C])⟩⟩
  map_one' := Subtype.ext (map_one ψ)
  map_mul' x y := Subtype.ext (map_mul ψ x y)
  map_zero' := Subtype.ext (map_zero ψ)
  map_add' x y := Subtype.ext (map_add ψ x y)

lemma Gen.coe_zp {r : ℕ} (G : Gen p r) (z : ℤ_[p]) : ((G.zp z : G.R) : 𝕂) = ψ z := rfl

lemma Gen.coe_eval_map_zp {r : ℕ} (G : Gen p r) (a : ℤ_[p][X]) (c : G.R) :
    (((a.map G.zp).eval c : G.R) : 𝕂) = (a.map ψ).eval (c : 𝕂) := by
  rw [eval_map, eval_map]
  have h := hom_eval₂ a G.zp G.R.subtype c
  rw [show G.R.subtype.comp G.zp = algebraMap ℤ_[p] 𝕂 from RingHom.ext fun _ => rfl] at h
  exact h

/-- The element `a(θ)` of `𝒪_r`. -/
noncomputable def Gen.at {r : ℕ} (G : Gen p r) (a : ℤ_[p][X]) : G.R :=
  ⟨(a.map ψ).eval G.θ, ⟨_, (G.eval_eq_elt a).symm⟩⟩

lemma two_ne_zero_res (hp2 : p ≠ 2) : (2 : 𝓀[𝕂]) ≠ 0 := by
  intro h0
  have : ((2 : ℕ) : 𝓀[𝕂]) = 0 := by exact_mod_cast h0
  rw [CharP.cast_eq_zero_iff 𝓀[𝕂] p] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- **A point `(ξ, η)` of `C̄`, `η ≠ 0`, lifts to a centre and a branch over some `𝒪_r`.** -/
theorem exists_centre (hp2 : p ≠ 2) (P : ℤ_[p][X]) {ξ η : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0) (hη0 : η ≠ 0)
    (hpt : η ^ 2 = ((P.map red).map zmodK).eval ξ) :
    ∃ (r : ℕ) (G : Gen p r) (c : G.R) (Y : PowerSeries G.R), rd (c : 𝕂) = ξ ∧
      Y ^ 2 = shS c (P.map G.zp) ∧ IsUnit (PowerSeries.constantCoeff Y) ∧
      rd ((PowerSeries.constantCoeff Y : G.R) : 𝕂) = η := by
  obtain ⟨r, G, a, b, ha, hb⟩ := exists_gen_point hξ hη
  have hS := G.intSub
  set c := G.at a
  set η' := G.at b
  set Pm := P.map G.zp
  set fc := Pm.eval c
  have hrdS : (rdS hS).comp G.zp = zmodK.comp red := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi]
  have hc : rdS hS c = ξ := ha
  have hfc : rdS hS fc = ((P.map red).map zmodK).eval ξ := by
    rw [show fc = P.eval₂ G.zp c from eval_map _ _, hom_eval₂, hrdS, hc, Polynomial.map_map,
      eval_map]
  have hη' : rdS hS η' = η := hb
  -- the exact square root of `f(c)`
  have hunit : ∀ x : G.R, rdS hS x ≠ 0 → IsUnit x := fun x hx => by
    rw [hS.isUnit_iff]; exact norm_eq_one_of_rd_ne_zero (hS.norm_le x) hx
  obtain ⟨y₀, hy₀, hy₀η⟩ := Risch.GC.exists_isRoot_of_isAdicComplete
    (IsLocalRing.maximalIdeal G.R) (X ^ 2 - C fc) η'
    (by
      rw [← rdS_eq_zero_iff hS]
      simp only [eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, hη', hfc, hpt, sub_self])
    (by
      apply IsUnit.map
      refine hunit _ ?_
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
        eval_pow, eval_X, map_mul, map_pow, hη']
      simp only [Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one]
      exact mul_ne_zero (two_ne_zero_res hp2) hη0)
  have hy₀2 : y₀ ^ 2 = fc := by
    have := hy₀; simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this
  have hy₀r : rdS hS y₀ = η := by
    rw [← hη', ← sub_eq_zero, ← map_sub, rdS_eq_zero_iff]; exact hy₀η
  obtain ⟨Y, hY, hY0⟩ := exists_branch_gen (shS c Pm) y₀ (by
      rw [shS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, hy₀2])
    (hunit _ (by rw [map_mul, hy₀r, map_ofNat]; exact mul_ne_zero (two_ne_zero_res hp2) hη0))
  refine ⟨r, G, c, Y, hc, hY, ?_, ?_⟩
  · rw [hY0]; exact hunit _ (by rw [hy₀r]; exact hη0)
  · rw [hY0]; exact hy₀r

end Risch.JacK.Unram
