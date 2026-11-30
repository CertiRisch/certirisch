import Risch.AlgC.M2.DivBCLin
import Risch.AlgC.M2.PlaceOver
import Risch.G5.K.RedDefs
import Risch.G5.K.RedBridge
import Risch.G5.K.RedBasic
import Risch.G5.Base.RedFibre
import Risch.G5.Base.RiemAux
import Risch.G5.RiemDefs
import Risch.K0.G5Compat
import Risch.NumField.Realizes
import Risch.NumField.Field
import Risch.JacK.ResAlgClosed
import Risch.AlgC.M1.P2

/-!
# ADR 0058 part A amendment A3 (2026-11-29): the unamended B3 `redEq_baseChange` is false

ADR 0058 part A's bridge B3 `redEq_baseChange` (A.6) was first signed without `h : superM1 C = true`.
S3's B3 build found it false (trigger T7); the lead signed off amendment A3, adding `h` (2026-11-29).
This file is the permanent guard: the unamended text (`UnamendedB3`, the signed text with `h` removed,
quantified over its parameters) is refuted.

The counterexample: `C : y² = x²(x + 2)` (`n = 2`, `f = x²(x + 2)`, not squarefree: singular at
`(0, 0)`), `K = ℚ(√2) = ℚ[z]/(z² − 2)`, `p = 7`, any `σ : K →+* ℚ_7` (one exists: `3² ≡ 2 mod 7`,
Hensel), `D = P0 − P1`, `N = 1`.

* `u = y/x` is integral (`u² = x + 2`) and `OC ≅ k[u]` over `k = ℚ` and `k = K`
  (`x ↦ u² − 2`, `y ↦ u(u² − 2)`, `psi`): `FF C → k(u)`, integral elements land in the integrally
  closed `k[u]`, and `u` hits `X`. So `(w)` is a place whenever `psi w` is irreducible (`placeOf`).
* Over ℚ: `P0 = (x)` (`x ↦ u² − 2`, irreducible over ℚ; residue field `ℚ(√2)`), whose only point in
  `OverPl`'s sense (only elements of `ℚ[x][y]` are read) is `(0, 0)`; `P1 = (u − 3)`, the smooth point
  `(7, 21)` (`21² = 7²·9`). Both reduce mod 7 to `(0̄, 0̄)`, so `redDiv D = 0` and the hypothesis holds.
* Over `K`: `x = (u − √2)(u + √2)`, so `P0` splits into `Q1 = (u − √2)`, `Q2 = (u + √2)`, both of index
  1 and both with the single point `(0, 0)`; over `P1` lies only `Q3 = (u − 3)`, index 1, point
  `(7, 21)`. So `divBC D = Q1 + Q2 − Q3` (`divBC_DQ`) and `redDivσ σ (divBC D) = (0̄, 0̄)`
  (`redDivσ_divBC`), of degree 1.
* A degree-1 divisor is never principal on `yⁿ = F` over an algebraically closed field with `n ≠ 0`
  (`not_prinK_single`: the orders over each `x` add up to the norm's root multiplicity, `sum_fibre`,
  and at `∞` the order is `−deg` of the norm), so the conclusion fails.

`not_superM1_CQ`: the curve is outside the amended statement (`superM1` asks `f` squarefree).
-/

open Polynomial Risch Risch.GC IsDedekindDomain

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace Adr58AS3B3Counter

section Reduced

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]

/-- Sum of root multiplicities over a finset containing the roots. -/
lemma sum_rootMult (N : k[X]) (S : Finset k) (hS : ∀ a ∈ N.roots, a ∈ S) :
    ∑ a ∈ S, N.rootMultiplicity a = N.natDegree := by
  rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.sum_count_eq_card hS]
  exact Finset.sum_congr rfl fun a _ => (count_roots N).symm

/-- A degree-one divisor `(ξ₀, η₀)` is not principal on `yⁿ = F` (orders over each `x` add up to the
norm's root multiplicity, `G5.sum_fibre`; at `∞` the order is `−deg` of the norm). -/
theorem not_prinK_single (n : ℕ) (hn : (n : k) ≠ 0) (F : k[X]) (ξ₀ η₀ : k) (b : Fin n → k[X])
    (q : k[X]) : ¬ G5.PrinK n F (Finsupp.single (some (ξ₀, η₀)) 1) b q := by
  rintro ⟨hq, hsupp, heq⟩
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  set N := G5.nrmK n F b with hNdef
  -- at `∞`
  have hinf := heq none trivial
  rw [G5.ordK_cstK_inf n F q hq, Finsupp.single_apply, if_neg (by simp)] at hinf
  have hN0 : N ≠ 0 := by
    intro h0
    simp only [G5.ordK, ← hNdef, h0, if_true] at hinf
    exact WithTop.top_ne_coe (hinf.trans (by push_cast; rfl))
  have hdeg : N.natDegree = n * q.natDegree := by
    simp only [G5.ordK, ← hNdef, hN0, if_false] at hinf
    have : ((-(N.natDegree : ℤ) : ℤ) : WithTop ℤ) = ((-((n * q.natDegree : ℕ) : ℤ) + 0 : ℤ) : WithTop ℤ) := by
      rw [hinf]; push_cast; rfl
    have := WithTop.coe_injective this
    omega
  have hon : η₀ ^ n = F.eval ξ₀ := hsupp (some (ξ₀, η₀)) (by simp)
  have hqn : G5.nrmK n F (G5.cstK n q) ≠ 0 := by rw [G5.nrmK_cstK]; exact pow_ne_zero n hq
  -- over each `x`
  have hfib : ∀ ξ : k, (N.rootMultiplicity ξ : ℤ) =
      ((q ^ n).rootMultiplicity ξ : ℤ) + (if ξ = ξ₀ then 1 else 0) := by
    intro ξ
    have h1 := G5.sum_fibre n hn F b hN0 ξ
    have h2 := G5.sum_fibre n hn F (G5.cstK n q) hqn ξ
    rw [G5.nrmK_cstK] at h2
    have hsum : ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, G5.ordK n F b (some (ξ, η)) =
        ∑ η ∈ (nthRoots n (F.eval ξ)).toFinset, G5.ordK n F (G5.cstK n q) (some (ξ, η)) +
          ((∑ η ∈ (nthRoots n (F.eval ξ)).toFinset,
            (Finsupp.single (some (ξ₀, η₀)) (1 : ℤ)) (some (ξ, η)) : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η hη => heq _ ?_
      exact (mem_nthRoots hn1).1 (Multiset.mem_toFinset.1 hη)
    have hD : (∑ η ∈ (nthRoots n (F.eval ξ)).toFinset,
        (Finsupp.single (some (ξ₀, η₀)) (1 : ℤ)) (some (ξ, η)) : ℤ) = if ξ = ξ₀ then 1 else 0 := by
      split_ifs with hξ
      · subst hξ
        rw [Finset.sum_eq_single η₀]
        · simp
        · intro η _ hne; rw [Finsupp.single_apply, if_neg]; simp [Ne.symm hne]
        · intro h; exact absurd (Multiset.mem_toFinset.2 ((mem_nthRoots hn1).2 hon)) h
      · refine Finset.sum_eq_zero fun η _ => ?_
        rw [Finsupp.single_apply, if_neg]; simp [Ne.symm hξ]
    rw [h1, h2, hD] at hsum
    exact WithTop.coe_injective (by push_cast at hsum ⊢; exact hsum)
  -- add up
  set S := (N.roots + (q ^ n).roots + {ξ₀}).toFinset
  have hS1 : ∀ a ∈ N.roots, a ∈ S := fun a ha =>
    Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl ha))))
  have hS2 : ∀ a ∈ (q ^ n).roots, a ∈ S := fun a ha =>
    Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr ha))))
  have hξS : ξ₀ ∈ S := Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self _)))
  have htot : ((N.natDegree : ℕ) : ℤ) = (((q ^ n).natDegree : ℕ) : ℤ) + 1 := by
    rw [← sum_rootMult N S hS1, ← sum_rootMult (q ^ n) S hS2]
    push_cast
    rw [Finset.sum_congr rfl fun ξ _ => hfib ξ, Finset.sum_add_distrib, Finset.sum_ite_eq' S ξ₀,
      if_pos hξS]
  rw [natDegree_pow, hdeg] at htot
  omega

/-- `0 ~ 0`. -/
lemma linEqK_zero_zero (n : ℕ) (F : k[X]) : G5.LinEqK n F 0 0 :=
  ⟨G5.cstK n 1, 1, one_ne_zero, fun P h => by simp at h, fun P _ => by simp⟩

end Reduced

section ULine

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `X² − 2`. -/
noncomputable abbrev s2 : K[X] := X ^ 2 - 2

lemma s2_ne_C (c : K) : (s2 : K[X]) ≠ Polynomial.C c := by
  intro h
  have := congrArg (fun p => Polynomial.coeff p 2) h
  simp [s2, coeff_X_pow] at this

lemma comp_s2_ne_zero {p : K[X]} (hp : p ≠ 0) : p.comp s2 ≠ 0 := by
  rw [Ne, comp_eq_zero_iff]
  rintro (h | ⟨-, h⟩)
  · exact hp h
  · exact s2_ne_C _ h

/-- `RatFunc K → RatFunc K`, `X ↦ X² − 2`. -/
noncomputable def rhoS : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom ((algebraMap K[X] (RatFunc K)).comp (compRingHom s2)) (by
    intro p hp
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp
    simp only [Submonoid.mem_comap, RingHom.coe_comp, Function.comp_apply, coe_compRingHom_apply,
      mem_nonZeroDivisors_iff_ne_zero, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact comp_s2_ne_zero hp)

lemma rhoS_alg (p : K[X]) : rhoS (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (p.comp s2) := by
  rw [rhoS, RatFunc.liftRingHom_algebraMap]; rfl

omit [DecidableEq K] [CharZero K] in
lemma algK_inj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _

lemma s2_alg_ne : algebraMap K[X] (RatFunc K) (s2 : K[X]) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
  intro h; exact s2_ne_C 0 (h.trans (map_zero Polynomial.C).symm)

variable (E : Curve K) [Fact (Irreducible E.toPolyK)]

/-- The shape of the curve `y² = x²(x + 2)`. -/
def Shape : Prop := E.toPolyK = X ^ 2 - Polynomial.C (algebraMap K[X] (RatFunc K) (X ^ 2 * (X + 2)))

variable {E} (hE : Shape E)
include hE

/-- `FF E → K(u)`, `x ↦ u² − 2`, `y ↦ u(u² − 2)`. -/
noncomputable def Phi : FF E →+* RatFunc K :=
  AdjoinRoot.lift rhoS (algebraMap K[X] (RatFunc K) (X * s2)) (by
    rw [show E.toPolyK = _ from hE]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, rhoS_alg, ← map_pow, sub_eq_zero]
    congr 1
    simp only [s2, mul_comp, pow_comp, X_comp, add_comp, ofNat_comp]
    ring)

lemma Phi_alg (r : RatFunc K) : Phi hE (algebraMap (RatFunc K) (FF E) r) = rhoS r := by
  rw [Phi, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

lemma Phi_poly (p : K[X]) : Phi hE (algebraMap K[X] (FF E) p) = algebraMap K[X] (RatFunc K) (p.comp s2) := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF E), Phi_alg, rhoS_alg]

lemma Phi_y : Phi hE (yF E) = algebraMap K[X] (RatFunc K) (X * s2) := by
  rw [Phi, yF, AdjoinRoot.lift_root]

lemma Phi_inj : Function.Injective (Phi hE) := (Phi hE).injective

lemma Phi_range (w : Risch.GC.K.OC E) : ∃ g : K[X], algebraMap K[X] (RatFunc K) g = Phi hE (w : FF E) := by
  have hcomp : (algebraMap K[X] (RatFunc K)).comp (compRingHom s2) = (Phi hE).comp (algebraMap K[X] (FF E)) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom_apply, Phi_poly]
  have hi : IsIntegral K[X] (w : FF E) := (mem_integralClosure_iff _ _).1 w.2
  exact IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq _ _ hcomp hi)

/-- `OC E → K[u]`. -/
noncomputable def psiF (w : Risch.GC.K.OC E) : K[X] := (Phi_range hE w).choose

lemma psiF_spec (w : Risch.GC.K.OC E) : algebraMap K[X] (RatFunc K) (psiF hE w) = Phi hE (w : FF E) :=
  (Phi_range hE w).choose_spec

/-- `OC E →+* K[u]`. -/
noncomputable def psi : Risch.GC.K.OC E →+* K[X] where
  toFun := psiF hE
  map_one' := algK_inj (by rw [psiF_spec, map_one, OneMemClass.coe_one, map_one])
  map_mul' a b := algK_inj (by rw [psiF_spec, map_mul, psiF_spec, psiF_spec, MulMemClass.coe_mul, map_mul])
  map_zero' := algK_inj (by rw [psiF_spec, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' a b := algK_inj (by rw [psiF_spec, map_add, psiF_spec, psiF_spec, AddMemClass.coe_add, map_add])

lemma psi_spec (w : Risch.GC.K.OC E) : algebraMap K[X] (RatFunc K) (psi hE w) = Phi hE (w : FF E) := psiF_spec hE w

lemma psi_inj : Function.Injective (psi hE) := fun a b h => by
  have := congrArg (algebraMap K[X] (RatFunc K)) h
  rw [psi_spec, psi_spec] at this
  exact Subtype.ext (Phi_inj hE this)

lemma psi_alg (p : K[X]) : psi hE (algebraMap K[X] (Risch.GC.K.OC E) p) = p.comp s2 := algK_inj (by
  rw [psi_spec, Subalgebra.coe_algebraMap, Phi_poly])

lemma psi_C (a : K) : psi hE (algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C a)) = Polynomial.C a := by
  rw [psi_alg, C_comp]

lemma psi_y : psi hE (Risch.GC.K.yOC E) = X * s2 := algK_inj (by
  rw [psi_spec]; exact Phi_y hE)

/-- `u = y/x`. -/
noncomputable def uF : FF E := yF E / xF E

lemma xF_eq : xF E = algebraMap K[X] (FF E) X := by
  rw [xF, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF E), RatFunc.algebraMap_X]

lemma Phi_u : Phi hE (uF (E := E)) = algebraMap K[X] (RatFunc K) X := by
  rw [uF, map_div₀, Phi_y hE, xF_eq hE, Phi_poly hE, X_comp, map_mul, mul_div_cancel_right₀ _ (s2_alg_ne)]

lemma isIntegral_u : IsIntegral K[X] (uF (E := E)) := by
  refine ⟨X ^ 2 - Polynomial.C (X + 2), monic_X_pow_sub_C _ (by norm_num), Phi_inj hE ?_⟩
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, map_sub, map_pow, Phi_u hE, Phi_poly hE, map_zero]
  rw [← map_pow, ← map_sub]
  simp [s2]

/-- `u` in `OC E`. -/
noncomputable def uO : Risch.GC.K.OC E := ⟨uF (E := E), isIntegral_u hE⟩

lemma psi_u : psi hE (uO hE) = X := algK_inj (by rw [psi_spec]; exact Phi_u hE)

lemma psi_surj : Function.Surjective (psi hE) := by
  intro g
  induction g using Polynomial.induction_on with
  | C a => exact ⟨_, psi_C hE a⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | monomial n a h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w * uO hE, by rw [map_mul, hw, psi_u, pow_succ, mul_assoc]⟩

/-- `OC E ≃+* K[u]`. -/
noncomputable def psiE : Risch.GC.K.OC E ≃+* K[X] := RingEquiv.ofBijective (psi hE) ⟨psi_inj hE, psi_surj hE⟩

lemma psiE_apply (w : Risch.GC.K.OC E) : psiE hE w = psi hE w := rfl

lemma span_isMaximal (w : Risch.GC.K.OC E) (hw : Irreducible (psi hE w)) : (Ideal.span {w}).IsMaximal := by
  have h1 : (Ideal.span {psi hE w}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hw
  have h2 := Ideal.map_isMaximal_of_equiv (psiE hE).symm (p := Ideal.span {psi hE w})
  rw [Ideal.map_span, Set.image_singleton, ← psiE_apply, RingEquiv.symm_apply_apply] at h2
  exact h2

lemma asIdeal_eq_of_mem (v : HeightOneSpectrum (Risch.GC.K.OC E)) (w : Risch.GC.K.OC E) (hw : Irreducible (psi hE w))
    (hmem : w ∈ v.asIdeal) : v.asIdeal = Ideal.span {w} :=
  ((span_isMaximal hE w hw).eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hmem)).symm

/-- The place `(w)` for `ψ w` irreducible. -/
noncomputable def placeOf (w : Risch.GC.K.OC E) (hw : Irreducible (psi hE w)) : HeightOneSpectrum (Risch.GC.K.OC E) :=
  ⟨Ideal.span {w}, (span_isMaximal hE w hw).isPrime, by
    rw [Ne, Ideal.span_singleton_eq_bot]; rintro rfl; exact hw.ne_zero (map_zero _)⟩

lemma placeOf_asIdeal (w : Risch.GC.K.OC E) (hw : Irreducible (psi hE w)) :
    (placeOf hE w hw).asIdeal = Ideal.span {w} := rfl

lemma intVal_placeOf (w : Risch.GC.K.OC E) (hw : Irreducible (psi hE w)) :
    (placeOf hE w hw).intValuation w = WithZero.exp (-1) :=
  HeightOneSpectrum.intValuation_singleton _ (by rintro rfl; exact hw.ne_zero (map_zero _)) rfl

end ULine

section Points

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {E : Curve K} [Fact (Irreducible E.toPolyK)]

lemma sum_fin_two {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2) (g : Fin n → M) :
    ∑ k, g k = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl

lemma val_lt_one_iff (v : HeightOneSpectrum (Risch.GC.K.OC E)) (w : Risch.GC.K.OC E) :
    Risch.GC.K.Place.val E (.inl v) (w : FF E) < 1 ↔ w ∈ v.asIdeal := by
  show v.valuation (FF E) (algebraMap _ _ w) < 1 ↔ _
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]

lemma val_eq_intVal (v : HeightOneSpectrum (Risch.GC.K.OC E)) (w : Risch.GC.K.OC E) :
    Risch.GC.K.Place.val E (.inl v) (w : FF E) = v.intValuation w :=
  HeightOneSpectrum.valuation_of_algebraMap _ _

lemma one_lt_val_xF_K (w : Risch.GC.K.InfPlace E) : 1 < Risch.GC.K.Place.val E (.inr w) (xF E) := by
  rw [Risch.GC.K.Place.val, Risch.GC.K.phiInf_xF, map_inv₀]
  have hx := Risch.AlgC.M2.xF_eq_algebraMapK E.atInf
  have hlt : w.1.valuation (FF E.atInf) (xF E.atInf) < 1 := by
    rw [hx]; exact (w.1.valuation_lt_one_iff_mem _).2 w.2
  have hne : w.1.valuation (FF E.atInf) (xF E.atInf) ≠ 0 := by
    rw [Valuation.ne_zero_iff, hx]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (Risch.GC.K.OC E.atInf) (FF E.atInf))).2 ?_
    exact (map_ne_zero_iff _ (Risch.GC.K.algebraMap_OC_injective E.atInf)).2 X_ne_zero
  exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hne, hlt⟩

lemma val_xF_le_one_K (v : HeightOneSpectrum (Risch.GC.K.OC E)) :
    Risch.GC.K.Place.val E (.inl v) (xF E) ≤ 1 := by
  rw [Risch.AlgC.M2.xF_eq_algebraMapK E]
  exact v.valuation_le_one _

variable {p : ℕ} [Fact p.Prime]

/-- The points over a finite place containing `x − a` and `y − s`: just `(σ a, σ s)`. -/
theorem overPlσ_iff (σ : K →+* PadicAlgCl p) (f : Poly K) (hn : E.n = 2)
    (v : HeightOneSpectrum (Risch.GC.K.OC E)) (a s : K)
    (hs : s ^ 2 = (CompPoly.CPolynomial.toPoly f).eval a)
    (hxa : algebraMap K[X] (Risch.GC.K.OC E) (X - Polynomial.C a) ∈ v.asIdeal)
    (hys : Risch.GC.K.yOC E - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C s) ∈ v.asIdeal)
    (P : G5.PtK (PadicAlgCl p)) :
    Risch.G5.K.OverPlσ σ E f (.inl v) P ↔ P = some (σ a, σ s) := by
  rcases P with _ | ⟨ξ, η⟩
  · simp [Risch.G5.K.OverPlσ]
  simp only [Risch.G5.K.OverPlσ, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨-, hall⟩
    have h1 := hall _ _ (Risch.G5.K.inR_polyBK E (X - Polynomial.C a)) (by
      have := (val_lt_one_iff v _).2 hxa; rwa [Subalgebra.coe_algebraMap] at this)
    rw [Risch.G5.K.evKσ_polyB σ (by omega) _ ξ η] at h1
    simp only [Risch.G5.K.toKKσ, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at h1
    let b : Fin E.n → K[X] := fun k => if (k : ℕ) = 0 then -Polynomial.C s else 1
    have hb : Risch.G5.K.InRK E (yF E - algebraMap K[X] (FF E) (Polynomial.C s)) b := by
      unfold Risch.G5.K.InRK
      rw [sum_fin_two hn]
      simp only [b, if_true, show ((1 : ℕ) = 0) = False from by simp, if_false, pow_zero, mul_one, pow_one,
        map_one, one_mul, map_neg]
      rw [← IsScalarTower.algebraMap_apply]; ring
    have h2 := hall _ _ hb (by
      have := (val_lt_one_iff v _).2 hys
      rwa [AddSubgroupClass.coe_sub, Subalgebra.coe_algebraMap] at this)
    simp only [Risch.G5.K.evKσ, sum_fin_two hn, b, if_true, show ((1 : ℕ) = 0) = False from by simp,
      if_false, eval₂_neg, eval₂_C, eval₂_one, pow_zero, mul_one, pow_one, one_mul] at h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by rw [hn, ← map_pow, hs, eval₂_at_apply], fun z b hz hval => ?_⟩
    set k0 : Fin E.n := ⟨0, by omega⟩
    set k1 : Fin E.n := ⟨1, by omega⟩
    set c : K := (b k0).eval a + (b k1).eval a * s with hc
    set A : K[X] → Risch.GC.K.OC E := fun q => algebraMap K[X] (Risch.GC.K.OC E) q
    have hzw : z = ((A (b k0) + A (b k1) * Risch.GC.K.yOC E : Risch.GC.K.OC E) : FF E) := by
      rw [hz, sum_fin_two hn]
      simp only [A, AddMemClass.coe_add, MulMemClass.coe_mul, Subalgebra.coe_algebraMap, pow_zero, mul_one,
        pow_one, ← IsScalarTower.algebraMap_apply]
      rfl
    have hw : A (b k0) + A (b k1) * Risch.GC.K.yOC E ∈ v.asIdeal := by
      rw [← val_lt_one_iff, ← hzw]; exact hval
    have hdvd : ∀ q : K[X], A (q - Polynomial.C (q.eval a)) ∈ v.asIdeal := fun q => by
      obtain ⟨r, hr⟩ := (X_sub_C_dvd_sub_C_eval : X - Polynomial.C a ∣ q - Polynomial.C (q.eval a))
      simp only [A]; rw [hr, map_mul]; exact Ideal.mul_mem_right _ _ hxa
    have hcm : A (Polynomial.C c) ∈ v.asIdeal := by
      have heq : A (Polynomial.C c) = (A (b k0) + A (b k1) * Risch.GC.K.yOC E) -
          (A (b k0 - Polynomial.C ((b k0).eval a)) + A (b k1 - Polynomial.C ((b k1).eval a)) * Risch.GC.K.yOC E
            + A (Polynomial.C ((b k1).eval a)) * (Risch.GC.K.yOC E - A (Polynomial.C s))) := by
        simp only [A, hc, map_sub, map_add, map_mul]; ring
      rw [heq]
      refine Ideal.sub_mem _ hw (Ideal.add_mem _ (Ideal.add_mem _ (hdvd _) (Ideal.mul_mem_right _ _ (hdvd _)))
        (Ideal.mul_mem_left _ _ hys))
    have hc0 : c = 0 := by
      by_contra hc0
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hcm
        (IsUnit.map _ (Polynomial.isUnit_C.2 (Ne.isUnit hc0))))
    simp only [Risch.G5.K.evKσ, sum_fin_two hn, pow_zero, mul_one, pow_one, eval₂_at_apply, ← map_mul,
      ← map_add]
    rw [← hc, hc0, map_zero]

/-- The reduction of such a place: one point. -/
theorem ptsRedσ_eq (σ₀ : K →+* ℚ_[p]) (f : Poly K) (hn : E.n = 2)
    (v : HeightOneSpectrum (Risch.GC.K.OC E)) (a s : K)
    (hs : s ^ 2 = (CompPoly.CPolynomial.toPoly f).eval a)
    (hxa : algebraMap K[X] (Risch.GC.K.OC E) (X - Polynomial.C a) ∈ v.asIdeal)
    (hys : Risch.GC.K.yOC E - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C s) ∈ v.asIdeal) :
    Risch.G5.K.ptsRedσ σ₀ E f (.inl v) =
      Finsupp.single (G5.redPt (some (Risch.G5.K.embσ σ₀ a, Risch.G5.K.embσ σ₀ s))) 1 := by
  classical
  have hS : {P | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ₀) E f (.inl v) P} =
      {some (Risch.G5.K.embσ σ₀ a, Risch.G5.K.embσ σ₀ s)} := by
    ext P; exact overPlσ_iff _ f hn v a s hs hxa hys P
  unfold Risch.G5.K.ptsRedσ
  simp only [hS, Set.finite_singleton, dif_pos, Set.Finite.toFinset_singleton, Finset.sum_singleton]

end Points

section Elements

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {E : Curve K} [Fact (Irreducible E.toPolyK)] (hE : Shape E)
include hE

lemma intVal_eq_one (v : HeightOneSpectrum (Risch.GC.K.OC E)) (r : Risch.GC.K.OC E) (h : r ∉ v.asIdeal) :
    v.intValuation r = 1 :=
  le_antisymm (v.intValuation_le_one r) (not_lt.1 fun h' => h ((v.intValuation_lt_one_iff_mem r).1 h'))

lemma cO_not_mem (v : HeightOneSpectrum (Risch.GC.K.OC E)) {c : K} (hc : c ≠ 0) :
    algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C c) ∉ v.asIdeal := fun h =>
  v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.map _ (Polynomial.isUnit_C.2 (Ne.isUnit hc))))

/-- `x − (d² − 2) = (u − d)(u + d)`. -/
lemma x_factor (d : K) : algebraMap K[X] (Risch.GC.K.OC E) (X - Polynomial.C (d ^ 2 - 2)) =
    (uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d)) *
      (uO hE + algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d)) := psi_inj hE (by
  simp only [map_mul, map_sub, map_add, psi_alg, psi_u, X_comp, C_comp, s2, map_pow]
  simp only [Polynomial.C_ofNat]; ring)

/-- `y = x·u`. -/
lemma y_eq : Risch.GC.K.yOC E = algebraMap K[X] (Risch.GC.K.OC E) X * uO hE := psi_inj hE (by
  rw [map_mul, psi_y, psi_alg, psi_u, X_comp]; ring)

/-- `y − 21 = (u − 3)(u² + 3u + 7)`. -/
lemma y21_eq : Risch.GC.K.yOC E - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C 21) =
    (uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C 3)) *
      (uO hE ^ 2 + algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C 3) * uO hE +
        algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C 7)) := psi_inj hE (by
  simp only [map_mul, map_sub, map_add, map_pow, psi_y, psi_u, psi_C, s2]
  simp only [Polynomial.C_ofNat]; ring)

lemma psi_x : psi hE (algebraMap K[X] (Risch.GC.K.OC E) X) = X ^ 2 - 2 := by rw [psi_alg, X_comp]

lemma psi_u_sub (d : K) : psi hE (uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d)) = X - Polynomial.C d := by
  rw [map_sub, psi_u, psi_C]

lemma irr_u_sub (d : K) : Irreducible (psi hE (uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d))) := by
  rw [psi_u_sub]; exact irreducible_X_sub_C d

/-- A place containing `u − d` is `(u − d)`. -/
lemma eq_placeOf_u (v : HeightOneSpectrum (Risch.GC.K.OC E)) (d : K)
    (h : uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d) ∈ v.asIdeal) :
    v = placeOf hE _ (irr_u_sub hE d) :=
  HeightOneSpectrum.ext (asIdeal_eq_of_mem hE v _ (irr_u_sub hE d) h)

/-- `(u − d) ≠ (u − d')` for `d ≠ d'`. -/
lemma placeOf_u_ne {d d' : K} (h : d ≠ d') :
    placeOf hE _ (irr_u_sub hE d) ≠ placeOf hE _ (irr_u_sub hE d') := by
  intro he
  have h1 : uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d') ∈ (placeOf hE _ (irr_u_sub hE d)).asIdeal := by
    rw [he]; exact Ideal.mem_span_singleton_self _
  have h2 : uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d) ∈ (placeOf hE _ (irr_u_sub hE d)).asIdeal :=
    Ideal.mem_span_singleton_self _
  have h3 := Ideal.sub_mem _ h1 h2
  rw [show uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d') -
      (uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d)) =
      algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C (d - d')) by
    rw [Polynomial.C_sub, map_sub]; ring] at h3
  exact cO_not_mem hE _ (sub_ne_zero.2 h) h3

/-- At `(u − d)`, `x − (d² − 2)` has valuation `exp (−1)` when `d ≠ 0`. -/
lemma intVal_x_factor (d : K) (hd : d ≠ 0) :
    (placeOf hE _ (irr_u_sub hE d)).intValuation
      (algebraMap K[X] (Risch.GC.K.OC E) (X - Polynomial.C (d ^ 2 - 2))) = WithZero.exp (-1) := by
  rw [x_factor hE d, map_mul, intVal_placeOf]
  have hmem : uO hE + algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d) ∉
      (placeOf hE _ (irr_u_sub hE d)).asIdeal := by
    intro h1
    have h2 : uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d) ∈ (placeOf hE _ (irr_u_sub hE d)).asIdeal :=
      Ideal.mem_span_singleton_self _
    have h3 := Ideal.sub_mem _ h1 h2
    rw [show uO hE + algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d) -
        (uO hE - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C d)) =
        algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C (2 * d)) by
      rw [Polynomial.C_mul, map_mul, Polynomial.C_ofNat, map_ofNat]; ring] at h3
    exact cO_not_mem hE _ (mul_ne_zero two_ne_zero hd) h3
  rw [intVal_eq_one hE _ _ hmem, mul_one]

end Elements

/-! ### The curve `y² = x²(x + 2)` -/

section Concrete

open CompPoly

/-- `f = x²(x + 2)` (not squarefree). -/
def fQ : PQ := CPolynomial.X * CPolynomial.X * (CPolynomial.X + CPolynomial.C 2)

/-- `y² = x²(x + 2)`: ADR 0029's `⟨2, [−f, 0]⟩`. -/
def CQ : Curve := ⟨2, [-fQ, 0]⟩

lemma toPoly_fQ : CPolynomial.toPoly fQ = X * X * (X + Polynomial.C 2) := by
  simp only [fQ, CPolynomial.toPoly_mul, CPolynomial.toPoly_add, CPolynomial.X_toPoly, CPolynomial.C_toPoly]

lemma superF_CQ : Risch.G5.superF CQ = some fQ := by
  simp [Risch.G5.superF, CQ, Curve.Valid]

lemma irr_shape {K : Type} [Field K] (E : Curve K)
    (h : E.toPolyK = X ^ 2 - Polynomial.C (algebraMap K[X] (RatFunc K) (X ^ 2 * (X + 2)))) :
    Irreducible E.toPolyK := by
  rw [h]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have hg0 : (X ^ 2 * (X + 2) : K[X]) ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_zero] at this
    have h3 : (X ^ 2 * (X + 2) : K[X]).natDegree = 3 := by compute_degree!
    omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))] at hb
    exact hg0 hb
  have := congrArg RatFunc.intDegree hb
  rw [pow_two, RatFunc.intDegree_mul hb0 hb0, RatFunc.intDegree_polynomial] at this
  have h3 : (X ^ 2 * (X + 2) : K[X]).natDegree = 3 := by compute_degree!
  rw [h3] at this
  omega

lemma shape_CQ_toPolyK : CQ.toPolyK = X ^ 2 - Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 * (X + 2))) := by
  rw [Curve.toPolyK, Risch.G5.toPoly_of_superF CQ superF_CQ, toPoly_fQ]
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  congr 3
  simp only [Polynomial.C_ofNat]; ring

instance factCQ : Fact (Irreducible CQ.toPolyK) := ⟨irr_shape CQ shape_CQ_toPolyK⟩

lemma shapeQ : Shape CQ := shape_CQ_toPolyK

variable (K : Type) [Field K] [DecidableEq K] [CharZero K]

lemma toPoly_fK : CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom K) fQ) =
    X * X * (X + Polynomial.C 2) := by
  rw [CPolynomial.toPoly_mapRingHom, toPoly_fQ]
  simp [Polynomial.map_mul, Polynomial.map_add]

lemma shape_CK_toPolyK : (CQ.baseChange K).toPolyK =
    X ^ 2 - Polynomial.C (algebraMap K[X] (RatFunc K) (X ^ 2 * (X + 2))) := by
  rw [Curve.toPolyK, Risch.GC.toPoly_baseChange, Risch.G5.toPoly_of_superF CQ superF_CQ, toPoly_fQ]
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, coe_mapRingHom, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, eq_ratCast, Rat.cast_ofNat]
  rw [show (CQ.n) = 2 from rfl]
  simp only [Polynomial.C_ofNat]; ring_nf

instance factCK : Fact (Irreducible (CQ.baseChange K).toPolyK) := ⟨irr_shape _ (shape_CK_toPolyK K)⟩

lemma shapeK : Shape (CQ.baseChange K) := shape_CK_toPolyK K

end Concrete

/-! ### The field `K = ℚ(√2)` and an embedding into `ℚ_7` -/

section Field

/-- `ℚ[z]/(z² − 2)`. -/
def P₂ : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[-2, 0], 0⟩

lemma poly_P₂ : P₂.poly = X ^ 2 - Polynomial.C 2 := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, P₂]
  erw [Fin.sum_univ_two]
  simp
  ring

lemma rat_sq_ne_two (b : ℚ) : b ^ 2 ≠ 2 := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := congrArg (padicValRat 2) h
  rw [padicValRat.pow] at this
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
  rw [h2] at this
  omega

instance factP₂ : Fact (Irreducible P₂.poly) :=
  ⟨by rw [poly_P₂]; exact X_pow_sub_C_irreducible_of_prime Nat.prime_two rat_sq_ne_two⟩

local notation "KK" => Risch.NumField.NF P₂

/-- `θ = √2`. -/
noncomputable abbrev θ : KK := Risch.NumField.NF.gen

lemma θ_sq : θ ^ 2 = 2 := by
  apply (Risch.NumField.NF.equivAdjoinRoot P₂).injective
  rw [map_pow, Risch.NumField.equivAdjoinRoot_gen, map_ofNat]
  have h : (X ^ 2 - Polynomial.C 2 : ℚ[X]).eval₂ (AdjoinRoot.of P₂.poly) (AdjoinRoot.root P₂.poly) = 0 := by
    rw [← poly_P₂]; exact AdjoinRoot.eval₂_root _
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_ofNat] at h
  linear_combination h

lemma θ_ne_zero : θ ≠ 0 := fun h => by have := θ_sq; rw [h] at this; norm_num at this

lemma θ_ne_three : θ ≠ 3 := fun h => by have := θ_sq; rw [h] at this; norm_num at this

lemma negθ_ne_three : -θ ≠ 3 := fun h => by
  have := θ_sq; rw [show θ = -3 by linear_combination -h] at this; norm_num at this

lemma θ_ne_negθ : θ ≠ -θ := fun h => θ_ne_zero (by linear_combination h / 2)

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Hensel: `√2 ∈ ℚ_7` (`3² ≡ 2 mod 7`). -/
lemma exists_sqrt_two : ∃ ρ : ℚ_[7], ρ ^ 2 = 2 := by
  have h7 : ‖(7 : ℤ_[7])‖ < 1 := by
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := 7) 7).2 (by norm_num)
    exact_mod_cast this
  have h6 : ‖(6 : ℤ_[7])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := 7) 6).1 (by exact_mod_cast h)
    norm_num at this
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := 7) (R := ℤ_[7]) (F := (X ^ 2 - 2 : ℤ_[7][X])) (a := 3) (by
    simp only [map_sub, map_pow, aeval_X, map_ofNat, derivative_X_pow, derivative_ofNat,
      sub_zero, map_mul, Nat.cast_ofNat]
    norm_num
    rw [h6]; norm_num; exact h7)
  refine ⟨z, ?_⟩
  simp only [map_sub, map_pow, aeval_X, map_ofNat] at hz
  rw [sub_eq_zero] at hz
  exact_mod_cast congrArg (fun t : ℤ_[7] => (t : ℚ_[7])) hz

/-- An embedding `σ : ℚ(√2) →+* ℚ_7`. -/
noncomputable def σ₇ : KK →+* ℚ_[7] :=
  Risch.GC.K.nfSigma P₂ exists_sqrt_two.choose (by
    rw [poly_P₂]; simp [exists_sqrt_two.choose_spec])

end Field

/-! ### The places -/

section Places

local notation "KK" => Risch.NumField.NF P₂
local notation "CK" => CQ.baseChange KK
local notation "𝕂" => PadicAlgCl 7

/-- `x` in `OC`. -/
noncomputable abbrev xO {K : Type} [Field K] [DecidableEq K] [CharZero K] (E : Curve K)
    [Fact (Irreducible E.toPolyK)] : Risch.GC.K.OC E := algebraMap K[X] (Risch.GC.K.OC E) X

/-- A constant in `OC`. -/
noncomputable abbrev cO {K : Type} [Field K] [DecidableEq K] [CharZero K] (E : Curve K)
    [Fact (Irreducible E.toPolyK)] (c : K) : Risch.GC.K.OC E := algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C c)

lemma irr_xQ : Irreducible (psi shapeQ (xO CQ)) := by
  rw [psi_x, show (2 : ℚ[X]) = Polynomial.C 2 from (Polynomial.C_ofNat 2).symm]
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_two rat_sq_ne_two

/-- `P0`: the place of `C` over `x = 0` (degree 2, `(y/x)² = x + 2`). -/
noncomputable def P0 : HeightOneSpectrum (Risch.GC.K.OC CQ) := placeOf shapeQ (xO CQ) irr_xQ

/-- `P1`: the place of `C` at `(7, 21)` (`u = y/x = 3`). -/
noncomputable def P1 : HeightOneSpectrum (Risch.GC.K.OC CQ) := placeOf shapeQ _ (irr_u_sub shapeQ 3)

/-- The two places of `C_K` over `P0` (`u = ±θ`) and the one over `P1`. -/
noncomputable def Q1 : HeightOneSpectrum (Risch.GC.K.OC CK) := placeOf (shapeK KK) _ (irr_u_sub (shapeK KK) θ)
noncomputable def Q2 : HeightOneSpectrum (Risch.GC.K.OC CK) := placeOf (shapeK KK) _ (irr_u_sub (shapeK KK) (-θ))
noncomputable def Q3 : HeightOneSpectrum (Risch.GC.K.OC CK) := placeOf (shapeK KK) _ (irr_u_sub (shapeK KK) 3)

/-- `x = (u − d)(u + d)` when `d² = 2`. -/
lemma xO_factor {K : Type} [Field K] [DecidableEq K] [CharZero K] {E : Curve K} [Fact (Irreducible E.toPolyK)]
    (hE : Shape E) (d : K) (hd : d ^ 2 = 2) :
    xO E = (uO hE - cO E d) * (uO hE + cO E d) := by
  rw [← x_factor hE d, hd, sub_self, map_zero, sub_zero]

lemma xO_mem_Q1 : xO CK ∈ Q1.asIdeal := by
  rw [xO_factor (shapeK KK) θ θ_sq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

lemma xO_mem_Q2 : xO CK ∈ Q2.asIdeal := by
  rw [xO_factor (shapeK KK) (-θ) (by rw [neg_sq, θ_sq])]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

lemma u3_mem_Q3 : uO (shapeK KK) - cO CK 3 ∈ Q3.asIdeal := Ideal.mem_span_singleton_self _

lemma Q12 : Q1 ≠ Q2 := placeOf_u_ne _ θ_ne_negθ
lemma Q13 : Q1 ≠ Q3 := placeOf_u_ne _ θ_ne_three
lemma Q23 : Q2 ≠ Q3 := placeOf_u_ne _ negθ_ne_three

lemma P01 : P0 ≠ P1 := by
  intro h
  have h1 : xO CQ ∈ P1.asIdeal := by rw [← h]; exact Ideal.mem_span_singleton_self _
  have h2 : algebraMap ℚ[X] (Risch.GC.K.OC CQ) (X - Polynomial.C (3 ^ 2 - 2)) ∈ P1.asIdeal := by
    rw [x_factor shapeQ 3]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h3 := Ideal.sub_mem _ h1 h2
  rw [show xO CQ - algebraMap ℚ[X] (Risch.GC.K.OC CQ) (X - Polynomial.C (3 ^ 2 - 2)) = cO CQ 7 by
    rw [map_sub]; norm_num] at h3
  exact cO_not_mem shapeQ _ (by norm_num) h3

/-- The ℚ-divisor `D = P0 − P1`. -/
noncomputable def DQ : Risch.GC.Divisor CQ :=
  Finsupp.single (Sum.inl P0) 1 + Finsupp.single (Sum.inl P1) (-1)

end Places

/-! ### `divBC D = Q1 + Q2 − Q3` -/

section DivBC

local notation "KK" => Risch.NumField.NF P₂
local notation "CK" => CQ.baseChange KK

lemma coe_xO {K : Type} [Field K] [DecidableEq K] [CharZero K] {E : Curve K} [Fact (Irreducible E.toPolyK)]
    (hE : Shape E) : ((xO E : Risch.GC.K.OC E) : FF E) = xF E := by
  rw [Subalgebra.coe_algebraMap, xF_eq hE]

lemma coe_u3 {K : Type} [Field K] [DecidableEq K] [CharZero K] {E : Curve K} [Fact (Irreducible E.toPolyK)]
    (hE : Shape E) : ((uO hE - cO E 3 : Risch.GC.K.OC E) : FF E) = yF E / xF E - 3 := by
  rw [AddSubgroupClass.coe_sub, Subalgebra.coe_algebraMap, Polynomial.C_ofNat, map_ofNat]; rfl

lemma bc_x : Risch.AlgC.M2.bcMap KK CQ ((xO CQ : Risch.GC.K.OC CQ) : FF CQ) = ((xO CK : Risch.GC.K.OC CK) : FF CK) := by
  rw [coe_xO shapeQ, coe_xO (shapeK KK), Risch.AlgC.M2.bcMap_x]

lemma bc_u3 : Risch.AlgC.M2.bcMap KK CQ ((uO shapeQ - cO CQ 3 : Risch.GC.K.OC CQ) : FF CQ) =
    ((uO (shapeK KK) - cO CK 3 : Risch.GC.K.OC CK) : FF CK) := by
  rw [coe_u3 shapeQ, coe_u3 (shapeK KK), map_sub, map_div₀, Risch.AlgC.M2.bcMap_x, Risch.AlgC.M2.bcMap_y,
    map_ofNat]

lemma valQ (v : HeightOneSpectrum (Risch.GC.K.OC CQ)) (w : Risch.GC.K.OC CQ) :
    Risch.GC.Place.val CQ (.inl v) (w : FF CQ) = v.intValuation w :=
  HeightOneSpectrum.valuation_of_algebraMap _ _

lemma exp_pow_eq {e : ℕ} (h : WithZero.exp (-1 : ℤ) = WithZero.exp (-1 : ℤ) ^ e) : e = 1 := by
  rw [← WithZero.exp_nsmul, WithZero.exp_inj] at h
  simp only [smul_neg, nsmul_eq_mul, mul_one, neg_inj] at h
  exact_mod_cast h.symm

lemma intVal_x_Q (Q0 : HeightOneSpectrum (Risch.GC.K.OC CK)) (h : Q0 = Q1 ∨ Q0 = Q2) :
    Q0.intValuation (xO CK) = WithZero.exp (-1) := by
  rcases h with rfl | rfl
  · have := intVal_x_factor (shapeK KK) θ θ_ne_zero
    rwa [θ_sq, sub_self, map_zero, sub_zero] at this
  · have := intVal_x_factor (shapeK KK) (-θ) (neg_ne_zero.2 θ_ne_zero)
    rwa [neg_sq, θ_sq, sub_self, map_zero, sub_zero] at this

theorem divBC_DQ : Risch.AlgC.M2.divBC KK CQ DQ =
    Finsupp.single (Sum.inl Q1) 1 + Finsupp.single (Sum.inl Q2) 1 + Finsupp.single (Sum.inl Q3) (-1) := by
  ext Q
  obtain ⟨P, e, he, hlo⟩ := Risch.AlgC.M2.exists_place_over KK inferInstance CQ (Risch.AlgC.M2.bcMap KK CQ)
    (Risch.AlgC.M2.bcMap_x KK CQ) (Risch.AlgC.M2.bcMap_y KK CQ) Q
  rw [Risch.AlgC.M2.divBC_spec KK CQ _ (Risch.AlgC.M2.bcMap_x KK CQ) (Risch.AlgC.M2.bcMap_y KK CQ) DQ Q P e he hlo]
  have hx := hlo (xF CQ)
  rw [Risch.AlgC.M2.bcMap_x] at hx
  rcases Q with Q0 | w <;> rcases P with P' | w'
  · -- both finite
    have hx' := hlo ((xO CQ : Risch.GC.K.OC CQ) : FF CQ)
    rw [bc_x, val_eq_intVal, valQ] at hx'
    have hu' := hlo ((uO shapeQ - cO CQ 3 : Risch.GC.K.OC CQ) : FF CQ)
    rw [bc_u3, val_eq_intVal, valQ] at hu'
    have hlt : ∀ r : Risch.GC.K.OC CQ, P'.intValuation r ^ e < 1 → r ∈ P'.asIdeal := fun r h =>
      (P'.intValuation_lt_one_iff_mem r).1
        ((Risch.AlgC.M2.pow_lt_one_iff_of_le_one (P'.intValuation_le_one r) he).1 h)
    have hpow : ∀ (r : Risch.GC.K.OC CQ), r ∈ P'.asIdeal → P'.intValuation r ^ e < 1 := fun r h =>
      (Risch.AlgC.M2.pow_lt_one_iff_of_le_one (P'.intValuation_le_one r) he).2
        ((P'.intValuation_lt_one_iff_mem r).2 h)
    by_cases hxm : xO CK ∈ Q0.asIdeal
    · have hQ : Q0 = Q1 ∨ Q0 = Q2 := by
        rw [xO_factor (shapeK KK) θ θ_sq] at hxm
        rcases Q0.isPrime.mem_or_mem hxm with h | h
        · exact Or.inl (eq_placeOf_u (shapeK KK) Q0 θ h)
        · refine Or.inr (eq_placeOf_u (shapeK KK) Q0 (-θ) ?_)
          rwa [map_neg, map_neg, sub_neg_eq_add]
      have hP : P' = P0 := HeightOneSpectrum.ext (asIdeal_eq_of_mem shapeQ P' _ irr_xQ
        (hlt _ (by rw [← hx']; exact (Q0.intValuation_lt_one_iff_mem _).2 hxm)))
      subst hP
      have he1 : e = 1 := by
        have h1 := intVal_x_Q Q0 hQ
        rw [hx', P0, intVal_placeOf] at h1
        exact exp_pow_eq h1.symm
      subst he1
      rcases hQ with rfl | rfl
      · simp [DQ, P01, Q12, Q13]
      · simp [DQ, P01, Q12.symm, Q23]
    · by_cases hum : uO (shapeK KK) - cO CK 3 ∈ Q0.asIdeal
      · have hQ : Q0 = Q3 := eq_placeOf_u (shapeK KK) Q0 3 hum
        have hP : P' = P1 := eq_placeOf_u shapeQ P' 3
          (hlt _ (by rw [← hu']; exact (Q0.intValuation_lt_one_iff_mem _).2 hum))
        subst hP hQ
        have he1 : e = 1 := by
          have h1 : Q3.intValuation (uO (shapeK KK) - cO CK 3) = WithZero.exp (-1) := intVal_placeOf _ _ _
          rw [hu', P1, intVal_placeOf] at h1
          exact exp_pow_eq h1.symm
        subst he1
        simp [DQ, P01.symm, Q13.symm, Q23.symm]
      · have h0 : P' ≠ P0 := by
          rintro rfl
          exact hxm ((Q0.intValuation_lt_one_iff_mem _).1 (by
            rw [hx']; exact hpow _ (Ideal.mem_span_singleton_self _)))
        have h1 : P' ≠ P1 := by
          rintro rfl
          exact hum ((Q0.intValuation_lt_one_iff_mem _).1 (by
            rw [hu']; exact hpow _ (Ideal.mem_span_singleton_self _)))
        have hq1 : Q0 ≠ Q1 := by rintro rfl; exact hxm xO_mem_Q1
        have hq2 : Q0 ≠ Q2 := by rintro rfl; exact hxm xO_mem_Q2
        have hq3 : Q0 ≠ Q3 := by rintro rfl; exact hum u3_mem_Q3
        simp [DQ, Ne.symm h0, Ne.symm h1, Ne.symm hq1, Ne.symm hq2, Ne.symm hq3]
  · -- `Q` finite, `P` infinite
    exfalso
    have h1 := val_xF_le_one_K Q0
    rw [hx] at h1
    exact absurd h1 (not_le.2 (one_lt_pow₀ (Risch.AlgC.M2.one_lt_val_xF CQ w') (by omega)))
  · -- `Q` infinite, `P` finite
    exfalso
    have h1 := one_lt_val_xF_K w
    rw [hx] at h1
    exact absurd h1 (not_lt.2 (pow_le_one' (Risch.AlgC.M2.val_xF_le_one CQ P') e))
  · simp [DQ]

end DivBC

/-! ### The reductions -/

section Reductions

local notation "KK" => Risch.NumField.NF P₂
local notation "CK" => CQ.baseChange KK
local notation "𝕂" => PadicAlgCl 7

lemma norm_seven : ‖(7 : 𝕂)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[7] 𝕂 7)‖ = ‖(7 : ℚ_[7])‖ := norm_algebraMap' 𝕂 (7 : ℚ_[7])
  rw [map_ofNat] at h
  rw [h]
  have := Padic.norm_p (p := 7)
  push_cast at this
  rw [this]; norm_num

lemma norm_twentyone : ‖(21 : 𝕂)‖ < 1 := by
  have h3 : ‖(3 : 𝕂)‖ ≤ 1 := by
    have h : ‖(algebraMap ℚ_[7] 𝕂 3)‖ = ‖(3 : ℚ_[7])‖ := norm_algebraMap' 𝕂 (3 : ℚ_[7])
    rw [map_ofNat] at h
    rw [h]
    exact_mod_cast Padic.norm_int_le_one (p := 7) 3
  rw [show (21 : 𝕂) = 3 * 7 by norm_num, norm_mul]
  calc ‖(3 : 𝕂)‖ * ‖(7 : 𝕂)‖ ≤ 1 * ‖(7 : 𝕂)‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact norm_seven

/-- Both points reduce to `(0̄, 0̄)`. -/
lemma redPt_zero {K : Type} [Field K] [DecidableEq K] [CharZero K] (σ₀ : K →+* ℚ_[7]) :
    G5.redPt (some (Risch.G5.K.embσ σ₀ 0, Risch.G5.K.embσ σ₀ 0)) =
      some (Risch.JacK.rd (0 : 𝕂), Risch.JacK.rd (0 : 𝕂)) := by
  rw [map_zero, G5.redPt, if_pos (by rw [norm_zero]; exact zero_le_one)]

lemma redPt_seven {K : Type} [Field K] [DecidableEq K] [CharZero K] (σ₀ : K →+* ℚ_[7]) :
    G5.redPt (some (Risch.G5.K.embσ σ₀ 7, Risch.G5.K.embσ σ₀ 21)) =
      some (Risch.JacK.rd (0 : 𝕂), Risch.JacK.rd (0 : 𝕂)) := by
  rw [map_ofNat, map_ofNat, G5.redPt, if_pos norm_seven.le,
    (Risch.JacK.rd_eq_iff norm_seven.le (by rw [norm_zero]; exact zero_le_one)).2 (by rw [sub_zero]; exact norm_seven),
    (Risch.JacK.rd_eq_iff norm_twentyone.le (by rw [norm_zero]; exact zero_le_one)).2
      (by rw [sub_zero]; exact norm_twentyone)]

lemma redDivσ_single {K : Type} [Field K] [DecidableEq K] [CharZero K] (σ₀ : K →+* ℚ_[7]) (E : Curve K)
    [Fact (Irreducible E.toPolyK)] (f : Poly K) (Q : Risch.GC.K.Place E) (m : ℤ) :
    Risch.G5.K.redDivσ σ₀ E f (Finsupp.single Q m) = m • Risch.G5.K.ptsRedσ σ₀ E f Q := by
  unfold Risch.G5.K.redDivσ
  exact Finsupp.sum_single_index (zero_smul _ _)

/-- The point `(0̄, 0̄)`. -/
noncomputable abbrev pt0 : G5.PtK (Valued.ResidueField 𝕂) := some (Risch.JacK.rd (0 : 𝕂), Risch.JacK.rd (0 : 𝕂))

lemma pts_P0 : Risch.G5.K.ptsRedσ (algebraMap ℚ ℚ_[7]) CQ fQ (.inl P0) = Finsupp.single pt0 1 := by
  rw [ptsRedσ_eq _ fQ rfl P0 0 0 (by rw [toPoly_fQ]; simp) (by
      simp only [map_zero, sub_zero]; exact Ideal.mem_span_singleton_self _)
    (by simp only [map_zero, sub_zero]; rw [y_eq shapeQ]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)),
    redPt_zero]

lemma mem_x7 {K : Type} [Field K] [DecidableEq K] [CharZero K] {E : Curve K} [Fact (Irreducible E.toPolyK)]
    (hE : Shape E) : algebraMap K[X] (Risch.GC.K.OC E) (X - Polynomial.C 7) ∈
      (placeOf hE _ (irr_u_sub hE 3)).asIdeal := by
  rw [show (7 : K) = 3 ^ 2 - 2 by norm_num, x_factor hE 3]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

lemma mem_y21 {K : Type} [Field K] [DecidableEq K] [CharZero K] {E : Curve K} [Fact (Irreducible E.toPolyK)]
    (hE : Shape E) : Risch.GC.K.yOC E - algebraMap K[X] (Risch.GC.K.OC E) (Polynomial.C 21) ∈
      (placeOf hE _ (irr_u_sub hE 3)).asIdeal := by
  rw [y21_eq hE]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

lemma pts_P1 : Risch.G5.K.ptsRedσ (algebraMap ℚ ℚ_[7]) CQ fQ (.inl P1) = Finsupp.single pt0 1 := by
  rw [ptsRedσ_eq _ fQ rfl P1 7 21 (by rw [toPoly_fQ]; simp; norm_num) (mem_x7 shapeQ) (mem_y21 shapeQ),
    redPt_seven]

/-- Over ℚ the reduction of `D` is `0`: both places reduce to `(0̄, 0̄)`. -/
theorem redDiv_DQ : G5.redDiv (p := 7) CQ fQ DQ = 0 := by
  rw [← Risch.K0.G5C.redDivσ_eq]
  have h := Risch.G5.K.redDivσ_add (algebraMap ℚ ℚ_[7]) CQ fQ
    (Finsupp.single (Sum.inl P0 : Risch.GC.K.Place CQ) 1) (Finsupp.single (Sum.inl P1 : Risch.GC.K.Place CQ) (-1))
  rw [redDivσ_single, redDivσ_single, pts_P0, pts_P1] at h
  exact h.trans (by simp)

/-- Over `K` it is `(0̄, 0̄)` (`Q1` and `Q2` both carry the point `(0, 0)`). -/
theorem redDivσ_divBC (σ : KK →+* ℚ_[7]) :
    Risch.G5.K.redDivσ σ CK (CompPoly.CPolynomial.mapRingHom (Rat.castHom KK) fQ)
      (Risch.AlgC.M2.divBC KK CQ DQ) = Finsupp.single pt0 1 := by
  have hs0 : (0 : KK) ^ 2 = (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.mapRingHom (Rat.castHom KK) fQ)).eval 0 := by
    rw [toPoly_fK]; simp
  have hs7 : (21 : KK) ^ 2 = (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.mapRingHom (Rat.castHom KK) fQ)).eval 7 := by
    rw [toPoly_fK]; simp; norm_num
  have hy0 : ∀ v : HeightOneSpectrum (Risch.GC.K.OC CK), xO CK ∈ v.asIdeal →
      Risch.GC.K.yOC CK - algebraMap KK[X] (Risch.GC.K.OC CK) (Polynomial.C 0) ∈ v.asIdeal := fun v h => by
    simp only [map_zero, sub_zero]; rw [y_eq (shapeK KK)]; exact Ideal.mul_mem_right _ _ h
  have hx0 : ∀ v : HeightOneSpectrum (Risch.GC.K.OC CK), xO CK ∈ v.asIdeal →
      algebraMap KK[X] (Risch.GC.K.OC CK) (X - Polynomial.C 0) ∈ v.asIdeal := fun v h => by
    simp only [map_zero, sub_zero]; exact h
  rw [divBC_DQ, Risch.G5.K.redDivσ_add, Risch.G5.K.redDivσ_add, redDivσ_single, redDivσ_single, redDivσ_single,
    ptsRedσ_eq σ _ rfl Q1 0 0 hs0 (hx0 _ xO_mem_Q1) (hy0 _ xO_mem_Q1),
    ptsRedσ_eq σ _ rfl Q2 0 0 hs0 (hx0 _ xO_mem_Q2) (hy0 _ xO_mem_Q2),
    ptsRedσ_eq σ _ rfl Q3 7 21 hs7 (mem_x7 (shapeK KK)) (mem_y21 (shapeK KK)), redPt_zero, redPt_seven]
  simp

end Reductions

/-! ### The unamended B3 and its refutation -/

section Statement

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2

/-- ADR 0058 part A's B3 `redEq_baseChange` as first signed (without `h : superM1 C = true`),
quantified over its parameters. -/
def UnamendedB3 : Prop :=
  ∀ (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (f : PQ)
    (_hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : Risch.NumField.NF P →+* ℚ_[p])
    (D : Divisor C) (N : ℕ)
    (_hred : LinEqK C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0),
    LinEqK (C.baseChange (Risch.NumField.NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ (C.baseChange (Risch.NumField.NF P))
        (CPolynomial.mapRingHom (Rat.castHom _) f) (divBC (Risch.NumField.NF P) C D)) 0

end Statement

/-- **The unamended B3 is false**: `y² = x²(x + 2)`, `K = ℚ(√2)`, `p = 7`, `D = P0 − P1`, `N = 1`. -/
theorem unamended_false : ¬ UnamendedB3 := by
  classical
  intro H
  have hred : G5.LinEqK CQ.n (G5.redPoly (p := 7) (CompPoly.CPolynomial.toPoly fQ))
      ((1 : ℕ) • G5.redDiv (p := 7) CQ fQ DQ) 0 := by
    rw [redDiv_DQ, smul_zero]; exact linEqK_zero_zero _ _
  obtain ⟨b, q, hpq⟩ := H P₂ CQ fQ superF_CQ σ₇ DQ 1 hred
  rw [one_smul, sub_zero, redDivσ_divBC] at hpq
  have h2 : (((CQ.baseChange (Risch.NumField.NF P₂)).n : ℕ) : Valued.ResidueField (PadicAlgCl 7)) ≠ 0 := by
    show ((2 : ℕ) : Valued.ResidueField (PadicAlgCl 7)) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff _ 7]; norm_num
  exact not_prinK_single _ h2 _ _ _ b q hpq

/-- The amended B3 does not apply: `superM1` asks `f` squarefree, and `x² ∣ x²(x + 2)`. -/
theorem not_superM1_CQ : Risch.AlgC.M1.superM1 CQ ≠ true := by
  intro h
  obtain ⟨f, hf, hsq⟩ := Risch.AlgC.M1.squarefree_of_superM1 h
  rw [superF_CQ, Option.some.injEq] at hf
  subst hf
  rw [toPoly_fQ] at hsq
  exact Polynomial.not_isUnit_X (hsq X ⟨X + Polynomial.C 2, rfl⟩)

end Adr58AS3B3Counter
