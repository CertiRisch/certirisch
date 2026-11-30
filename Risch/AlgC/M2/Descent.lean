import Risch.AlgC.M2.PlaceOver

/-!
# ADR 0058 part A: M2-S7 `principal_of_baseChange` (descent of principality, ℚ ← `K`)

Route (i), components and constants, for any number field `K` (`FiniteDimensional ℚ K`):

* `ds_rat_span`, `ds_rat_indep`: a `ℚ`-basis `e` of `K` spans `K(x)` over `ℚ(x)`, freely.
* `ds_ff_span`, `ds_ff_indep`: the same for `FF D'` over `FF C'` through `ψ` (`ψ = bcMap`, and
  `ψ = bcMapInf` on the charts at infinity), so `e` is an `FF C'`-basis of `FF D'`.
* `ds_trace_const`, `ds_trace_coord`: `Tr_{FF D'/FF C'}` restricts to `Tr_{K/ℚ}` on `K`; the
  coordinates of `Σⱼ eⱼ ψ(cⱼ)` are traces against the trace-dual basis.
* `ds_trace_int`, `ds_trace_le`, `ds_comp_bound` (M1's `cl_fin`/`cl_inf`): a component of an element
  with order `≥ n·m` at every place over `v` (index `n`) has order `≥ m` at `v`. Multiply by
  `ψ(t)^N` (`t ∉ v`, vanishing under the other poles) to land in `OC D'`; integral elements have
  integral traces.
* `ds_exists_over`: every place of `C` has a place of the base change over it (lying over).
* `ds_isAlgebraic`, `ds_val_eq_one`: a nonzero function over `K` without poles is algebraic over
  `K` (minimal polynomial over `K(x)` with coefficients in `K[x] ∩ K[1/x]`), so has no zeros.
* `ds_principal`: write `b` (with `div b = divBC D`) as `Σⱼ eⱼ·bcMap(cⱼ)`; every `cⱼ` has
  `div cⱼ ≥ D`; for `cⱼ ≠ 0`, `bcMap(cⱼ)/b` has no poles, hence no zeros, and a place over each `P`
  gives `div cⱼ = D`. **M2-S7** is `ds_principal` at `K = NF P`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Rat

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)

/-- `K[X]` is integral over `ℚ[X]` (`K` algebraic). -/
lemma ds_polyIntegral (hK : Algebra.IsAlgebraic ℚ K) :
    letI : Algebra ℚ[X] K[X] := (mapRingHom (Rat.castHom K)).toAlgebra
    Algebra.IsIntegral ℚ[X] K[X] := by
  letI : Algebra ℚ[X] K[X] := (mapRingHom (Rat.castHom K)).toAlgebra
  have hC : ∀ k : K, IsIntegral ℚ[X] (Polynomial.C k) := by
    intro k
    have hk : IsIntegral ℚ k := (hK.isAlgebraic k).isIntegral
    exact IsIntegral.map_of_comp_eq (Polynomial.C : ℚ →+* ℚ[X]) (Polynomial.C : K →+* K[X])
      (Subsingleton.elim _ _) hk
  have hX : IsIntegral ℚ[X] (X : K[X]) := by
    have h := isIntegral_algebraMap (R := ℚ[X]) (A := K[X]) (x := X)
    rwa [RingHom.algebraMap_toAlgebra, coe_mapRingHom, Polynomial.map_X] at h
  exact ⟨fun p => by
    induction p using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hp.add hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact h.mul hX⟩

/-- A nonzero `q ∈ K[X]` divides some nonzero `c ∈ ℚ[X]`. -/
lemma ds_dvd_rat (hK : Algebra.IsAlgebraic ℚ K) (q : K[X]) (hq : q ≠ 0) :
    ∃ c : ℚ[X], c ≠ 0 ∧ q ∣ c.map (Rat.castHom K) := by
  letI : Algebra ℚ[X] K[X] := (mapRingHom (Rat.castHom K)).toAlgebra
  haveI := ds_polyIntegral hK
  have hI : Ideal.span {q} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hq
  have hne := Ideal.under_ne_bot_of_integral_mem hq (Ideal.mem_span_singleton_self q)
    (Algebra.IsIntegral.isIntegral (R := ℚ[X]) q)
  obtain ⟨c, hc, hc0⟩ := (Ideal.under ℚ[X] (Ideal.span {q})).ne_bot_iff.mp hne
  refine ⟨c, hc0, ?_⟩
  rw [Ideal.mem_under, Ideal.mem_span_singleton] at hc
  exact hc

/-- Coordinates of a polynomial over `K` in a `ℚ`-basis. -/
noncomputable def ds_polyCoord (p : K[X]) (j : ι) : ℚ[X] :=
  ∑ m ∈ p.support, Polynomial.C (e.repr (p.coeff m) j) * X ^ m

lemma ds_polyCoord_coeff (p : K[X]) (j : ι) (m : ℕ) :
    (ds_polyCoord e p j).coeff m = e.repr (p.coeff m) j := by
  simp only [ds_polyCoord, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq p.support m]
  split_ifs with hm
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hm, map_zero]; rfl

lemma ds_polyCoord_sum (p : K[X]) :
    p = ∑ j, Polynomial.C (e j) * (ds_polyCoord e p j).map (Rat.castHom K) := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, ds_polyCoord_coeff]
  conv_lhs => rw [← e.sum_repr (p.coeff m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm]; rfl

/-- **`K(x)` is spanned by `K` over `ℚ(x)`.** -/
lemma ds_rat_span (hK : Algebra.IsAlgebraic ℚ K) (r : RatFunc K) :
    ∃ s : ι → RatFunc ℚ, r = ∑ j, algebraMap K (RatFunc K) (e j) * ratBC K (s j) := by
  obtain ⟨c, hc0, q', hq'⟩ := ds_dvd_rat hK r.denom (RatFunc.denom_ne_zero r)
  have hcK : c.map (Rat.castHom K) ≠ 0 := (Polynomial.map_ne_zero_iff (Rat.castHom K).injective).2 hc0
  refine ⟨fun j => algebraMap ℚ[X] (RatFunc ℚ) (ds_polyCoord e (r.num * q') j) /
    algebraMap ℚ[X] (RatFunc ℚ) c, ?_⟩
  have hden : algebraMap K[X] (RatFunc K) (c.map (Rat.castHom K)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hcK
  simp only [map_div₀, ratBC_algebraMap]
  have : ∀ j, algebraMap K (RatFunc K) (e j) *
      (algebraMap K[X] (RatFunc K) ((ds_polyCoord e (r.num * q') j).map (Rat.castHom K)) /
        algebraMap K[X] (RatFunc K) (c.map (Rat.castHom K))) =
      algebraMap K[X] (RatFunc K) (Polynomial.C (e j) *
        (ds_polyCoord e (r.num * q') j).map (Rat.castHom K)) /
        algebraMap K[X] (RatFunc K) (c.map (Rat.castHom K)) := fun j => by
    rw [map_mul, mul_div_assoc, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  simp_rw [this, ← Finset.sum_div, ← map_sum, ← ds_polyCoord_sum]
  have hq0 : q' ≠ 0 := by rintro rfl; rw [mul_zero] at hq'; exact hcK hq'
  rw [hq', map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hq0),
    RatFunc.num_div_denom]

/-- **`K` is linearly independent over `ℚ(x)`** in `K(x)`. -/
lemma ds_rat_indep (s : ι → RatFunc ℚ)
    (h : ∑ j, algebraMap K (RatFunc K) (e j) * ratBC K (s j) = 0) : ∀ j, s j = 0 := by
  classical
  set c : ℚ[X] := ∏ j, (s j).denom with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => RatFunc.denom_ne_zero _
  have hP : ∀ j, ∃ P : ℚ[X], s j * algebraMap ℚ[X] (RatFunc ℚ) c = algebraMap ℚ[X] (RatFunc ℚ) P := by
    intro j
    refine ⟨(s j).num * ∏ i ∈ Finset.univ.erase j, (s i).denom, ?_⟩
    rw [hc, ← Finset.mul_prod_erase Finset.univ (fun i => (s i).denom) (Finset.mem_univ j),
      map_mul, map_mul, ← mul_assoc]
    congr 1
    have hd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (s j))
    nth_rewrite 1 [← RatFunc.num_div_denom (s j)]
    rw [div_mul_cancel₀ _ hd]
  choose P hP using hP
  have hsum : algebraMap K[X] (RatFunc K) (∑ j, Polynomial.C (e j) * (P j).map (Rat.castHom K)) = 0 := by
    have := congrArg (· * ratBC K (algebraMap ℚ[X] (RatFunc ℚ) c)) h
    simp only [zero_mul, Finset.sum_mul] at this
    rw [← this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← map_mul, hP, ratBC_algebraMap, map_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
  rw [map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))] at hsum
  have hPz : ∀ j, P j = 0 := by
    intro j
    ext m
    have hm := congrArg (fun p => p.coeff m) hsum
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero] at hm
    have hli := Fintype.linearIndependent_iff.1 e.linearIndependent (fun i => (P i).coeff m)
      (by
        rw [← hm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, mul_comm]; rfl)
    rw [hli j, Polynomial.coeff_zero]
  intro j
  have := hP j
  rw [hPz j, map_zero] at this
  have hcne : algebraMap ℚ[X] (RatFunc ℚ) c ≠ 0 := RatFunc.algebraMap_ne_zero hc0
  exact (mul_eq_zero.1 this).resolve_right hcne

end Rat

section TraceGen

variable {K : Type} [Field K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)
variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E] [Algebra F E] (κ : K →+* E)
  (hli : LinearIndependent F (fun j => κ (e j)))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => κ (e j)))

lemma ds_kappa_smul (q : ℚ) (x : K) : κ (q • x) = algebraMap F E (q : F) * κ x := by
  rw [Rat.smul_def, map_mul, map_ratCast, map_ratCast]

include hli hsp in
/-- The trace of a constant: `Tr_{E/F}(κ x) = Tr_{K/ℚ}(x)`. -/
lemma ds_trace_const (x : K) : Algebra.trace F E (κ x) = ((Algebra.trace ℚ K x : ℚ) : F) := by
  rw [Algebra.trace_eq_matrix_trace (Module.Basis.mk hli hsp), Algebra.trace_eq_matrix_trace e,
    Matrix.trace, Matrix.trace, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.mk_apply]
  have h : κ x * κ (e i) = ∑ k, ((e.repr (x * e i) k : ℚ) : F) • (Module.Basis.mk hli hsp) k := by
    rw [← map_mul]
    conv_lhs => rw [← e.sum_repr (x * e i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Module.Basis.mk_apply, ds_kappa_smul (F := F) κ, Algebra.smul_def]
  rw [h, Module.Basis.repr_sum_self]

include hli hsp in
/-- **Coordinates by traces**: against the trace-dual basis. -/
lemma ds_trace_coord [FiniteDimensional ℚ K] (c : ι → F) (i : ι) :
    Algebra.trace F E (κ ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) e i) *
      ∑ j, κ (e j) * algebraMap F E (c j)) = c i := by
  rw [Finset.mul_sum, map_sum]
  have h : ∀ j, Algebra.trace F E (κ ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) e i) *
      (κ (e j) * algebraMap F E (c j))) = if j = i then c i else 0 := by
    intro j
    rw [← mul_assoc, ← map_mul, mul_comm, ← Algebra.smul_def, LinearMap.map_smul,
      ds_trace_const e κ hli hsp, ← Algebra.traceForm_apply,
      LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul]
    split_ifs with hj
    · subst hj; simp
    · simp
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ i))]

end TraceGen

section FF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)
variable {C' : Curve} [Fact (Irreducible C'.toPolyK)] {D' : Curve K} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C' →+* FF D')

lemma ds_psi_mk
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (g : (RatFunc ℚ)[X]) :
    ψ (AdjoinRoot.mk C'.toPolyK g) = AdjoinRoot.mk D'.toPolyK (g.map (ratBC K)) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, aeval_def, aeval_def, Polynomial.hom_eval₂,
    eval₂_map]
  rw [show yF C' = AdjoinRoot.root C'.toPolyK from rfl, show yF D' = AdjoinRoot.root D'.toPolyK from rfl] at hy
  rw [hy]
  congr 1
  exact RingHom.ext fun r => by rw [RingHom.comp_apply, RingHom.comp_apply]; exact hψ r

/-- Every element of `FF D'` is `Σⱼ eⱼ · ψ(cⱼ)`. -/
lemma ds_ff_span (hK : Algebra.IsAlgebraic ℚ K)
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (z : FF D') :
    ∃ c : ι → FF C', z = ∑ j, algebraMap K (FF D') (e j) * ψ (c j) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  choose s hs using fun k => ds_rat_span e hK (g.coeff k)
  refine ⟨fun j => AdjoinRoot.mk C'.toPolyK
    (∑ k ∈ Finset.range (g.natDegree + 1), Polynomial.C (s k j) * X ^ k), ?_⟩
  simp_rw [ds_psi_mk ψ hψ hy, IsScalarTower.algebraMap_apply K (RatFunc K) (FF D'),
    AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul, ← map_sum]
  congr 1
  ext m
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hm : m ≤ g.natDegree
  · have hm' : m < g.natDegree + 1 := Nat.lt_succ_of_le hm
    rw [hs m]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true hm')]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hm)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hm (Nat.lt_succ_iff.1 h)))]

/-- The `eⱼ` are linearly independent over `FF C'` (through `ψ`). -/
lemma ds_ff_indep
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (c : ι → FF C') (h : ∑ j, algebraMap K (FF D') (e j) * ψ (c j) = 0) : ∀ j, c j = 0 := by
  have hf0 : C'.toPolyK ≠ 0 := (Fact.out : Irreducible C'.toPolyK).ne_zero
  choose g hg using fun j => AdjoinRoot.mk_surjective (c j)
  have hh : ∀ j, AdjoinRoot.mk C'.toPolyK (g j % C'.toPolyK) = c j := fun j => by
    rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul,
      sub_zero, hg]
  set G : (RatFunc K)[X] := ∑ j, Polynomial.C (algebraMap K (RatFunc K) (e j)) *
    (g j % C'.toPolyK).map (ratBC K) with hGdef
  have hG : AdjoinRoot.mk D'.toPolyK G = 0 := by
    rw [← h, hGdef, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← ds_psi_mk ψ hψ hy, hh, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]
  have hdegf : D'.toPolyK.degree = C'.toPolyK.degree := by
    rw [hpoly]; exact Polynomial.degree_map_eq_of_injective (ratBC K).injective _
  have hbot : (⊥ : WithBot ℕ) < C'.toPolyK.degree := by
    rw [bot_lt_iff_ne_bot, Ne, Polynomial.degree_eq_bot]; exact hf0
  have hGdeg : G.degree < D'.toPolyK.degree := by
    rw [hdegf]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).2 fun j _ => ?_)
    have he0 : algebraMap K (RatFunc K) (e j) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).2 (e.ne_zero j)
    rw [Polynomial.degree_C_mul he0, Polynomial.degree_map_eq_of_injective (ratBC K).injective]
    exact Polynomial.degree_mod_lt _ hf0
  have hG0 : G = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.1 hG) hGdeg
  have hcoef : ∀ m j, (g j % C'.toPolyK).coeff m = 0 := by
    intro m
    refine ds_rat_indep e (fun j => (g j % C'.toPolyK).coeff m) ?_
    have := congrArg (fun p => p.coeff m) hG0
    simp only [hGdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero] at this
    exact this
  intro j
  rw [← hh j]
  have : g j % C'.toPolyK = 0 := Polynomial.ext fun m => by rw [hcoef m j, Polynomial.coeff_zero]
  rw [this, map_zero]

end FF

section Local

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [FiniteDimensional ℚ K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ K)
variable {C' : Curve} [Fact (Irreducible C'.toPolyK)] {D' : Curve K} [Fact (Irreducible D'.toPolyK)]
  (ψ : FF C' →+* FF D')

lemma ds_charZero (C' : Curve) [Fact (Irreducible C'.toPolyK)] : CharZero (FF C') :=
  charZero_of_injective_algebraMap (algebraMap ℚ (FF C')).injective

lemma ds_charZeroK (D' : Curve K) [Fact (Irreducible D'.toPolyK)] : CharZero (FF D') :=
  charZero_of_injective_algebraMap (algebraMap K (FF D')).injective

lemma ds_hli
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K)) :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    LinearIndependent (FF C') (fun j => algebraMap K (FF D') (e j)) := by
  letI : Algebra (FF C') (FF D') := ψ.toAlgebra
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine ds_ff_indep e ψ hψ hy hpoly g ?_
  rw [← hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm]; rfl

lemma ds_hsp
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    ⊤ ≤ Submodule.span (FF C') (Set.range fun j => algebraMap K (FF D') (e j)) := by
  letI : Algebra (FF C') (FF D') := ψ.toAlgebra
  rintro z -
  obtain ⟨c, rfl⟩ := ds_ff_span e ψ (Algebra.IsAlgebraic.of_finite ℚ K) hψ hy z
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_comm, show ψ (c j) = algebraMap (FF C') (FF D') (c j) from rfl, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The trace of an element integral over `K[x]` has no pole at a finite place. -/
lemma ds_trace_int
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (v : HeightOneSpectrum (OC C')) (u : FF D') (huK : IsIntegral K[X] u) :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    v.valuation (FF C') (Algebra.trace (FF C') (FF D') u) ≤ 1 := by
  letI : Algebra (FF C') (FF D') := ψ.toAlgebra
  have hK : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  haveI : FiniteDimensional (FF C') (FF D') :=
    Module.Finite.of_basis (Module.Basis.mk (ds_hli (Module.finBasis ℚ K) ψ hψ hy hpoly)
      (ds_hsp (Module.finBasis ℚ K) ψ hψ hy))
  have hcomp := un_comp_eq C' D' ψ hψ
  let algQD : Algebra ℚ[X] (FF D') :=
    ((algebraMap (FF C') (FF D')).comp (algebraMap ℚ[X] (FF C'))).toAlgebra
  let algQK : Algebra ℚ[X] K[X] := (mapRingHom (Rat.castHom K)).toAlgebra
  have htow2 : @IsScalarTower ℚ[X] (FF C') (FF D') _ _ algQD.toSMul :=
    @IsScalarTower.of_algebraMap_eq ℚ[X] (FF C') (FF D') _ _ _ _ _ algQD (fun _ => rfl)
  have htow : @IsScalarTower ℚ[X] K[X] (FF D') algQK.toSMul _ algQD.toSMul :=
    @IsScalarTower.of_algebraMap_eq ℚ[X] K[X] (FF D') _ _ _ algQK _ algQD (fun p => by
      have := RingHom.congr_fun hcomp p
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this.symm)
  have hint : @Algebra.IsIntegral ℚ[X] K[X] _ _ algQK := ds_polyIntegral hK
  have huQ : @IsIntegral ℚ[X] (FF D') _ _ algQD u :=
    @isIntegral_trans ℚ[X] K[X] (FF D') _ _ _ _ algQD algQK htow hint u huK
  have htr : IsIntegral ℚ[X] (Algebra.trace (FF C') (FF D') u) :=
    @Algebra.isIntegral_trace ℚ[X] _ (FF C') _ (FF D') _ _ _ algQD htow2 _ u huQ
  have hmem : Algebra.trace (FF C') (FF D') u ∈ OC C' := by
    rw [mem_integralClosure_iff]
    exact htr
  have h := v.valuation_le_one (K := FF C') (⟨_, hmem⟩ : OC C')
  exact h

/-- **The trace bound at a place** (the local step): if `z` has no pole at any place over `v`, its
trace has no pole at `v`. Multiply by `ψ(t)^N`, `t ∉ v` vanishing at the places under the poles of
`z`, to land in `OC D'`; integral elements have integral traces. -/
lemma ds_trace_le
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (v : HeightOneSpectrum (OC C')) (z : FF D')
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C', Q.valuation (FF D') (ψ a) = v.valuation (FF C') a ^ n) →
      Q.valuation (FF D') z ≤ 1) :
    letI : Algebra (FF C') (FF D') := ψ.toAlgebra
    v.valuation (FF C') (Algebra.trace (FF C') (FF D') z) ≤ 1 := by
  classical
  haveI : IsFractionRing (OC C') (FF C') := inferInstance
  haveI : IsFractionRing (Risch.GC.K.OC D') (FF D') := inferInstance
  letI : Algebra (FF C') (FF D') := ψ.toAlgebra
  have hK : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, map_zero]; exact zero_le
  have hfin : {Q : HeightOneSpectrum (Risch.GC.K.OC D') | Q.valuation (FF D') z ≠ 1}.Finite :=
    ((finite_val_ne_one D' hz0).preimage Sum.inl_injective.injOn).subset (fun Q hQ => hQ)
  have hs : ∀ Q : HeightOneSpectrum (Risch.GC.K.OC D'), ∃ s : OC C', s ∉ v.asIdeal ∧
      (1 < Q.valuation (FF D') z →
        Q.valuation (FF D') (ψ (algebraMap (OC C') (FF C') s)) ≤ WithZero.exp (-1)) := by
    intro Q
    by_cases hQ : 1 < Q.valuation (FF D') z
    · obtain ⟨P, n, hn, hmem, hval⟩ := exists_under hK C' D' ψ hψ Q
      have hPv : P ≠ v := by
        rintro rfl
        exact absurd (hz Q n hn hval) (not_le.2 hQ)
      have hle : ¬ P.asIdeal ≤ v.asIdeal := fun hle =>
        hPv (HeightOneSpectrum.ext (P.isMaximal.eq_of_le v.isPrime.ne_top hle))
      obtain ⟨s, hsP, hsv⟩ := Set.not_subset.1 hle
      exact ⟨s, hsv, fun _ => Risch.GC.K.le_exp_neg_one_of_lt_one ((hmem s).1 hsP)⟩
    · exact ⟨1, fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), fun h => absurd h hQ⟩
  choose s hsv hsQ using hs
  set S := hfin.toFinset with hS
  set t : OC C' := ∏ Q ∈ S, s Q with ht
  set N : ℕ := ∑ Q ∈ S, (WithZero.log (Q.valuation (FF D') z)).toNat with hN
  clear_value N t S
  have hcomp := un_comp_eq C' D' ψ hψ
  have hle1 : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (a : OC C'),
      Q.valuation (FF D') (ψ (algebraMap (OC C') (FF C') a)) ≤ 1 := fun Q a =>
    Q.valuation_le_one (K := FF D') (⟨_, un_mem C' D' ψ hcomp a⟩ : Risch.GC.K.OC D')
  set u := ψ (algebraMap (OC C') (FF C') t) ^ N * z with hu
  clear_value u
  have hu1 : ∀ Q : HeightOneSpectrum (Risch.GC.K.OC D'), Q.valuation (FF D') u ≤ 1 := by
    intro Q
    rw [hu, map_mul, map_pow]
    by_cases hQ : 1 < Q.valuation (FF D') z
    · have hQS : Q ∈ S := by
        rw [hS, Set.Finite.mem_toFinset]; exact ne_of_gt hQ
      have hpt : Q.valuation (FF D') (ψ (algebraMap (OC C') (FF C') t)) ≤ WithZero.exp (-1) := by
        rw [ht, map_prod, map_prod, map_prod, ← Finset.mul_prod_erase S _ hQS]
        calc _ ≤ WithZero.exp (-1) * 1 :=
              mul_le_mul' (hsQ Q hQ) (Finset.prod_le_one fun Q' _ => hle1 Q (s Q'))
          _ = _ := mul_one _
      have hz0' : Q.valuation (FF D') z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
      have hlog : WithZero.log (Q.valuation (FF D') z) ≤ (N : ℤ) := by
        have h1 : (WithZero.log (Q.valuation (FF D') z)).toNat ≤ N := hN ▸
          Finset.single_le_sum (f := fun Q => (WithZero.log (Q.valuation (FF D') z)).toNat)
            (fun _ _ => Nat.zero_le _) hQS
        omega
      calc Q.valuation (FF D') (ψ (algebraMap (OC C') (FF C') t)) ^ N * Q.valuation (FF D') z
          ≤ WithZero.exp (-1) ^ N * WithZero.exp (WithZero.log (Q.valuation (FF D') z)) := by
            rw [WithZero.exp_log hz0']
            exact mul_le_mul' (pow_le_pow_left₀ zero_le hpt N) le_rfl
        _ = WithZero.exp (-(N : ℤ) + WithZero.log (Q.valuation (FF D') z)) := by
            rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; simp
        _ ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    · calc Q.valuation (FF D') (ψ (algebraMap (OC C') (FF C') t)) ^ N * Q.valuation (FF D') z
          ≤ 1 * 1 := mul_le_mul' (pow_le_one' (hle1 Q t) N) (not_lt.1 hQ)
        _ = 1 := mul_one 1
  obtain ⟨u', hu'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D') u hu1
  have huK : IsIntegral K[X] u := by
    rw [← hu']; exact (mem_integralClosure_iff _ _).1 u'.2
  have h1 := ds_trace_int ψ hψ hy hpoly v u huK
  have hut : u = algebraMap (FF C') (FF D') (algebraMap (OC C') (FF C') t ^ N) * z := by
    rw [hu, map_pow]; rfl
  rw [hut, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, map_mul, map_pow] at h1
  have htv : v.valuation (FF C') (algebraMap (OC C') (FF C') t) = 1 := by
    refine le_antisymm (v.valuation_le_one t) (not_lt.1 fun hlt => ?_)
    have := (v.valuation_lt_one_iff_mem t).1 hlt
    rw [ht] at this
    obtain ⟨Q, -, hQ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 this
    exact hsv Q hQ
  rwa [htv, one_pow, one_mul] at h1

/-- **The component bound** (M1's `cl_fin`, by traces): if `Σⱼ eⱼ ψ(cⱼ)` has order `≥ n·m` at every
place over `v` (index `n`), every `cⱼ` has order `≥ m` at `v`. -/
lemma ds_comp_bound
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (hy : ψ (yF C') = yF D') (hpoly : D'.toPolyK = C'.toPolyK.map (ratBC K))
    (v : HeightOneSpectrum (OC C')) (m : ℤ) (c : ι → FF C')
    (hz : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C', Q.valuation (FF D') (ψ a) = v.valuation (FF C') a ^ n) →
      Q.valuation (FF D') (∑ j, algebraMap K (FF D') (e j) * ψ (c j)) ≤
        WithZero.exp (-((n : ℤ) * m)))
    (i : ι) : v.valuation (FF C') (c i) ≤ WithZero.exp (-m) := by
  letI : Algebra (FF C') (FF D') := ψ.toAlgebra
  haveI := ds_charZero C'
  haveI := ds_charZeroK D'
  have hli := ds_hli e ψ hψ hy hpoly
  have hsp := ds_hsp e ψ hψ hy
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer (FF C')
  set d := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) e i with hd
  set z := ∑ j, algebraMap K (FF D') (e j) * ψ (c j) with hzdef
  set w := ψ (π ^ (-m)) * (algebraMap K (FF D') d * z) with hw
  have hhyp : ∀ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n →
      (∀ a : FF C', Q.valuation (FF D') (ψ a) = v.valuation (FF C') a ^ n) →
      Q.valuation (FF D') w ≤ 1 := by
    intro Q n hn hrel
    rw [hw, map_mul, map_mul, hrel, map_zpow₀, hπ]
    have h1 : Q.valuation (FF D') (algebraMap K (FF D') d) ≤ 1 :=
      Risch.GC.K.val_le_one_of_isIntegral_rat Q isIntegral_algebraMap
    have h2 := hz Q n hn hrel
    calc (WithZero.exp (-1 : ℤ) ^ (-m)) ^ n *
          (Q.valuation (FF D') (algebraMap K (FF D') d) * Q.valuation (FF D') z)
        ≤ (WithZero.exp (-1 : ℤ) ^ (-m)) ^ n * (1 * WithZero.exp (-((n : ℤ) * m))) :=
          mul_le_mul' le_rfl (mul_le_mul' h1 h2)
      _ = 1 := by
          rw [one_mul, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add,
            ← WithZero.exp_zero]
          congr 1
          simp only [smul_eq_mul, nsmul_eq_mul]
          ring
  have hwle := ds_trace_le ψ hψ hy hpoly v w hhyp
  have htr : Algebra.trace (FF C') (FF D') w = π ^ (-m) * c i := by
    have hw' : w = algebraMap (FF C') (FF D') (π ^ (-m)) * (algebraMap K (FF D') d *
        ∑ j, algebraMap K (FF D') (e j) * algebraMap (FF C') (FF D') (c j)) := rfl
    rw [hw', ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
      ds_trace_coord e (algebraMap K (FF D')) hli hsp c i]
  change v.valuation (FF C') (Algebra.trace (FF C') (FF D') w) ≤ 1 at hwle
  rw [htr, map_mul, map_zpow₀, hπ, ← WithZero.exp_zsmul] at hwle
  have hm : WithZero.exp ((-m) • (-1 : ℤ)) = WithZero.exp m := by congr 1; simp
  rw [hm] at hwle
  calc v.valuation (FF C') (c i)
      = WithZero.exp (-m) * (WithZero.exp m * v.valuation (FF C') (c i)) := by
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
    _ ≤ WithZero.exp (-m) * 1 := mul_le_mul' le_rfl hwle
    _ = WithZero.exp (-m) := mul_one _

/-- **Every place of `C'` has a place of `D'` over it** (lying over, `OC D'` integral over `OC C'`). -/
lemma ds_exists_over
    (hψ : ∀ r : RatFunc ℚ, ψ (algebraMap (RatFunc ℚ) (FF C') r) =
      algebraMap (RatFunc K) (FF D') (ratBC K r))
    (v : HeightOneSpectrum (OC C')) :
    ∃ (Q : HeightOneSpectrum (Risch.GC.K.OC D')) (n : ℕ), 1 ≤ n ∧
      ∀ a : FF C', Q.valuation (FF D') (ψ a) = v.valuation (FF C') a ^ n := by
  have hK : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have hcomp := un_comp_eq C' D' ψ hψ
  set ψO := un_psiO C' D' ψ hcomp with hψO
  letI : Algebra (OC C') (Risch.GC.K.OC D') := ψO.toAlgebra
  let algQO : Algebra ℚ[X] (Risch.GC.K.OC D') := (ψO.comp (algebraMap ℚ[X] (OC C'))).toAlgebra
  let algQK : Algebra ℚ[X] K[X] := (mapRingHom (Rat.castHom K)).toAlgebra
  have htow : @IsScalarTower ℚ[X] K[X] (Risch.GC.K.OC D') algQK.toSMul _ algQO.toSMul :=
    @IsScalarTower.of_algebraMap_eq ℚ[X] K[X] (Risch.GC.K.OC D') _ _ _ algQK _ algQO (fun p => by
      apply Subtype.ext
      have := RingHom.congr_fun hcomp p
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this.symm)
  have htow2 : @IsScalarTower ℚ[X] (OC C') (Risch.GC.K.OC D') _ _ algQO.toSMul :=
    @IsScalarTower.of_algebraMap_eq ℚ[X] (OC C') (Risch.GC.K.OC D') _ _ _ _ _ algQO (fun _ => rfl)
  have hint : @Algebra.IsIntegral ℚ[X] K[X] _ _ algQK := ds_polyIntegral hK
  haveI : Algebra.IsIntegral (OC C') (Risch.GC.K.OC D') := ⟨fun u => by
    have huK : IsIntegral K[X] u := Algebra.IsIntegral.isIntegral (R := K[X]) u
    have huQ : @IsIntegral ℚ[X] (Risch.GC.K.OC D') _ _ algQO u :=
      @isIntegral_trans ℚ[X] K[X] (Risch.GC.K.OC D') _ _ _ _ algQO algQK htow hint u huK
    exact @IsIntegral.tower_top ℚ[X] (OC C') (Risch.GC.K.OC D') _ _ _ _ algQO _ htow2 u huQ⟩
  have hinj : Function.Injective ψO := by
    intro a b hab
    have h1 := congrArg (fun x : Risch.GC.K.OC D' => (x : FF D')) hab
    exact Subtype.ext (ψ.injective h1)
  obtain ⟨Q, -, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal
    (⊥ : Ideal (Risch.GC.K.OC D')) (by
      intro a ha
      rw [Ideal.mem_under, Ideal.mem_bot] at ha
      rw [show a = 0 from hinj (ha.trans (map_zero ψO).symm)]
      exact zero_mem _)
  have hne : Q ≠ ⊥ := by
    rintro rfl
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    rw [← hQu, Ideal.mem_under, Ideal.mem_bot] at ha
    exact ha0 (hinj (ha.trans (map_zero ψO).symm))
  let Q' : HeightOneSpectrum (Risch.GC.K.OC D') := ⟨Q, hQp, hne⟩
  obtain ⟨P, n, hn, hmem, hval⟩ := exists_under hK C' D' ψ hψ Q'
  have hPv : P = v := by
    refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
    rw [hmem a, ← hQu, Ideal.mem_under]
    exact Q'.valuation_lt_one_iff_mem (K := FF D') (ψO a)
  subst hPv
  exact ⟨Q', n, hn, hval⟩

end Local

/-! ### A function without poles has no zeros -/

lemma ds_val_le_one_of_root {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    (p : F[X]) (hp : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1) (x : F) (hx : p.eval x = 0) :
    v x ≤ 1 := by
  by_contra h
  push Not at h
  set n := p.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    have hc0 : p.coeff 0 = 1 := by
      have := hp.leadingCoeff; rwa [Polynomial.leadingCoeff, ← hn, h0] at this
    rw [Polynomial.eval_eq_sum_range, ← hn, h0, Finset.sum_range_one, pow_zero, mul_one, hc0] at hx
    exact one_ne_zero hx
  rw [Polynomial.eval_eq_sum_range, ← hn, Finset.sum_range_succ, hn, hp.coeff_natDegree, one_mul,
    ← hn] at hx
  have hxn : x ^ n = -∑ i ∈ Finset.range n, p.coeff i * x ^ i := by linear_combination hx
  have hle : v (∑ i ∈ Finset.range n, p.coeff i * x ^ i) ≤ v x ^ (n - 1) :=
    Valuation.map_sum_le _ fun i hi => by
      rw [map_mul, map_pow]
      calc v (p.coeff i) * v x ^ i ≤ 1 * v x ^ (n - 1) :=
            mul_le_mul' (hc i) (pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hi; omega))
        _ = _ := one_mul _
  have h2 := congrArg v hxn
  rw [Valuation.map_neg, map_pow] at h2
  rw [← h2] at hle
  exact absurd hle (not_le.2 (pow_lt_pow_right₀ h (by omega)))

section NoPoles

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma ds_sig_const (a b : K[X])
    (h : Risch.GC.K.sigG (algebraMap K[X] (RatFunc K) a) = algebraMap K[X] (RatFunc K) b) :
    a.natDegree = 0 := by
  by_contra hm
  have hrev := Risch.GC.K.sigG_rev a a.natDegree le_rfl
  rw [h, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul] at hrev
  have h2 := IsFractionRing.injective K[X] (RatFunc K) hrev
  have h3 := congrArg (fun p => p.coeff 0) h2
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow_mul',
    Finset.sum_ite_eq, Finset.mem_range] at h3
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.succ_pos _)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    Nat.sub_zero] at h3
  exact hm (by rw [Polynomial.leadingCoeff_eq_zero.1 h3, Polynomial.natDegree_zero])

/-- **No poles ⇒ algebraic over `K`**: `z` is integral over `K[x]` and (through `phiInf`) over
`K[1/x]`, so the coefficients of its minimal polynomial over `K(x)` lie in `K[x] ∩ K[1/x] = K`. -/
lemma ds_isAlgebraic (D : Curve K) [Fact (Irreducible D.toPolyK)] (z : FF D)
    (hz : ∀ p : Risch.GC.K.Place D, Risch.GC.K.Place.val D p z ≤ 1) : IsAlgebraic K z := by
  have hzint : IsIntegral K[X] z := by
    obtain ⟨u, hu⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D) z
      (fun v => hz (.inl v))
    rw [← hu]; exact (mem_integralClosure_iff _ _).1 u.2
  set φ : K[X] →+* FF D.atInf :=
    (Risch.GC.K.phiInf D : FF D →+* FF D.atInf).comp (algebraMap K[X] (FF D)) with hφ
  have hφv : ∀ w : HeightOneSpectrum (Risch.GC.K.OC D.atInf),
      algebraMap K[X] (Risch.GC.K.OC D.atInf) X ∉ w.asIdeal →
      ∀ q : K[X], w.valuation (FF D.atInf) (φ q) ≤ 1 := by
    intro w hX q
    have ht : w.valuation (FF D.atInf) (xF D.atInf) = 1 := by
      rw [xF_eq_algebraMapK]
      exact le_antisymm (w.valuation_le_one _)
        (not_lt.1 fun h => hX ((w.valuation_lt_one_iff_mem _).1 h))
    have hφq : φ q = aeval (xF D.atInf)⁻¹ q := by
      rw [hφ, RingHom.comp_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF D)]
      erw [Risch.GC.K.phiInf_algebraMap, Risch.GC.K.sigG_alg]
      rw [← Polynomial.aeval_algebraMap_apply, map_inv₀]
      rfl
    rw [hφq, Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one]
    exact Risch.GC.K.val_le_one_of_isIntegral_rat w isIntegral_algebraMap
  have hzinf : IsIntegral K[X] (Risch.GC.K.phiInf D z) := by
    obtain ⟨u, hu⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF D.atInf)
      (Risch.GC.K.phiInf D z) (fun w => by
        by_cases hX : algebraMap K[X] (Risch.GC.K.OC D.atInf) X ∈ w.asIdeal
        · exact hz (.inr ⟨w, hX⟩)
        · obtain ⟨p, hpm, hp⟩ := hzint
          refine ds_val_le_one_of_root (w.valuation (FF D.atInf)) (p.map φ) (hpm.map φ)
            (fun i => by rw [Polynomial.coeff_map]; exact hφv w hX _) _ ?_
          rw [Polynomial.eval_map, hφ, show (Risch.GC.K.phiInf D) z =
            (Risch.GC.K.phiInf D : FF D →+* FF D.atInf) z from rfl, ← Polynomial.hom_eval₂, hp,
            map_zero])
    rw [← hu]; exact (mem_integralClosure_iff _ _).1 u.2
  have hzF : IsIntegral (RatFunc K) z := hzint.tower_top
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hzint
  have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hzinf
  have hcompat : (algebraMap (RatFunc K) (FF D.atInf)).comp Risch.GC.K.sigK =
      (Risch.GC.K.phiInf D : FF D →+* FF D.atInf).comp (algebraMap (RatFunc K) (FF D)) :=
    RingHom.ext fun r => (Risch.GC.K.phiInf_algebraMap D r).symm
  have h3 : minpoly (RatFunc K) (Risch.GC.K.phiInf D z) =
      (minpoly (RatFunc K) z).map Risch.GC.K.sigK := by
    symm
    refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ((minpoly.monic hzF).map _)
    · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv (Risch.GC.K.sigE (K := K)))).2
        (minpoly.irreducible hzF)
      rwa [Polynomial.mapEquiv_apply, Risch.GC.K.sigE_coe] at this
    · rw [aeval_def, eval₂_map, hcompat, show (Risch.GC.K.phiInf D) z =
        (Risch.GC.K.phiInf D : FF D →+* FF D.atInf) z from rfl, ← Polynomial.hom_eval₂,
        ← aeval_def, minpoly.aeval, map_zero]
  have hcoef : ∀ i, ∃ c : K, (minpoly (RatFunc K) z).coeff i = algebraMap K (RatFunc K) c := by
    intro i
    have ha : (minpoly (RatFunc K) z).coeff i =
        algebraMap K[X] (RatFunc K) ((minpoly K[X] z).coeff i) := by
      rw [h1, Polynomial.coeff_map]
    have hb : Risch.GC.K.sigK ((minpoly (RatFunc K) z).coeff i) =
        algebraMap K[X] (RatFunc K) ((minpoly K[X] (Risch.GC.K.phiInf D z)).coeff i) := by
      rw [← Polynomial.coeff_map, ← h3, h2, Polynomial.coeff_map]
    rw [ha] at hb
    have hdeg := ds_sig_const _ _ hb
    refine ⟨((minpoly K[X] z).coeff i).coeff 0, ?_⟩
    rw [ha, Polynomial.eq_C_of_natDegree_eq_zero hdeg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C, Polynomial.coeff_C_zero]
  have hlift : minpoly (RatFunc K) z ∈ Polynomial.lifts (algebraMap K (RatFunc K)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hcoef n; exact ⟨c, hc.symm⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hzF hq.symm
  · rw [← Polynomial.aeval_map_algebraMap (RatFunc K) z q, hq, minpoly.aeval]

/-- A nonzero function without poles has no zeros. -/
lemma ds_val_eq_one (D : Curve K) [Fact (Irreducible D.toPolyK)] (z : FF D) (hz0 : z ≠ 0)
    (hz : ∀ p : Risch.GC.K.Place D, Risch.GC.K.Place.val D p z ≤ 1) (p : Risch.GC.K.Place D) :
    Risch.GC.K.Place.val D p z = 1 := by
  have halg := (ds_isAlgebraic D z hz).inv
  have h1 := Risch.GC.K.Place.val_le_one_of_isAlgebraic D p halg
  rw [Risch.GC.K.Place.val_inv] at h1
  have hx0 : Risch.GC.K.Place.val D p z ≠ 0 := by
    cases p with
    | inl v => exact (Valuation.ne_zero_iff _).2 hz0
    | inr v => exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hz0)
  refine le_antisymm (hz p) ?_
  calc (1 : WithZero (Multiplicative ℤ))
      = Risch.GC.K.Place.val D p z * (Risch.GC.K.Place.val D p z)⁻¹ := (mul_inv_cancel₀ hx0).symm
    _ ≤ Risch.GC.K.Place.val D p z * 1 := mul_le_mul' le_rfl h1
    _ = _ := mul_one _

end NoPoles

/-! ### The descent -/

lemma ds_val_divK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] (Q : Risch.GC.K.Place D) (x y : FF D) :
    Risch.GC.K.Place.val D Q (x / y) = Risch.GC.K.Place.val D Q x / Risch.GC.K.Place.val D Q y := by
  cases Q <;> simp only [Risch.GC.K.Place.val, map_div₀]

lemma ds_val_ne_zeroK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] (Q : Risch.GC.K.Place D) {x : FF D} (hx : x ≠ 0) :
    Risch.GC.K.Place.val D Q x ≠ 0 := by
  cases Q with
  | inl v => exact (Valuation.ne_zero_iff _).2 hx
  | inr v => exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx)

/-- **M2-S7 for any number field `K`** (`FiniteDimensional ℚ K`). -/
theorem ds_principal (K : Type) [Field K] [DecidableEq K] [CharZero K] [FiniteDimensional ℚ K]
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (D : Divisor C) (h : ∃ a, Risch.GC.K.PrincipalRel (C.baseChange K) (divBC K C D) 0 a) :
    ∃ a, PrincipalRel C D 0 a := by
  classical
  obtain ⟨b, hb0, hb⟩ := h
  have hK : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  set e := Module.finBasis ℚ K with he
  have hbQ : ∀ Q P (n : ℕ), LiesOver C K Q P n →
      Risch.GC.K.Place.val (C.baseChange K) Q b = WithZero.exp (-((n : ℤ) * D P)) := by
    intro Q P n hl
    rw [hb Q, Finsupp.coe_zero, Pi.zero_apply, zero_sub, divBC, Finsupp.onFinset_apply,
      divBCFun_eq C K D hl]
  have hψ := bcMap_algebraMap K C
  have hy := bcMap_y K C
  have hpoly := (toPolyK_baseChange K C).symm
  obtain ⟨c, hc⟩ := ds_ff_span e (bcMap K C) hK hψ hy b
  have hψI : ∀ r : RatFunc ℚ, bcMapInf K C (algebraMap (RatFunc ℚ) (FF C.atInf) r) =
      algebraMap (RatFunc K) (FF (C.baseChange K).atInf) (ratBC K r) := fun r =>
    AdjoinRoot.lift_of (eval₂_bcInf_root K C)
  have hyI := bcMapInf_y K C
  have hpolyI : (C.baseChange K).atInf.toPolyK = C.atInf.toPolyK.map (ratBC K) := by
    rw [atInf_baseChange]; exact (toPolyK_baseChange K C.atInf).symm
  have hphi : ∀ z, Risch.GC.K.phiInf (C.baseChange K) (bcMap K C z) = bcMapInf K C (phiInf C z) :=
    fun z => by
      have hc := RingHom.congr_fun (phiInf_bcMap K C) z
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hc
      exact hc
  have hcI : Risch.GC.K.phiInf (C.baseChange K) b =
      ∑ j, algebraMap K (FF (C.baseChange K).atInf) (e j) * bcMapInf K C (phiInf C (c j)) := by
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Risch.GC.K.phiInf_const, hphi]
  have hXQ : ∀ (w : InfPlace C) (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K).atInf))
      (n : ℕ), 1 ≤ n → (∀ a, Q'.valuation (FF (C.baseChange K).atInf) (bcMapInf K C a) =
        w.1.valuation (FF C.atInf) a ^ n) →
      algebraMap K[X] (Risch.GC.K.OC (C.baseChange K).atInf) X ∈ Q'.asIdeal := by
    intro w Q' n hn hrel
    have hw : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
      rw [xF_eq_algebraMap C.atInf]; exact (w.1.valuation_lt_one_iff_mem _).2 w.2
    have hlt : Q'.valuation (FF (C.baseChange K).atInf) (xF (C.baseChange K).atInf) < 1 := by
      rw [← bcMapInf_x, hrel]; exact pow_lt_one₀ zero_le hw (by omega)
    rw [xF_eq_algebraMapK] at hlt
    exact (Q'.valuation_lt_one_iff_mem _).1 hlt
  have hlieI : ∀ (w : InfPlace C) (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K).atInf))
      (n : ℕ) (hn : 1 ≤ n) (hrel : ∀ a, Q'.valuation (FF (C.baseChange K).atInf) (bcMapInf K C a) =
        w.1.valuation (FF C.atInf) a ^ n),
      LiesOver C K (.inr ⟨Q', hXQ w Q' n hn hrel⟩) (.inr w) n := fun w Q' n hn hrel =>
    ⟨hn, fun z => by
      simp only [Risch.GC.K.Place.val, Place.val]
      rw [hphi, hrel]⟩
  -- the component bounds
  have hbound : ∀ P i, Place.val C P (c i) ≤ WithZero.exp (-D P) := by
    intro P i
    rcases P with v | w
    · refine ds_comp_bound e (bcMap K C) hψ hy hpoly v (D (.inl v)) c (fun Q n hn hrel => ?_) i
      rw [← hc]
      exact le_of_eq (hbQ (.inl Q) (.inl v) n ⟨hn, hrel⟩)
    · refine ds_comp_bound e (bcMapInf K C) hψI hyI hpolyI w.1 (D (.inr w))
        (fun j => phiInf C (c j)) (fun Q' n hn hrel => ?_) i
      rw [← hcI]
      exact le_of_eq (hbQ _ _ n (hlieI w Q' n hn hrel))
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hb0 (by rw [hc]; exact Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero])
  -- `bcMap (c i0) / b` has no poles, so no zeros
  have hbc0 : bcMap K C (c i0) ≠ 0 := (map_ne_zero_iff _ (bcMap K C).injective).2 hi0
  have ht0 : bcMap K C (c i0) / b ≠ 0 := div_ne_zero hbc0 hb0
  have hpow : ∀ (P : Place C) (n : ℕ),
      WithZero.exp (-D P) ^ n = WithZero.exp (-((n : ℤ) * D P)) := fun P n => by
    rw [← WithZero.exp_nsmul]; congr 1; simp
  have ht1 : ∀ Q, Risch.GC.K.Place.val (C.baseChange K) Q (bcMap K C (c i0) / b) ≤ 1 := by
    intro Q
    obtain ⟨P, n, hn, hrel⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C) (bcMap_y K C) Q
    rw [ds_val_divK, hrel, hbQ Q P n ⟨hn, hrel⟩, div_le_one₀ (zero_lt_iff.2 (by simp)), ← hpow]
    exact pow_le_pow_left₀ zero_le (hbound P i0) n
  have ht := ds_val_eq_one _ _ ht0 ht1
  have heqQ : ∀ Q P (n : ℕ), LiesOver C K Q P n →
      Place.val C P (c i0) ^ n = WithZero.exp (-((n : ℤ) * D P)) := by
    intro Q P n hl
    have h1 := ht Q
    rw [ds_val_divK, div_eq_one_iff_eq (ds_val_ne_zeroK _ Q hb0), hl.2, hbQ Q P n hl] at h1
    exact h1
  have hover : ∀ P : Place C, ∃ Q n, LiesOver C K Q P n := by
    intro P
    rcases P with v | w
    · obtain ⟨Q, n, hn, hrel⟩ := ds_exists_over (bcMap K C) hψ v
      exact ⟨.inl Q, n, hn, hrel⟩
    · obtain ⟨Q', n, hn, hrel⟩ := ds_exists_over (bcMapInf K C) hψI w.1
      exact ⟨_, n, hlieI w Q' n hn hrel⟩
  refine ⟨c i0, hi0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  obtain ⟨Q, n, hl⟩ := hover P
  have h1 := heqQ Q P n hl
  refine le_antisymm (hbound P i0) (not_lt.1 fun hlt => ?_)
  have h2 : Place.val C P (c i0) ^ n < WithZero.exp (-D P) ^ n :=
    pow_lt_pow_left₀ hlt zero_le (by have := hl.1; omega)
  rw [h1, hpow] at h2
  exact lt_irrefl _ h2

/-- **M2-S7 (new; descent, step a4).** For a number field `K`, a ℚ-divisor whose base change is
principal over `K` is principal over ℚ (`L_K(D) = L_ℚ(D) ⊗ K`; M1-S25's rank argument). -/
theorem principal_of_baseChange (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (D : Divisor C)
    (h : ∃ a, Risch.GC.K.PrincipalRel (C.baseChange (Risch.NumField.NF P))
      (divBC (Risch.NumField.NF P) C D) 0 a) :
    ∃ a, PrincipalRel C D 0 a :=
  ds_principal (Risch.NumField.NF P) C D h

end Risch.AlgC.M2
