import Risch.GC.R2RefuseSound
import Risch.GC.R2Complete

/-!
# C1 T9, the constants (ADR 0065 §11.4 T9, Lemma C2′ item 1 of §10.3)

`const_of_integral`: if `F` is absolutely irreducible, every element of `FF C = K(x)[y]/(F)` integral over `K` is a
constant (in `⊥ : Subalgebra K (FF C)`). This is the hypothesis of `finrank_eq_one_of_const` (`R2Complete.lean`):
with it, any finite-dimensional `K`-subalgebra of `FF C` (such as `H⁰`, the functions without poles) has dimension
one, which is `h = 1`.

Proof: write the element in E's canonical representation `c = (Σ uᵢ yⁱ)/d` (`exists_cElt`); its integral equation
`m(c) = 0` (`m ∈ K[T]` monic) is equivalent to the Horner list `evalAtCoords C u d m` vanishing
(`evalAtCoords_zero_of_aeval`, the converse of `aeval_cElt_eq_zero`); that list maps to `K̄`, where `FF C̄` is a
field and `c̄` a root of `m̄ ≠ 0`, hence a constant (`isConst_of_aeval`); by `const_iff` its coordinates are
`(a, 0, …)`, so the checker's clause fails over `K̄`, hence over `K` (`notConstClause_map`), hence `c` is a constant
(`const_iff` over `K`).
-/

namespace Risch.GC.R2

open CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

section Coords

variable {F : Type} [Field F] [DecidableEq F] (C : Curve F)

local notation "ιA" => algebraMap (Polynomial F) (FF C)

/-- The Horner list has at most `max n 1` entries (`yreduce` pads to `n`). -/
lemma evalAtCoords_length (u : List (Poly F)) (d m : Poly F) (hn : 1 ≤ C.n) :
    (evalAtCoords C u d m).length ≤ C.n := by
  unfold evalAtCoords
  dsimp only
  generalize List.range m.natDegree = l
  cases l with
  | nil => simp; omega
  | cons k ks =>
    simp only [List.foldr_cons, ladd, List.length_map, List.length_range, Risch.GC.R2.yreduce_length,
      List.length_singleton]
    omega

/-- A list of at most `n` coordinates with zero value at `y` is zero (the power basis is a basis). -/
lemma lget_zero_of_yval [Nontrivial (FF C)] (hv : C.low.length = C.n) (l : List (Poly F)) (hl : l.length ≤ C.n)
    (h0 : Risch.GC.K.yval C l = 0) : ∀ i, lget l i = 0 := by
  set κ := algebraMap (Polynomial F) (RatFunc F)
  have hsum : ∑ i ∈ Finset.range C.n, κ (tp (lget l i)) • yF C ^ i = 0 := by
    rw [← h0, KR.yval_eq_sum C l C.n hl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have hind := KR.powers_indep C hv _ hsum
  intro i
  by_cases hi : i < C.n
  · have := hind i hi
    have h2 : tp (lget l i) = 0 := (map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 this
    exact CPolynomial.toPoly_injective (by rw [h2, CPolynomial.toPoly_zero])
  · exact Risch.GC.K.lget_eq_zero (by omega)

/-- **The converse of `aeval_cElt_eq_zero`**: a root `c` of `m` has a vanishing Horner list. -/
lemma evalAtCoords_zero_of_aeval [Nontrivial (FF C)] (hv : C.low.length = C.n) (hn : 1 ≤ C.n)
    (u : List (Poly F)) (d m : Poly F) (hd : d ≠ 0)
    (h : Polynomial.aeval (cElt C u d) ((tp m).map Polynomial.C) = 0) :
    (evalAtCoords C u d m).all (· == 0) = true := by
  have htd : tp d ≠ 0 := fun h0 => hd (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hu : ιA (tp d) * KR.invA C (tp d) = 1 := KR.mul_invA C htd
  -- `yval (evalAtCoords) = d^N · m(c)`
  have hval : Risch.GC.K.yval C (evalAtCoords C u d m) =
      ιA (tp d) ^ m.natDegree * Polynomial.aeval (cElt C u d) ((tp m).map Polynomial.C) := by
    rw [yval_evalAtCoords C hv, Polynomial.aeval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective), CPolynomial.toPoly_natDegree,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Polynomial.coeff_map, ← CPolynomial.coeff_toPoly, Algebra.smul_def, cElt, mul_pow,
      show ιA (tp d) ^ m.natDegree = ιA (tp d) ^ (m.natDegree - k) * ιA (tp d) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hk']]
    calc ιA (Polynomial.C (m.coeff k)) * Risch.GC.K.yval C u ^ k * ιA (tp d) ^ (m.natDegree - k)
        = ιA (Polynomial.C (m.coeff k)) * Risch.GC.K.yval C u ^ k * ιA (tp d) ^ (m.natDegree - k) *
            (ιA (tp d) * KR.invA C (tp d)) ^ k := by rw [hu, one_pow, mul_one]
      _ = _ := by ring
  rw [h, mul_zero] at hval
  have hz := lget_zero_of_yval C hv _ (evalAtCoords_length C u d m hn) hval
  refine List.all_eq_true.2 fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := hz i
  rw [lget, List.getD_eq_getElem _ _ hi] at this
  simp [this]

/-- **E's canonical representation exists**: every element of `FF C` is `(Σ uᵢ yⁱ)/d` with `n` numerators. -/
lemma exists_cElt [Nontrivial (FF C)] (hv : C.low.length = C.n) (z : FF C) :
    ∃ u : List (Poly F), ∃ d : Poly F, u.length ≤ C.n ∧ d ≠ 0 ∧ z = cElt C u d := by
  classical
  set pb := AdjoinRoot.powerBasis (KR.toPolyK_ne_zero' C)
  have hdim : pb.dim = C.n := by rw [AdjoinRoot.powerBasis_dim, KR.natDegree_toPolyK C hv]
  set κ := algebraMap (Polynomial F) (RatFunc F)
  -- coordinates over `F(x)`
  let c : ℕ → RatFunc F := fun i => if h : i < pb.dim then pb.basis.repr z ⟨i, h⟩ else 0
  have hz : z = ∑ i ∈ Finset.range C.n, c i • yF C ^ i := by
    conv_lhs => rw [← pb.basis.sum_repr z]
    rw [← hdim, ← Fin.sum_univ_eq_sum_range (fun i => c i • yF C ^ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, dif_pos i.2, PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen, yF]
  -- a common denominator
  let D : Polynomial F := ∏ i ∈ Finset.range C.n, (c i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => RatFunc.denom_ne_zero _
  let num : ℕ → Polynomial F := fun i => (c i).num * ∏ j ∈ (Finset.range C.n).erase i, (c j).denom
  have hc : ∀ i ∈ Finset.range C.n, c i = κ (num i) / κ D := by
    intro i hi
    have hden : κ (c i).denom ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (RatFunc.denom_ne_zero _)
    have hrest : κ (∏ j ∈ (Finset.range C.n).erase i, (c j).denom) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
        (Finset.prod_ne_zero_iff.2 fun j _ => RatFunc.denom_ne_zero _)
    rw [show D = (c i).denom * ∏ j ∈ (Finset.range C.n).erase i, (c j).denom from
      (Finset.mul_prod_erase _ _ hi).symm]
    rw [map_mul, map_mul, mul_div_mul_right _ _ hrest]
    exact (RatFunc.num_div_denom (c i)).symm
  let e := (CPolynomial.ringEquiv (R := F)).symm
  have htp : ∀ q : Polynomial F, tp (e q) = q := fun q => by
    show (CPolynomial.ringEquiv (R := F)) (e q) = q
    simp [e]
  refine ⟨(List.range C.n).map fun i => e (num i), e D, by simp, ?_, ?_⟩
  · intro h0
    apply hD
    have := congrArg tp h0
    rwa [htp, CPolynomial.toPoly_zero] at this
  · have hlen : ((List.range C.n).map fun i => e (num i)).length ≤ C.n := by simp
    rw [hz, cElt, KR.yval_eq_sum C _ C.n hlen, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hli : lget ((List.range C.n).map fun i => e (num i)) i = e (num i) := by
      rw [lget, List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 hi)]; simp
    rw [hli, htp, htp, hc i hi, KR.invA, Algebra.smul_def, div_eq_mul_inv, map_mul,
      IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (FF C) (num i)]
    ring

end Coords

section Const

variable {K : Type} [Field K] [DecidableEq K]

/-- **The constants of `FF C` are `K`** when `F` is absolutely irreducible: an element integral over `K` is in
`⊥`. -/
theorem const_of_integral (C : Curve K) (hA : AbsIrr C) (hn2 : 2 ≤ C.n) (hlow : C.low.length = C.n)
    [Nontrivial (FF C)] (z : FF C) (hz : IsIntegral K z) : z ∈ (⊥ : Subalgebra K (FF C)) := by
  classical
  obtain ⟨u, d, hu, hd, rfl⟩ := exists_cElt C hlow z
  obtain ⟨g, hgm, hg⟩ := hz
  set e := (CPolynomial.ringEquiv (R := K)).symm
  have htp : ∀ q : Polynomial K, tp (e q) = q := fun q => by
    show (CPolynomial.ringEquiv (R := K)) (e q) = q
    simp [e]
  set m := e g
  -- the integral equation over `K[x]`
  have hroot : Polynomial.aeval (cElt C u d) ((tp m).map Polynomial.C) = 0 := by
    rw [htp, ← Polynomial.algebraMap_eq, Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
    exact hg
  have hev := evalAtCoords_zero_of_aeval C hlow (by omega) u d m hd hroot
  -- to `K̄`
  set φ := algebraMap K (AlgebraicClosure K)
  set C' := CM.mapC φ C
  have hlow' : C'.low.length = C'.n := by simp [C', CM.mapC, CM.LM, hlow]
  have hn' : C'.n = C.n := rfl
  haveI : Nontrivial (FF C') := KR.nontrivial_FF C' hlow' (by rw [hn']; omega)
  have hirr : Irreducible C'.toPolyK := by
    have h1 : Irreducible C'.toPoly := by rw [toPoly_mapC]; exact hA
    exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (Risch.GC.K.toPoly_monic C')).1 h1
  haveI : Fact (Irreducible C'.toPolyK) := ⟨hirr⟩
  have hd' : CM.pm φ d ≠ 0 := by
    intro h0; apply hd; exact CM.pm_injective φ (by rw [h0, map_zero])
  have hev' : (evalAtCoords C' (CM.LM φ u) (CM.pm φ d) (CM.pm φ m)).all (· == 0) = true := by
    rw [evalAtCoords_map, CM.LM, List.all_map]
    refine List.all_eq_true.2 fun x hx => ?_
    have := List.all_eq_true.1 hev x hx
    simp only [Function.comp_apply, beq_iff_eq] at this ⊢
    rw [this, map_zero]
  have hroot' := aeval_cElt_eq_zero C' hlow' (CM.LM φ u) (CM.pm φ d) (CM.pm φ m) hd' hev'
  have hm' : tp (CM.pm φ m) ≠ 0 := by
    rw [CM.toPoly_pm, htp]
    exact Polynomial.map_ne_zero (hgm.ne_zero)
  have hconst := isConst_of_aeval C' hm' hroot'
  have hulen : (CM.LM φ u).length ≤ C'.n := by simp [CM.LM, hn', hu]
  have h1 := (const_iff C' hlow' (by rw [hn']; omega) (CM.LM φ u) (CM.pm φ d) hulen hd').1 hconst
  rw [hn', notConstClause_map] at h1
  have h2 := (const_iff C hlow (by omega) u d hu hd).2 h1
  obtain ⟨a, ha⟩ := h2
  rw [← ha, Algebra.mem_bot]
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (FF C)]
  rfl

/-- **`h = 1` in the abstract** (Lemma C2′ item 1's conclusion): under `AbsIrr`, every finite-dimensional
`K`-subalgebra of `FF C` (e.g. `H⁰`, the functions without poles) is `K`, of dimension one. -/
theorem finrank_subalgebra_eq_one (C : Curve K) (hA : AbsIrr C) (hn2 : 2 ≤ C.n) (hlow : C.low.length = C.n)
    [Nontrivial (FF C)] (A : Subalgebra K (FF C)) [FiniteDimensional K A] : Module.finrank K A = 1 :=
  finrank_eq_one_of_const C A (const_of_integral C hA hn2 hlow)

end Const

end Risch.GC.R2
