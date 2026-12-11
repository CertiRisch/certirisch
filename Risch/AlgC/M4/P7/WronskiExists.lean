import Risch.AlgC.M4.P7.WronskiRes
import Risch.AlgC.M4.P4.Irr
import Risch.AlgC.M4.GoodRed
import Risch.GC.K.BaseChange

/-!
# ADR 0062 P7-S3: non-Weierstrass base points exist (characteristic 0)

`exists_nonWeierP`: for a class P curve over `ℚ` there is a nonzero `R ∈ ℚ[x]` such that at every `x₀ ∈ ℚ` with
`R(x₀) ≠ 0`, **every** point `(x₀, y₀)` over **any** field `K ⊇ ℚ` has H6 (the fibre over `x₀` is separable),
`F_y ≠ 0`, and a nonzero Taylor determinant `det M_g` (`A` is not a Weierstrass point).
`R := Res_y(F, F_y) · Res_y(F, B)`. Its second factor is nonzero because at one point `A₀` over `ℚ̄`:
* the `g` series `ω_h/ds` are linearly independent (`linIndep_f`: `Φ(H) = 0`, `deg_y H < n` gives `H = 0`), so their
  Wronskian is nonzero (`det_wmat_ne_zero`), hence `Φ(B) ≠ 0` (`det_wmat_f`), hence `F ∤ B`;
* `B` commutes with base change (`wB_baseChange`), and so does the resultant.
At `x₀`, `Res(F, P)(x₀) ≠ 0` makes `P` nonzero at every root of the fibre (`ne_zero_of_resultant`, through
`resultant_eq_prod_eval` in an algebraic closure).
-/

open Polynomial Risch.GC

namespace Risch.AlgC.M4.P7

open Risch.AlgC.M4

section Spec

variable {K : Type} [Field K]

/-- **Specialization.** If `ψ(Res_y(F, P)) ≠ 0` then `P^ψ` is nonzero at every root of `F^ψ`. -/
theorem ne_zero_of_resultant {E : Type} [Field E] (F P : K[X][X]) (hF : F.Monic) (ψ : K[X] →+* E) (y₀ : E)
    (hy : (F.map ψ).eval y₀ = 0) (hres : ψ (resultant F P) ≠ 0) : (P.map ψ).eval y₀ ≠ 0 := by
  classical
  intro hP
  apply hres
  set j := algebraMap E (AlgebraicClosure E)
  have hmon : ((F.map ψ).map j).Monic := (hF.map ψ).map j
  have hdeg : ((F.map ψ).map j).natDegree = F.natDegree := by
    rw [(hF.map ψ).natDegree_map, hF.natDegree_map]
  have hkey := resultant_eq_prod_eval ((F.map ψ).map j) ((P.map ψ).map j) P.natDegree
    (natDegree_map_le.trans natDegree_map_le) (IsAlgClosed.splits _)
  rw [hdeg, hmon.leadingCoeff, one_pow, one_mul, resultant_map_map, resultant_map_map] at hkey
  have hmem : j y₀ ∈ ((F.map ψ).map j).roots := by
    rw [mem_roots hmon.ne_zero, IsRoot, eval_map, eval₂_at_apply, hy, map_zero]
  have hz : ((P.map ψ).map j).eval (j y₀) = 0 := by
    rw [eval_map, eval₂_at_apply, hP, map_zero]
  have h0 : (((F.map ψ).map j).roots.map ((P.map ψ).map j).eval).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, hmem, hz⟩)
  rw [h0] at hkey
  exact (FaithfulSMul.algebraMap_injective E (AlgebraicClosure E)) (by rw [hkey, map_zero])

end Spec

section Indep

variable {K : Type} [Field K] [CharZero K]

theorem nodup_holoIdxP (n : ℕ) : (holoIdxP n).Nodup := by
  unfold holoIdxP
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map fun a b h => by simpa using h, ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun i _ j _ hij => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩
  exact hij (congrArg Prod.fst hb).symm

variable (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
  (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0)

local notation "Φ" => evalHomL (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA)

theorem Φ_smul (c : K) (P : K[X][X]) : Φ (c • P) = c • Φ P := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  simp [evalHomL, Polynomial.algebraMap_apply]

include hA hfy

theorem linIndep_f (hF : Irreducible C.toPoly) (hn : C.toPoly.natDegree = C.n) (hn0 : C.n ≠ 0) :
    LinearIndependent K fun i : Fin (holoIdxP C.n).length =>
      Φ (hmon ((holoIdxP C.n).get i)) * (Φ (derivative C.toPoly))⁻¹ := by
  classical
  set fy := Φ (derivative C.toPoly)
  have hcc : PowerSeries.constantCoeff fy ≠ 0 := by rw [cc_Φ C xA yA hA hfy]; exact hfy
  have hu0 : fy⁻¹ ≠ 0 := by
    intro h0; have := PowerSeries.mul_inv_cancel _ hcc; rw [h0, mul_zero] at this; exact zero_ne_one this
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set H : K[X][X] := ∑ i, c i • hmon ((holoIdxP C.n).get i) with hH
  have hΦ : Φ H = 0 := by
    have : Φ H * fy⁻¹ = 0 := by
      rw [hH, map_sum, Finset.sum_mul]
      simpa [Φ_smul, smul_mul_assoc] using hc
    exact (mul_eq_zero.1 this).resolve_right hu0
  have hdeg : H.natDegree < C.toPoly.natDegree := by
    rw [hn]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := C.n - 3) fun i _ => ?_) (by omega)
    refine (natDegree_smul_le _ _).trans ?_
    have := mem_holoIdxP (List.get_mem _ i)
    simp only [hmon]
    exact (natDegree_monomial_le _).trans (by omega)
  have hH0 := eq_zero_of_Φ C xA yA hA hfy hF (by rw [hn]; exact hn0) H hdeg hΦ
  intro i
  have hcoef := congrArg (fun P : K[X][X] => (P.coeff ((holoIdxP C.n).get i).2).coeff ((holoIdxP C.n).get i).1) hH0
  simp only [hH, finset_sum_coeff, coeff_smul, hmon, coeff_monomial, Polynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single i] at hcoef
  · simpa using hcoef
  · intro j _ hji
    have hne : (holoIdxP C.n).get j ≠ (holoIdxP C.n).get i := fun h => hji ((nodup_holoIdxP C.n).get_inj_iff.1 h)
    by_cases h2 : ((holoIdxP C.n).get j).2 = ((holoIdxP C.n).get i).2
    · rw [if_pos h2, coeff_monomial, if_neg (fun h1 => hne (Prod.ext h1 h2)), smul_zero]
    · rw [if_neg h2, Polynomial.coeff_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

end Indep

section BaseChange

variable {K E : Type} [Field K] [Field E]

theorem wPk_map (φ : K →+* E) (F h : K[X][X]) (k : ℕ) :
    wPk (F.map (mapRingHom φ)) (h.map (mapRingHom φ)) k = (wPk F h k).map (mapRingHom φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wPk, wdelta, ih, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map,
      dXL_map]

theorem hmon_map (φ : K →+* E) (ij : ℕ × ℕ) : (hmon ij : K[X][X]).map (mapRingHom φ) = hmon ij := by
  simp [hmon]

end BaseChange

section Final

theorem wB_baseChange (C : Curve) (E : Type) [Field E] [DecidableEq E] [CharZero E] :
    wB (C.baseChange E) = (wB C).map (mapRingHom (Rat.castHom E)) := by
  show _ = Polynomial.mapRingHom (mapRingHom (Rat.castHom E)) (wB C)
  rw [wB, wB, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i k => ?_
  change wPk (C.baseChange E).toPoly (hmon ((holoIdxP C.n).get i)) k =
    (wPk C.toPoly (hmon ((holoIdxP C.n).get i)) k).map (mapRingHom (Rat.castHom E))
  rw [toPoly_baseChange, ← wPk_map, hmon_map]

theorem evalAt_baseChange (P : ℚ[X][X]) {K : Type} [Field K] [CharZero K] (x₀ : ℚ) (y₀ : K) :
    evalAt (P.map (mapRingHom (Rat.castHom K))) (x₀ : K) y₀ = (P.map (eval₂RingHom (Rat.castHom K) x₀)).eval y₀ := by
  rw [evalAt, Polynomial.map_map]
  congr 2
  refine Polynomial.ringHom_ext (fun a => by simp) (by simp)

theorem res_ne_zero_of_map {E : Type} [Field E] (φ : ℚ →+* E) (F P : ℚ[X][X])
    (h : resultant (F.map (mapRingHom φ)) (P.map (mapRingHom φ)) ≠ 0) : resultant F P ≠ 0 := by
  have hinj : Function.Injective (mapRingHom φ) := Polynomial.map_injective _ φ.injective
  intro h0
  apply h
  rw [show resultant (F.map (mapRingHom φ)) (P.map (mapRingHom φ)) =
      resultant (F.map (mapRingHom φ)) (P.map (mapRingHom φ)) F.natDegree P.natDegree by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj],
    resultant_map_map, show resultant F P F.natDegree P.natDegree = resultant F P from rfl, h0, map_zero]

open Classical in
/-- `Res_y(F, F_y) ≠ 0` and `Res_y(F, B) ≠ 0` for a class P curve over `ℚ` (through a point over `ℚ̄`). -/
theorem res_ne_zero_P (C : Curve) (hC : ClassP C) :
    resultant C.toPoly (derivative C.toPoly) ≠ 0 ∧ resultant C.toPoly (wB C) ≠ 0 := by
  set Ck := AlgebraicClosure ℚ
  set C' := C.baseChange Ck
  have hcast : (Rat.castHom Ck) = algebraMap ℚ Ck := Subsingleton.elim _ _
  have hF' : C'.toPoly = Risch.AlgC.M4.P4.FCk Ck C := by rw [toPoly_baseChange, hcast]
  have hirr : Irreducible C'.toPoly := hF' ▸ Risch.AlgC.M4.P4.irreducible_Ck Ck C hC
  have hv : C.low.length = C.n := hC.1.2.1
  have hn : C'.toPoly.natDegree = C'.n := hF' ▸ Risch.AlgC.M4.P4.FCk_natDegree Ck C hv
  have hn0 : C'.n ≠ 0 := by have := hC.1.1; show C.n ≠ 0; omega
  have hmon : C'.toPoly.Monic := Risch.GC.K.toPoly_monic C'
  -- `Res(F', F'_y) ≠ 0`
  have hrd : resultant C'.toPoly (derivative C'.toPoly) ≠ 0 := by
    intro h0
    have hd := dvd_of_resultant_eq_zero _ _ hmon hirr h0
    have hne : derivative C'.toPoly ≠ 0 := by
      intro h; have := natDegree_eq_zero_of_derivative_eq_zero h; omega
    have := natDegree_le_of_dvd hd hne
    have := natDegree_derivative_lt (p := C'.toPoly) (by omega)
    omega
  -- a point `A₀` with `F_y(A₀) ≠ 0`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Ck, (resultant C'.toPoly (derivative C'.toPoly)).eval x₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hrd (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (C'.toPoly.map (evalRingHom x₀)) (by
    rw [degree_eq_natDegree ((hmon.map _).ne_zero), (hmon.natDegree_map _), hn]; exact_mod_cast hn0)
  have hA : evalAt C'.toPoly x₀ y₀ = 0 := hy₀
  have hfy : evalAt (derivative C'.toPoly) x₀ y₀ ≠ 0 :=
    ne_zero_of_resultant _ _ hmon (evalRingHom x₀) y₀ hy₀ hx₀
  -- `Φ(B') ≠ 0`
  have hW := det_wmat_ne_zero _ _ (linIndep_f C' x₀ y₀ hA hfy hirr hn hn0)
  rw [det_wmat_f C' x₀ y₀ hA hfy] at hW
  have hΦB := left_ne_zero_of_mul hW
  have hrB : resultant C'.toPoly (wB C') ≠ 0 := by
    intro h0
    exact hΦB ((Φ_eq_zero_iff C' x₀ y₀ hA hfy hirr (by rw [hn]; exact hn0) _).2
      (dvd_of_resultant_eq_zero _ _ hmon hirr h0))
  refine ⟨res_ne_zero_of_map (Rat.castHom Ck) _ _ ?_, res_ne_zero_of_map (Rat.castHom Ck) _ _ ?_⟩
  · rw [← derivative_map, ← toPoly_baseChange]; exact hrd
  · rw [← toPoly_baseChange, ← wB_baseChange]; exact hrB

/-- **P7-S3. Non-Weierstrass base points exist.** For a class P curve over `ℚ` there is a nonzero `R ∈ ℚ[x]` such
that at every `x₀ ∈ ℚ` with `R(x₀) ≠ 0`, every point `(x₀, y₀)` over any field `K ⊇ ℚ` has `F_y ≠ 0`, a separable
fibre (H6), and `det M_g ≠ 0`. -/
theorem exists_nonWeierP (C : Curve) (hC : ClassP C) :
    ∃ R : ℚ[X], R ≠ 0 ∧ ∀ x₀ : ℚ, R.eval x₀ ≠ 0 → ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (y₀ : K),
      evalAt (C.baseChange K).toPoly (x₀ : K) y₀ = 0 →
        evalAt (derivative (C.baseChange K).toPoly) (x₀ : K) y₀ ≠ 0 ∧ (fibre (C.baseChange K) (x₀ : K)).Separable ∧
          Risch.GC.K.detK (taylorP (C.baseChange K) (x₀ : K) y₀ ((C.n - 1) * (C.n - 2) / 2)) ≠ 0 := by
  classical
  obtain ⟨h1, h2⟩ := res_ne_zero_P C hC
  refine ⟨resultant C.toPoly (derivative C.toPoly) * resultant C.toPoly (wB C), mul_ne_zero h1 h2, ?_⟩
  intro x₀ hx₀ K _ _ _ y₀ hy₀
  rw [eval_mul] at hx₀
  have hmon : C.toPoly.Monic := Risch.GC.K.toPoly_monic C
  set ψ : ℚ[X] →+* K := eval₂RingHom (Rat.castHom K) x₀ with hψ
  have hψr : ∀ r : ℚ[X], r.eval x₀ ≠ 0 → ψ r ≠ 0 := fun r hr => by
    rw [hψ, coe_eval₂RingHom, show ((x₀ : ℚ) : K) = Rat.castHom K x₀ from rfl, eval₂_at_apply]
    exact (map_ne_zero_iff _ (Rat.castHom K).injective).2 hr
  have hψF : ∀ P : ℚ[X][X], (P.map (mapRingHom (Rat.castHom K))).map (evalRingHom (x₀ : K)) = P.map ψ := fun P => by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a => by simp [hψ]) (by simp [hψ])
  have hyψ : (C.toPoly.map ψ).eval y₀ = 0 := by
    rw [← hψF, ← toPoly_baseChange]; exact hy₀
  have hfy : evalAt (derivative (C.baseChange K).toPoly) (x₀ : K) y₀ ≠ 0 := by
    rw [toPoly_baseChange, derivative_map, evalAt, hψF]
    exact ne_zero_of_resultant _ _ hmon ψ y₀ hyψ (hψr _ (left_ne_zero_of_mul hx₀))
  refine ⟨hfy, ?_, ?_⟩
  · -- H6: no common root of the fibre and its derivative in `K̄`
    have hfib : fibre (C.baseChange K) (x₀ : K) = C.toPoly.map ψ := by rw [fibre, toPoly_baseChange, hψF]
    rw [hfib, Polynomial.Separable]
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := AlgebraicClosure K) _ _).2 fun a => ?_
    by_cases ha : aeval a (C.toPoly.map ψ) = 0
    · right
      set j := algebraMap K (AlgebraicClosure K)
      have hj : ∀ P : ℚ[X][X], aeval a (P.map ψ) = (P.map (j.comp ψ)).eval a := fun P => by
        rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
      rw [derivative_map, hj]
      rw [hj] at ha
      refine ne_zero_of_resultant _ _ hmon (j.comp ψ) a ha ?_
      rw [RingHom.comp_apply]
      exact (map_ne_zero_iff _ j.injective).2 (hψr _ (left_ne_zero_of_mul hx₀))
    · exact Or.inl ha
  · rw [← length_holoIdxP]
    refine (detK_taylorP_ne_zero_iff (C.baseChange K) (x₀ : K) y₀ hy₀ hfy).2 ?_
    rw [wB_baseChange, evalAt, hψF]
    exact ne_zero_of_resultant _ _ hmon ψ y₀ hyψ (hψr _ (right_ne_zero_of_mul hx₀))

end Final

end Risch.AlgC.M4.P7
