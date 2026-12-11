import Risch.AlgC.M4.P7.CheckIP
import Risch.AlgC.M4.RationalPt

/-!
# ADR 0062 P7 (A4, step 3): divisor bookkeeping for the torsion theorem

* `degP D = Σ D(v)·[κ(v) : K]`: the degree over `K`, additive; `0` on principal divisors (`degP_principal`, from
  `degK3_liftDivP_nonneg` both ways); it is `deg D̄` (`degK3_redDivσP_eq`); `E ≥ 0` of degree `0` is `0`;
* `redDivσP` is additive (`redDivσP_add`, `redDivσP_zsmul`), and sends the place of a rational integral point `A` to
  `Ā` (`redDivσP_single_placeAt`);
* `PrincipalRel` composes (`rel_trans`, `rel_nsmul`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The degree over `K`. -/
noncomputable def degP (D : Divisor C) : ℤ := D.sum fun v m => m * (cntP C v : ℤ)

lemma degP_add (D E : Divisor C) : degP C (D + E) = degP C D + degP C E := by
  unfold degP
  exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)

lemma degP_zsmul (k : ℤ) (D : Divisor C) : degP C (k • D) = k * degP C D := by
  unfold degP
  rw [Finsupp.sum_smul_index' (fun _ => by ring), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul]; ring

lemma degP_neg (D : Divisor C) : degP C (-D) = -degP C D := by
  rw [← neg_one_zsmul, degP_zsmul]; ring

lemma degP_single (v : Place C) (m : ℤ) : degP C (Finsupp.single v m) = m * cntP C v := by
  unfold degP; rw [Finsupp.sum_single_index (by ring)]

lemma rel_trans {F G H : Divisor C} {a b : FF C} (ha : PrincipalRel C F G a) (hb : PrincipalRel C G H b) :
    PrincipalRel C F H (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, fun p => by
    rw [Place.val_mul'K, ha.2 p, hb.2 p, ← WithZero.exp_add]; congr 1; ring⟩

lemma rel_nsmul {F G : Divisor C} {a : FF C} (ha : PrincipalRel C F G a) (k : ℕ) :
    PrincipalRel C (k • F) (k • G) (a ^ k) := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact one_ne_zero, fun p => ?_⟩
    rw [pow_zero, Place.val_one'K, zero_smul, zero_smul, Finsupp.coe_zero, Pi.zero_apply, sub_self,
      WithZero.exp_zero]
  | succ k ih =>
    refine ⟨pow_ne_zero _ ha.1, fun p => ?_⟩
    rw [pow_succ, Place.val_mul'K, ih.2 p, ha.2 p, ← WithZero.exp_add, succ_nsmul, succ_nsmul]
    congr 1
    simp only [Finsupp.coe_add, Pi.add_apply]
    ring

/-- **`E ≥ 0` of degree `0` is `0`.** -/
lemma eq_zero_of_degP (E : Divisor C) (hE0 : 0 ≤ E) (h : degP C E = 0) : E = 0 := by
  classical
  unfold degP Finsupp.sum at h
  have hnn : ∀ v ∈ E.support, 0 ≤ E v * (cntP C v : ℤ) := fun v _ =>
    mul_nonneg (by have := hE0 v; simpa using this) (Nat.cast_nonneg _)
  ext v
  by_contra hv
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h v (Finsupp.mem_support_iff.2 hv)
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact hv h1
  · exact (cntP_pos C v).ne' (by exact_mod_cast h1)

section Sigma

variable {p : ℕ} [hp : Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

/-- **Principal divisors have degree `0`.** -/
theorem degP_principal (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsm𝕂 : SmoothProjP C.n (C.toPoly.map (mapRingHom (embσ σ))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmC : SmoothCp (bivσ σ C.toPoly))
    (hsmCI : SmoothCp (bivσ σ C.atInf.toPoly)) (D : Divisor C) (a : FF C) (ha : PrincipalRel C D 0 a) :
    degP C D = 0 := by
  have h1 : a ∈ LSpace C (-D) := fun v => by
    rw [ha.2 v, Finsupp.coe_zero, Pi.zero_apply, zero_sub, Finsupp.coe_neg, Pi.neg_apply]
  have h2 : a⁻¹ ∈ LSpace C D := fun v => by
    rw [Place.val_inv'K C v ha.1, ha.2 v, ← WithZero.exp_neg, Finsupp.coe_zero, Pi.zero_apply, zero_sub, neg_neg]
  have e1 := degK3_liftDivP_nonneg C σ hC hsq hsm hsm𝕂 hint hsmC hsmCI _ a h1 ha.1
  have e2 := degK3_liftDivP_nonneg C σ hC hsq hsm hsm𝕂 hint hsmC hsmCI _ a⁻¹ h2 (inv_ne_zero ha.1)
  rw [degK3_liftDivP_eq C _ hC hsq hsm] at e1 e2
  change 0 ≤ degP C (-D) at e1
  change 0 ≤ degP C D at e2
  rw [degP_neg] at e1
  omega

lemma redDivσP_add (D E : Divisor C) : redDivσP σ C (D + E) = redDivσP σ C D + redDivσP σ C E := by
  unfold redDivσP
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma redDivσP_zsmul (k : ℤ) (D : Divisor C) : redDivσP σ C (k • D) = k • redDivσP σ C D := by
  unfold redDivσP
  rw [Finsupp.sum_smul_index' (h := fun v m => m • ptsRedσP σ C v) (fun _ => zero_smul _ _), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_smul]

lemma redDivσP_nsmul (k : ℕ) (D : Divisor C) : redDivσP σ C (k • D) = k • redDivσP σ C D := by
  rw [← natCast_zsmul, redDivσP_zsmul, natCast_zsmul]

lemma redDivσP_sub (D E : Divisor C) : redDivσP σ C (D - E) = redDivσP σ C D - redDivσP σ C E := by
  rw [sub_eq_add_neg, redDivσP_add, ← neg_one_zsmul, redDivσP_zsmul, neg_one_zsmul, ← sub_eq_add_neg]

/-- **The place of a rational integral point reduces to its reduction.** -/
theorem redDivσP_single_placeAt (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (xA yA : K) (hxA : ‖σ xA‖ ≤ 1) (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA) :
    redDivσP σ C (Finsupp.single (.inl vA) 1) =
      Finsupp.single (.inl (Risch.JacK.rd (embσ σ xA), Risch.JacK.rd (embσ σ yA))) 1 := by
  classical
  have hn : 2 ≤ C.n := by have := hC.1; omega
  set P₀ : PtK3 𝕂 := .inl (embσ σ xA, embσ σ yA)
  have hmkx : Ideal.Quotient.mk vA.asIdeal (xOC C) = algebraMap K (OC C ⧸ vA.asIdeal) xA := by
    refine mk_eq_of_placeAt C vA _ xA ?_
    rw [IsScalarTower.algebraMap_apply K K[X] (OC C)]
    have := hvA.1
    rw [map_sub] at this
    exact this
  have hmky : Ideal.Quotient.mk vA.asIdeal (yOC C) = algebraMap K (OC C ⧸ vA.asIdeal) yA := by
    refine mk_eq_of_placeAt C vA _ yA ?_
    rw [IsScalarTower.algebraMap_apply K K[X] (OC C)]
    exact hvA.2
  have honly : ∀ P, OverPlσP (embσ σ) C (.inl vA) P → P = P₀ := by
    intro P hP
    rcases P with ⟨ξ, η⟩ | u
    · obtain ⟨h, hK, hx, hy⟩ := exists_hom_of_overPlσP C (embσ σ) vA hsm ξ η hP
      rw [hmkx, ← Ideal.Quotient.mk_algebraMap, hK] at hx
      rw [hmky, ← Ideal.Quotient.mk_algebraMap, hK] at hy
      rw [← hx, ← hy]
    · exact (show False from hP).elim
  have hfin := finite_over C σ hC hsm (.inl vA)
  have hne : {P : PtK3 𝕂 | OverPlσP (embσ σ) C (.inl vA) P}.Nonempty := by
    rw [← Set.ncard_pos hfin]
    have h1 : {P : PtK3 𝕂 | OverPlσP (embσ σ) C (.inl vA) P}.ncard = 1 := by
      have hset : {P : PtK3 𝕂 | OverPlσP (embσ σ) C (.inl vA) P} =
          Sum.inl '' {q : 𝕂 × 𝕂 | OverPlσP (embσ σ) C (.inl vA) (.inl q)} := by
        ext P
        rcases P with q | u
        · simp
        · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
          exact fun h => h
      rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, (ncard_overPlσP C (embσ σ) vA hsm).1,
        finrank_placeAt C σ hsm hn xA yA vA hvA]
    omega
  obtain ⟨P, hP⟩ := hne
  have hP0 : OverPlσP (embσ σ) C (.inl vA) P₀ := honly P hP ▸ hP
  have hset : hfin.toFinset = {P₀} := by
    ext Q
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨honly Q, fun h => h ▸ hP0⟩
  rw [redDivσP, Finsupp.sum_single_index (h := fun v m => m • ptsRedσP σ C v) (zero_smul _ _), one_smul, ptsRedσP, dif_pos hfin, hset,
    Finset.sum_singleton, redPtP_int _ _ (by rw [norm_embσ]; exact hxA)]

end Sigma

/-- **`deg D̄ = degP D`.** -/
theorem degK3_redDivσP_eq (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (D : Divisor C) :
    degK3 (redDivσP σ C D) = degP C D := by
  rw [degK3_redDivσP R C D, degP]
  refine Finsupp.sum_congr fun v _ => ?_
  rw [ncard_over C (embσ σ) hC hsq hsm v]

end Risch.AlgC.M4.P7
