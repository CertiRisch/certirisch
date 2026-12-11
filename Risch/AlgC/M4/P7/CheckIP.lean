import Risch.AlgC.M4.P7.GoodSmP
import Risch.AlgC.M4.B2
import Risch.AlgC.M4.P6.PointsP
import Risch.AlgC.M1.OrdRedGeoRed

/-!
# ADR 0062 P7 (A4, step 2): check (i) from `Ē = dĀ` (`checkI_of_redDiv`)

`normCoord C E c = Π_v charpolyAt(v, c)^{E(v)}`. Every root of `charpolyAt(v, c)` over an algebraically closed field is
`c`'s value at a point over `v` (`exists_pt_of_root`: a `K`-embedding of `κ(v)` sending `c̄` to the root,
`IntermediateField.exists_algHom_of_splits_of_aeval`). When `Ē = dĀ`, every `𝕂`-point over `E`'s support reduces
to `Ā`, so every root of `normCoord(E, x)` reduces to `x̄_A`, and its reduction is `(T − x̄_A)^d`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **A root of `charpolyAt(v, c)` is `c`'s value under an embedding of `κ(v)`.** -/
theorem exists_hom_of_root {T : Type} [Field T] [IsAlgClosed T] (τ : K →+* T) (v : HeightOneSpectrum (OC C))
    (c : OC C) (r : T) (hr : ((charpolyAt C v c).map τ).IsRoot r) :
    ∃ h : (OC C ⧸ v.asIdeal) →+* T,
      (∀ k : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) k)) = τ k) ∧
        h (Ideal.Quotient.mk v.asIdeal c) = r := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  let _ : Algebra K T := τ.toAlgebra
  set cb := Ideal.Quotient.mk v.asIdeal c
  have hint : ∀ s : OC C ⧸ v.asIdeal, IsIntegral K s ∧ ((minpoly K s).map (algebraMap K T)).Splits :=
    fun s => ⟨IsIntegral.of_finite K s, IsAlgClosed.splits _⟩
  have hroot : aeval r (minpoly K cb) = 0 := by
    have hk : Module.finrank K (OC C ⧸ v.asIdeal) / (minpoly K cb).natDegree ≠ 0 := by
      intro h0
      have := natDegree_charpolyAt C v c
      rw [charpolyAt, h0, pow_zero, natDegree_one] at this
      exact (Module.finrank_pos (R := K) (M := OC C ⧸ v.asIdeal)).ne' this.symm
    have h1 : ((minpoly K cb).map τ).eval r ^ (Module.finrank K (OC C ⧸ v.asIdeal) /
        (minpoly K cb).natDegree) = 0 := by
      rw [← eval_pow, ← Polynomial.map_pow]; exact hr
    rw [aeval_def, eval₂_eq_eval_map]
    exact pow_eq_zero_iff hk |>.1 h1
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hint hroot
  refine ⟨φ.toRingHom, fun k => ?_, hφ⟩
  have := φ.commutes k
  show φ (Ideal.Quotient.mk _ (algebraMap K (OC C) k)) = algebraMap K T k
  rw [Ideal.Quotient.mk_algebraMap]
  exact this

section Roots

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma intPoly_mul {P Q : 𝕂[X]} (hP : Risch.JacK.IntPoly P) (hQ : Risch.JacK.IntPoly Q) :
    Risch.JacK.IntPoly (P * Q) := fun k => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hP _) (norm_nonneg _) (hQ _)

lemma intPoly_prod_X_sub_C (s : Multiset 𝕂) (hs : ∀ r ∈ s, ‖r‖ ≤ 1) :
    Risch.JacK.IntPoly (s.map fun r => X - Polynomial.C r).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine intPoly_mul (fun k => ?_) (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    rw [coeff_sub, coeff_X, coeff_C]
    have ha := hs a (Multiset.mem_cons_self a s)
    split_ifs <;> first | omega | simp [ha]

end Roots

section CheckI

variable (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)

local notation "𝕂" => PadicAlgCl R.p

include hR in
lemma zmodK_res (c : K) (hc : ‖σ c‖ ≤ 1) : Risch.JacK.zmodK (R.res c) = Risch.JacK.rd (embσ σ c) := by
  have h := Risch.JacK.Unram.rd_psi (p := R.p) (⟨σ c, hc⟩ : ℤ_[R.p])
  rw [← hR.res_eq c hc, ← h]
  congr 1

include hR in
/-- **Check (i) from the roots.** A monic `U` whose roots over `𝕂` all lie in `a`'s residue disc passes check (i)
with `d = deg U`. -/
theorem checkI_of_roots (U : K[X]) (hU : U.Monic) (a : K) (ha : ‖σ a‖ ≤ 1)
    (hroots : ∀ r : 𝕂, (U.map (embσ σ)).IsRoot r → ‖r‖ ≤ 1 ∧ Risch.JacK.rd r = Risch.JacK.rd (embσ σ a)) :
    CheckI R U a U.natDegree := by
  classical
  set G := U.map (embσ σ)
  have hG : G.Monic := hU.map _
  have hG0 : G ≠ 0 := hG.ne_zero
  have hsplit : (G.roots.map fun r => X - Polynomial.C r).prod = G :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG IsAlgClosed.card_roots_eq_natDegree
  have hr1 : ∀ r ∈ G.roots, ‖r‖ ≤ 1 := fun r hr => (hroots r ((mem_roots hG0).1 hr)).1
  have hGi : Risch.JacK.IntPoly G := by rw [← hsplit]; exact intPoly_prod_X_sub_C _ hr1
  have hint : ∀ i, ‖σ (U.coeff i)‖ ≤ 1 := fun i => by
    have := hGi i
    rwa [coeff_map, norm_embσ] at this
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  refine ⟨fun i => (hR.isInt_iff _).2 (hint i), ?_⟩
  apply Polynomial.map_injective Risch.JacK.zmodK Risch.JacK.zmodK.injective
  have hlhs : (resPoly R U).map Risch.JacK.zmodK = Risch.JacK.redP G := by
    ext i
    rw [coeff_map, coeff_resPoly R hres0, zmodK_res R σ hR _ (hint i), Risch.JacK.coeff_redP, coeff_map]
  rw [hlhs, Risch.AlgC.M1.redP_prod G hG hGi hr1, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C,
    zmodK_res R σ hR a ha]
  have hall : ∀ r ∈ G.roots, X - Polynomial.C (Risch.JacK.rd r) = X - Polynomial.C (Risch.JacK.rd (embσ σ a)) := fun r hr => by
    rw [(hroots r ((mem_roots hG0).1 hr)).2]
  rw [Multiset.map_congr rfl hall, Multiset.map_const', Multiset.prod_replicate,
    IsAlgClosed.card_roots_eq_natDegree, hU.natDegree_map]

/-- **The points over `E`'s support reduce to `Ā` when `Ē = dĀ`.** -/
lemma pt_red_of_redDiv (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (E : Divisor C) (hE0 : 0 ≤ E) (Ab : PtK3 𝓀[𝕂]) (d : ℕ)
    (hred : redDivσP σ C E = (d : ℤ) • Finsupp.single Ab (1 : ℤ)) (v : Place C) (hv : E v ≠ 0) (P : PtK3 𝕂)
    (hP : OverPlσP (embσ σ) C v P) : redPtP P = Ab := by
  classical
  by_contra hne
  have h1 : redDivσP σ C E (redPtP P) = 0 := by
    rw [hred, Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hne), smul_zero]
  rw [redDivσP_apply' σ C E _ E.support subset_rfl] at h1
  have hpts : ∀ w, 0 ≤ ptsRedσP σ C w (redPtP P) := fun w => by
    rw [ptsRedσP_apply' σ C w (finite_over C σ hC hsm w)]; exact Nat.cast_nonneg _
  have hnn : ∀ w ∈ E.support, 0 ≤ E w * ptsRedσP σ C w (redPtP P) := fun w _ =>
    mul_nonneg (by have := hE0 w; simpa using this) (hpts w)
  have hv0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h1 v (Finsupp.mem_support_iff.2 hv)
  have hfin := finite_over C σ hC hsm v
  have hcard : 1 ≤ ptsRedσP σ C v (redPtP P) := by
    rw [ptsRedσP_apply' σ C v hfin]
    have : 0 < (hfin.toFinset.filter fun Q => redPtP Q = redPtP P).card :=
      Finset.card_pos.2 ⟨P, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 hP, rfl⟩⟩
    exact_mod_cast this
  have hEv : 0 < E v := lt_of_le_of_ne (by have := hE0 v; simpa using this) (Ne.symm hv)
  have : 0 < E v * ptsRedσP σ C v (redPtP P) := mul_pos hEv (by omega)
  omega

/-- **The degree of the coordinate norm.** -/
lemma natDegree_normCoord (E : Divisor C) (hE0 : 0 ≤ E) (c : OC C) :
    ((normCoord C E c).natDegree : ℤ) = ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      E (.inl v) * (Module.finrank K (OC C ⧸ v.asIdeal) : ℤ) := by
  rw [normCoord, natDegree_prod_of_monic _ _ fun v _ => (charpolyAt_monic C v c).pow _, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natDegree_pow, natDegree_charpolyAt, Nat.cast_mul, Int.toNat_of_nonneg (by have := hE0 (.inl v); simpa using this)]

include hR in
/-- **The degree of `Ē`.** -/
lemma degK3_redDivσP_aff (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (E : Divisor C) (hEaff : ∀ w, E (.inr w) = 0) :
    degK3 (redDivσP σ C E) = ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      E (.inl v) * (Module.finrank K (OC C ⧸ v.asIdeal) : ℤ) := by
  classical
  rw [degK3_redDivσP R C E, Finsupp.sum]
  rw [← Finset.sum_preimage (s := E.support) (f := Sum.inl) (hf := Sum.inl_injective.injOn)
    (g := fun w => E w * ({P : PtK3 𝕂 | OverPlσP (embσ σ) C w P}.ncard : ℤ)) (fun w hw hw' => by
      rcases w with v | w
      · exact absurd ⟨v, rfl⟩ hw'
      · rw [hEaff w, zero_mul])]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2
  have hset : {P : PtK3 𝕂 | OverPlσP (embσ σ) C (.inl v) P} =
      Sum.inl '' {q : 𝕂 × 𝕂 | OverPlσP (embσ σ) C (.inl v) (.inl q)} := by
    ext P
    rcases P with q | u
    · simp
    · simp only [Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      exact fun h => h
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, (ncard_overPlσP C (embσ σ) v hsm).1]

include hR in
/-- **Check (i) from `Ē = dĀ`** (`checkI_of_redDiv`, §2.28.2 (A) step 4). -/
theorem checkI_of_redDiv (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (E : Divisor C) (hE0 : 0 ≤ E)
    (hEaff : ∀ w, E (.inr w) = 0) (xA yA : K) (hxA : ‖σ xA‖ ≤ 1) (hyA : ‖σ yA‖ ≤ 1) (d : ℕ)
    (hred : redDivσP σ C E =
      (d : ℤ) • Finsupp.single (.inl (Risch.JacK.rd (embσ σ xA), Risch.JacK.rd (embσ σ yA))) (1 : ℤ)) :
    CheckI R (normCoord C E (xOC C)) xA d ∧ CheckI R (normCoord C E (yOC C)) yA d := by
  classical
  set S := E.support.preimage Sum.inl Sum.inl_injective.injOn
  -- the points over the support
  have hpt : ∀ v ∈ S, ∀ ξ η, OverPlσP (embσ σ) C (.inl v) (.inl (ξ, η)) →
      ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ Risch.JacK.rd ξ = Risch.JacK.rd (embσ σ xA) ∧
        Risch.JacK.rd η = Risch.JacK.rd (embσ σ yA) := by
    intro v hv ξ η hP
    have hv' : E (.inl v) ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_preimage.1 hv)
    have h := pt_red_of_redDiv C R σ hC hsm E hE0 _ d hred (.inl v) hv' _ hP
    by_cases hξ : ‖ξ‖ ≤ 1
    · rw [redPtP_int ξ η hξ, Sum.inl.injEq, Prod.mk.injEq] at h
      have hη : ‖η‖ ≤ 1 := by
        refine Risch.JacK.norm_le_one_of_root_int (((Risch.GC.K.toPoly_monic C).map _).map _) (fun k => ?_) hP.1
        rw [coeff_map, coe_evalRingHom, coeff_map, coe_mapRingHom]
        refine Risch.JacK.norm_eval_le_one (fun j => ?_) hξ
        rw [coeff_map, norm_embσ]; exact hint k j
      exact ⟨hξ, hη, h.1, h.2⟩
    · rw [redPtP_nonint ξ η hξ] at h
      exact absurd h Sum.inr_ne_inl
  -- the roots of the coordinate norms
  have hroot_pt : ∀ (c : OC C) (r : 𝕂), ((normCoord C E c).map (embσ σ)).IsRoot r →
      ∃ v ∈ S, ∃ h : (OC C ⧸ v.asIdeal) →+* 𝕂,
        (∀ k : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) k)) = embσ σ k) ∧
          h (Ideal.Quotient.mk v.asIdeal c) = r := by
    intro c r hr
    rw [normCoord, Polynomial.map_prod, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨v, hv, hr⟩ := hr
    rw [Polynomial.map_pow, eval_pow, pow_eq_zero_iff'] at hr
    obtain ⟨h, hK, hc⟩ := exists_hom_of_root C (embσ σ) v c r hr.1
    exact ⟨v, hv, h, hK, hc⟩
  have hdeg : ∀ c : OC C, (normCoord C E c).natDegree = d := fun c => by
    have h1 := natDegree_normCoord C E hE0 c
    rw [← degK3_redDivσP_aff C R σ hR hsm E hEaff, hred, degK3_zsmul] at h1
    have h2 : degK3 (Finsupp.single (.inl (Risch.JacK.rd (embσ σ xA), Risch.JacK.rd (embσ σ yA)) :
        PtK3 𝓀[𝕂]) (1 : ℤ)) = 1 := by
      rw [degK3, Finsupp.sum_single_index rfl]
    rw [h2, mul_one] at h1
    exact_mod_cast h1
  constructor
  · rw [← hdeg (xOC C)]
    refine checkI_of_roots R σ hR _ (normCoord_monic C E _) xA hxA fun r hr => ?_
    obtain ⟨v, hv, h, hK, hc⟩ := hroot_pt _ r hr
    have hP := overPlσP_of_hom C (embσ σ) v h hK
    rw [hc] at hP
    obtain ⟨h1, -, h3, -⟩ := hpt v hv _ _ hP
    exact ⟨h1, h3⟩
  · rw [← hdeg (yOC C)]
    refine checkI_of_roots R σ hR _ (normCoord_monic C E _) yA hyA fun r hr => ?_
    obtain ⟨v, hv, h, hK, hc⟩ := hroot_pt _ r hr
    have hP := overPlσP_of_hom C (embσ σ) v h hK
    rw [hc] at hP
    obtain ⟨-, h2, -, h4⟩ := hpt v hv _ _ hP
    exact ⟨h2, h4⟩

end CheckI

end Risch.AlgC.M4.P7
