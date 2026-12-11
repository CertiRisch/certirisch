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

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6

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

end CheckI

end Risch.AlgC.M4.P7
