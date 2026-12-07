import Risch.AlgC.M3.DS1Main3
import Risch.AlgC.M3.BaseChange3
import Risch.AlgC.M3.RiemFrob3
import Risch.G5.K.RedPrincipal2

/-!
# ADR 0060 stage S4: D-S3e on the K1 model (`red_principalσ3`, `red_principal3`)

Milestone 2's `red_principalσ` on `PtK3`: D-S1 everywhere (`specialization_cases3`), the bridge
(`ordK_bridgeσ3`, `overPl_uniqueσ3`), and the K1 helpers below (scaling, finiteness, curve membership and
uniqueness of the place under a point).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued Risch.G5

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `ordK3` is unchanged by a nonzero constant factor. -/
lemma ordK3_smul {L : Type} [Field L] (n : ℕ) (F : L[X]) (b : Fin n → L[X]) (c : L) (hc : c ≠ 0)
    (P : PtK3 L) : ordK3 n F (fun k => Polynomial.C c * b k) P = ordK3 n F b P := by
  rcases P with ⟨ξ, η⟩ | u
  · exact Risch.G5.ordK_smul n F b c hc (some (ξ, η))
  · show (evalBr _ _).orderTop = (evalBr _ _).orderTop
    have : evalBr (fun k => Polynomial.C c * b k) ((infDatumK1 n F).br u) =
        HahnSeries.C c * evalBr b ((infDatumK1 n F).br u) := by
      rw [evalBr, evalBr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval₂_mul, eval₂_C, mul_assoc]
    rw [this, HahnSeries.orderTop_mul, HahnSeries.C_apply, HahnSeries.orderTop_single hc, WithTop.coe_zero, zero_add]

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- A point over a place is on the curve. -/
lemma overPl3_onCurveσ (σ : K →+* 𝕂) {f : Poly K} (v : Risch.GC.K.Place C) (P : PtK3 𝕂)
    (h : OverPlσ3 σ C f v P) : onCurveK3 C.n (Risch.G5.K.toKKσ σ (CPolynomial.toPoly f)) P := by
  rcases v with v | w <;> rcases P with ⟨ξ, η⟩ | u
  · exact Risch.G5.K.overPl_onCurveσ C σ (.inl v) (some (ξ, η)) h
  · exact (show False from h).elim
  · exact (show False from h).elim
  · show (infDatumK1 C.n ((CPolynomial.toPoly f).map σ)).R.IsRoot u
    rw [infDatumK1_R_map]; exact h.1

variable {C}

/-- The points over a place are finitely many. -/
lemma overPl3_finiteσ {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : Risch.GC.K.GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (σ : K →+* 𝕂) (v : Risch.GC.K.Place C) :
    {P : PtK3 𝕂 | OverPlσ3 σ C f v P}.Finite := by
  classical
  rcases v with v | w
  · have hM := (Risch.G5.K.overPl_finiteσ C hf gw hgw σ (.inl v)).preimage (Option.some_injective _).injOn
    refine (hM.image Sum.inl).subset ?_
    rintro (x | u) hP
    · exact ⟨x, hP, rfl⟩
    · exact (show False from hP).elim
  · obtain ⟨q, -, hqirr, -, hiff⟩ := overInf_iff_minpoly σ hf w
    have hq0 : q.map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hqirr.ne_zero
    refine ((((q.map σ).roots.toFinset).image (Sum.inr : 𝕂 → PtK3 𝕂)).finite_toSet).subset ?_
    rintro (x | u) hP
    · exact (show False from hP).elim
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset]
      refine ⟨u, (mem_roots hq0).2 ?_, rfl⟩
      rw [IsRoot, eval_map]; exact (hiff u).1 hP

/-- A point lies over at most one place. -/
lemma overPl3_atMostOneσ {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : Risch.GC.K.GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (σ : K →+* 𝕂) (v₁ v₂ : Risch.GC.K.Place C)
    (P : PtK3 𝕂) (h₁ : OverPlσ3 σ C f v₁ P) (h₂ : OverPlσ3 σ C f v₂ P) : v₁ = v₂ := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgw
    exact zero_ne_one hgw
  rcases P with ⟨ξ, η⟩ | u
  · rcases v₁ with v₁ | w₁
    swap
    · exact (show False from h₁).elim
    rcases v₂ with v₂ | w₂
    swap
    · exact (show False from h₂).elim
    congr 1
    apply HeightOneSpectrum.ext
    rw [Risch.G5.K.overPl_inl_eqσ C hf gw hgw σ v₁ ξ η h₁, Risch.G5.K.overPl_inl_eqσ C hf gw hgw σ v₂ ξ η h₂]
  · rcases v₁ with v₁ | w₁
    · exact (show False from h₁).elim
    rcases v₂ with v₂ | w₂
    · exact (show False from h₂).elim
    rw [over_inr_unique hf hf0 σ u w₁ w₂ h₁ h₂]

end Risch.AlgC.M3
