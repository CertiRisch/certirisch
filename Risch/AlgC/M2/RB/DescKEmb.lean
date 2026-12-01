import Risch.AlgC.M2.RB.DescKOver
import Risch.AlgC.M2.RB.PrinKInfVal
import Risch.AlgC.M1.DescentFin
import Risch.G5.K.RedDS2
import Risch.G5.K.InfBound

/-!
# ADR 0058 part B, B3: M2-S25K, 2: a `DPlace` over each finite `K`-place, per embedding

Milestone 1's `dplace_of_emb` (M1-S25-2) over `K`: for a finite place `v` of `FF(C_K)` and a ring
hom `σ` of its residue field into `Ck` extending `τ`, a place of `L` over `v` through the point
`(σ x̄, σ ȳ)` (milestone 1's `exists_dplace`, a point of the ℚ curve over `Ck`), on which the
constant coefficient of an element of `OC(C_K)` is `σ` of its residue. Coordinates over `K[x]` by
G5's `coOCK`.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M2

section Coeff0K
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] {K : Type} [Field K] (τ : K →+* Ck)

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

lemma coeff0_eval₂K {s : LaurentSeries Ck} (hs : (0 : WithTop ℤ) ≤ s.orderTop) (q : K[X]) :
    (0 : WithTop ℤ) ≤ (q.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s).orderTop ∧
      (q.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s).coeff 0 = q.eval₂ τ (s.coeff 0) := by
  classical
  induction q using Polynomial.induction_on with
  | C a =>
    rw [eval₂_C, eval₂_C, RingHom.comp_apply]
    exact nn_C _
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add]
    exact ⟨le_trans (le_min hp.1 hq.1) HahnSeries.min_orderTop_le_orderTop_add,
      by rw [HahnSeries.coeff_add, hp.2, hq.2]⟩
  | monomial k a _ =>
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply]
    have hC := nn_C (τ a)
    have hp := coeff_zero_pow hs (k + 1)
    exact ⟨nonneg_mul hC.1 hp.1, by rw [coeff_zero_mul hC.1 hp.1, hC.2, hp.2]⟩

lemma coeff0_sum_eval₂K {s Y : LaurentSeries Ck} (hs : (0 : WithTop ℤ) ≤ s.orderTop)
    (hY : (0 : WithTop ℤ) ≤ Y.orderTop) {n : ℕ} (b : Fin n → K[X]) :
    (0 : WithTop ℤ) ≤ (∑ k : Fin n, (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).orderTop ∧
      (∑ k : Fin n, (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).coeff 0 =
        ∑ k : Fin n, (b k).eval₂ τ (s.coeff 0) * Y.coeff 0 ^ (k : ℕ) := by
  classical
  have hterm : ∀ k : Fin n, (0 : WithTop ℤ) ≤ ((b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).orderTop ∧
      ((b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) s * Y ^ (k : ℕ)).coeff 0 = (b k).eval₂ τ (s.coeff 0) * Y.coeff 0 ^ (k : ℕ) :=
    fun k => by
      have h1 := coeff0_eval₂K τ hs (b k)
      have h2 := coeff_zero_pow hY k
      exact ⟨nonneg_mul h1.1 h2.1, by rw [coeff_zero_mul h1.1 h2.1, h1.2, h2.2]⟩
  have := nn_sum Finset.univ _ fun k _ => (hterm k).1
  exact ⟨this.1, by rw [this.2]; exact Finset.sum_congr rfl fun k _ => (hterm k).2⟩

end Coeff0K

section EmbK

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- `φ` of `embRK` of a polynomial in `x` and `y` over `K`. -/
lemma phi_embRK_sum (R : AlgReal inp Ck L) (τ : K →+* Ck) (q : DPlace Ck L)
    (b : Fin (inp.C.baseChange K).n → K[X]) :
    q.φ (embRK K R τ (∑ k, algebraMap (RatFunc K) (FF (inp.C.baseChange K))
      (algebraMap K[X] (RatFunc K) (b k)) * yF (inp.C.baseChange K) ^ (k : ℕ))) =
      ∑ k, (b k).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (q.φ R.x) * (q.φ R.y) ^ (k : ℕ) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, embRK_y, ← IsScalarTower.algebraMap_apply, embRK_poly, map_mul, map_pow,
    phi_poly]

/-- An element of positive order at `p` (over the finite `K`-place `v`) lies in `v`. -/
lemma mem_of_order_posK (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) (k : ℕ)
    (hD : DOverK K R τ p (.inl v) k) (z : Risch.GC.K.OC (inp.C.baseChange K))
    (hz : (z : FF (inp.C.baseChange K)) ≠ 0)
    (hpos : 1 ≤ (p.φ (embRK K R τ z)).order) : z ∈ v.asIdeal := by
  have hvne : Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) z ≠ 0 := by
    simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 hz
  have hord := hD.2 _ (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) z)) hz
    (by rw [neg_neg, WithZero.exp_log hvne])
  rw [hord] at hpos
  have hj : 0 < -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) z) := by
    by_contra hle; push Not at hle; nlinarith
  have hlt : Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) z < 1 := by
    rw [← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  exact (v.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange K)) _).1 hlt

set_option synthInstance.maxHeartbeats 200000 in
/-- **M1-S25-2 over `K`.** For a finite `K`-place `v` and a ring hom `σ` of its residue field into
`Ck` extending `τ`, a place of `L` over `v` on which `OC(C_K)`'s constant coefficients are `σ` of
the residues. -/
theorem dplace_of_embK (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K)))
    (σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →+* Ck)
    (hστ : ∀ c : K, σ (Ideal.Quotient.mk v.asIdeal
      (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (Polynomial.C c))) = τ c) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inl v) e ∧ (0 : WithTop ℤ) ≤ (q.φ R.x).orderTop ∧
      ∀ c : Risch.GC.K.OC (inp.C.baseChange K), (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ c)).orderTop ∧
        (q.φ (embRK K R τ c)).coeff 0 = σ (Ideal.Quotient.mk v.asIdeal c) := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, -⟩ := infData_facts hS
  have hfK := cb_superF_bc K inp.C hT
  obtain ⟨f, hf, -, -, -, -, gw, hgw⟩ := bcCurve_facts (K := K) inp.C hS
  have hfe : f = mapP (K := K) T := Option.some.inj (hf.symm.trans hfK)
  let mk := Ideal.Quotient.mk v.asIdeal
  let ρ : Risch.GC.K.OC (inp.C.baseChange K) →+* Ck := σ.comp mk
  let ξ := ρ (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) X)
  let η := ρ (Risch.GC.K.yOC (inp.C.baseChange K))
  have hρq : ∀ b : K[X], ρ (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) b) = b.eval₂ τ ξ := by
    intro b
    have : ρ.comp (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))) = Polynomial.eval₂RingHom τ ξ := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]; exact hστ c
      · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]; rfl
    exact congrArg (fun g : K[X] →+* Ck => g b) this
  have hρc : ∀ c : Risch.GC.K.OC (inp.C.baseChange K), ρ c = ∑ k : Fin (inp.C.baseChange K).n,
      (Risch.G5.K.coOCK (inp.C.baseChange K) hf gw hgw c k).eval₂ τ ξ * η ^ (k : ℕ) := by
    intro c
    have hA : c = ∑ k : Fin (inp.C.baseChange K).n, algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))
        (Risch.G5.K.coOCK (inp.C.baseChange K) hf gw hgw c k) * Risch.GC.K.yOC (inp.C.baseChange K) ^ (k : ℕ) := by
      apply Subtype.ext
      rw [Risch.G5.K.coOC_specK (inp.C.baseChange K) hf gw hgw c]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    conv_lhs => rw [hA]
    simp only [map_sum, map_mul, map_pow, hρq]
    rfl
  have hon : η ^ inp.C.n = (tCk (Ck := Ck) T).eval ξ := by
    have hy : Risch.GC.K.yOC (inp.C.baseChange K) ^ (inp.C.baseChange K).n =
        algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (CPolynomial.toPoly f) := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      exact Risch.G5.K.yF_pow_nK (inp.C.baseChange K) hf
    have h1 : η ^ inp.C.n = ρ (Risch.GC.K.yOC (inp.C.baseChange K) ^ (inp.C.baseChange K).n) := by
      rw [map_pow]; rfl
    rw [h1, hy, hρq, hfe, ebc_toPoly_mapP, eval₂_map, tCk, eval_map]
    congr 1
    exact RingHom.ext_rat _ _
  obtain ⟨q, D, hφ, hφy, -⟩ := exists_dplace hS R hT ξ η hon
  have hsx : q.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
  have hs0 : (0 : WithTop ℤ) ≤ D.s.orderTop ∧ D.s.coeff 0 = ξ := by
    have h1 : D.s = Cc ξ + (D.s - Cc ξ) := by ring
    have h2 : (0 : WithTop ℤ) ≤ (D.s - Cc ξ).orderTop := by
      rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
    refine ⟨?_, ?_⟩
    · rw [h1]; exact le_trans (le_min (orderTop_C ξ) h2) HahnSeries.min_orderTop_le_orderTop_add
    · have h3 : (D.s - Cc ξ).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
      rw [HahnSeries.coeff_sub, (nn_C ξ).2] at h3
      exact sub_eq_zero.1 h3
  have hval : ∀ c : Risch.GC.K.OC (inp.C.baseChange K), (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ c)).orderTop ∧
      (q.φ (embRK K R τ c)).coeff 0 = σ (mk c) := by
    intro c
    have hc := Risch.G5.K.coOC_specK (inp.C.baseChange K) hf gw hgw c
    rw [Risch.G5.K.InRK] at hc
    rw [hc, phi_embRK_sum, hsx, hφy]
    have := coeff0_sum_eval₂K τ hs0.1 D.hY0 (Risch.G5.K.coOCK (inp.C.baseChange K) hf gw hgw c)
    refine ⟨this.1, ?_⟩
    rw [this.2, hs0.2, D.hYc]
    exact (hρc c).symm
  -- the place is seen
  obtain ⟨c0, hc0v, hc00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hc0F : (c0 : FF (inp.C.baseChange K)) ≠ 0 := fun h => hc00 (Subtype.ext h)
  have hφ0 : q.φ (embRK K R τ c0) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hc0F)
  have hpos : 1 ≤ (q.φ (embRK K R τ c0)).order := by
    obtain ⟨h1, h2⟩ := hval c0
    rw [show mk c0 = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc0v, map_zero] at h2
    exact order_pos_of hφ0 h1 h2
  obtain ⟨P, e, hPe⟩ := dplace_overK K R τ q ⟨c0, hc0F, by omega⟩
  rcases P with v' | w
  · have hvv : v = v' := by
      have hle : v.asIdeal ≤ v'.asIdeal := by
        intro c hc
        by_cases hc0 : c = 0
        · rw [hc0]; exact v'.asIdeal.zero_mem
        have hcF : (c : FF (inp.C.baseChange K)) ≠ 0 := fun h => hc0 (Subtype.ext h)
        refine mem_of_order_posK K R τ q v' e hPe c hcF ?_
        have hφc : q.φ (embRK K R τ c) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hcF)
        obtain ⟨h1, h2⟩ := hval c
        rw [show mk c = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero] at h2
        exact order_pos_of hφc h1 h2
      have := v.isMaximal.eq_of_le v'.isPrime.ne_top hle
      cases v; cases v'; simp only at this; subst this; rfl
    subst hvv
    exact ⟨q, e, hPe, by rw [hsx]; exact hs0.1, hval⟩
  · exfalso
    obtain ⟨e', he', hxo⟩ := neg_order_of_DOverK_inf K R τ q w hPe
    have := hs0.1
    rw [← hsx, hxo] at this
    have := WithTop.coe_le_coe.1 this
    omega

end EmbK

end Risch.AlgC.M2
