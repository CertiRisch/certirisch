import Risch.AlgC.M2.RB.DescKInf

/-!
# ADR 0058 part B, B3: M2-S25K, 5: elements without poles; `DPlace`s over every `K`-place

* `const_of_noPoles`: an element of `L` with order `≥ 0` at every place of `L` is a constant: its
  power-basis coordinates lie in `Ck[x]` (milestone 1's `coord_poly`), and at the place at infinity
  the terms `bₖ(x)·yᵏ` have distinct orders `−n·deg bₖ − d·k` (`orderTop_cmp_inf`), all `< 0` but
  for a constant. This replaces milestone 1's lifted degree in M1-S25's last step (there is no
  prime for a general algebraic `K`).
* `dplace_surjK`: M1-S25b over `K`: every `K`-place has a place of `L` over it.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M2

section Const

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `φ` of a polynomial expression in `x` and `y` over `Ck`. -/
lemma phi_aeval_sum (q : DPlace Ck L) (x y : L) {n : ℕ} (b : Fin n → Ck[X]) :
    q.φ (∑ k : Fin n, aeval x (b k) * y ^ (k : ℕ)) = ∑ k : Fin n, aeval (q.φ x) (b k) * (q.φ y) ^ (k : ℕ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_def, aeval_def, hom_eval₂]
  congr 2
  ext c : 1
  simp only [RingHom.comp_apply, q.φ_C, Risch.GCInt.C_eq_algebraMap']

/-- **An element of `L` without poles is a constant.** -/
theorem const_of_noPoles (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (t : L)
    (ht : ∀ q : DPlace Ck L, 0 ≤ (q.φ t).order) : ∃ c : Ck, t = algebraMap Ck L c := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, hn2, hd2, hgcd, -⟩ := infData_facts hS
  have hn : 0 < inp.C.n := by omega
  obtain ⟨b, hb⟩ := coord_poly hS R t fun q _ => ht q
  obtain ⟨q, hx0, hxo, hy0, hyo⟩ := exists_dplace_inf hS R hT
  set s := q.φ R.x
  set Y := q.φ R.y
  have hs : s.orderTop = ((-(inp.C.n : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, hxo]
  have hdeg : (tCk (Ck := Ck) T).natDegree = T.natDegree := by
    rw [tCk, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Ck).injective,
      CPolynomial.natDegree_toPoly]
  have hY : Y.orderTop = ((-((tCk (Ck := Ck) T).natDegree : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy0, hyo]
  have hcop : Nat.Coprime inp.C.n (tCk (Ck := Ck) T).natDegree := by rw [hdeg]; exact hgcd
  have hd1 : 1 ≤ (tCk (Ck := Ck) T).natDegree := by rw [hdeg]; omega
  have hφt : q.φ t = ∑ k, aeval s (b k) * Y ^ (k : ℕ) := by rw [hb, phi_aeval_sum]
  -- every nonzero coordinate is a constant at `k = 0`
  have hkey : ∀ k1, b k1 ≠ 0 → (k1 : ℕ) = 0 ∧ (b k1).natDegree = 0 := by
    intro k1 hk1
    have hw : ∑ k, aeval s ((fun k => if k = k1 then b k1 else 0) k) * Y ^ (k : ℕ) =
        aeval s (b k1) * Y ^ (k1 : ℕ) := by
      rw [Finset.sum_eq_single k1]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht0 : t ≠ 0 := by
      intro h0
      have : q.φ t = 0 := by rw [h0, map_zero]
      rw [hφt] at this
      have hcmp := orderTop_cmp_inf hn hcop hs hY b (fun k => if k = k1 then b k1 else 0) ⟨k1, hk1⟩
        (fun k hk => by
          by_cases hkk : k = k1
          · subst hkk; exact ⟨hk1, by simp⟩
          · simp [hkk] at hk)
      rw [this, HahnSeries.orderTop_zero, hw, orderTop_term_inf hn hs hY hk1 k1] at hcmp
      exact WithTop.coe_ne_top (top_le_iff.1 hcmp)
    have hφ0 : q.φ t ≠ 0 := (_root_.map_ne_zero _).2 ht0
    have hcmp := orderTop_cmp_inf hn hcop hs hY b (fun k => if k = k1 then b k1 else 0) ⟨k1, hk1⟩
      (fun k hk => by
        by_cases hkk : k = k1
        · subst hkk; exact ⟨hk1, by simp⟩
        · simp [hkk] at hk)
    rw [← hφt, hw] at hcmp
    rw [orderTop_term_inf hn hs hY hk1 k1, ← HahnSeries.order_eq_orderTop_of_ne_zero hφ0,
      WithTop.coe_le_coe] at hcmp
    have h0 := ht q
    have hk0 : (0 : ℤ) ≤ (k1 : ℕ) := by positivity
    have hdg : (0 : ℤ) ≤ (b k1).natDegree := by positivity
    constructor
    · by_contra hne
      have : (1 : ℤ) ≤ (k1 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      nlinarith
    · by_contra hne
      have : (1 : ℤ) ≤ (b k1).natDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      nlinarith
  have hk0 : (0 : ℕ) < inp.C.n := hn
  refine ⟨(b ⟨0, hk0⟩).coeff 0, ?_⟩
  rw [hb, Finset.sum_eq_single (⟨0, hk0⟩ : Fin inp.C.n)]
  · by_cases h0 : b ⟨0, hk0⟩ = 0
    · simp [h0]
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (hkey _ h0).2, aeval_C]
      simp
  · intro k _ hk
    by_cases hbk : b k = 0
    · rw [hbk, map_zero, zero_mul]
    · exact absurd (Fin.ext (hkey k hbk).1) hk
  · intro h; exact absurd (Finset.mem_univ _) h

end Const

section Surj

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **M1-S25b over `K`.** Every `K`-place has a place of `L` over it (via `τ`). -/
theorem dplace_surjK (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (P : Risch.GC.K.Place (inp.C.baseChange K)) : ∃ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q P e := by
  rcases P with v | w
  · have := v.isMaximal
    let _ : Field (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K)) :=
      Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
    have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
      Algebra.FiniteType.trans (S := Risch.GC.K.OC (inp.C.baseChange K)) inferInstance inferInstance
    have : Module.Finite K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal)
    have : Algebra.IsAlgebraic K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
      Algebra.IsAlgebraic.of_finite K _
    let _ : Algebra K Ck := τ.toAlgebra
    let σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →ₐ[K] Ck := IsAlgClosed.lift
    have hστ : ∀ c : K, (σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →+* Ck)
        (Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))
          (Polynomial.C c))) = τ c := by
      intro c
      have e1 : Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))
          (Polynomial.C c)) = algebraMap K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X]
          (Risch.GC.K.OC (inp.C.baseChange K)), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, -⟩ := dplace_of_embK K hS R τ v σ hστ
    exact ⟨q, e, hD⟩
  · have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
    obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
    obtain ⟨q, hx0, hxo, -⟩ := exists_dplace_inf hS R hT
    obtain ⟨e, he⟩ := dplace_over_infK K hS R τ w q hx0 (by rw [hxo]; omega)
    exact ⟨q, e, he⟩

end Surj

end Risch.AlgC.M2
