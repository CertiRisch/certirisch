import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Localization.Integral
import Mathlib.NumberTheory.Padics.RingHoms
import Risch.Lint.DroppedHyp

/-!
# ADR 0058 part A, S1: Schur's lemmas (ADR 0057 Appendix D.6 = A.11's K0-P1–K0-P3)

ADR 0057's signed texts, verbatim, with their proofs (deferred to milestone 2 by the lead,
2026-11-26; built in ADR 0058 part A's S1).

* **K0-P1** `exists_prime_gt_dvd_eval` (Schur): a nonconstant `F ∈ ℤ[X]` has a value divisible by a
  prime past any bound. Proof: `c = F(0)`; at `m = c·B!·k`, `m ∣ F(m) − c`, so `F(m) = c·g` with
  `g ≡ 1 (mod B!)`; choosing `m` off the finitely many roots of `F ∓ c` makes `g ≠ ±1`, and a prime
  factor of `g` exceeds `B`.
* **K0-P2** `exists_prime_gt_root_mod_one`: past any bound, primes `p ≡ 1 (mod n)` where `P` has a
  root mod `p`. Proof: roots `α` of `P`, `ζ` of `Φ_n` in `ℚ̄`; a primitive element `γ` of `ℚ(α, ζ)`
  (`α = A(γ)`, `ζ = Z(γ)`); `minpoly γ ∣ P∘A, Φ_n∘Z`; K0-P1 for `minpoly γ` cleared of denominators,
  past every denominator; reduce through `ℤ_p` (`toZMod`): `P` and `Φ_n` have roots mod `p`, and a
  root of `Φ_n` mod `p ∤ n` has order `n`, so `n ∣ p − 1`.
* **K0-P3** `exists_prime_gt_pow_root`: route (a)'s prime, K0-P2 for `den(a)·Xⁿ − num(a)`.
-/

namespace Risch.NumField.Schur

open Polynomial IntermediateField

/-- **K0-P1 (review M-4). Schur's lemma for a general polynomial:** a nonconstant `F ∈ ℤ[X]` has a
value divisible by a prime past any bound. -/
theorem exists_prime_gt_dvd_eval (F : Polynomial ℤ) (hF : 0 < F.natDegree) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ m : ℤ, (p : ℤ) ∣ F.eval m := by
  set c := F.eval 0 with hc
  -- every prime past `B` divides `0`
  have hzero : ∀ m : ℤ, F.eval m = 0 → ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ m : ℤ, (p : ℤ) ∣ F.eval m := by
    intro m hm
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨p, by omega, hpr, m, by rw [hm]; exact dvd_zero _⟩
  by_cases hc0 : c = 0
  · exact hzero 0 hc0
  have hN0 : ((B.factorial : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Nat.factorial_ne_zero B)
  set N : ℤ := ((B.factorial : ℕ) : ℤ) with hNdef
  -- `F ∓ c` are nonzero, so `F(m) = ±c` at finitely many `m`
  have hne : ∀ e : ℤ, F - C e ≠ 0 := by
    intro e h
    have : F = C e := sub_eq_zero.1 h
    rw [this, natDegree_C] at hF; omega
  have hfin : {m : ℤ | F.eval m = c ∨ F.eval m = -c}.Finite := by
    refine ((finite_setOfPred_isRoot (hne c)).union (finite_setOfPred_isRoot (hne (-c)))).subset ?_
    intro m hm
    rcases hm with h | h
    · left; simp [IsRoot, h]
    · right; simp [IsRoot, h]
  have hinj : Function.Injective fun k : ℕ => c * N * (k : ℤ) := by
    intro a b h
    have : (a : ℤ) = b := mul_left_cancel₀ (mul_ne_zero hc0 hN0) h
    exact_mod_cast this
  obtain ⟨k, -, hk⟩ := Set.infinite_univ.exists_notMem_finset
    ((hfin.preimage hinj.injOn).toFinset)
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, not_or] at hk
  set m : ℤ := c * N * (k : ℤ)
  -- `F(m) = c·g`, `g = 1 + N·k·t`
  obtain ⟨t, ht⟩ : m ∣ F.eval m - c := by
    simpa [hc] using sub_dvd_eval_sub m 0 F
  set g : ℤ := 1 + N * (k * t)
  have hFg : F.eval m = c * g := by
    have : F.eval m = c + m * t := by linarith
    rw [this]; simp only [g, m]; ring
  by_cases hg0 : g = 0
  · exact hzero m (by rw [hFg, hg0, mul_zero])
  have hg1 : g.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.1 h with h | h
    · exact hk.1 (by rw [hFg, h]; ring)
    · exact hk.2 (by rw [hFg, h]; push_cast; ring)
  obtain ⟨q, hq, hqg⟩ := Int.exists_prime_and_dvd hg1
  have hpr : q.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hq
  refine ⟨q.natAbs, ?_, hpr, m, ?_⟩
  · by_contra hle
    push Not at hle
    have hqN : q ∣ N := by
      have : (q.natAbs : ℤ) ∣ N := Int.natCast_dvd_natCast.2 ((Nat.Prime.dvd_factorial hpr).2 hle)
      exact (Int.natAbs_dvd.1 this)
    have h1 : q ∣ (1 : ℤ) := by
      have : q ∣ g - N * (k * t) := dvd_sub hqg (dvd_mul_of_dvd_left hqN _)
      simpa [g] using this
    exact hq.not_dvd_one h1
  · rw [hFg]
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd.2 hqg) c


section Red

variable {p : ℕ} [hp : Fact p.Prime]

/-- The ultrametric bound for a polynomial over `ℚ_p` with integral coefficients. -/
theorem norm_eval_le_one_of (Q : ℚ_[p][X]) (hQ : ∀ i, ‖Q.coeff i‖ ≤ 1) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖Q.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Finset.sum_induction _ (fun y : ℚ_[p] => ‖y‖ ≤ 1)
    (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb)) (by simp) ?_
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hQ i) (pow_nonneg (norm_nonneg _) i) (pow_le_one₀ (norm_nonneg _) hx)

/-- A `p`-integral rational polynomial at an integer is `p`-integral. -/
theorem norm_eval_le_one (Q : ℚ[X]) (h : ∀ i, ¬ p ∣ (Q.coeff i).den) (t : ℤ) :
    ‖((Q.eval (t : ℚ) : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have e : ((Q.eval (t : ℚ) : ℚ) : ℚ_[p]) = (Q.map (Rat.castHom ℚ_[p])).eval ((t : ℚ) : ℚ_[p]) := by
    rw [eval_map, show ((t : ℚ) : ℚ_[p]) = Rat.castHom ℚ_[p] (t : ℚ) from rfl, eval₂_at_apply]; rfl
  rw [e]
  refine norm_eval_le_one_of _ (fun i => ?_) _ ?_
  · rw [coeff_map]; exact Padic.norm_rat_le_one (h i)
  · rw [Rat.cast_intCast]; exact Padic.norm_int_le_one t

/-- An integer polynomial at a `p`-integral `z`, reduced mod `p`. -/
theorem toZMod_eval (P : ℤ[X]) (z : ℤ_[p]) :
    PadicInt.toZMod ((P.map (Int.castRingHom ℤ_[p])).eval z) =
      (P.map (Int.castRingHom (ZMod p))).eval (PadicInt.toZMod z) := by
  rw [eval_map, eval_map, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

end Red

/-- The sum of a rational polynomial's coefficient denominators: a bound for each of them. -/
def denSum (Q : ℚ[X]) : ℕ := Q.support.sum fun i => (Q.coeff i).den

theorem den_le_denSum (Q : ℚ[X]) (i : ℕ) : (Q.coeff i).den ≤ denSum Q + 1 := by
  by_cases hi : i ∈ Q.support
  · exact (Finset.single_le_sum (f := fun i => (Q.coeff i).den) (fun _ _ => Nat.zero_le _) hi).trans
      (Nat.le_succ _)
  · rw [notMem_support_iff.1 hi]; simp

theorem not_dvd_den {p : ℕ} (Q : ℚ[X]) (h : denSum Q + 1 < p) (i : ℕ) : ¬ p ∣ (Q.coeff i).den :=
  Nat.not_dvd_of_pos_of_lt (Q.coeff i).den_pos ((den_le_denSum Q i).trans_lt h)

/-- K0-P2 for two polynomials at once (ADR 0058 part B, B5, for M2-S22a): past any bound, primes
`p ≡ 1 (mod n)` where both `P` and `Q` have a root mod `p`. The proof is K0-P2's, with a primitive
element of `ℚ(α, β, ζ)`. -/
theorem exists_prime_gt_root2_mod_one (P Q : Polynomial ℤ) (hP : 0 < P.natDegree)
    (hQ : 0 < Q.natDegree) (n : ℕ) (hn : 0 < n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧
      (∃ r : ZMod p, (P.map (Int.castRingHom (ZMod p))).IsRoot r) ∧
      ∃ r : ZMod p, (Q.map (Int.castRingHom (ZMod p))).IsRoot r := by
  classical
  let E := AlgebraicClosure ℚ
  -- a root of `P` and a root of `Φ_n`
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (P.map (Int.castRingHom E)) (by
    rw [degree_map_eq_of_injective (RingHom.injective_int _)]
    exact (natDegree_pos_iff_degree_pos.1 hP).ne')
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (Q.map (Int.castRingHom E)) (by
    rw [degree_map_eq_of_injective (RingHom.injective_int _)]
    exact (natDegree_pos_iff_degree_pos.1 hQ).ne')
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n E) (by
    rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hn).ne')
  -- a primitive element of `ℚ(α, β, ζ)`
  obtain ⟨γ₁, hγ₁⟩ := Field.primitive_element_inf_aux ℚ α β
  obtain ⟨γ, hγ⟩ := Field.primitive_element_inf_aux ℚ γ₁ ζ
  have hγi : IsIntegral ℚ γ := Algebra.IsIntegral.isIntegral γ
  have hmem : ∀ x ∈ IntermediateField.adjoin ℚ ({γ₁, ζ} : Set E), ∃ A : ℚ[X], aeval γ A = x := by
    intro x hx
    rw [hγ] at hx
    have : x ∈ (ℚ⟮γ⟯).toSubalgebra := hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hγi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨A, hA⟩ := this
    exact ⟨A, hA⟩
  have h1 : ∀ x ∈ IntermediateField.adjoin ℚ ({α, β} : Set E),
      x ∈ IntermediateField.adjoin ℚ ({γ₁, ζ} : Set E) := by
    intro x hx
    rw [hγ₁] at hx
    exact (adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin _ _ (by simp))) hx
  obtain ⟨A, hA⟩ := hmem α (h1 α (IntermediateField.subset_adjoin _ _ (by simp)))
  obtain ⟨A', hA'⟩ := hmem β (h1 β (IntermediateField.subset_adjoin _ _ (by simp)))
  obtain ⟨Z, hZ⟩ := hmem ζ (IntermediateField.subset_adjoin _ _ (by simp))
  set m := minpoly ℚ γ
  obtain ⟨G, hG⟩ : m ∣ (P.map (Int.castRingHom ℚ)).comp A := minpoly.dvd ℚ γ (by
    rw [aeval_comp, hA, aeval_def, eval₂_eq_eval_map, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ E).comp (Int.castRingHom ℚ)) (Int.castRingHom E)]
    exact hα)
  obtain ⟨G', hG'⟩ : m ∣ (Q.map (Int.castRingHom ℚ)).comp A' := minpoly.dvd ℚ γ (by
    rw [aeval_comp, hA', aeval_def, eval₂_eq_eval_map, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ E).comp (Int.castRingHom ℚ)) (Int.castRingHom E)]
    exact hβ)
  obtain ⟨H, hH⟩ : m ∣ (cyclotomic n ℚ).comp Z := minpoly.dvd ℚ γ (by
    rw [aeval_comp, hZ, aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact hζ)
  -- clear `m`'s denominators
  obtain ⟨b, hb, hM⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  set M := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbq : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb0
  have hM' : M.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * m := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, hM, ← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hMdeg : 0 < M.natDegree := by
    have h1 := congrArg natDegree hM'
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_C_mul hbq] at h1
    rw [h1]; exact minpoly.natDegree_pos hγi
  -- the prime
  obtain ⟨p, hpB, hpr, t, hpt⟩ := exists_prime_gt_dvd_eval M hMdeg
    (B + n + (b : ℤ).natAbs + denSum A + denSum Z + denSum G + denSum H + denSum A' + denSum G' + 1)
  have : Fact p.Prime := ⟨hpr⟩
  have hdA := not_dvd_den (p := p) A (by omega)
  have hdZ := not_dvd_den (p := p) Z (by omega)
  have hdG := not_dvd_den (p := p) G (by omega)
  have hdH := not_dvd_den (p := p) H (by omega)
  have hdA' := not_dvd_den (p := p) A' (by omega)
  have hdG' := not_dvd_den (p := p) G' (by omega)
  have hpb : ¬ (p : ℤ) ∣ (b : ℤ) := fun h => by
    have := Int.natAbs_dvd_natAbs.2 h
    simp only [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hb0) this; omega
  -- `‖m(t)‖ < 1`: `b·m(t) = M(t)`, `p ∣ M(t)`, `p ∤ b`
  have hmt : ‖((m.eval (t : ℚ) : ℚ) : ℚ_[p])‖ < 1 := by
    have e : ((M.eval t : ℤ) : ℚ) = ((b : ℤ) : ℚ) * m.eval (t : ℚ) := by
      have := congrArg (eval (t : ℚ)) hM'
      rwa [eval_C_mul, eval_intCast_map, eq_intCast] at this
    have hm : ((m.eval (t : ℚ) : ℚ) : ℚ_[p]) = ((M.eval t : ℤ) : ℚ_[p]) / ((b : ℤ) : ℚ_[p]) := by
      rw [eq_div_iff (by exact_mod_cast hb0), mul_comm]
      exact_mod_cast e.symm
    have hMt : ‖((M.eval t : ℤ) : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.2 hpt
    have hbn : ‖((b : ℤ) : ℚ_[p])‖ = 1 :=
      le_antisymm (Padic.norm_int_le_one _) (not_lt.1 fun h => hpb (Padic.norm_intCast_lt_one_iff.1 h))
    rw [hm, norm_div, hbn, div_one]
    exact hMt
  -- a root mod `p` of every integer polynomial that `m` divides after substituting `X₀`
  have root : ∀ (Q : ℤ[X]) (X₀ K : ℚ[X]), (Q.map (Int.castRingHom ℚ)).comp X₀ = m * K →
      (∀ i, ¬ p ∣ (X₀.coeff i).den) → (∀ i, ¬ p ∣ (K.coeff i).den) →
      ∃ r : ZMod p, (Q.map (Int.castRingHom (ZMod p))).IsRoot r := by
    intro Q X₀ K hQ h0 hK
    let z : ℤ_[p] := ⟨((X₀.eval (t : ℚ) : ℚ) : ℚ_[p]), norm_eval_le_one X₀ h0 t⟩
    refine ⟨PadicInt.toZMod z, ?_⟩
    rw [IsRoot, ← toZMod_eval]
    have hv : (((Q.map (Int.castRingHom ℤ_[p])).eval z : ℤ_[p]) : ℚ_[p]) =
        ((m.eval (t : ℚ) : ℚ) : ℚ_[p]) * ((K.eval (t : ℚ) : ℚ) : ℚ_[p]) := by
      have h1 : (((Q.map (Int.castRingHom ℤ_[p])).eval z : ℤ_[p]) : ℚ_[p]) =
          (Q.map (Int.castRingHom ℚ_[p])).eval (z : ℚ_[p]) := by
        rw [eval_map, eval_map]
        show PadicInt.Coe.ringHom (eval₂ _ z Q) = _
        rw [hom_eval₂]; congr 1
      have h2 : Q.map (Int.castRingHom ℚ_[p]) = (Q.map (Int.castRingHom ℚ)).map (Rat.castHom ℚ_[p]) := by
        rw [Polynomial.map_map]; congr 1
      rw [h1, h2, eval_map, show (z : ℚ_[p]) = Rat.castHom ℚ_[p] (X₀.eval (t : ℚ)) from rfl,
        eval₂_at_apply, ← eval_comp, hQ, eval_mul, map_mul]
      rfl
    have hlt : ‖(Q.map (Int.castRingHom ℤ_[p])).eval z‖ < 1 := by
      rw [PadicInt.norm_def, hv, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_eval_le_one K hK t)).trans_lt hmt
    obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 hlt
    rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  obtain ⟨r, hr⟩ := root P A G hG hdA hdG
  obtain ⟨r', hr'⟩ := root Q A' G' hG' hdA' hdG'
  obtain ⟨z, hz⟩ := root (cyclotomic n ℤ) Z H (by rw [map_cyclotomic]; exact hH) hdZ hdH
  rw [map_cyclotomic] at hz
  have hpn : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt hn (by omega)
  have : NeZero (n : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hprim := (isRoot_cyclotomic_iff).1 hz
  have hz0 : z ≠ 0 := hprim.ne_zero hn.ne'
  have hdvd : n ∣ p - 1 := hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hz0
  refine ⟨p, by omega, hpr, ?_, ⟨r, hr⟩, r', hr'⟩
  have := (Nat.modEq_iff_dvd' hpr.one_le).2 hdvd
  exact this.symm

/-- **K0-P2 (review M-4, L-1).** Degree-1 primes with `p ≡ 1 (mod n)` past any bound: `P` has a
root mod `p`. -/
theorem exists_prime_gt_root_mod_one (P : Polynomial ℤ) (hP : 0 < P.natDegree) (n : ℕ)
    (hn : 0 < n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧
      ∃ r : ZMod p, (P.map (Int.castRingHom (ZMod p))).IsRoot r := by
  obtain ⟨p, hB, hp, hn', hr, -⟩ := exists_prime_gt_root2_mod_one P P hP hP n hn B
  exact ⟨p, hB, hp, hn', hr⟩

/-- **K0-P3 (review L-2, re-review M-2, L-5): TD-S route (a)'s prime**, decided directly by the run at
`a = T(x₀)`: past any bound, a prime `p ≡ 1 (mod n)`, prime to `n`, `num a` and `den a`, with an
`n`-th root of `a` mod `p`. K0-P2 for `den(a)·Xⁿ − num(a)`. -/
theorem exists_prime_gt_pow_root (n : ℕ) (hn : 0 < n) (a : ℚ) (ha : a ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧ ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ a.num ∧ ¬ p ∣ a.den ∧
      ∃ y : ZMod p, y ^ n * (a.den : ZMod p) = (a.num : ZMod p) := by
  set P : ℤ[X] := C (a.den : ℤ) * X ^ n - C a.num
  have hden : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hP : P.natDegree = n := by
    rw [natDegree_sub_C, natDegree_C_mul_X_pow n _ hden]
  obtain ⟨p, hpB, hpr, hpn, r, hr⟩ :=
    exists_prime_gt_root_mod_one P (by omega) n hn (B + n + a.num.natAbs + a.den)
  have hnum0 : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  refine ⟨p, by omega, hpr, hpn, Nat.not_dvd_of_pos_of_lt hn (by omega), fun h => ?_,
    Nat.not_dvd_of_pos_of_lt a.den_pos (by omega), r, ?_⟩
  · have := Nat.le_of_dvd (Int.natAbs_pos.2 hnum0) (by simpa using Int.natAbs_dvd_natAbs.2 h)
    omega
  · have h := hr
    simp only [IsRoot, P, Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      eval_sub, eval_mul, eval_C, eval_pow, eval_X, eq_intCast, Int.cast_natCast,
      Polynomial.map_natCast, Polynomial.map_intCast, eval_natCast, eval_intCast] at h
    rw [mul_comm]; exact sub_eq_zero.1 h

end Risch.NumField.Schur
