import Risch.TB.Point

/-!
# ADR 0055: facts about the point computation (moved from `Risch/TB/Indep.lean`)

Moved verbatim from `Risch/TB/Indep.lean` (ADR 0051 S2b-P1, 2026-12-07) so that C-S9c's proof, which sits
below `Risch/TB/Interface.lean` (amendment S′), can use them: evaluation of `SP` at a point
(`evalSP_eq`), the point's evaluation of `ℤ[c₀, …, c_k]` (`evPt`, `evPt_denK`), coprime bases, what a
successful `expVecs` gives (`expVecs_spec`), and `mapM_some`. Names and statements unchanged.
-/

namespace Risch.TB

open Risch Risch.FF

section EvalSP

open MvPolynomial

mutual
theorem evalSP_eq (pt : ℕ → ℚ) : ∀ x : SP,
    FQOps.evalSP pt x = eval₂ (Int.castRingHom ℚ) pt (SP.den x)
  | .c a => by
    show (a : ℚ) = eval₂ (Int.castRingHom ℚ) pt (C a)
    rw [eval₂_C]; rfl
  | .p v ts => by simp only [FQOps.evalSP, SP.den]; exact evalTs_eq pt v ts
theorem evalTs_eq (pt : ℕ → ℚ) (v : ℕ) : ∀ ts : List (ℕ × SP),
    FQOps.evalTs pt v ts = eval₂ (Int.castRingHom ℚ) pt (SP.den.denT v ts)
  | [] => by simp [FQOps.evalTs, SP.den.denT]
  | (d, a) :: ts => by
    simp only [FQOps.evalTs, SP.den.denT, evalSP_eq pt a, evalTs_eq pt v ts, eval₂_add, eval₂_mul,
      eval₂_pow, eval₂_X]
    ring
end

end EvalSP

section EvalPt

open MvPolynomial

variable {k : ℕ} (pt : ℕ → ℚ)

/-- Evaluation of `ℤ[c₀, …, c_k]` at the point. -/
noncomputable def evPt : MvPolynomial (Fin (k + 1)) ℤ →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (fun i : Fin (k + 1) => pt i)

theorem evPt_denK (a : PolyK k) : evPt pt (denK k a.val) = FQOps.evalSP pt a.val := by
  rw [evalSP_eq]
  have key : ∀ i ∈ (SP.den a.val).vars, i < k + 1 := by
    intro i hi
    rw [MvPolynomial.mem_vars_iff_mem_support] at hi
    obtain ⟨d, hd, hid⟩ := hi
    by_contra hlt
    have := SP.den_vars a.val a.wf i (SP.varsBelow_mono (by omega) a.bd) d (mem_support_iff.mp hd)
    exact (Finsupp.mem_support_iff.mp hid) this
  unfold denK
  change ((evPt pt).comp (aeval (fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1))
    else 0)).toRingHom) (SP.den a.val) = (eval₂Hom (Int.castRingHom ℚ) pt) (SP.den a.val)
  refine MvPolynomial.hom_congr_vars (RingHom.ext_int _ _) (fun i hi _ => ?_) rfl
  have hik : i ≤ k := by have := key i hi; omega
  simp [evPt, hik]

end EvalPt

section Coprime

theorem coprime_get {ps : List ℕ} (hcop : ps.Pairwise Nat.Coprime) {i j : Fin ps.length}
    (hij : i ≠ j) : Nat.Coprime (ps.get i) (ps.get j) := by
  rw [List.pairwise_iff_getElem] at hcop
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hcop _ _ _ _ h
  · exact (hcop _ _ _ _ h).symm

/-- One side of `Π pⱼ^{cⱼ} = 1` over a pairwise coprime base: a factor of the positive part is
coprime to the negative part. -/
theorem coprime_part {ps : List ℕ} (hcop : ps.Pairwise Nat.Coprime) (e : Fin ps.length → ℕ)
    (j : Fin ps.length) (hj : e j = 0) : Nat.Coprime (ps.get j) (∏ l, ps.get l ^ e l) := by
  refine Nat.Coprime.prod_right fun l _ => ?_
  by_cases hl : l = j
  · subst hl; rw [hj, pow_zero]; exact Nat.coprime_one_right _
  · exact (coprime_get hcop (Ne.symm hl)).pow_right _

/-- **Over a pairwise coprime base of numbers `> 1`, `Π pⱼ^{cⱼ} = 1` forces `c = 0`.** -/
theorem coprime_zpow_eq_one {ps : List ℕ} (hcop : ps.Pairwise Nat.Coprime) (hgt : ∀ p ∈ ps, 1 < p)
    (c : Fin ps.length → ℤ) (h : ∏ j, ((ps.get j : ℕ) : ℚ) ^ c j = 1) : c = 0 := by
  set P := ∏ j, ps.get j ^ (c j).toNat
  set Q := ∏ j, ps.get j ^ (-c j).toNat
  have hpos : ∀ j, ((ps.get j : ℕ) : ℚ) ≠ 0 := fun j => by
    have := hgt (ps.get j) (List.get_mem ps j); exact_mod_cast (by omega : ps.get j ≠ 0)
  have hPQ : P = Q := by
    have e : ∀ j, ((ps.get j : ℕ) : ℚ) ^ c j =
        ((ps.get j : ℕ) : ℚ) ^ (c j).toNat / ((ps.get j : ℕ) : ℚ) ^ (-c j).toNat := by
      intro j
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hpos j)]
      congr 1; omega
    simp_rw [e] at h
    rw [Finset.prod_div_distrib, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr
      fun j _ => pow_ne_zero _ (hpos j))] at h
    exact_mod_cast h
  funext j
  by_contra hne
  simp only [Pi.zero_apply] at hne
  have hgtj := hgt (ps.get j) (List.get_mem ps j)
  rcases lt_or_gt_of_ne hne with hneg | hposc
  · have hdvd : ps.get j ∣ Q := by
      have : 0 < (-c j).toNat := by simp at hneg ⊢; omega
      exact (dvd_pow_self _ this.ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hcopP : Nat.Coprime (ps.get j) P := coprime_part hcop _ j (by simp; omega)
    rw [hPQ] at hcopP
    have := Nat.Coprime.eq_one_of_dvd hcopP hdvd
    omega
  · have hdvd : ps.get j ∣ P := by
      have : 0 < (c j).toNat := by simp; omega
      exact (dvd_pow_self _ this.ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hcopQ : Nat.Coprime (ps.get j) Q := coprime_part hcop _ j (by simp; omega)
    rw [← hPQ] at hcopQ
    have := Nat.Coprime.eq_one_of_dvd hcopQ hdvd
    omega

end Coprime

section ExpVecs

theorem sum_zipIdx_map {α M : Type} [AddCommMonoid M] (g : α × ℕ → M) :
    ∀ (l : List α) (n : ℕ), ((l.zipIdx n).map g).sum = ∑ j : Fin l.length, g (l.get j, n + j)
  | [], _ => by simp
  | a :: l, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_zipIdx_map g l (n + 1)]
    show _ = ∑ j : Fin (l.length + 1), _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      add_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; ring

/-- **What a successful `expVecs` gives**: a pairwise coprime base of numbers `> 1` over which every
nonzero value's absolute value factors, and each vector is that factorization's exponents. -/
theorem expVecs_spec {qs : List ℚ} {vs : List (LvlK ℚ 0)} (h : FQOps.expVecs qs = some vs) :
    ∃ ps : List ℕ, ps.Pairwise Nat.Coprime ∧ (∀ p ∈ ps, 1 < p) ∧
      ∃ E : ℚ → Fin ps.length → ℤ, (∀ q ∈ qs, |q| = ∏ j, ((ps.get j : ℕ) : ℚ) ^ E q j) ∧
        vs = qs.map fun q => ∑ j : Fin ps.length, LvlK.cst 0 ((E q j : ℤ) : ℚ) * LvlK.x 0 ^ (j : ℕ) := by
  unfold FQOps.expVecs at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, gt_iff_lt] at hc
  obtain ⟨hok, hgt, hcop⟩ := hc
  set ps := FQOps.cbase _ _
  set e : ℕ → ℕ → ℕ := fun f n => FQOps.multB (Nat.log 2 n + 1) f n
  refine ⟨ps, hcop, hgt, fun q j => (e (ps.get j) q.num.natAbs : ℤ) - e (ps.get j) q.den,
    fun q hq => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hok q hq
    rw [← Fin.prod_univ_fun_getElem] at h1 h2
    have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have hpos : ∀ j, ((ps.get j : ℕ) : ℚ) ≠ 0 := fun j => by
      have := hgt (ps.get j) (List.get_mem ps j); exact_mod_cast (by omega : ps.get j ≠ 0)
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_pos hden, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← h1, ← h2]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zpow_sub₀ (hpos j), zpow_natCast, zpow_natCast]
    rfl
  · congr 1
    funext q
    rw [sum_zipIdx_map]
    simp [e]

end ExpVecs

section MapM

theorem mapM_some {α β : Type} (f : α → Option β) : ∀ (xs : List α) (qs : List β),
    xs.mapM f = some qs → ∃ hl : qs.length = xs.length,
      ∀ i : Fin xs.length, f (xs.get i) = some (qs.get (Fin.cast hl.symm i))
  | [], qs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun i => Fin.elim0 i⟩
  | a :: xs, qs, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hx : xs.mapM f with
      | none => simp [ha, hx] at h
      | some bs =>
        simp only [ha, hx, bind, pure] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hi⟩ := mapM_some f xs bs hx
        refine ⟨by simp [hl], fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using hi j

end MapM

end Risch.TB
