import Risch.Run.DynGcdSpec
import Risch.Run.CallSite

/-!
# `dynGcd` never fails on `Lvl n` at the call's shape (ADR 0005 P10c, revised in status 9)

Every list entry stays reduced modulo `R` (`eRed`-fixed); a trimmed list's top entry is then
nonzero modulo `R`, so `unitTest_ne_fail` applies, and the lengths bound the fuel.
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

section Trim

variable {K : Type} [Field K] [DecidableEq K]

theorem tTrim_eq (S : List (Poly K)) : tTrim S = S.rdropWhile (fun x => decide (x = 0)) := rfl

theorem mem_of_mem_tTrim {S : List (Poly K)} {x : Poly K} (h : x ∈ tTrim S) : x ∈ S :=
  (List.rdropWhile_prefix (fun x : Poly K => decide (x = 0)) S).subset h

theorem length_tTrim_le (S : List (Poly K)) : (tTrim S).length ≤ S.length :=
  (List.rdropWhile_prefix (fun x : Poly K => decide (x = 0)) S).length_le

theorem tTrim_tTrim (S : List (Poly K)) : tTrim (tTrim S) = tTrim S :=
  List.rdropWhile_idempotent (fun x : Poly K => decide (x = 0)) S

theorem tTrim_getLast_ne (S : List (Poly K)) (h : tTrim S ≠ []) : (tTrim S).getLast h ≠ 0 := by
  have := List.rdropWhile_last_not (p := fun x : Poly K => decide (x = 0)) (l := S) h
  simp only [decide_eq_true_eq] at this
  exact this

theorem tTrim_of_getLast_ne (S : List (Poly K)) (h : ∀ hS : S ≠ [], S.getLast hS ≠ 0) :
    tTrim S = S :=
  List.rdropWhile_eq_self_iff.mpr fun hS => by simpa using h hS

end Trim

section Reduced

variable {K : Type} [Field K] [DecidableEq K]

/-- An entry reduced modulo `RK`. -/
def IsRed (RK x : Poly K) : Prop := eRed RK x = x

theorem isRed_eRed (RK x : Poly K) (hRK : RK ≠ 0) : IsRed RK (eRed RK x) := by
  apply CompPoly.CPolynomial.toPoly_injective
  have hRK' : RK.toPoly ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff RK).not.mpr hRK
  rw [toPoly_eRed _ _ hRK, toPoly_eRed _ _ hRK, Polynomial.mod_eq_self_iff hRK']
  exact Polynomial.degree_mod_lt _ hRK'

theorem isRed_C (RK : Poly K) (h1 : 1 ≤ RK.natDegree) (c : K) :
    IsRed RK (CompPoly.CPolynomial.C c) := by
  have hRK : RK ≠ 0 := fun h => by
    rw [h, CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.natDegree_zero] at h1; omega
  apply CompPoly.CPolynomial.toPoly_injective
  have hRK' : RK.toPoly ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff RK).not.mpr hRK
  rw [toPoly_eRed _ _ hRK, CompPoly.CPolynomial.C_toPoly, Polynomial.mod_eq_self_iff hRK']
  refine lt_of_le_of_lt Polynomial.degree_C_le ?_
  rw [Polynomial.degree_eq_natDegree hRK', ← CompPoly.CPolynomial.natDegree_toPoly]
  exact_mod_cast h1

/-- A reduced nonzero entry is nonzero modulo `RK`. -/
theorem eRed_ne_zero_of_isRed {RK x : Poly K} (h : IsRed RK x) (hx : x ≠ 0) : eRed RK x ≠ 0 := by
  rw [h]; exact hx

omit [DecidableEq K] in
theorem length_tSubShift [DecidableEq K] (RK : Poly K) (p q : List (Poly K)) (c : Poly K) (m : ℕ) :
    (tSubShift RK p q c m).length = max p.length (m + q.length) := by
  unfold tSubShift
  simp only [List.length_map, List.length_range, List.length_append, List.length_replicate]

theorem isRed_tSubShift (RK : Poly K) (hRK : RK ≠ 0) (p q : List (Poly K)) (c : Poly K) (m : ℕ) :
    ∀ x ∈ tSubShift RK p q c m, IsRed RK x := by
  intro x hx
  unfold tSubShift at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact isRed_eRed RK _ hRK

end Reduced

section Total

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]

theorem toK_ne_zero_gen (R : Poly ℚ) (hR : R.leadingCoeff = 1) : toK K R ≠ 0 := fun h => by
  have := congrArg CompPoly.CPolynomial.toPoly h
  rw [toPoly_toK, CompPoly.CPolynomial.toPoly_zero, Polynomial.map_eq_zero_iff
    (Rat.castHom (K)).injective] at this
  rw [CompPoly.CPolynomial.leadingCoeff_toPoly, this, Polynomial.leadingCoeff_zero] at hR
  exact zero_ne_one hR

variable (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
    ∃ Gq : Poly ℚ, G = toK K Gq)
  (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
  (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
  (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
include hrat hreadQ hread hR h1

/-- **`dynRem` never fails** on reduced lists, and its remainder is reduced and shorter. -/
theorem dynRem_total_gen : ∀ (fuel : ℕ) (p q : List (Poly (K))),
    (∀ x ∈ p, IsRed (toK (K) R) x) → (∀ x ∈ q, IsRed (toK (K) R) x) → tTrim q ≠ [] →
      (tTrim p).length < fuel →
      dynRem R fuel p q ≠ .fail ∧ ∀ r, dynRem R fuel p q = .gcd r →
        (∀ x ∈ r, IsRed (toK (K) R) x) ∧ (tTrim r).length < (tTrim q).length
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, p, q, hp, hq, hq0, hf => by
    have hRK := toK_ne_zero_gen (K := K) R hR
    suffices key : ∀ res, dynRem R (fuel + 1) p q = res → res ≠ .fail ∧ ∀ r, res = .gcd r →
        (∀ x ∈ r, IsRed (toK (K) R) x) ∧ (tTrim r).length < (tTrim q).length by
      obtain ⟨k1, k2⟩ := key _ rfl
      exact ⟨k1, fun r hr => k2 r hr⟩
    intro res hres
    unfold dynRem at hres
    simp only at hres
    split_ifs at hres with hlt
    · subst hres
      refine ⟨fun h => (by cases h), fun r hr => ?_⟩
      cases hr
      exact ⟨fun x hx => hp x (mem_of_mem_tTrim hx), by rw [tTrim_tTrim]; exact hlt⟩
    · rw [List.getLast?_eq_some_getLast hq0] at hres
      simp only at hres
      set lq := (tTrim q).getLast hq0
      have hlq0 : lq ≠ 0 := tTrim_getLast_ne q hq0
      have hlqR : IsRed (toK (K) R) lq := hq lq (mem_of_mem_tTrim (List.getLast_mem hq0))
      have hu := unitTest_ne_fail_gen hrat hreadQ hread R hR h1 lq (eRed_ne_zero_of_isRed hlqR hlq0)
      cases hut : unitTest R lq with
      | fail => exact absurd hut hu
      | split G H =>
        rw [hut] at hres; subst hres
        exact ⟨fun h => (by cases h), fun r hr => (by cases hr)⟩
      | unit li =>
        rw [hut] at hres
        simp only at hres
        set p' := tTrim p
        set q' := tTrim q
        set L := (tSubShift (toK (K) R) p' q' (eRed (toK (K) R) (p'.getLastD 0 * li))
          (p'.length - q'.length)).dropLast
        have hq'len := List.length_pos_of_ne_nil hq0
        have hLlen : L.length = p'.length - 1 := by
          simp only [L, List.length_dropLast, length_tSubShift]
          omega
        have hLred : ∀ x ∈ L, IsRed (toK (K) R) x := fun x hx =>
          isRed_tSubShift _ hRK _ _ _ _ x (List.dropLast_subset _ hx)
        have hq'red : ∀ x ∈ q', IsRed (toK (K) R) x := fun x hx => hq x (mem_of_mem_tTrim hx)
        have hq'0 : tTrim q' ≠ [] := by rw [tTrim_tTrim]; exact hq0
        obtain ⟨ih1, ih2⟩ := dynRem_total_gen fuel L q' hLred hq'red hq'0
          (lt_of_le_of_lt (length_tTrim_le L) (by omega))
        subst hres
        refine ⟨ih1, fun r hr => ?_⟩
        obtain ⟨hr1, hr2⟩ := ih2 r hr
        exact ⟨hr1, by rw [tTrim_tTrim] at hr2; exact hr2⟩

/-- `dynGcd` never fails on reduced lists with enough fuel. -/
theorem dynGcd_total_gen : ∀ (fuel : ℕ) (p q : List (Poly (K))),
    (∀ x ∈ p, IsRed (toK (K) R) x) → (∀ x ∈ q, IsRed (toK (K) R) x) → tTrim p ≠ [] →
      (tTrim q).length + 1 ≤ fuel → dynGcd R fuel p q ≠ .fail
  | 0, _, _, _, _, _, hf => by omega
  | fuel + 1, p, q, hp, hq, hp0, hf => by
    intro hfail
    unfold dynGcd at hfail
    simp only at hfail
    split_ifs at hfail with hq0
    · rw [List.getLast?_eq_some_getLast hp0] at hfail
      simp only at hfail
      have hlp0 := tTrim_getLast_ne p hp0
      have hlpR := hp _ (mem_of_mem_tTrim (List.getLast_mem hp0))
      have hu := unitTest_ne_fail_gen hrat hreadQ hread R hR h1 _ (eRed_ne_zero_of_isRed hlpR hlp0)
      cases hut : unitTest R ((tTrim p).getLast hp0) with
      | fail => exact hu hut
      | split G H => rw [hut] at hfail; cases hfail
      | unit li => rw [hut] at hfail; cases hfail
    · have hq'red : ∀ x ∈ tTrim q, IsRed (toK (K) R) x := fun x hx => hq x (mem_of_mem_tTrim hx)
      have hq'0 : tTrim (tTrim q) ≠ [] := by rw [tTrim_tTrim]; exact hq0
      obtain ⟨hr1, hr2⟩ := dynRem_total_gen hrat hreadQ hread R hR h1 (p.length + 1) p (tTrim q) hp hq'red hq'0
        (Nat.lt_succ_of_le (length_tTrim_le p))
      cases hr : dynRem R (p.length + 1) p (tTrim q) with
      | fail => exact hr1 hr
      | split G H => rw [hr] at hfail; cases hfail
      | gcd r =>
        rw [hr] at hfail
        obtain ⟨hrr, hrl⟩ := hr2 r hr
        rw [tTrim_tTrim] at hrl
        exact dynGcd_total_gen fuel (tTrim q) r hq'red hrr hq'0 (by omega) hfail

end Total

/-- **`dynGcd` never fails at the call's shape** (generic form). -/
theorem dynGcd_ne_fail_gen {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    (hrat : ∀ R : Poly ℚ, R ≠ 0 → ∀ G : Poly K, G.leadingCoeff = 1 → G ∣ toK K R →
      ∃ Gq : Poly ℚ, G = toK K Gq)
    (hreadQ : ∀ Gq : Poly ℚ, (readMonic (toK K Gq)).isSome)
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (a B d : Poly K) (hd : d.leadingCoeff = 1) (_hd1 : 1 ≤ d.natDegree)
    (ha : a.natDegree < d.natDegree) (hB : B.natDegree < d.natDegree) (fuel : ℕ)
    (hfuel : d.natDegree + 2 ≤ fuel) :
    dynGcd R fuel (tConst d) (tRT (toK (K) R) a B) ≠ .fail := by
  have hRK := toK_ne_zero_gen (K := K) R hR
  have hRKdeg : 1 ≤ (toK (K) R).natDegree := by
    rw [CompPoly.CPolynomial.natDegree_toPoly, toPoly_toK,
      Polynomial.natDegree_map_eq_of_injective (Rat.castHom (K)).injective,
      ← CompPoly.CPolynomial.natDegree_toPoly]; exact h1
  have hpR : ∀ x ∈ tConst d, IsRed (toK (K) R) x := by
    intro x hx
    unfold tConst at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact isRed_C _ hRKdeg _
  have hqR : ∀ x ∈ tRT (toK (K) R) a B, IsRed (toK (K) R) x := by
    intro x hx
    unfold tRT at hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact isRed_eRed _ _ hRK
  have hp0 : tTrim (tConst d) ≠ [] := by
    rw [tTrim_of_getLast_ne]
    · unfold tConst; simp
    · intro hS
      rw [List.getLast_eq_getElem]
      simp only [tConst, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
        Nat.add_sub_cancel]
      intro h0
      have hlc : d.coeff d.natDegree = 1 := by
        rw [CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.natDegree_toPoly,
          ← Polynomial.leadingCoeff, ← CompPoly.CPolynomial.leadingCoeff_toPoly, hd]
      have := congrArg (fun p : Poly (K) => p.coeff 0) h0
      simp only [Poly.coeff_C_zero', hlc] at this
      rw [CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
        Polynomial.coeff_zero] at this
      exact one_ne_zero this
  have hqlen : (tTrim (tRT (toK (K) R) a B)).length ≤ d.natDegree := by
    refine (length_tTrim_le _).trans ?_
    unfold tRT
    simp only [List.length_map, List.length_range]
    omega
  exact dynGcd_total_gen hrat hreadQ hread R hR h1 fuel _ _ hpR hqR hp0 (by omega)

/-- **`dynGcd` never fails on `Lvl n` at the call's shape** (Appendix I v2 §4, revised in P10c
status 9: `deg a < deg d`, `deg B < deg d`). -/
theorem dynGcd_ne_fail (n : ℕ) (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (a B d : Poly (Lvl n)) (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree)
    (ha : a.natDegree < d.natDegree) (hB : B.natDegree < d.natDegree) (fuel : ℕ)
    (hfuel : d.natDegree + 2 ≤ fuel) :
    dynGcd R fuel (tConst d) (tRT (toK (Lvl n) R) a B) ≠ .fail :=
  dynGcd_ne_fail_gen (monic_dvd_toK_rat n) (readMonic_toK_isSome n) (fun a q h => lvlToRat_sound n a q h) R hR h1 a B d hd hd1 ha hB
    fuel hfuel

end Risch.Run
