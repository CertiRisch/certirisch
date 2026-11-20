import Risch.Super.Split
import Risch.Super.EvenPart

/-!
# ADR 0019 S4: H8′ and H8″, soundness of `rischSup`

**H8′** (`rischSup_sound`, signed off): every answer holds in every realization, for every
producer. The answers carry their checks, so:
- `integral`: per component, `a_k·y^k = (h_k·y^k)′ + (c_k/T)·y^k` (the definition of `c_k`, H3′)
  and `(c_k/T)·y^k = (b_k·y^k)′` (the checked identity); sum, then H2′;
- `notElementary k`: an elementary integral of the source (any constants) would give one of
  component `k` (H4′, H2′), so of `(c_k/T)·y^k = a_k·y^k − (h_k·y^k)′`; H5′ then gives an
  antiderivative in `L`, H6′ bounds it, and H7′ (the inconsistency vector) excludes it.
**H8″** (`rischSup_hasElementaryIntegral`): an `integral` answer gives an elementary integral.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Identities

variable {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

lemma SupRealization.ev_T_ne_zero : R.ev inp.T ≠ 0 := (_root_.map_ne_zero R.ev).mpr (T_ne_zero hc)

/-- `(h·y^k)′ = (h′ + (k/n)·h·T′/T)·y^k`. -/
lemma SupRealization.deriv_mul_yk (g : Lvl 0) (k : ℕ) :
    (R.ev g * R.y ^ k)′ =
      R.ev (D0 g + ((k : ℚ) / (inp.n : ℚ) : ℚ) * g * D0 inp.T / inp.T) * R.y ^ k := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hn := n_ge hc
  have hTe := R.ev_T_ne_zero hc
  obtain ⟨hg, hy⟩ := R.deriv hc g
  rw [Derivation.leibniz, Derivation.leibniz_pow, hg, hy]
  simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_div₀, map_ratCast]
  have hn0 : ((inp.n : ℚ) : L) ≠ 0 := by exact_mod_cast (show (inp.n : ℚ) ≠ 0 by positivity)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e : R.y ^ k = R.y ^ (k - 1) * R.y := by rw [← pow_succ]; congr 1; omega
    rw [e]
    push_cast
    field_simp
    ring

/-- `a_k·y^k − (h_k·y^k)′ = (c_k/T)·y^k`. -/
lemma SupRealization.sub_deriv_eq_crK (k : ℕ) :
    R.ev (inp.a.getD k 0) * R.y ^ k - (R.ev (c.comp k).h * R.y ^ k)′ =
      R.ev (crK inp c k) / R.ev inp.T * R.y ^ k := by
  have hTe := R.ev_T_ne_zero hc
  rw [R.deriv_mul_yk hc, crK]
  simp only [map_add, map_sub, map_mul, map_div₀, map_ratCast]
  field_simp

/-- With the checked identity `n·T·b′ + k·T′·b = n·c_k`: `(b·y^k)′ = (c_k/T)·y^k`. -/
lemma SupRealization.deriv_bK {k : ℕ} {b : Lvl 0}
    (hb : LopK inp.n k inp.T b = ((inp.n : ℚ) : Lvl 0) * crK inp c k) :
    (R.ev b * R.y ^ k)′ = R.ev (crK inp c k) / R.ev inp.T * R.y ^ k := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hTe := R.ev_T_ne_zero hc
  have hn := n_ge hc
  have hn0 : ((inp.n : ℚ) : L) ≠ 0 := by exact_mod_cast (show (inp.n : ℚ) ≠ 0 by positivity)
  have hL := congrArg R.ev hb
  simp only [LopK, map_add, map_mul, map_ratCast] at hL
  rw [R.deriv_mul_yk hc]
  simp only [map_add, map_mul, map_div₀, map_ratCast]
  congr 1
  have hn' : (inp.n : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hL ⊢
  rw [eq_div_iff hTe]
  field_simp
  linear_combination hL

/-- The source value is `Σ_{k<n} a_k·y^k`. -/
lemma SupRealization.srcVal_eq (hs : checkSrcS inp = true) :
    R.srcVal = ((List.range inp.n).map fun k => R.ev (inp.a.getD k 0) * R.y ^ k).sum := by
  unfold checkSrcS at hs
  split at hs
  · rename_i u hu
    simp only [decide_eq_true_eq] at hs
    rw [SupRealization.srcVal, toS_sound hc R hu, hs]
    rfl
  · exact absurd hs (by simp)

end Identities

/-- An elementary integral of `f` gives one of `f − v′`. -/
lemma hasElementaryIntegralAnyConstants_sub_derivS {inp : SupInput} (R : SupRealization inp C L)
    {f : L} (v : L) (h : HasElementaryIntegralAnyConstants L f) :
    HasElementaryIntegralAnyConstants L (f - v′) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hf := liouville_anyConstants R.constantsAlgClosed h
  have hv : HasLF L (-v′) := ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, -v,
    by simp⟩
  rw [sub_eq_add_neg]
  exact (hasElementaryIntegral_of_hasLF (HasLF.add hf hv)).anyConstants

/-- A source accepted by `checkSrcS` names no generator (`toS` refuses `gen`). -/
lemma toS_hasGen {n : ℕ} {T : Lvl 0} {e : Risch.G0.XYExpr} {u : SElt} (he : toS n T e = some u) :
    e.hasGen = false := by
  induction e generalizing u with
  | x => rfl
  | y => rfl
  | gen i => cases he
  | rat q => rfl
  | add a b iha ihb =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha, ihb hb]
  | neg a iha =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha]
  | mul a b iha ihb =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha, ihb hb]
  | inv a iha =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨va, ha, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha]
  | pow a k iha =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha]

lemma checkSrcS_hasGen {inp : SupInput} (h : checkSrcS inp = true) : inp.src.hasGen = false := by
  unfold checkSrcS at h
  split at h
  · next u hu => exact toS_hasGen hu
  · cases h

/-- An integral component: a polynomial remainder, an accepted solution. -/
lemma compV_integral {inp : SupInput} {c : SupCert} {k : ℕ} (h : compV inp c k = .integral) :
    isPoly (crK inp c k) = true ∧ checkLinK inp c k = true ∧ ∃ b, (c.comp k).lin = .sol b := by
  unfold compV at h
  by_cases h1 : isPoly (crK inp c k) = false
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : checkLinK inp c k = false
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  refine ⟨by simpa using h1, by simpa using h2, ?_⟩
  cases hl : (c.comp k).lin with
  | sol b => exact ⟨b, rfl⟩
  | incons lam => rw [hl] at h; dsimp only at h; split_ifs at h

/-- A refuted component: a polynomial remainder, an accepted inconsistency vector, no residue at
infinity. -/
lemma compV_refuted {inp : SupInput} {c : SupCert} {k : ℕ} (h : compV inp c k = .refuted) :
    isPoly (crK inp c k) = true ∧ checkLinK inp c k = true ∧ infFree inp k = true ∧
      ∃ lam, (c.comp k).lin = .incons lam := by
  unfold compV at h
  by_cases h1 : isPoly (crK inp c k) = false
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : checkLinK inp c k = false
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  cases hl : (c.comp k).lin with
  | sol b => rw [hl] at h; cases h
  | incons lam =>
    rw [hl] at h; dsimp only at h
    split_ifs at h with h3
    exact ⟨by simpa using h1, by simpa using h2, h3, lam, rfl⟩

lemma range_eq_zero_cons_ks (inp : SupInput) (hn : 1 ≤ inp.n) :
    List.range inp.n = 0 :: ks inp := by
  rw [ks, List.range_eq_range', show inp.n = (inp.n - 1) + 1 by omega, List.range'_succ]
  simp

/-- H8′ for E7′'s body before ADR 0011 amendment B (`HoldsPre`): the proof signed off with ADR
0019, verbatim but for the name and `HoldsPre`. -/
theorem rischSup_soundPre (prod : SupInput → Option SupCert) (inp : SupInput)
    (R : SupRealization inp C L) : (rischSup prod inp).HoldsPre R := by
  generalize rischSup prod inp = r
  rcases r with ⟨c, h⟩ | ⟨c, k, ⟨h, hk, hv⟩⟩ | why
  · -- integral
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hcur, hsrc⟩, hall⟩ := h
    refine ⟨checkSrcS_hasGen hsrc, ?_⟩
    have hn := n_ge hcur
    rw [R.srcVal_eq hcur hsrc, range_eq_zero_cons_ks inp (by omega), List.map_cons, List.sum_cons,
      SupRealization.antideriv, map_list_sum, List.map_map, pow_zero, mul_one]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    have hkv := List.all_eq_true.mp hall k hk
    simp only [beq_iff_eq] at hkv
    obtain ⟨-, hlin, b, hb⟩ := compV_integral hkv
    simp only [checkLinK, hb, Bool.and_eq_true, decide_eq_true_eq] at hlin
    simp only [Function.comp_apply, hb, LinWit.solVal, add_mul, Derivation.map_add,
      R.deriv_bK hcur hlin.2]
    rw [← R.sub_deriv_eq_crK hcur k]
    ring
  · -- notElementary
    simp only [Bool.and_eq_true] at h
    obtain ⟨hcur, hsrc⟩ := h
    refine ⟨checkSrcS_hasGen hsrc, ?_⟩
    show ¬ HasElementaryIntegralAnyConstants L R.srcVal
    rw [R.srcVal_eq hcur hsrc]
    intro hany
    obtain ⟨hpoly, hlin, hinf, lam, hl⟩ := compV_refuted hv
    have hK := (hasElementaryIntegral_comp_iff hcur R inp.a).2.mp hany k hk
    have hcr := hasElementaryIntegralAnyConstants_sub_derivS R (R.ev (c.comp k).h * R.y ^ k) hK
    rw [R.sub_deriv_eq_crK hcur] at hcr
    obtain ⟨v, hv'⟩ := residueFree_algebraic hcur R hpoly hk hinf hcr
    obtain ⟨-, bC, -, hdeg, heq⟩ := antideriv_poly_bound hcur R hpoly hk hv'
    exact checkLinK_incons_sound hcur hk hl hlin bC hdeg heq
  · -- refused
    trivial

/-- **H8′ (soundness)** (ADR 0019, signed off; E7′ as amended by ADR 0011 amendment B). Every
answer holds in every realization, for every producer (from `rischSup_soundPre` and S-S3). -/
theorem rischSup_sound (prod : SupInput → Option SupCert) (inp : SupInput)
    (R : SupRealization inp C L) : (rischSup prod inp).Holds R :=
  (SupResult.holds_iff_holdsPre R _).2 (rischSup_soundPre prod inp R)

/-- **H8″** (ADR 0019, signed off). An `integral` answer gives an elementary integral of the
source. -/
theorem rischSup_hasElementaryIntegral (prod : SupInput → Option SupCert) (inp : SupInput)
    (R : SupRealization inp C L) {c : SupCert}
    {h : checkCurve inp c && checkSrcS inp && (ks inp).all (fun k => compV inp c k == .integral)
      = true}
    (he : rischSup prod inp = .integral c h) : HasElementaryIntegral L R.srcVal := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hid := rischSup_soundPre prod inp R
  rw [he] at hid
  rw [hid.2]
  apply hasElementaryIntegral_of_hasLF
  have hv : HasLF L (R.antideriv c)′ :=
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, R.antideriv c, by simp⟩
  rw [R.ev_eq]
  exact (R.hasLF_psi _).add hv

end Risch.Super
