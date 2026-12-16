import Risch.GC.C5c.RedS7

/-!
# ADR 0065 C5c-3, S8: L3 `redDiv_principal` (§10.7 (d), §19.24)

If `div φ = D` on `C`, write `φ = c·a/g` with `a = Σ uⱼwⱼ`, `g ∈ ℚ[x]`, both scaled to be `p`-integral with nonzero
reduction (`exists_primitive_scale`). S7 gives `redDiv(div a) = div ā` and `redDiv(div g) = div ḡ`, so
`redDiv D = div(ā/ḡ)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

section Scale

variable (q : ℕ) [Fact q.Prime]

lemma inv_q_not_mem : ((q : ℚ))⁻¹ ∉ Zq q := by
  intro h
  have hq : (q : ℕ) ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hden : ((q : ℚ)⁻¹).den = q := by rw [Rat.inv_natCast_den, if_neg hq]
  have := (mem_Zq q).1 h
  rw [hden, ZMod.natCast_self] at this
  exact this rfl

/-- **Primitive scaling.** A nonzero vector of rational polynomials has a nonzero rational multiple with
`p`-integral coefficients and nonzero reduction. -/
lemma exists_primitive_scale {n : ℕ} (u : Fin n → ℚ[X]) (hu : u ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ (∀ i, IntP q (Polynomial.C c * u i)) ∧ ∃ i, redK q (Polynomial.C c * u i) ≠ 0 := by
  classical
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  choose N hN using fun i => exists_IntP_pow (q := q) (u i)
  set N0 := Finset.univ.sup N
  have hN0 : ∀ i, IntP q (Polynomial.C ((q : ℚ) ^ N0) * u i) := fun i => hN i N0 (Finset.le_sup (Finset.mem_univ i))
  let Q : ℕ → Prop := fun j => ∀ i, IntP q (Polynomial.C ((q : ℚ) ^ N0 * ((q : ℚ) ^ j)⁻¹) * u i)
  obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨k0, hk0⟩ : ∃ k, (u i0).coeff k ≠ 0 := by
    by_contra h; push Not at h; exact hi0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  set y := (q : ℚ) ^ N0 * (u i0).coeff k0
  have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) hk0
  obtain ⟨a, ha⟩ := exists_pow_mul_mem (q := q) y⁻¹
  have hex : ∃ j, ¬ Q j := ⟨a + 1, fun hQ => by
    have h1 := hQ i0 k0
    rw [Polynomial.coeff_C_mul] at h1
    have h2 := (Zq q).mul_mem (ha a le_rfl) h1
    apply inv_q_not_mem q
    convert h2 using 1
    field_simp
    ring⟩
  set j0 := Nat.find hex
  have hj0 : ¬ Q j0 := Nat.find_spec hex
  have hQ0 : Q 0 := fun i => by simpa using hN0 i
  have hj0pos : 0 < j0 := Nat.pos_of_ne_zero fun h => hj0 (by rw [h]; exact hQ0)
  have hQ1 : Q (j0 - 1) := by_contra fun h => Nat.find_min hex (by omega : j0 - 1 < j0) h
  refine ⟨(q : ℚ) ^ N0 * ((q : ℚ) ^ (j0 - 1))⁻¹, mul_ne_zero (pow_ne_zero _ hq0) (inv_ne_zero (pow_ne_zero _ hq0)),
    hQ1, ?_⟩
  by_contra hall
  push Not at hall
  apply hj0
  intro i
  have := IntP_div_of_redK (hQ1 i) (hall i)
  rw [← mul_assoc, ← Polynomial.C_mul] at this
  convert this using 3
  have hpow : (q : ℚ) ^ j0 = (q : ℚ) ^ (j0 - 1) * q := by rw [← pow_succ]; congr 1; omega
  rw [hpow]
  field_simp

end Scale


section Generic

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- Nonzero constants have valuation `1` at every place. -/
lemma place_val_C {r : F} (hr : r ≠ 0) (P : K.Place D) :
    K.Place.val D P (algebraMap F[X] (FF D) (Polynomial.C r)) = 1 := by
  rcases P with v | w
  · change v.valuation (FF D) _ = 1
    rw [show Polynomial.C r = algebraMap F F[X] r from rfl, ← IsScalarTower.algebraMap_apply]
    exact val_const_eq_one v hr
  · change w.1.valuation (FF D.atInf) (K.phiInf D _) = 1
    rw [phi_poly_eq, Polynomial.eval₂_C]
    exact val_const_eq_one w.1 hr

end Generic

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

/-- Every integral element has coordinates in the checked basis. -/
lemma exists_LamF (hA : AC.checkAccept C B mc Bi mci δ = true) {z : FF C}
    (hz : z ∈ integralClosure ℚ[X] (FF C)) : ∃ u : Fin C.n → ℚ[X], LamF C B u = z := by
  have hz' : z ∈ B.spanR C := by
    rw [KR.span_eq_integralClosure_red' C B mc (accept_checkMax hA)]; exact hz
  rw [OrderBasis.spanR, Submodule.mem_span_range_iff_exists_fun] at hz'
  obtain ⟨β, hβ⟩ := hz'
  refine ⟨β, ?_⟩
  rw [← hβ, LamF]
  exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm

/-- A polynomial as a lattice vector (on the first basis element, `w₀ = 1`). -/
lemma LamF_LamK_poly (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (g : ℚ[X]) :
    LamF C B (fun i : Fin C.n => if (i : ℕ) = 0 then g else 0) = algebraMap ℚ[X] (FF C) g ∧
      LamK C Cb (redBasis q B) (fun i : Fin C.n => if (i : ℕ) = 0 then g else 0) =
        algebraMap (Kbar q)[X] (FF Cb) (redK q g) := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hnC := n_pos_of_acceptF hA
  constructor
  · rw [LamF, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
      simp only [if_neg (fun h => hi (Fin.ext h)), map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_mk, if_true, elemR_zero_of_accept hA, mul_one]
  · rw [LamK_eq hn, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
      simp only [if_neg (fun h => hi (Fin.ext h)), redK_zero, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_mk, if_true]
    rw [show (finCongr hn.symm ⟨0, hnC⟩) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, elemR_zero_of_accept hA', mul_one]

/-- **L3 `redDiv_principal`** (§10.7 (d)). If `div φ = D` on `C`, then `redDiv D` is principal on `C̄`. -/
theorem redDiv_principal (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    {D : K.Divisor C} {φ : FF C} (h : K.PrincipalRel C D 0 φ) :
    ∃ φb : FF Cb, K.PrincipalRel Cb (redDiv q C B Bi D) 0 φb := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hfI := KR.checkMaxAt_basis (by
    have := accept_checkMax hA'; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  have hφ0 := h.1
  have hD : divOf C φ hφ0 = D := by rw [divOf_of_principalRel h, sub_zero]
  -- `φ = a / g` with `a` integral
  have halg : IsAlgebraic ℚ[X] φ :=
    (IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) (FF C)).2 (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨g, hg0, hint⟩ := halg.exists_integral_multiple
  rw [Algebra.smul_def] at hint
  obtain ⟨u, hu⟩ := exists_LamF hA hint
  have ha0 : algebraMap ℚ[X] (FF C) g * φ ≠ 0 := mul_ne_zero (algebraMap_poly_ne_zero hg0) hφ0
  have hune : u ≠ 0 := fun h0 => ha0 (by rw [← hu, h0, LamF]; simp)
  obtain ⟨c, hc0, hcI, i1, hci⟩ := exists_primitive_scale q u hune
  -- the polynomial `g`, scaled
  have hgne : (fun _ : Fin 1 => g) ≠ 0 := fun h0 => hg0 (congrFun h0 0)
  obtain ⟨c', hc'0, hc'I, -, hc'r⟩ := exists_primitive_scale q (fun _ : Fin 1 => g) hgne
  set u' : Fin C.n → ℚ[X] := fun i => Polynomial.C c * u i
  set g' : ℚ[X] := Polynomial.C c' * g
  set w' : Fin C.n → ℚ[X] := fun i => if (i : ℕ) = 0 then g' else 0
  have hw'I : ∀ i, IntP q (w' i) := fun i => by
    simp only [w']; split_ifs
    · exact hc'I 0
    · exact IntP_zero
  obtain ⟨hwF, hwK⟩ := LamF_LamK_poly q hA hg g'
  have hLu' : LamF C B u' = algebraMap ℚ[X] (FF C) (Polynomial.C c) * (algebraMap ℚ[X] (FF C) g * φ) := by
    rw [LamF_smul, hu]
  have hCc : algebraMap ℚ[X] (FF C) (Polynomial.C c) ≠ 0 :=
    algebraMap_poly_ne_zero (Polynomial.C_ne_zero.2 hc0)
  have hCc' : algebraMap ℚ[X] (FF C) (Polynomial.C c') ≠ 0 :=
    algebraMap_poly_ne_zero (Polynomial.C_ne_zero.2 hc'0)
  have hu'0 : LamF C B u' ≠ 0 := by rw [hLu']; exact mul_ne_zero hCc ha0
  have hg'0 : g' ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 hc'0) hg0
  have hwF0 : LamF C B w' ≠ 0 := by rw [hwF]; exact algebraMap_poly_ne_zero hg'0
  have hK0 : LamK C Cb (redBasis q B) u' ≠ 0 := fun h0 => hci (redK_of_LamK_eq_zero hfI hn h0 i1)
  have hrg' : redK q g' ≠ 0 := hc'r
  have hwK0 : LamK C Cb (redBasis q B) w' ≠ 0 := by rw [hwK]; exact algebraMap_poly_ne_zero hrg'
  -- S7 on both
  have h1 := redDiv_divOf_LamF q hA hg hcI hu'0 hK0
  have h2 := redDiv_divOf_LamF q hA hg hw'I hwF0 hwK0
  -- `div φ = div a' − div g'`
  have hφ : φ = LamF C B u' * (LamF C B w')⁻¹ *
      (algebraMap ℚ[X] (FF C) (Polynomial.C c') * (algebraMap ℚ[X] (FF C) (Polynomial.C c))⁻¹) := by
    rw [hLu', hwF, show g' = Polynomial.C c' * g from rfl, map_mul]
    have hgF : algebraMap ℚ[X] (FF C) g ≠ 0 := algebraMap_poly_ne_zero hg0
    field_simp
  have hdiv : divOf C φ hφ0 = divOf C (LamF C B u') hu'0 - divOf C (LamF C B w') hwF0 := by
    refine divOf_eq hφ0 fun P => ?_
    rw [hφ, K.Place.val_mul, K.Place.val_mul, K.Place.val_mul, val_inv, val_inv, place_val_C hc'0 P,
      place_val_C hc0 P, inv_one, mul_one, mul_one, val_divOf hu'0, val_divOf hwF0, ← WithZero.exp_neg,
      ← WithZero.exp_add, Finsupp.sub_apply]
    congr 1; ring
  refine ⟨LamK C Cb (redBasis q B) u' * (LamK C Cb (redBasis q B) w')⁻¹, mul_ne_zero hK0 (inv_ne_zero hwK0),
    fun P => ?_⟩
  rw [← hD, hdiv, redDiv_sub, h1, h2, K.Place.val_mul, val_inv, val_divOf hK0, val_divOf hwK0,
    ← WithZero.exp_neg, ← WithZero.exp_add, Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
  congr 1; ring

end Risch.GC.C5c
