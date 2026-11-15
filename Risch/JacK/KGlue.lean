import Risch.JacK.PatternCore
import Risch.JacK.FinPart
import Risch.JacK.Trace
import Risch.Jac.Descent
import Risch.Jac.ReduceDiv

/-!
# ADR 0027 T7, part 7: the checker's data over `ℚ̄_p` (stage K4)

Helpers that read `kcheck`'s computed objects in Mathlib's terms: list folds as products over
`range`, `ratMP`, the free residue `freeRes`, the curve `P` through `σ` and its reduction
`pbarPoly`, the Bézout witness at the roots, and the traces as root sums.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac Risch.Hyp CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-! ## Lists -/

section Lists

lemma foldl_mul_eq {M β : Type*} [CommMonoid M] (f : β → M) :
    ∀ (l : List β) (a : M), l.foldl (fun acc x => acc * f x) a = a * (l.map f).prod
  | [], a => by simp
  | b :: l, a => by
    rw [List.foldl_cons, foldl_mul_eq f l, List.map_cons, List.prod_cons, mul_assoc]

lemma list_prod_range_getD {M β : Type*} [CommMonoid M] (f : β → M) (d : β) :
    ∀ l : List β, (l.map f).prod = ∏ j ∈ Finset.range l.length, f (l.getD j d)
  | [] => by simp
  | b :: l => by
    rw [List.map_cons, List.prod_cons, list_prod_range_getD f d l, List.length_cons,
      Finset.prod_range_succ', mul_comm]
    simp

lemma prod_filter_ne_list {M : Type*} [CommMonoid M] (f : ℕ → M) (m i : ℕ) :
    (((List.range m).filter (· ≠ i)).map f).prod = ∏ j ∈ (Finset.range m).erase i, f j := by
  rw [← Finset.filter_ne']
  rfl

end Lists

/-! ## `ratMP` and the free residue -/

section Misc

variable {d : ℚ} [Fact (¬ IsSquare d)]

lemma coeff_eq_zero_of_gt {K : Type} [Field K] [DecidableEq K] (f : Poly K) {i : ℕ}
    (h : f.natDegree < i) : f.coeff i = 0 := by
  rw [CPolynomial.coeff_toPoly]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; exact h)

lemma ratMP_spec {X : MP (QF d)} (h : ratMP X = true) :
    (∀ i, (X.u.coeff i).im = 0) ∧ (∀ i, (X.v.coeff i).im = 0) := by
  simp only [ratMP, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hu, hv⟩ := h
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : i < X.u.natDegree + 1
    · exact hu i hi
    · rw [coeff_eq_zero_of_gt _ (by omega)]; rfl
  · by_cases hi : i < X.v.natDegree + 1
    · exact hv i hi
    · rw [coeff_eq_zero_of_gt _ (by omega)]; rfl

lemma freeRes_spec {p : ℕ} [hp : Fact p.Prime] (cen : List (ℕ × ℕ)) (hlen : cen.length < p) :
    ∀ cn ∈ cen, ((freeRes p cen : ℕ) : ZMod p) ≠ (cn.1 : ZMod p) := by
  classical
  -- a residue below `p` that is no centre's
  have hex : ∃ b ∈ Finset.range p, b ∉ (cen.map fun cn => cn.1 % p).toFinset := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    calc (cen.map fun cn => cn.1 % p).toFinset.card ≤ (cen.map fun cn => cn.1 % p).length :=
          List.toFinset_card_le _
      _ = cen.length := List.length_map _
      _ < p := hlen
      _ = (Finset.range p).card := (Finset.card_range p).symm
  obtain ⟨b, hb, hbn⟩ := hex
  have hfind : ((List.range p).find? fun a => !(cen.any fun cn => cn.1 % p = a)).isSome := by
    rw [List.find?_isSome]
    refine ⟨b, List.mem_range.2 (Finset.mem_range.1 hb), ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    intro cn hcn h
    exact hbn (List.mem_toFinset.2 (List.mem_map.2 ⟨cn, hcn, h⟩))
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfind
  have hr1 := List.find?_some hr
  have hr2 := List.mem_range.1 (List.mem_of_find?_eq_some hr)
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hr1
  intro cn hcn heq
  have hfr : freeRes p cen = r := by simp only [freeRes, hr, Option.getD_some]
  rw [hfr, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr2] at heq
  exact hr1 cn hcn heq.symm

end Misc

/-! ## The curve through `σ`, and its reduction -/

section Curve

variable {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [he : Fact (Nat.Prime e.p)]

local notation "𝕂" => PadicAlgCl e.p

lemma pcoeff_eq_zero (P : Lvl 0) {k : ℕ} (hk : pdeg P < k) : pcoeff P k = 0 := by
  rw [pcoeff_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← pdeg_eq]; exact hk)

lemma coeff_F (σ : QF d →+* 𝕂) (P : Lvl 0) (k : ℕ) :
    (polyCl σ (polyQF d P)).coeff k = ((pcoeff P k : ℚ) : 𝕂) := by
  rw [polyCl, tp_polyQF, Polynomial.map_map, coeff_map, pcoeff_eq, RingHom.comp_apply,
    eq_ratCast, map_ratCast]

lemma natDegree_F (σ : QF d →+* 𝕂) (P : Lvl 0) : (polyCl σ (polyQF d P)).natDegree ≤ pdeg P := by
  rw [polyCl, ← natDegree_tp_polyQF (d := d)]; exact natDegree_map_le

lemma pInt_all {P : Lvl 0} (hpint : ∀ i ∈ List.range (pdeg P + 1), pInt e.p (pcoeff P i) = true)
    (k : ℕ) : pInt e.p (pcoeff P k) = true := by
  by_cases hk : k < pdeg P + 1
  · exact hpint k (List.mem_range.2 hk)
  · rw [pcoeff_eq_zero P (by omega)]
    simp only [pInt, Rat.den_zero, bne_iff_ne, ne_eq]
    rw [Nat.one_mod_eq_one.2 he.out.one_lt.ne']; exact one_ne_zero

lemma intPoly_F (σ : QF d →+* 𝕂) {P : Lvl 0}
    (hpint : ∀ k, pInt e.p (pcoeff P k) = true) : IntPoly (polyCl σ (polyQF d P)) := by
  intro k
  rw [coeff_F]
  obtain ⟨x, hx, -⟩ := rat_integral (hpint k)
  rw [← hx]; exact (mem_integer_iff' _).1 x.2

lemma tp_pbarPoly (P : Lvl 0) (k : ℕ) : (tp (pbarPoly e.p P)).coeff k = modP e.p (pcoeff P k) := by
  have h : tp (pbarPoly e.p P) = ∑ i ∈ Finset.range (pdeg P + 1),
      Polynomial.C (modP e.p (pcoeff P i)) * X ^ i := by
    rw [pbarPoly, ← CPolynomial.toPolyRingHom_apply, map_list_sum, List.map_map]
    rw [show (∑ i ∈ Finset.range (pdeg P + 1), Polynomial.C (modP e.p (pcoeff P i)) * X ^ i) =
      ((List.range (pdeg P + 1)).map fun i => Polynomial.C (modP e.p (pcoeff P i)) * X ^ i).sum
      from rfl]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPolyRingHom_apply, CPolynomial.toPoly_mul,
      CPolynomial.C_toPoly, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    rw [pcoeff_eq_zero P (by omega), modP_zero]

lemma redP_F (σ : QF d →+* 𝕂) {P : Lvl 0} (hpint : ∀ k, pInt e.p (pcoeff P k) = true) :
    redP (polyCl σ (polyQF d P)) = (tp (pbarPoly e.p P)).map zmodK := by
  ext k
  rw [coeff_redP, coeff_F, coeff_map, tp_pbarPoly]
  obtain ⟨x, hx, hxr⟩ := rat_integral (hpint k)
  rw [← hx, rd_coe, hxr]

end Curve

/-! ## The traces at the roots -/

section Traces

variable {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [he : Fact (Nat.Prime e.p)]

local notation "𝕂" => PadicAlgCl e.p

lemma eval_root (φ : QF d →+* 𝕂) {u : Poly (QF d)} (hu : (tp u).Monic) {α : 𝕂}
    (hα : α ∈ (polyCl φ u).roots) : (polyCl φ u).eval α = 0 :=
  (mem_roots (hu.map φ).ne_zero).1 hα

lemma polyCl_mul (φ : QF d →+* 𝕂) (f h : Poly (QF d)) :
    polyCl φ (f * h) = polyCl φ f * polyCl φ h := by
  rw [polyCl, polyCl, polyCl, CPolynomial.toPoly_mul, Polynomial.map_mul]

lemma polyCl_X_sub_nat (φ : QF d →+* 𝕂) (n : ℕ) :
    polyCl φ (CPolynomial.X - CPolynomial.C (((n : ℚ)) : QF d)) = X - C (n : 𝕂) := by
  rw [polyCl, CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly,
    Polynomial.map_sub, map_X, map_C, map_ratCast]
  push_cast; rfl

/-- **The Bézout witness at the roots**: `q(α) = (α − a)^{−M}`. -/
lemma bezout_root (φ : QF d →+* 𝕂) {u q : Poly (QF d)} (hu : (tp u).Monic) {a M : ℕ}
    (hb : ((CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M * q) % u = 1)
    {α : 𝕂} (hα : α ∈ (polyCl φ u).roots) :
    (polyCl φ q).eval α = ((α - (a : 𝕂)) ^ M)⁻¹ := by
  set A := (CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M * q
  have h1 := congrArg CPolynomial.toPoly hb
  rw [tp_mod_monic _ _ hu, mod_monic_eq _ _ hu, CPolynomial.toPoly_one] at h1
  have h2 := modByMonic_add_div (tp A) (tp u)
  rw [h1] at h2
  have h3 := congrArg (fun f => (f.map φ).eval α) h2
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, eval_add, eval_one,
    eval_mul] at h3
  rw [show (tp u).map φ = polyCl φ u from rfl, eval_root φ hu hα, zero_mul, add_zero] at h3
  have hA : (tp A).map φ = (X - C (a : 𝕂)) ^ M * polyCl φ q := by
    rw [show (tp A).map φ = polyCl φ A from rfl, polyCl_mul, polyCl, CPolynomial.toPoly_pow,
      Polynomial.map_pow, ← polyCl, polyCl_X_sub_nat]
  rw [hA, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
  exact eq_inv_of_mul_eq_one_right h3.symm

/-- The centre polynomial `Wᵢ` of `kcheck`. -/
def wpoly (cen : List (ℕ × ℕ)) (i : ℕ) : Poly (QF d) :=
  ((List.range cen.length).filter (· ≠ i)).foldl
    (fun acc j => acc * (CPolynomial.X - CPolynomial.C (((cen.getD j (0, 0)).1 : ℚ) : QF d))) 1

lemma eval_wpoly (φ : QF d →+* 𝕂) (cen : List (ℕ × ℕ)) (i : ℕ) (α : 𝕂) :
    (polyCl φ (wpoly cen i)).eval α =
      Wv cen.length (fun j => (cen.getD j (0, 0)).1) i α := by
  rw [wpoly, foldl_mul_eq, one_mul, polyCl, ← CPolynomial.toPolyRingHom_apply, map_list_prod,
    Polynomial.map_list_prod, eval_list_prod, List.map_map, List.map_map, List.map_map, Wv,
    ← prod_filter_ne_list]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPolyRingHom_apply]
  rw [← polyCl, polyCl_X_sub_nat, eval_sub, eval_X, eval_C]

/-- **The trace as a root sum.** -/
lemma trace_formula (φ : QF d →+* 𝕂) {u v q : Poly (QF d)} (hu : (tp u).Monic)
    (h1 : 1 ≤ u.natDegree) {a M : ℕ}
    (hb : ((CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M * q) % u = 1)
    (cen : List (ℕ × ℕ)) (i : ℕ) :
    φ (tr u (v * wpoly cen i * q)) = ((polyCl φ u).roots.map fun α =>
      (polyCl φ v).eval α * Wv cen.length (fun j => (cen.getD j (0, 0)).1) i α *
        ((α - (a : 𝕂)) ^ M)⁻¹).sum := by
  rw [tr_map φ hu h1]
  congr 1
  refine Multiset.map_congr rfl fun α hα => ?_
  rw [show (tp (v * wpoly cen i * q)).map φ = polyCl φ (v * wpoly cen i * q) from rfl,
    polyCl_mul, polyCl_mul, eval_mul, eval_mul, eval_wpoly, bezout_root φ hu hb hα]

/-- **For a rational pair the traces are rational** (conjugation fixes the root sum). -/
lemma trace_im (σ : QF d →+* 𝕂) {u v q : Poly (QF d)} (hu : (tp u).Monic)
    (h1 : 1 ≤ u.natDegree) {a M : ℕ}
    (hb : ((CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M * q) % u = 1)
    (hur : ∀ i, (u.coeff i).im = 0) (hvr : ∀ i, (v.coeff i).im = 0)
    (cen : List (ℕ × ℕ)) (i : ℕ) : (tr u (v * wpoly cen i * q)).im = 0 := by
  set τ := σ.comp (starRingEnd (QF d))
  have hfix : ∀ f : Poly (QF d), (∀ i, (f.coeff i).im = 0) → polyCl τ f = polyCl σ f := by
    intro f hf
    rw [polyCl, polyCl, ← Polynomial.map_map, map_star_tp f hf]
  have h := trace_formula τ hu h1 hb cen i (v := v)
  rw [hfix u hur, hfix v hvr, ← trace_formula σ hu h1 hb cen i] at h
  have h' : σ (star (tr u (v * wpoly cen i * q))) = σ (tr u (v * wpoly cen i * q)) := h
  exact (star_eq_self_iff _).1 (σ.injective h')

/-- **The checker's trace test, over `𝕂`.** -/
lemma small_of_check (σ : QF d →+* 𝕂) {T : QF d} (hag : AgreesAt σ e T)
    (h : T = 0 ∨ (match redEmb e T with | some t => t == 0 | none => false) = true) :
    ‖σ T‖ < 1 := by
  rcases h with h | h
  · rw [h, map_zero, norm_zero]; exact zero_lt_one
  · cases hr : redEmb e T with
    | none => rw [hr] at h; exact absurd h Bool.false_ne_true
    | some t =>
      rw [hr] at h
      have ht : t = 0 := by simpa using h
      obtain ⟨x, hx, hxr⟩ := redEmb_spec σ hag hr
      rw [ht, map_zero, resK_eq_zero_iff, hx] at hxr
      exact hxr

end Traces

end Risch.JacK
