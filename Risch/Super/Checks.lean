import Risch.Super.Defs
import Risch.Hyp.Checks
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# ADR 0019 S1: the checks (H1′a, H1′, H2′, H3′, H7′, H9′)

The signed-off statements of ADR 0019 (Appendix A, draft v2, 2026-11-11) about the checks alone:
- **H1′a** `irreducible_X_pow_sub_of_squarefree`: `Yⁿ − T` is irreducible over `K(x)` for `T`
  squarefree of positive degree, every `n ≥ 1` (composite `n` included);
- **H1′** `checkCurve_irreducible`: a checked curve;
- **H2′** `toS_sound`: the meaning of `toS`;
- **H3′** `SupRealization.deriv`: the derivation in a realization;
- **H7′** `checkLinK_incons_sound`: an accepted inconsistency vector excludes every bounded
  polynomial solution over `C`;
- **H9′** `rischSup_refused_iff`: the refusal reasons.
-/

universe u

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

/-! ## H1′a and H1′ -/

/-- **H1′a** (ADR 0019, signed off). Over any field `K`, `Yⁿ − T` is irreducible over `K(x)` for
`T ∈ K[x]` squarefree of positive degree, for every `n ≥ 1`: Eisenstein at an irreducible factor
of `T`, then Gauss's lemma. Proof by the ADR 0019 reviewer (`~/scratch/review-adr19/w/H1a.lean`,
review 2026-11-11), adopted verbatim. -/
theorem irreducible_X_pow_sub_of_squarefree {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {T : Polynomial K} (hT : Squarefree T) (hd : 1 ≤ T.natDegree) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) T)) := by
  open Polynomial in (
  have hT0 : T ≠ 0 := fun h => by simp [h] at hd
  have hTu : ¬ IsUnit T := fun h => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit h] at hd; omega
  obtain ⟨q, hq, hqT⟩ := WfDvdMonoid.exists_irreducible_factor hTu hT0
  set f : (Polynomial K)[X] := X ^ n - C T with hf
  have hmon : f.Monic := monic_X_pow_sub_C T (by omega)
  have hdeg : f.degree = n := degree_X_pow_sub_C (by omega) T
  have hP : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq.prime
  have hirr : Irreducible f := by
    apply irreducible_of_eisenstein_criterion hP
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      exact fun h => hq.not_isUnit (isUnit_of_dvd_one h)
    · intro m hm
      rw [hdeg] at hm
      have hm' : m < n := by exact_mod_cast hm
      rw [hf, coeff_sub, coeff_X_pow, coeff_C, if_neg (by omega), zero_sub]
      split_ifs
      · exact (Ideal.neg_mem_iff _).2 (Ideal.mem_span_singleton.2 hqT)
      · simp
    · rw [hdeg]; exact_mod_cast (by omega : 0 < n)
    · rw [hf, coeff_sub, coeff_X_pow, coeff_C, if_neg (by omega), if_pos rfl, zero_sub,
        Ideal.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      exact hq.not_isUnit (hT q (by rwa [← pow_two]))
    · exact hmon.isPrimitive
  have := (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc K)).1 hirr
  simpa [hf, Polynomial.map_sub, Polynomial.map_pow] using this
  )

open Polynomial in
/-- A checked curve: `n ≥ 3`, and `T` separable of degree `≥ 2` over every field of characteristic
0. -/
lemma checkCurve_separable {inp : SupInput} {c : SupCert} (h : checkCurve inp c = true)
    (K : Type*) [Field K] [CharZero K] :
    3 ≤ inp.n ∧ ((numQ inp.T).map (algebraMap ℚ K)).Separable ∧
      2 ≤ ((numQ inp.T).map (algebraMap ℚ K)).natDegree := by
  simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hT⟩, hdeg⟩, hs⟩, ht⟩, hb⟩ := h
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toR0_D0_of_isPoly hT,
    toRF_of_isPoly hT, toRF_of_isPoly hs, toRF_of_isPoly ht, ← map_mul, ← map_mul,
    ← map_add, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  have hbq := RatFunc.algebraMap_injective ℚ hb'
  refine ⟨hn, ⟨(numQ c.s).map (algebraMap ℚ K), (numQ c.t).map (algebraMap ℚ K), ?_⟩, ?_⟩
  · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
      hbq, Polynomial.map_one]
  · rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, ← pdeg_eq]; exact hdeg

/-- **H1′** (ADR 0019, signed off). A checked curve: `T` squarefree over every field of
characteristic 0, `deg T ≥ 2`, `n ≥ 3`, and `Yⁿ − T` irreducible over `K(x)`. -/
theorem checkCurve_irreducible {inp : SupInput} {c : SupCert} (h : checkCurve inp c = true)
    (K : Type) [Field K] [CharZero K] :
    let Tk : Polynomial K := (Frac.toRFEquiv inp.T).num.map (algebraMap ℚ K)
    3 ≤ inp.n ∧ Squarefree Tk ∧ 2 ≤ Tk.natDegree ∧
      Irreducible (Polynomial.X ^ inp.n - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) Tk)) := by
  intro Tk
  have hTk : Tk = (numQ inp.T).map (algebraMap ℚ K) := by
    simp only [Tk, toRFEquiv_eq, toRF_num]
  obtain ⟨hn, hsep, h2⟩ := checkCurve_separable h K
  rw [← hTk] at hsep h2
  exact ⟨hn, hsep.squarefree, h2,
    irreducible_X_pow_sub_of_squarefree (by omega) hsep.squarefree (by omega)⟩

/-- A checked curve's `T` is nonzero. -/
lemma T_ne_zero {inp : SupInput} {c : SupCert} (h : checkCurve inp c = true) : inp.T ≠ 0 := by
  intro h0
  simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.1.1.1.2
  rw [h0] at h2
  exact absurd h2 (by decide)

/-! ## H2′: the meaning of `toS` -/

section H2

open Finset in
/-- The wrap-around product: `Σ_{i,j<n} a_i b_j Y^{i+j}`, with `Yⁿ = τ`, regrouped by the
exponent mod `n` as `SElt.mul` does. -/
theorem wrap_sum {R : Type*} [CommRing R] (n : ℕ) (a b : ℕ → R) (Y τ : R) (hY : Y ^ n = τ) :
    ∑ m ∈ Finset.range n, ((∑ i ∈ range (m + 1), a i * b (m - i)) +
      τ * ∑ i ∈ range n, (if m < i then a i * b (m + n - i) else 0)) * Y ^ m =
    (∑ i ∈ range n, a i * Y ^ i) * (∑ j ∈ range n, b j * Y ^ j) := by
  rw [sum_mul]
  simp_rw [mul_sum]
  have key : ∀ i ∈ range n, ∑ j ∈ range n, a i * Y ^ i * (b j * Y ^ j) =
      ∑ m ∈ Ico i n, a i * b (m - i) * Y ^ m +
        ∑ m ∈ range i, τ * (a i * b (m + n - i)) * Y ^ m := by
    intro i hi
    rw [mem_range] at hi
    rw [← sum_range_add_sum_Ico _ (show n - i ≤ n by omega), sum_Ico_eq_sum_range,
      sum_Ico_eq_sum_range]
    congr 1
    · apply sum_congr rfl; intro j hj
      rw [show i + j - i = j by omega, pow_add]; ring
    · rw [show n - (n - i) = i by omega]
      apply sum_congr rfl; intro m hm
      rw [mem_range] at hm
      rw [show m + n - i = n - i + m by omega, ← hY,
        show Y ^ n * (a i * b (n - i + m)) * Y ^ m = a i * b (n - i + m) * Y ^ (n + m) by
          rw [pow_add]; ring,
        show n + m = i + (n - i + m) by omega, pow_add]; ring
  rw [sum_congr rfl key, sum_add_distrib]
  simp_rw [add_mul, sum_add_distrib, sum_mul]
  congr 1
  · rw [sum_comm' (t' := range n) (s' := fun i => Ico i n)]
    intro m i; simp only [mem_range, mem_Ico]; omega
  · rw [sum_comm]
    apply sum_congr rfl; intro i hi
    rw [mem_range] at hi
    simp_rw [mul_ite, ite_mul, mul_zero, zero_mul]
    rw [← sum_filter, show (range n).filter (· < i) = range i by
      ext m; simp only [mem_filter, mem_range]; omega]

lemma list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma get_map_range (n k : ℕ) (f : ℕ → Lvl 0) :
    SElt.get ((List.range n).map f) k = if k < n then f k else 0 := by
  unfold SElt.get
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

set_option linter.unusedSectionVars false

/-- The value `Σ_{k<n} u_k·y^k` of an element in a realization. -/
def SElt.val {inp : SupInput} (R : SupRealization inp C L) (u : SElt) : L :=
  ∑ k ∈ Finset.range inp.n, R.ev (u.get k) * R.y ^ k


lemma SElt.val_mono {inp : SupInput} (R : SupRealization inp C L) {k : ℕ} (hk : k < inp.n)
    (a : Lvl 0) : SElt.val R (SElt.mono inp.n k a) = R.ev a * R.y ^ k := by
  simp only [SElt.val, SElt.mono, get_map_range]
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j hj hjk; simp [Finset.mem_range.mp hj, hjk]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

lemma SElt.val_add {inp : SupInput} (R : SupRealization inp C L) (u v : SElt) :
    SElt.val R (SElt.add inp.n u v) = SElt.val R u + SElt.val R v := by
  simp only [SElt.val, SElt.add, get_map_range, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k hk
  simp [Finset.mem_range.mp hk, add_mul]

lemma SElt.val_neg {inp : SupInput} (R : SupRealization inp C L) (u : SElt) :
    SElt.val R (SElt.neg inp.n u) = -SElt.val R u := by
  simp only [SElt.val, SElt.neg, get_map_range, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k hk
  simp [Finset.mem_range.mp hk]

lemma SElt.val_mul {inp : SupInput} (R : SupRealization inp C L) (u v : SElt) :
    SElt.val R (SElt.mul inp.n inp.T u v) = SElt.val R u * SElt.val R v := by
  simp only [SElt.val, SElt.mul, get_map_range]
  rw [← wrap_sum inp.n (fun i => R.ev (u.get i)) (fun j => R.ev (v.get j)) R.y (R.ev inp.T) R.rad]
  apply Finset.sum_congr rfl; intro m hm
  simp only [Finset.mem_range.mp hm, ite_true, list_sum_range, map_add, map_mul, map_sum]
  congr 3
  apply Finset.sum_congr rfl; intro i _
  split_ifs <;> simp

lemma SElt.val_pow {inp : SupInput} (R : SupRealization inp C L) (hn : 0 < inp.n) (u : SElt)
    (k : ℕ) : SElt.val R (SElt.pow inp.n inp.T u k) = SElt.val R u ^ k := by
  induction k with
  | zero => simp [SElt.pow, SElt.val_mono R hn]
  | succ k ih => rw [SElt.pow, SElt.val_mul, ih, pow_succ]

lemma SElt.supp_eq_single {n : ℕ} {u : SElt} {k : ℕ} (h : SElt.supp n u = [k]) :
    k < n ∧ u.get k ≠ 0 ∧ ∀ j < n, j ≠ k → u.get j = 0 := by
  have hk : k ∈ SElt.supp n u := by rw [h]; simp
  simp only [SElt.supp, List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
  refine ⟨hk.1, hk.2, fun j hj hjk => ?_⟩
  by_contra h0
  have : j ∈ SElt.supp n u := by
    simp only [SElt.supp, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hj, h0⟩
  rw [h, List.mem_singleton] at this
  exact hjk this

lemma SElt.val_inv {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {u v : SElt}
    (h : SElt.inv? inp.n inp.T u = some v) : SElt.val R v = (SElt.val R u)⁻¹ := by
  have hn : 3 ≤ inp.n := (checkCurve_separable hc ℚ).1
  have hTe : R.ev inp.T ≠ 0 := (map_ne_zero R.ev).mpr (T_ne_zero hc)
  unfold SElt.inv? at h
  split at h
  · rename_i k hs
    obtain ⟨hk, hu, h0⟩ := SElt.supp_eq_single hs
    have hval : SElt.val R u = R.ev (u.get k) * R.y ^ k := by
      unfold SElt.val
      rw [Finset.sum_eq_single k]
      · intro j hj hjk; rw [h0 j (Finset.mem_range.mp hj) hjk, map_zero, zero_mul]
      · intro h'; exact absurd (Finset.mem_range.mpr hk) h'
    have hue : R.ev (u.get k) ≠ 0 := (map_ne_zero R.ev).mpr hu
    split_ifs at h with hk0
    · cases h; subst hk0
      rw [SElt.val_mono R (by omega), hval]; simp
    · cases h
      rw [SElt.val_mono R (by omega), hval, map_div₀, map_inv₀]
      have hy : R.y ^ k * R.y ^ (inp.n - k) = R.ev inp.T := by
        rw [← pow_add, show k + (inp.n - k) = inp.n by omega, R.rad]
      symm; apply inv_eq_of_mul_eq_one_right
      field_simp
      linear_combination hy

  · cases h

/-- **H2′** (ADR 0019, signed off). The meaning of `toS`: on a checked curve, a source expression's
value is `Σ_{k<n} ev(u_k)·y^k`. -/
theorem toS_sound {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {e : XYExpr} {u : SElt} (h : toS inp.n inp.T e = some u) :
    e.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0) =
      ((List.range inp.n).map fun k => R.ev (u.get k) * R.y ^ k).sum := by
  have hn : 3 ≤ inp.n := (checkCurve_separable hc ℚ).1
  rw [list_sum_range]
  change _ = SElt.val R u
  induction e generalizing u with
  | x => cases h; rw [SElt.val_mono R (by omega)]; simp [XYExpr.eval]
  | y => cases h; rw [SElt.val_mono R (by omega)]; simp [XYExpr.eval]
  | gen i => cases h
  | rat q => cases h; rw [SElt.val_mono R (by omega)]; simp [XYExpr.eval]
  | add a b iha ihb =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    rw [XYExpr.eval, iha ha, ihb hb, SElt.val_add]
  | neg a iha =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    rw [XYExpr.eval, iha ha, SElt.val_neg]
  | mul a b iha ihb =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    rw [XYExpr.eval, iha ha, ihb hb, SElt.val_mul]
  | inv a iha =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, hv⟩ := h
    rw [XYExpr.eval, iha ha, SElt.val_inv hc R hv]
  | pow a k iha =>
    simp only [toS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    rw [XYExpr.eval, iha ha, SElt.val_pow R (by omega)]

end H2

/-! ## H3′: the derivation in a realization -/

section Real

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

set_option linter.unusedSectionVars false in
/-- **H3′** (ADR 0019, signed off). `ev` intertwines `d/dx`; `y′ = (T′/(n·T))·y`. -/
theorem SupRealization.deriv {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) (g : Lvl 0) :
    (R.ev g)′ = R.ev (D0 g) ∧ R.y′ = R.ev (D0 inp.T / (((inp.n : ℚ) : Lvl 0) * inp.T)) * R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hD : ∀ g, (R.ev g)′ = R.ev (D0 g) := fun g => by
    rw [chain_rule0 R.ev g, R.x_deriv, mul_one]; rfl
  refine ⟨hD g, ?_⟩
  have hn : 3 ≤ inp.n := (checkCurve_separable hc ℚ).1
  have hTe : R.ev inp.T ≠ 0 := (map_ne_zero R.ev).mpr (T_ne_zero hc)
  have hy : R.y ≠ 0 := by
    rintro h0; apply hTe; rw [← R.rad, h0, zero_pow (by omega)]
  have h2 : (inp.n : L) * R.y ^ (inp.n - 1) * R.y′ = R.ev (D0 inp.T) := by
    rw [← hD, ← R.rad, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have hn' : (inp.n : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hyn : R.y ^ inp.n = R.y ^ (inp.n - 1) * R.y := by
    rw [← pow_succ]; congr 1; omega
  rw [map_div₀, map_mul, map_ratCast, ← h2, ← R.rad, hyn]
  have hyp : R.y ^ (inp.n - 1) ≠ 0 := pow_ne_zero _ hy
  push_cast
  field_simp

end Real

/-! ## H7′: the inconsistency vector -/

section H7

open Polynomial

/-- A rational constant of `ℚ(x)` is the constant polynomial. -/
lemma toR0_ratCast (q : ℚ) : toR0 ((q : Lvl 0)) = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q) := by
  rw [map_ratCast]
  rw [show (Polynomial.C q : ℚ[X]) = algebraMap ℚ ℚ[X] q from rfl, ← IsScalarTower.algebraMap_apply]
  simp

/-- `numQ (q·g) = q·numQ g` for a nonzero rational `q`. -/
lemma numQ_ratCast_mul {q : ℚ} (hq : q ≠ 0) (g : Lvl 0) :
    numQ ((q : Lvl 0) * g) = Polynomial.C q * numQ g := by
  rw [← toRF_num, ← toRF_num]
  set f := toR0 g
  have hf : toR0 ((q : Lvl 0) * g) = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q * f.num) /
      algebraMap ℚ[X] (RatFunc ℚ) f.denom := by
    rw [map_mul, toR0_ratCast, map_mul, mul_div_assoc, RatFunc.num_div_denom]
  have hu : IsUnit (Polynomial.C q) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq)
  have hcop : IsCoprime (Polynomial.C q * f.num) f.denom :=
    (isCoprime_mul_unit_left_left hu _ _).mpr (RatFunc.isCoprime_num_denom f)
  rw [hf, (num_denom_div_of_isCoprime hcop (RatFunc.monic_denom f)).1]

/-- The columns: `LopK n k T xʲ` is the polynomial `n·T·(xʲ)′ + k·T′·xʲ`. -/
lemma numQ_LopK_xpow {T : Lvl 0} (hT : isPoly T = true) (n k j : ℕ) :
    numQ (LopK n k T (xpow j)) = Polynomial.C (n : ℚ) * numQ T * derivative (X ^ j) +
      Polynomial.C (k : ℚ) * derivative (numQ T) * X ^ j := by
  have hx : toR0 (xpow j) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ j) := by
    rw [xpow, map_pow, toR0_x, map_pow, RatFunc.algebraMap_X]
  have h : toR0 (LopK n k T (xpow j)) = algebraMap ℚ[X] (RatFunc ℚ)
      (Polynomial.C (n : ℚ) * numQ T * derivative (X ^ j) +
        Polynomial.C (k : ℚ) * derivative (numQ T) * X ^ j) := by
    rw [LopK, map_add, map_mul, map_mul, map_mul, map_mul, toR0_D0, toR0_D0, hx,
      toRF_of_isPoly hT, ratDeriv_algebraMap, ratDeriv_algebraMap, toR0_ratCast, toR0_ratCast]
    simp only [map_add, map_mul]
  rw [← toRF_num, h, RatFunc.num_algebraMap]

variable {C : Type u} [Field C] [CharZero C]

omit [CharZero C] in
/-- The operator `b ↦ n·T·b′ + k·T′·b` over `C`. -/
noncomputable def lopKC (n k : ℕ) (P : C[X]) : C[X] →+ C[X] where
  toFun b := (n : C[X]) * P * derivative b + (k : C[X]) * derivative P * b
  map_zero' := by simp
  map_add' f g := by simp only [derivative_add]; ring

omit [CharZero C] in
lemma lopKC_C_mul (n k : ℕ) (P : C[X]) (a : C) (f : C[X]) :
    lopKC n k P (Polynomial.C a * f) = Polynomial.C a * lopKC n k P f := by
  simp only [lopKC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, derivative_C_mul]; ring

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- **H7′** (ADR 0019, signed off). On a checked curve, an accepted inconsistency vector for
component `k` excludes every polynomial `b` over `C` within the bound. -/
theorem checkLinK_incons_sound {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {inp : SupInput} {c : SupCert} {k : ℕ} {lam : List ℚ}
    (hc : checkCurve inp c = true) (hk : k ∈ ks inp)
    (hl : (c.comp k).lin = .incons lam) (hlin : checkLinK inp c k = true) (b : Polynomial C)
    (hb : b = 0 ∨ (b.natDegree : ℤ) ≤ degBoundK inp c k) :
    (inp.n : Polynomial C) * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) *
        Polynomial.derivative b
      + (k : Polynomial C) *
        Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) * b
      ≠ (inp.n : Polynomial C) *
        Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv (crK inp c k)).num := by
  have hT : isPoly inp.T = true := by
    simp only [checkCurve, Bool.and_eq_true] at hc; exact hc.1.1.1.1.2
  have hn : 3 ≤ inp.n := (checkCurve_separable hc ℚ).1
  have hnq : ((inp.n : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [checkLinK, hl, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hlin
  obtain ⟨hcol, hrhs⟩ := hlin
  set l := lam.zipIdx
  set N := degBoundK inp c k
  rw [toRFEquiv_eq, toRFEquiv_eq, toRF_num, toRF_num]
  set PC := (numQ inp.T).map (algebraMap ℚ C)
  have hlop : ∀ f, (inp.n : C[X]) * PC * derivative f + (k : C[X]) * derivative PC * f =
      lopKC inp.n k PC f := fun _ => rfl
  rw [hlop]
  intro heq
  -- the right side is not killed
  have hR : linForm l ((inp.n : C[X]) * (numQ (crK inp c k)).map (algebraMap ℚ C)) ≠ 0 := by
    have : (inp.n : C[X]) * (numQ (crK inp c k)).map (algebraMap ℚ C) =
        (numQ (((inp.n : ℚ) : Lvl 0) * crK inp c k)).map (algebraMap ℚ C) := by
      rw [numQ_ratCast_mul hnq, Polynomial.map_mul, Polynomial.map_C]
      simp
    rw [this, linForm_map]
    simp_rw [← pcoeff_eq]
    exact (map_ne_zero (algebraMap ℚ C)).mpr hrhs
  -- every column is killed
  have hcolC : ∀ j : ℕ, (j : ℤ) ≤ N → linForm l (lopKC inp.n k PC (X ^ j)) = 0 := by
    intro j hj
    have hj' : j < N.toNat.succ := by omega
    rcases hcol j hj' with hneg | h0
    · omega
    have : lopKC inp.n k PC (X ^ j) = (numQ (LopK inp.n k inp.T (xpow j))).map (algebraMap ℚ C) := by
      rw [numQ_LopK_xpow hT]
      simp only [lopKC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PC, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_C, derivative_map, Polynomial.map_pow, map_X]
      simp [derivative_X_pow]
    rw [this, linForm_map]
    simp_rw [← pcoeff_eq]
    rw [h0, map_zero]
  apply hR
  rw [← heq]
  rcases hb with rfl | hb
  · simp
  rw [b.as_sum_range_C_mul_X_pow, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [lopKC_C_mul, linForm_C_mul, hcolC j (by
    have := Finset.mem_range.mp hj; omega), mul_zero]

end H7

/-! ## H9′: the refusal reasons -/

/-- A component refusal is a Hermite, system or residue-at-infinity refusal. -/
lemma compV_refused {inp : SupInput} {c : SupCert} {k : ℕ} {r : SupRefuse}
    (h : compV inp c k = .refused r) :
    r ≠ .noCertificate ∧ r ≠ .notCurve ∧ r ≠ .sourceMismatch := by
  unfold compV at h
  split_ifs at h <;> (try split at h) <;> cases h <;> simp

lemma firstRefusal_ne {inp : SupInput} {c : SupCert} {r : SupRefuse}
    (h : firstRefusal inp c = some r) :
    r ≠ .noCertificate ∧ r ≠ .notCurve ∧ r ≠ .sourceMismatch := by
  simp only [firstRefusal] at h
  obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
  revert hk
  cases hv : compV inp c k with
  | integral => simp
  | refuted => simp
  | refused r' => intro e; cases e; exact compV_refused hv

lemma getD_firstRefusal_ne (inp : SupInput) (c : SupCert) :
    (firstRefusal inp c).getD .linRejected ≠ .noCertificate ∧
    (firstRefusal inp c).getD .linRejected ≠ .notCurve ∧
    (firstRefusal inp c).getD .linRejected ≠ .sourceMismatch := by
  cases h : firstRefusal inp c with
  | none => simp
  | some r => exact firstRefusal_ne h

/-- **H9′** (ADR 0019, signed off). Each refusal reason occurs exactly when the checks fail in the
run's order. -/
theorem rischSup_refused_iff (prod : SupInput → Option SupCert) (inp : SupInput) :
    (rischSup prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (∀ c, prod inp = some c →
      (rischSup prod inp = .refused .notCurve ↔ checkCurve inp c = false) ∧
      (rischSup prod inp = .refused .sourceMismatch ↔
        checkCurve inp c = true ∧ checkSrcS inp = false) ∧
      (∀ r, r ≠ .noCertificate → r ≠ .notCurve → r ≠ .sourceMismatch →
        (rischSup prod inp = .refused r ↔
          checkCurve inp c = true ∧ checkSrcS inp = true ∧
          (∀ k ∈ ks inp, compV inp c k ≠ .refuted) ∧ firstRefusal inp c = some r))) := by
  refine ⟨?_, fun c hc => ?_⟩
  · unfold rischSup
    cases h : prod inp with
    | none => simp
    | some c =>
      simp only [reduceCtorEq, iff_false]
      split_ifs <;> (try split) <;> simp [(getD_firstRefusal_ne inp c).1]
  by_cases h1 : checkCurve inp c = true
  swap
  · have e : rischSup prod inp = .refused .notCurve := by
      simp only [rischSup, hc]; rw [dif_neg h1]
    rw [e]
    refine ⟨by simpa using h1, by simp [h1], fun r _ hr _ => ?_⟩
    constructor
    · intro h; cases h; exact absurd rfl hr
    · rintro ⟨h, _⟩; exact absurd h h1
  by_cases h2 : checkSrcS inp = true
  swap
  · have e : rischSup prod inp = .refused .sourceMismatch := by
      simp only [rischSup, hc]; rw [dif_pos h1, dif_neg h2]
    rw [e]
    refine ⟨by simp [h1], by simp [h1, h2], fun r _ _ hr => ?_⟩
    constructor
    · intro h; cases h; exact absurd rfl hr
    · rintro ⟨_, h, _⟩; exact absurd h h2
  have hfr_ne := getD_firstRefusal_ne inp c
  cases hf : (ks inp).find? (fun k => compV inp c k == .refuted) with
  | some k =>
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [beq_iff_eq] at hk
    have e : ∃ hh, rischSup prod inp = .notElementary c k hh := by
      simp only [rischSup, hc]; rw [dif_pos h1, dif_pos h2]; split
      · rename_i k' hk'; rw [hf] at hk'; cases hk'; exact ⟨⟨by simp [h1, h2], hm, hk⟩, rfl⟩
      · rename_i hk'; rw [hf] at hk'; cases hk'
    obtain ⟨_, e⟩ := e
    rw [e]
    refine ⟨by simp [h1], by simp [h1, h2], fun r _ _ _ => ?_⟩
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun _ _ h => absurd hk (h k hm)
  | none =>
    have hnr : ∀ k ∈ ks inp, compV inp c k ≠ .refuted := by
      intro k hk h'
      have := List.find?_eq_none.mp hf k hk
      simp [h'] at this
    by_cases hall : (ks inp).all (fun k => compV inp c k == .integral) = true
    · have e : ∃ hh, rischSup prod inp = .integral c hh := by
        simp only [rischSup, hc]; rw [dif_pos h1, dif_pos h2]; split
        · rename_i k' hk'; rw [hf] at hk'; cases hk'
        · rw [dif_pos hall]; exact ⟨by simp [h1, h2, hall], rfl⟩
      obtain ⟨_, e⟩ := e
      have hfr : firstRefusal inp c = none := by
        simp only [firstRefusal, List.findSome?_eq_none_iff]
        intro k hk
        have := List.all_eq_true.mp hall k hk
        simp only [beq_iff_eq] at this
        simp [this]
      rw [e]
      refine ⟨by simp [h1], by simp [h1, h2], fun r _ _ _ => ?_⟩
      simp [hfr]
    · have e : rischSup prod inp = .refused ((firstRefusal inp c).getD .linRejected) := by
        simp only [rischSup, hc]; rw [dif_pos h1, dif_pos h2]; split
        · rename_i k' hk'; rw [hf] at hk'; cases hk'
        · rw [dif_neg hall]
      have hex : ∃ r, firstRefusal inp c = some r := by
        simp only [List.all_eq_true, not_forall] at hall
        obtain ⟨k, hk, hk'⟩ := hall
        cases hv : compV inp c k with
        | integral => simp [hv] at hk'
        | refuted => exact absurd hv (hnr k hk)
        | refused r =>
          cases hfr : firstRefusal inp c with
          | some r' => exact ⟨r', rfl⟩
          | none =>
            simp only [firstRefusal, List.findSome?_eq_none_iff] at hfr
            have := hfr k hk
            simp [hv] at this
      obtain ⟨r, hr⟩ := hex
      rw [e, hr, Option.getD_some]
      rw [hr, Option.getD_some] at hfr_ne
      refine ⟨by simp [h1, hfr_ne.2.1], by simp [h1, h2, hfr_ne.2.2], fun r' _ _ _ => ?_⟩
      simp only [SupResult.refused.injEq, h1, h2, true_and, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hnr, rfl⟩
      · rintro ⟨_, h⟩; exact h

end Risch.Super
