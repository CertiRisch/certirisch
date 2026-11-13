import Risch.Jac.ComposeDiv

/-!
# The chain of step relations (ADR 0023 V4, `chain_div`; stage J5a)

Principal divisors form a group (`Prin`); `cadd` changes the class by a principal divisor (V2 for
each reduction step, V3 for the composition); `cnsmul k D` is `k·D` up to a principal divisor
(induction over `Nat.bits`); so `m·D − (E − B)` is principal for `B = red(kD + T)`,
`E = red((k+m)D + T)`.
-/

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Tor.AJ CompPoly Polynomial HahnSeries
open Kinds Places

local notation "tp" => CompPoly.CPolynomial.toPoly

section Prin

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

/-- `D` is principal. -/
def Prin (D : Option (C × C) → ℤ) : Prop := ∃ w : L, HasDivG hc R w D

lemma prin_zero : Prin hc R 0 :=
  ⟨1, one_ne_zero, fun q _ => by rw [map_one, HahnSeries.order_one]; rfl⟩

lemma prin_add {D₁ D₂ : Option (C × C) → ℤ} (h₁ : Prin hc R D₁) (h₂ : Prin hc R D₂) :
    Prin hc R (D₁ + D₂) := by
  obtain ⟨w₁, hw₁, h₁⟩ := h₁
  obtain ⟨w₂, hw₂, h₂⟩ := h₂
  refine ⟨w₁ * w₂, mul_ne_zero hw₁ hw₂, fun q hq => ?_⟩
  rw [map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 hw₁) ((_root_.map_ne_zero _).2 hw₂),
    h₁ q hq, h₂ q hq]; rfl

lemma prin_neg {D : Option (C × C) → ℤ} (h : Prin hc R D) : Prin hc R (-D) := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w⁻¹, inv_ne_zero hw, fun q hq => ?_⟩
  have h1 : q.phi hc R w * q.phi hc R w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hw, map_one]
  have h2 := congrArg HahnSeries.order h1
  rw [HahnSeries.order_mul ((_root_.map_ne_zero _).2 hw)
    ((_root_.map_ne_zero _).2 (inv_ne_zero hw)), HahnSeries.order_one, h q hq] at h2
  show _ = -D (ptcG q); omega

lemma prin_sub {D₁ D₂ : Option (C × C) → ℤ} (h₁ : Prin hc R D₁) (h₂ : Prin hc R D₂) :
    Prin hc R (D₁ - D₂) := by
  rw [sub_eq_add_neg]; exact prin_add hc R h₁ (prin_neg hc R h₂)

lemma prin_congr {D₁ D₂ : Option (C × C) → ℤ} (h : D₁ = D₂) (h₁ : Prin hc R D₁) : Prin hc R D₂ :=
  h ▸ h₁

end Prin

section Mp

variable {C : Type} [Field C] {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C)

/-- A pair with `u = 1` has divisor `0`. -/
lemma mpDiv_of_u_one {D : MP (QF d)} (h : tp D.u = 1) : mpDiv σ D = 0 := by
  funext q
  rcases q with _ | ⟨a, b⟩
  · simp only [mpDiv, CPolynomial.natDegree_toPoly, h, Polynomial.natDegree_one]; rfl
  · simp only [mpDiv, h, Polynomial.map_one, Polynomial.eval_one, one_ne_zero, false_and,
      ↓reduceIte]; rfl

lemma mpDiv_zero : mpDiv σ (MP.zero : MP (QF d)) = 0 :=
  mpDiv_of_u_one σ (by simp [MP.zero, CPolynomial.toPoly_one])

end Mp

section Valid

variable {K : Type} [Field K] [DecidableEq K]

lemma zero_valid (P : Poly K) : (MP.zero : MP K).Valid P := by
  rw [valid_iff]
  refine ⟨by simp [MP.zero, CPolynomial.toPoly_one], Or.inl ?_, by simp [MP.zero, CPolynomial.toPoly_one]⟩
  simp [MP.zero]

lemma neg_valid {P : Poly K} {D : MP K} (h : D.Valid P) : D.neg.Valid P := by
  rw [valid_iff] at h ⊢
  simp only [MP.neg, CPolynomial.toPoly_neg, neg_eq_zero, Polynomial.natDegree_neg, neg_sq]
  exact h

/-- `compose D (−D)` has `u = 1`. -/
lemma compose_neg_u {P : Poly K} {D : MP K} (h : D.Valid P) : tp (compose P D D.neg).u = 1 := by
  obtain ⟨hv, -⟩ := compose_valid h (neg_valid h)
  rw [valid_iff] at hv
  obtain ⟨⟨d0, e1, e2, g, w, r, X1, X2, s1, s2, s3, cc, hcc, hd0, H1, H2, H3, -, -, -, -, H8, -⟩⟩ :=
    compose_data h (neg_valid h)
  simp only [MP.neg, CPolynomial.toPoly_neg, add_neg_cancel, mul_zero, add_zero] at H1 H2 H8
  have hu0 : tp D.u ≠ 0 := by rw [valid_iff] at h; exact h.1.ne_zero
  -- `u = d e₁` and `d = (s₁ + s₂) u`, so `e₁` is a unit; likewise `e₂`
  have he1 : (s1 + s2) * e1 = 1 := by
    have : tp D.u * ((s1 + s2) * e1) = tp D.u * 1 := by
      rw [mul_one]; nth_rewrite 2 [H1]; rw [H8]; ring
    exact mul_left_cancel₀ hu0 this
  have he2 : (s1 + s2) * e2 = 1 := by
    have : tp D.u * ((s1 + s2) * e2) = tp D.u * 1 := by
      rw [mul_one]; nth_rewrite 2 [H2]; rw [H8]; ring
    exact mul_left_cancel₀ hu0 this
  have hd1 : e1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one (a := e1) (s1 + s2) (by rw [mul_comm]; exact he1))
  have hd2 : e2.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one (a := e2) (s1 + s2) (by rw [mul_comm]; exact he2))
  have hu3 : (tp (compose P D D.neg).u).natDegree = 0 := by
    have hne1 : e1 ≠ 0 := fun h0 => by simp [h0] at he1
    have hne2 : e2 ≠ 0 := fun h0 => by simp [h0] at he2
    have := congrArg Polynomial.natDegree H3
    rw [Polynomial.natDegree_mul hne1 hne2, hd1, hd2, Polynomial.natDegree_C_mul hcc] at this
    omega
  exact Polynomial.eq_one_of_monic_natDegree_zero hv.1 hu3

end Valid

section Steps

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (hodd : Odd (pdeg inp.P))
  (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C)

local notation "PQ" => polyQF d inp.P
local notation "gg" => genus inp.P

include hodd in
lemma deg_PQ : (tp (polyQF d inp.P)).natDegree = 2 * genus inp.P + 1 := by
  rw [natDegree_tp_polyQF]; obtain ⟨k, hk⟩ := hodd; simp only [genus, hk]; omega

include hodd in
/-- `reduce` changes the class by a principal divisor. -/
lemma reduce_div : ∀ (n : ℕ) (D : MP (QF d)), D.Valid PQ →
    Prin hc R (mpDiv σ D - mpDiv σ (reduce gg PQ n D)) := by
  intro n
  induction n with
  | zero => intro D _; exact prin_congr hc R (by simp [reduce]) (prin_zero hc R)
  | succ n ih =>
    intro D hD
    by_cases hg : D.u.natDegree ≤ gg
    · have e : reduce gg PQ (n + 1) D = D := by simp [reduce, hg]
      rw [e]; exact prin_congr hc R (by simp) (prin_zero hc R)
    · have e : reduce gg PQ (n + 1) D = reduce gg PQ n (reduceStep PQ D) := by simp [reduce, hg]
      rw [e]
      have hg' : gg < (tp D.u).natDegree := by rw [← CPolynomial.natDegree_toPoly]; omega
      obtain ⟨hv, -⟩ := reduceStep_valid (deg_PQ (d := d) hodd) hD hg'
      have h1 := prin_neg hc R (reduceStep_div hc hodd R σ D hD (by omega))
      exact prin_congr hc R (by abel) (prin_add hc R h1 (ih _ hv))

include hodd in
/-- `cadd` changes the class by a principal divisor. -/
lemma cadd_div {D₁ D₂ : MP (QF d)} (h₁ : D₁.Valid PQ) (h₂ : D₂.Valid PQ) :
    Prin hc R (mpDiv σ D₁ + mpDiv σ D₂ - mpDiv σ (cadd gg PQ D₁ D₂)) := by
  have h1 := compose_div hc hodd R σ D₁ D₂ h₁ h₂
  have h2 := reduce_div hc hodd R σ (D₁.u.natDegree + D₂.u.natDegree + 1) _
    (compose_valid h₁ h₂).1
  exact prin_congr hc R (by simp only [cadd]; abel) (prin_add hc R h1 h2)

include hodd in
/-- `D + (−D)` is principal. -/
lemma neg_div {D : MP (QF d)} (h : D.Valid PQ) : Prin hc R (mpDiv σ D + mpDiv σ D.neg) := by
  have h1 := compose_div hc hodd R σ D D.neg h (neg_valid h)
  rw [mpDiv_of_u_one σ (compose_neg_u h), sub_zero] at h1
  exact h1

/-- `A` is valid and represents `a·D₀` (up to a principal divisor). -/
def Rel (D₀ A : MP (QF d)) (a : ℤ) : Prop :=
  A.Valid PQ ∧ Prin hc R (a • mpDiv σ D₀ - mpDiv σ A)

lemma rel_zero (D₀ : MP (QF d)) : Rel hc R σ D₀ MP.zero 0 :=
  ⟨zero_valid _, prin_congr hc R (by rw [mpDiv_zero]; simp) (prin_zero hc R)⟩

include hodd in
lemma rel_add {D₀ A B : MP (QF d)} {a b : ℤ} (hA : Rel hc R σ D₀ A a) (hB : Rel hc R σ D₀ B b) :
    Rel hc R σ D₀ (cadd gg PQ A B) (a + b) := by
  refine ⟨(cadd_valid (deg_PQ (d := d) hodd) hA.1 hB.1).1, ?_⟩
  have h := prin_add hc R (prin_add hc R hA.2 hB.2) (cadd_div hc hodd R σ hA.1 hB.1)
  exact prin_congr hc R (by rw [add_smul]; abel) h

include hodd in
lemma rel_neg {D₀ A : MP (QF d)} {a : ℤ} (hA : Rel hc R σ D₀ A a) :
    Rel hc R σ D₀ A.neg (-a) := by
  refine ⟨neg_valid hA.1, ?_⟩
  have h := prin_sub hc R (prin_neg hc R hA.2) (neg_div hc hodd R σ hA.1)
  exact prin_congr hc R (by rw [neg_smul]; abel) h

include hodd in
lemma rel_cnsmul {D₀ B : MP (QF d)} {b : ℤ} (hB : Rel hc R σ D₀ B b) (n : ℕ) :
    Rel hc R σ D₀ (cnsmul gg PQ B n) ((n : ℤ) * b) := by
  induction n using Nat.binaryRec' with
  | zero => simpa [cnsmul, Nat.zero_bits] using rel_zero hc R σ D₀
  | bit bt n hn ih =>
    have e : cnsmul gg PQ B (Nat.bit bt n) =
        (let a2 := cadd gg PQ (cnsmul gg PQ B n) (cnsmul gg PQ B n)
         if bt then cadd gg PQ a2 B else a2) := by
      simp only [cnsmul, Nat.bits_append_bit n bt hn, List.foldr_cons]
    rw [e, Nat.bit_val]
    have h2 := rel_add hc hodd R σ ih ih
    cases bt
    · simpa [two_mul, add_mul] using h2
    · have h3 := rel_add hc hodd R σ h2 hB
      simp only [↓reduceIte]
      convert h3 using 1
      simp only [Bool.toNat_true]; push_cast; ring

include hodd in
lemma rel_czsmul {D₀ B : MP (QF d)} {b : ℤ} (hB : Rel hc R σ D₀ B b) (n : ℤ) :
    Rel hc R σ D₀ (czsmul gg PQ B n) (n * b) := by
  unfold czsmul
  split_ifs with h
  · have := rel_cnsmul hc hodd R σ hB n.toNat
    rwa [Int.toNat_of_nonneg h] at this
  · have := rel_cnsmul hc hodd R σ (rel_neg hc hodd R σ hB) (-n).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    convert this using 1; ring

end Steps

section Inputs

variable {K : Type} [Field K] [DecidableEq K]

lemma cnsmul_valid {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1) {B : MP K}
    (hB : B.Valid P) (n : ℕ) : (cnsmul g P B n).Valid P := by
  induction n using Nat.binaryRec' with
  | zero => simpa [cnsmul, Nat.zero_bits] using zero_valid P
  | bit bt n hn ih =>
    simp only [cnsmul, Nat.bits_append_bit n bt hn, List.foldr_cons]
    have h2 := (cadd_valid hP ih ih).1
    cases bt
    · exact h2
    · exact (cadd_valid hP h2 hB).1

lemma czsmul_valid {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1) {B : MP K}
    (hB : B.Valid P) (n : ℤ) : (czsmul g P B n).Valid P := by
  unfold czsmul
  split_ifs
  · exact cnsmul_valid hP hB _
  · exact cnsmul_valid hP (neg_valid hB) _

/-- A point pair `(x − α, β)` with `β² = P(α)` is valid. -/
lemma point_valid {P : Poly K} {α β : K} (h : β ^ 2 = (tp P).eval α) :
    (⟨CPolynomial.X - CPolynomial.C α, CPolynomial.C β⟩ : MP K).Valid P := by
  rw [valid_iff]
  simp only [CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly]
  refine ⟨Polynomial.monic_X_sub_C α, ?_, ?_⟩
  · by_cases hb : β = 0
    · left; simp [hb]
    · right; rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]; omega
  · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← Polynomial.C_pow, Polynomial.eval_sub,
      Polynomial.eval_C, h, sub_self]

/-- A root pair `(x − r, 0)` with `P(r) = 0` is valid. -/
lemma root_valid {P : Poly K} {r : K} (h : (tp P).eval r = 0) :
    (⟨CPolynomial.X - CPolynomial.C r, 0⟩ : MP K).Valid P := by
  have := point_valid (P := P) (α := r) (β := 0) (by rw [h]; ring)
  simpa [CPolynomial.C_zero] using this

end Inputs

section InputsQF

lemma tp_polyQ (P : Lvl 0) : tp (polyQ P) = numQ P := by
  rw [polyQ, ← CPolynomial.toPolyRingHom_apply, map_list_sum, List.map_map]
  conv_rhs => rw [(numQ P).as_sum_range' (pdeg P + 1) (by rw [← pdeg_eq]; omega)]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Function.comp_apply, map_mul, map_pow, CPolynomial.toPolyRingHom_apply,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly, pcoeff_eq,
      ← Polynomial.C_mul_X_pow_eq_monomial]

variable {d : ℚ} [Fact (¬ IsSquare d)]

lemma eval_polyQF (P : Lvl 0) (a : QF d) : (tp (polyQF d P)).eval a = evNum P a := by
  rw [tp_polyQF, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range' _ (by rw [← pdeg_eq]; exact Nat.lt_succ_self _), evNum,
    ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pcoeff_eq, eq_ratCast]

lemma eval_polyQF_rat (P : Lvl 0) (r : ℚ) :
    (tp (polyQF d P)).eval (r : QF d) = (((tp (polyQ P)).eval r : ℚ) : QF d) := by
  rw [tp_polyQF, tp_polyQ, Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ (QF d)),
    Polynomial.eval₂_at_apply, eq_ratCast]

lemma resDiv_valid {inp : HypInput} {res : TorCert} [Fact (¬ IsSquare res.d)]
    (hodd : Odd (pdeg inp.P)) (h : checkDivisor inp res = true) :
    (resDiv inp.P res).Valid (polyQF res.d inp.P) := by
  have hP := deg_PQ (d := res.d) hodd
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hpl := h.2
  unfold resDiv
  suffices ∀ (l : List (TorPlace res.d)) (acc : MP (QF res.d)), (∀ pl ∈ l, pl ∈ res.places) →
      acc.Valid (polyQF res.d inp.P) →
      (l.foldl (fun acc pl => cadd (genus inp.P) (polyQF res.d inp.P) acc
        (czsmul (genus inp.P) (polyQF res.d inp.P)
          ⟨CPolynomial.X - CPolynomial.C pl.α, CPolynomial.C pl.β⟩ (2 * pl.n))) acc).Valid
        (polyQF res.d inp.P) from this _ _ (fun _ h => h) (zero_valid _)
  intro l
  induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons pl l ih =>
    intro acc hl hacc
    rw [List.foldl_cons]
    refine ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (cadd_valid hP hacc ?_).1
    refine czsmul_valid hP (point_valid ?_) _
    rw [eval_polyQF]
    exact (hpl pl (hl pl List.mem_cons_self)).1.2

lemma shift_valid {inp : HypInput} (i : ℕ) :
    ((shiftMenu d inp.P).getD i MP.zero).Valid (polyQF d inp.P) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hget : (shiftMenu d inp.P)[i]? with _ | T
  · exact zero_valid _
  · have hmem := List.mem_of_getElem? hget
    simp only [shiftMenu, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨r, hr, rfl⟩
    · exact zero_valid _
    · refine root_valid ?_
      rw [eval_polyQF_rat]
      simp only [List.mem_dedup, List.mem_append] at hr
      rcases hr with hr | hr
      · split_ifs at hr with h0
        · simp only [List.mem_singleton] at hr; subst hr
          rw [← CPolynomial.eval_toPoly, h0]; simp
        · simp at hr
      · rw [Poly.mem_rationalRoots hr]; simp

end InputsQF

section V4

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **V4 (the chain of step relations).** For `B = red(kD + T)` and `E = red((k+m)D + T)`, the
divisor `m·D − (E − B)` is principal: each `cadd` (V2 per reduction step, V3 for the composition)
changes the class by a principal divisor. -/
theorem chain_div {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) :
    ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((c.jp.m : ℤ) • mpDiv σ (resDiv inp.P c.res) -
        (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c))) := by
  set hc := checkCurve_of_checkJac h
  have hr : checkRes inp c.res = true := by
    simp only [checkJac, Bool.and_eq_true] at h; exact h.1
  simp only [checkRes, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hodd : Odd (pdeg inp.P) := hr.1.1.1.1.1.2
  have hD := resDiv_valid (inp := inp) (res := c.res) hodd hr.1.1.2
  set D := resDiv inp.P c.res
  set T := (shiftMenu c.res.d inp.P).getD c.jp.shift MP.zero
  have hT : T.Valid (polyQF c.res.d inp.P) := shift_valid _
  have h1 : Rel hc R σ D D 1 := ⟨hD, prin_congr hc R (by simp) (prin_zero hc R)⟩
  have hk := rel_cnsmul hc hodd R σ h1 c.jp.k
  have hkm := rel_cnsmul hc hodd R σ h1 (c.jp.k + c.jp.m)
  have hB := cadd_div hc hodd R σ hk.1 hT
  have hE := cadd_div hc hodd R σ hkm.1 hT
  have eB : baseB inp c = cadd (genus inp.P) (polyQF c.res.d inp.P)
      (cnsmul (genus inp.P) (polyQF c.res.d inp.P) D c.jp.k) T := rfl
  have eE : baseE inp c = cadd (genus inp.P) (polyQF c.res.d inp.P)
      (cnsmul (genus inp.P) (polyQF c.res.d inp.P) D (c.jp.k + c.jp.m)) T := rfl
  have hall := prin_sub hc R (prin_add hc R (prin_sub hc R hkm.2 hk.2) hE) hB
  rw [eB, eE]
  refine prin_congr hc R ?_ hall
  simp only [mul_one, Nat.cast_add, add_smul]
  abel

end V4

end Risch.Jac
