import Risch.AlgC.M2.Scale

/-!
# ADR 0058 part A, S3: specialization of the generic Taylor determinant (A.3, review M-2)

**M2-S3a `taylorDetR_eval`**: at `x₀` with `T(x₀) ≠ 0`, `taylorDetR`'s denominator does not vanish
and its value is `Ŵ(x₀)`. `se_R x₀ r q` says `r`'s denominator does not vanish at `x₀` and `r(x₀) = q`;
it is closed under the ring operations and under division by a related element with nonzero value
(`se_add`, `se_mul`, `se_div`), so each list function over `ℚ(X)` (`shiftCK`, `powSerK`, `sMulK`,
`taylorMK`, `detK`) is related entrywise to its ℚ counterpart at `x₀` (`f(x₀) ≠ 0` for the division
by `f(X)`, characteristic 0 for the divisions by `k + 1`).
-/

/-!
# ADR 0058 part A, step a1: M2-S3a `taylorDetR_eval`

Specialization of the generic Taylor determinant `taylorDetR n f ∈ ℚ(X)` at a rational abscissa
`x₀` with `f(x₀) ≠ 0`: its denominator does not vanish at `x₀` and its value there is G5's ℚ
Taylor determinant at `(x₀, 1)`.

Proof: the relation `se_R x₀ r q` (`r.denom(x₀) ≠ 0` and `r(x₀) = q`) is preserved by the ring
operations and by division by a related element with nonzero value; every list function of G5-D4
over `K = ℚ(X)` (at `x_A = X`) is related entrywise to its ℚ counterpart (at `x_A = x₀`).
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5

section S3a

/-- `r ∈ ℚ(X)` is regular at `x₀` with value `q`. -/
def se_R (x₀ : ℚ) (r : RatFunc ℚ) (q : ℚ) : Prop :=
  r.denom.eval x₀ ≠ 0 ∧ RatFunc.eval (RingHom.id ℚ) x₀ r = q

variable {x₀ : ℚ}

lemma se_add {a b : RatFunc ℚ} {qa qb : ℚ} (ha : se_R x₀ a qa) (hb : se_R x₀ b qb) :
    se_R x₀ (a + b) (qa + qb) := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h0
    rw [Polynomial.eval_mul] at this
    rcases mul_eq_zero.1 this with h | h
    exacts [ha.1 h, hb.1 h]
  · rw [RatFunc.eval_add (RingHom.id ℚ) x₀ ha.1 hb.1, ha.2, hb.2]

lemma se_mul {a b : RatFunc ℚ} {qa qb : ℚ} (ha : se_R x₀ a qa) (hb : se_R x₀ b qb) :
    se_R x₀ (a * b) (qa * qb) := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h0
    rw [Polynomial.eval_mul] at this
    rcases mul_eq_zero.1 this with h | h
    exacts [ha.1 h, hb.1 h]
  · rw [RatFunc.eval_mul (RingHom.id ℚ) x₀ ha.1 hb.1, ha.2, hb.2]

lemma se_C (c : ℚ) : se_R x₀ (RatFunc.C c) c := by
  refine ⟨?_, ?_⟩
  · rw [RatFunc.denom_C, Polynomial.eval_one]; exact one_ne_zero
  · rw [RatFunc.eval_C]; rfl

lemma se_alg (c : ℚ) : se_R x₀ (algebraMap ℚ (RatFunc ℚ) c) c := by
  have e : algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c :=
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ (RatFunc ℚ)) (RatFunc.C (K := ℚ))) c
  rw [e]; exact se_C c

lemma se_zero : se_R x₀ 0 0 := by
  have := se_alg (x₀ := x₀) 0; rwa [map_zero] at this

lemma se_one : se_R x₀ 1 1 := by
  have := se_alg (x₀ := x₀) 1; rwa [map_one] at this

lemma se_natCast (k : ℕ) : se_R x₀ (k : RatFunc ℚ) (k : ℚ) := by
  have := se_alg (x₀ := x₀) (k : ℚ); rwa [map_natCast] at this

lemma se_neg {a : RatFunc ℚ} {qa : ℚ} (ha : se_R x₀ a qa) : se_R x₀ (-a) (-qa) := by
  have := se_mul (se_alg (x₀ := x₀) (-1)) ha
  rwa [map_neg, map_one, neg_one_mul, neg_one_mul] at this

lemma se_sub {a b : RatFunc ℚ} {qa qb : ℚ} (ha : se_R x₀ a qa) (hb : se_R x₀ b qb) :
    se_R x₀ (a - b) (qa - qb) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact se_add ha (se_neg hb)

lemma se_X : se_R x₀ RatFunc.X x₀ := by
  refine ⟨?_, ?_⟩
  · rw [RatFunc.denom_X, Polynomial.eval_one]; exact one_ne_zero
  · rw [RatFunc.eval_X]

lemma se_pow {a : RatFunc ℚ} {qa : ℚ} (ha : se_R x₀ a qa) : ∀ m : ℕ, se_R x₀ (a ^ m) (qa ^ m)
  | 0 => by rw [pow_zero, pow_zero]; exact se_one
  | m + 1 => by rw [pow_succ, pow_succ]; exact se_mul (se_pow ha m) ha

lemma se_inv {a : RatFunc ℚ} {qa : ℚ} (ha : se_R x₀ a qa) (hq : qa ≠ 0) :
    se_R x₀ a⁻¹ qa⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hq (by rw [← ha.2, RatFunc.eval_zero])
  have hnum : a.num.eval x₀ ≠ 0 := by
    intro h0
    apply hq
    rw [← ha.2, RatFunc.eval]
    change a.num.eval x₀ / a.denom.eval x₀ = 0
    rw [h0, zero_div]
  have hinv : a⁻¹ = algebraMap (Polynomial ℚ) (RatFunc ℚ) a.denom /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) a.num := by
    conv_lhs => rw [← RatFunc.num_div_denom a]
    rw [inv_div]
  have hden : a⁻¹.denom.eval x₀ ≠ 0 := by
    intro h0
    have hd : a⁻¹.denom ∣ a.num := by rw [hinv]; exact RatFunc.denom_div_dvd _ _
    exact hnum (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd h0)
  refine ⟨hden, ?_⟩
  have h1 := RatFunc.eval_mul (RingHom.id ℚ) x₀ (x := a) (y := a⁻¹) ha.1 hden
  rw [mul_inv_cancel₀ ha0, RatFunc.eval_one, ha.2] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

lemma se_div {a b : RatFunc ℚ} {qa qb : ℚ} (ha : se_R x₀ a qa) (hb : se_R x₀ b qb)
    (hq : qb ≠ 0) : se_R x₀ (a / b) (qa / qb) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact se_mul ha (se_inv hb hq)

lemma se_sum {ι : Type} (f : ι → RatFunc ℚ) (g : ι → ℚ) :
    ∀ (l : List ι), (∀ i ∈ l, se_R x₀ (f i) (g i)) → se_R x₀ (l.map f).sum (l.map g).sum
  | [], _ => by rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil]; exact se_zero
  | i :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact se_add (h i (List.mem_cons_self ..)) (se_sum f g l fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma se_sget : ∀ {a : List (RatFunc ℚ)} {b : List ℚ}, List.Forall₂ (se_R x₀) a b →
    ∀ k, se_R x₀ (Risch.GC.K.sgetK a k) (sget b k)
  | [], [], .nil, _ => se_zero
  | _ :: _, _ :: _, .cons h _, 0 => h
  | _ :: _, _ :: _, .cons _ t, k + 1 => se_sget t k

lemma se_sMul (N : ℕ) {a b : List (RatFunc ℚ)} {a' b' : List ℚ} (ha : List.Forall₂ (se_R x₀) a a')
    (hb : List.Forall₂ (se_R x₀) b b') :
    List.Forall₂ (se_R x₀) (Risch.GC.K.sMulK N a b) (sMul N a' b') := by
  unfold Risch.GC.K.sMulK sMul
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro k _
  exact se_sum _ _ _ fun i _ => se_mul (se_sget ha i) (se_sget hb (k - i))

open Classical in
lemma se_shiftC (g : PQ) (N : ℕ) :
    List.Forall₂ (se_R x₀)
      (Risch.GC.K.shiftCK (CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) g) RatFunc.X N)
      (shiftC g x₀ N) := by
  unfold Risch.GC.K.shiftCK shiftC
  rw [natDegree_mapRingHom, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro k _
  refine se_sum _ _ _ fun i _ => ?_
  split_ifs
  · rw [coeff_mapRingHom]
    exact se_mul (se_mul (se_alg _) (se_natCast _)) (se_pow se_X _)
  · exact se_zero

lemma se_powSer_fold (α : RatFunc ℚ) (α' : ℚ) (hα : se_R x₀ α α') {F : List (RatFunc ℚ)}
    {F' : List ℚ} (hF : List.Forall₂ (se_R x₀) F F') (N : ℕ) :
    ∀ (l : List ℕ) (s : List (RatFunc ℚ)) (s' : List ℚ), List.Forall₂ (se_R x₀) s s' →
      List.Forall₂ (se_R x₀)
      (l.foldl (fun s k =>
        if k + 1 < N then
          s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
            (α * ((i : RatFunc ℚ) + 1) - ((k : RatFunc ℚ) - i)) * Risch.GC.K.sgetK F (i + 1) *
              Risch.GC.K.sgetK s (k - i)).sum / ((k : RatFunc ℚ) + 1)]
        else s) s)
      (l.foldl (fun s k =>
        if k + 1 < N then
          s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
            (α' * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F' (i + 1) * sget s (k - i)).sum /
              ((k : ℚ) + 1)]
        else s) s')
  | [], _, _, h => h
  | k :: ks, s, s', h => by
    simp only [List.foldl_cons]
    refine se_powSer_fold α α' hα hF N ks _ _ ?_
    split_ifs
    · refine List.rel_append h (List.Forall₂.cons ?_ .nil)
      refine se_div (se_sum _ _ _ fun i _ => ?_) (se_add (se_natCast k) se_one)
        (Nat.cast_add_one_ne_zero k)
      exact se_mul (se_mul (se_sub (se_mul hα (se_add (se_natCast i) se_one))
        (se_sub (se_natCast k) (se_natCast i))) (se_sget hF _)) (se_sget h _)
    · exact h

open Classical in
lemma se_powSer (α : RatFunc ℚ) (α' : ℚ) (hα : se_R x₀ α α') {F : List (RatFunc ℚ)}
    {F' : List ℚ} (hF : List.Forall₂ (se_R x₀) F F') (N : ℕ) :
    List.Forall₂ (se_R x₀) (Risch.GC.K.powSerK α F N) (powSer α' F' N) := by
  unfold Risch.GC.K.powSerK powSer
  exact se_powSer_fold α α' hα hF N _ _ _ (.cons se_one .nil)

lemma se_eraseIdx : ∀ {r : List (RatFunc ℚ)} {r' : List ℚ}, List.Forall₂ (se_R x₀) r r' →
    ∀ j, List.Forall₂ (se_R x₀) (r.eraseIdx j) (r'.eraseIdx j)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons _ t, 0 => t
  | _ :: _, _ :: _, .cons h t, j + 1 => .cons h (se_eraseIdx t j)

open Classical in
theorem se_detK : ∀ (M : List (List (RatFunc ℚ))) (M' : List (List ℚ)),
    List.Forall₂ (List.Forall₂ (se_R x₀)) M M' → se_R x₀ (Risch.GC.K.detK M) (detQ M')
  | [], [], .nil => by rw [Risch.GC.K.detK, detQ]; exact se_one
  | r :: rs, r' :: rs', .cons h t => by
    rw [Risch.GC.K.detK, detQ, h.length_eq]
    refine se_sum _ _ _ fun j _ => se_mul (se_mul ?_ (se_sget h j)) (se_detK _ _ ?_)
    · split_ifs
      · exact se_one
      · exact se_neg se_one
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact t.imp fun a b hab => se_eraseIdx hab j
termination_by M => M.length

open Classical in
lemma se_evalX (g : PQ) :
    se_R x₀ ((CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) g).eval RatFunc.X) (g.eval x₀) := by
  rw [CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, CPolynomial.toPoly_mapRingHom,
    Polynomial.eval_map]
  induction g.toPoly using Polynomial.induction_on with
  | C a => rw [Polynomial.eval₂_C, Polynomial.eval_C]; exact se_alg a
  | add p q hp hq => rw [Polynomial.eval₂_add, Polynomial.eval_add]; exact se_add hp hq
  | monomial m a _ =>
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X_pow]
    exact se_mul (se_alg a) (se_pow se_X _)

open Classical in
lemma se_taylorM (n : ℕ) (f : PQ) (h : f.eval x₀ ≠ 0) (N : ℕ) :
    List.Forall₂ (List.Forall₂ (se_R x₀))
      (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) f) RatFunc.X 1 N)
      (taylorM n f x₀ 1 N) := by
  unfold Risch.GC.K.taylorMK taylorM
  rw [natDegree_mapRingHom, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro ij _
  unfold Risch.GC.K.taylorRowK taylorRow
  simp only [inv_one, one_pow, mul_one, List.map_id']
  refine se_sMul N ?_ (se_powSer _ _ ?_ ?_ N)
  · rw [← mapRingHom_pX_pow (algebraMap ℚ (RatFunc ℚ))]
    exact se_shiftC _ _
  · have : (-(ij.2 : RatFunc ℚ) / n) = algebraMap ℚ (RatFunc ℚ) (-(ij.2 : ℚ) / n) := by
      rw [map_div₀, map_neg, map_natCast, map_natCast]
    rw [this]; exact se_alg _
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (se_shiftC f N).imp fun a b hab => se_div hab (se_evalX f) h

end S3a

/-- **M2-S3a.** -/
theorem taylorDetR_eval (n : ℕ) (f : PQ) (x₀ : ℚ) (h : f.eval x₀ ≠ 0) :
    (taylorDetR n f).denom.eval x₀ ≠ 0 ∧
      RatFunc.eval (RingHom.id ℚ) x₀ (taylorDetR n f) = detQ (taylorM n f x₀ 1 (supGenus n f.natDegree)) := by
  unfold taylorDetR
  exact se_detK _ _ (se_taylorM n f h _)

end Risch.AlgC.M2
