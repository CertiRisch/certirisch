import Risch.G0F.Defs

/-!
# ADR 0031 (G0-F), stage F1: S1 `toL_hom`, the evaluation `A → L` is a ring hom on representatives

`AW.toL ev r j` reads an element of the radical algebra at level `j` in a field `L`: level 0
through `ev`, level `j + 1` as `Σᵢ cᵢ·r_j^i`. Given `toL(baseᵢ) = rᵢ^{qᵢ}` for the levels below,
it respects `add`, `mul` (the reduction `T_j^{q+m} ↦ base_j·T_j^m` preserves the value), constants,
the generators, `evalPoly`, and sends what `isZero` accepts to `0`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Risch.Run Risch.G0

universe u

variable {L : Type u} [Field L]

/-! ## Lists of coefficients evaluated at a point -/

/-- `Σᵢ f(uᵢ)·ρ^(n+i)`. -/
def levFrom (f : AW → L) (ρ : L) (n : ℕ) (u : List AW) : L :=
  ((u.zipIdx n).map fun p => f p.1 * ρ ^ p.2).sum

lemma levFrom_nil (f : AW → L) (ρ : L) (n : ℕ) : levFrom f ρ n [] = 0 := by
  simp [levFrom]

lemma levFrom_cons (f : AW → L) (ρ : L) (n : ℕ) (a : AW) (u : List AW) :
    levFrom f ρ n (a :: u) = f a * ρ ^ n + levFrom f ρ (n + 1) u := by
  simp [levFrom, List.zipIdx_cons]

lemma levFrom_succ (f : AW → L) (ρ : L) (n : ℕ) (u : List AW) :
    levFrom f ρ (n + 1) u = ρ * levFrom f ρ n u := by
  induction u generalizing n with
  | nil => simp [levFrom_nil]
  | cons a u ih => rw [levFrom_cons, levFrom_cons, ih, mul_add]; ring

/-- The padded `Finset` form: `Σ_{i<N} f(u.getD i z)·ρ^i` for any `N ≥ |u|`, when `f z = 0`. -/
lemma levFrom_eq_sum (f : AW → L) (ρ : L) (z : AW) (hz : f z = 0) :
    ∀ (u : List AW) (N : ℕ), u.length ≤ N →
      levFrom f ρ 0 u = ∑ i ∈ Finset.range N, f (u.getD i z) * ρ ^ i
  | [], N, _ => by simp [levFrom_nil, hz]
  | a :: u, 0, h => by simp at h
  | a :: u, N + 1, h => by
    rw [levFrom_cons, levFrom_succ, levFrom_eq_sum f ρ z hz u N (by simp at h; omega),
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ## The evaluation at each level -/

variable (ev : Lvl 0 →+* L) (r : ℕ → L)

lemma toL_succ (j : ℕ) (a : AW) :
    AW.toL ev r (j + 1) a = levFrom (AW.toL ev r j) (r j) 0 (a.coeffs j) := rfl

lemma toL_const : ∀ (j : ℕ) (c : Lvl 0), AW.toL ev r j (AW.const j c) = ev c
  | 0, c => rfl
  | j + 1, c => by
    rw [toL_succ, AW.const, AW.coeffs, levFrom_cons, levFrom_nil, toL_const j c]; ring

lemma toL_zero (j : ℕ) : AW.toL ev r j (AW.zero j) = 0 := by
  rw [AW.zero, toL_const, map_zero]

lemma toL_one (j : ℕ) : AW.toL ev r j (AW.one j) = 1 := by
  rw [AW.one, toL_const, map_one]

lemma toL_add : ∀ (j : ℕ) (a b : AW),
    AW.toL ev r j (AW.add j a b) = AW.toL ev r j a + AW.toL ev r j b
  | 0, a, b => by simp [AW.toL, AW.add, AW.val0]
  | j + 1, a, b => by
    set u := a.coeffs j
    set v := b.coeffs j
    have hz := toL_zero ev r j
    rw [toL_succ, toL_succ, toL_succ]
    show levFrom _ _ 0 ((List.range (max u.length v.length)).map fun i =>
      AW.add j (u.getD i (AW.zero j)) (v.getD i (AW.zero j))) = _
    rw [levFrom_eq_sum _ _ _ hz _ (max u.length v.length) (by simp),
      levFrom_eq_sum _ _ _ hz u (max u.length v.length) (le_max_left _ _),
      levFrom_eq_sum _ _ _ hz v (max u.length v.length) (le_max_right _ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    rw [toL_add j, add_mul]

lemma toL_neg : ∀ (j : ℕ) (a : AW), AW.toL ev r j (AW.neg j a) = -AW.toL ev r j a
  | 0, a => by simp [AW.toL, AW.neg, AW.val0]
  | j + 1, a => by
    rw [toL_succ, toL_succ]
    show levFrom _ _ 0 ((a.coeffs j).map (AW.neg j)) = _
    generalize a.coeffs j = u
    suffices ∀ n, levFrom (AW.toL ev r j) (r j) n (u.map (AW.neg j)) =
        -levFrom (AW.toL ev r j) (r j) n u from this 0
    induction u with
    | nil => intro n; simp [levFrom_nil]
    | cons c u ih => intro n; rw [List.map_cons, levFrom_cons, levFrom_cons, ih, toL_neg j]; ring

lemma toL_isZero : ∀ (j : ℕ) (a : AW), AW.isZero j a = true → AW.toL ev r j a = 0
  | 0, a, h => by
    simp only [AW.isZero, decide_eq_true_eq] at h
    simp [AW.toL, h]
  | j + 1, a, h => by
    rw [toL_succ]
    simp only [AW.isZero, List.all_eq_true] at h
    generalize a.coeffs j = u at h ⊢
    suffices ∀ n, levFrom (AW.toL ev r j) (r j) n u = 0 from this 0
    induction u with
    | nil => intro n; simp [levFrom_nil]
    | cons c u ih =>
      intro n
      rw [levFrom_cons, toL_isZero j c (h c (by simp)),
        ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (n + 1)]
      ring

lemma toL_gen : ∀ (j i : ℕ), i < j → AW.toL ev r j (AW.gen j i) = r i
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h => by
    rw [toL_succ, AW.gen]
    split_ifs with hij
    · subst hij
      simp only [AW.coeffs, levFrom_cons, levFrom_nil, toL_zero, toL_one]; ring
    · simp only [AW.coeffs, levFrom_cons, levFrom_nil]
      rw [toL_gen j i (by omega)]; ring

/-! ## Multiplication -/

lemma toL_foldl_add (j : ℕ) : ∀ (l : List AW) (z0 : AW),
    AW.toL ev r j (l.foldl (AW.add j) z0) = AW.toL ev r j z0 + (l.map (AW.toL ev r j)).sum
  | [], z0 => by simp
  | a :: l, z0 => by
    rw [List.foldl_cons, toL_foldl_add j l, toL_add, List.map_cons, List.sum_cons]; ring

/-- The polynomial `Σ_{i<N} C(aᵢ)·Xⁱ` in `L[X]`. -/
noncomputable def polyOf (a : ℕ → L) (N : ℕ) : Polynomial L :=
  ∑ i ∈ Finset.range N, Polynomial.C (a i) * Polynomial.X ^ i

lemma polyOf_coeff (a : ℕ → L) (N : ℕ) (ha : ∀ i, N ≤ i → a i = 0) (k : ℕ) :
    (polyOf a N).coeff k = a k := by
  simp only [polyOf, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [ha k (by simpa using h)]

lemma polyOf_eval (a : ℕ → L) (N : ℕ) (ρ : L) :
    (polyOf a N).eval ρ = ∑ i ∈ Finset.range N, a i * ρ ^ i := by
  simp [polyOf, Polynomial.eval_finset_sum]

lemma polyOf_natDegree (a : ℕ → L) (N : ℕ) : (polyOf a N).natDegree ≤ N := by
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hi.le

/-- The Cauchy product of two padded coefficient sequences. -/
lemma cauchy (a b : ℕ → L) (A B : ℕ) (ha : ∀ i, A ≤ i → a i = 0) (hb : ∀ i, B ≤ i → b i = 0)
    (ρ : L) :
    (∑ i ∈ Finset.range A, a i * ρ ^ i) * (∑ i ∈ Finset.range B, b i * ρ ^ i) =
      ∑ k ∈ Finset.range (A + B + 1),
        (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * ρ ^ k := by
  rw [← polyOf_eval a A, ← polyOf_eval b B, ← Polynomial.eval_mul,
    Polynomial.eval_eq_sum_range' (n := A + B + 1)
      (lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans
        (add_le_add (polyOf_natDegree a A) (polyOf_natDegree b B))) (by omega))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyOf_coeff a A ha, polyOf_coeff b B hb]

variable (qs : ℕ → ℕ) (bs : List AW)

/-- One reduction step (the lambda in `AW.mul`) keeps the value, when `f(base) = ρ^q`, `q ≥ 1`. -/
lemma red_step (j : ℕ) (q : ℕ) (hq : 1 ≤ q) (base : AW)
    (hmul : ∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b)
    (hbase : AW.toL ev r j base = r j ^ q) (w : List AW) :
    levFrom (AW.toL ev r j) (r j) 0
      (if w.length ≤ q then w else
        let d := w.length - 1
        let c := w.getD d (AW.zero j)
        let w' := w.take d
        (List.range (max w'.length (d - q + 1))).map fun i =>
          if i = d - q then AW.add j (w'.getD i (AW.zero j)) (AW.mul qs bs j c base)
          else w'.getD i (AW.zero j)) =
      levFrom (AW.toL ev r j) (r j) 0 w := by
  split_ifs with hw
  · rfl
  push_neg at hw
  have hz := toL_zero ev r j
  set f := AW.toL ev r j
  set d := w.length - 1 with hd
  have hdq : q ≤ d := by omega
  have hlen : (w.take d).length = d := by simp [List.length_take]; omega
  have hmax : max (w.take d).length (d - q + 1) = d := by rw [hlen]; omega
  simp only []
  rw [hmax, levFrom_eq_sum f (r j) (AW.zero j) hz _ d (by simp),
    levFrom_eq_sum f (r j) (AW.zero j) hz w (d + 1) (by omega), Finset.sum_range_succ]
  have hentry : ∀ i ∈ Finset.range d,
      f (((List.range d).map fun i =>
          if i = d - q then AW.add j ((w.take d).getD i (AW.zero j))
            (AW.mul qs bs j (w.getD d (AW.zero j)) base)
          else (w.take d).getD i (AW.zero j)).getD i (AW.zero j)) * r j ^ i =
        f (w.getD i (AW.zero j)) * r j ^ i +
          (if i = d - q then f (w.getD d (AW.zero j)) * r j ^ d else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    have htk : (w.take d).getD i (AW.zero j) = w.getD i (AW.zero j) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
    split_ifs with hi'
    · rw [show ∀ a b, f (AW.add j a b) = f a + f b from toL_add ev r j, htk, hmul, hbase, hi']
      have : r j ^ q * r j ^ (d - q) = r j ^ d := by rw [← pow_add]; congr 1; omega
      rw [← this]; ring
    · rw [htk]; ring
  rw [Finset.sum_congr rfl hentry, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.2 (by omega))]

/-- The whole reduction loop keeps the value. -/
lemma red_loop (j : ℕ) (q : ℕ) (hq : 1 ≤ q) (base : AW)
    (hmul : ∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b)
    (hbase : AW.toL ev r j base = r j ^ q) :
    ∀ (l : List ℕ) (w : List AW),
      levFrom (AW.toL ev r j) (r j) 0 (l.foldl (fun (w : List AW) _ =>
        if w.length ≤ q then w else
          let d := w.length - 1
          let c := w.getD d (AW.zero j)
          let w' := w.take d
          (List.range (max w'.length (d - q + 1))).map fun i =>
            if i = d - q then AW.add j (w'.getD i (AW.zero j)) (AW.mul qs bs j c base)
            else w'.getD i (AW.zero j)) w) =
        levFrom (AW.toL ev r j) (r j) 0 w
  | [], w => rfl
  | _ :: l, w => by
    rw [List.foldl_cons, red_loop j q hq base hmul hbase l, red_step ev r qs bs j q hq base hmul hbase]

/-- **S1, `mul`.** -/
lemma toL_mul : ∀ (j : ℕ), (∀ i < j, 1 ≤ qs i) →
    (∀ i < j, AW.toL ev r i (bs.getD i (AW.zero i)) = r i ^ qs i) →
    ∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b
  | 0, _, _, a, b => by simp [AW.toL, AW.mul, AW.val0]
  | j + 1, hq, hb, a, b => by
    have hmul := toL_mul j (fun i hi => hq i (by omega)) (fun i hi => hb i (by omega))
    have hz := toL_zero ev r j
    set f := AW.toL ev r j
    rw [toL_succ, toL_succ, toL_succ]
    show levFrom f (r j) 0 ((List.range _).foldl _ _) = _
    rw [red_loop ev r qs bs j (qs j) (hq j (by omega)) _ hmul (hb j (by omega))]
    set u := a.coeffs j
    set v := b.coeffs j
    set M := u.length + v.length - 1
    set N := u.length + v.length + 1
    have hent : ∀ k, f (((List.range M).map fun k =>
        ((List.range (k + 1)).map fun i =>
          AW.mul qs bs j (u.getD i (AW.zero j)) (v.getD (k - i) (AW.zero j))).foldl
          (AW.add j) (AW.zero j)).getD k (AW.zero j)) =
        ∑ i ∈ Finset.range (k + 1), f (u.getD i (AW.zero j)) * f (v.getD (k - i) (AW.zero j)) := by
      intro k
      by_cases hk : k < M
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        simp only [Option.map_some, Option.getD_some]
        rw [show ∀ (l : List AW) z0, f (l.foldl (AW.add j) z0) = f z0 + (l.map f).sum from
          toL_foldl_add ev r j, hz, zero_add, List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
        · rw [List.toFinset_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Function.comp, hmul]
      · rw [List.getD_eq_default _ _ (by simp; omega), hz]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        by_cases hiu : i < u.length
        · rw [List.getD_eq_default v _ (by omega : v.length ≤ k - i), hz, mul_zero]
        · rw [List.getD_eq_default u _ (by omega), hz, zero_mul]
    rw [levFrom_eq_sum f (r j) (AW.zero j) hz _ N (by simp; omega),
      levFrom_eq_sum f (r j) (AW.zero j) hz u u.length le_rfl,
      levFrom_eq_sum f (r j) (AW.zero j) hz v v.length le_rfl,
      cauchy (fun i => f (u.getD i (AW.zero j))) (fun i => f (v.getD i (AW.zero j)))
        u.length v.length (fun i hi => by rw [List.getD_eq_default _ _ hi, hz])
        (fun i hi => by rw [List.getD_eq_default _ _ hi, hz])]
    exact Finset.sum_congr rfl fun k _ => by rw [hent]


/-! ## S1 -/

section S1

-- The signed-off statement was elaborated with `[Differential L]` among its section variables;
-- the same here, so the binders match (`Test/Adr31Statements.lean`).
variable [Differential L]

/-- **S1 (v2, review L-5: the hom lemma).** If the bases read in `L` are the node values' powers
(`toL(baseᵢ) = rᵢ^{qᵢ}` for `i < j`), the evaluation `A → L` at level `j` is a ring hom on
representatives: it respects `add`, `mul`, constants, the generators and `evalPoly`, and sends
every representative that `isZero` accepts to `0`. -/
theorem toL_hom (ev : Lvl 0 →+* L) (r : ℕ → L) (qs : ℕ → ℕ) (bs : List AW) (j : ℕ)
    (hq : ∀ i < j, 1 ≤ qs i)
    (hb : ∀ i < j, AW.toL ev r i (bs.getD i (AW.zero i)) = r i ^ qs i) :
    (∀ a b, AW.toL ev r j (AW.add j a b) = AW.toL ev r j a + AW.toL ev r j b) ∧
    (∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b) ∧
    (∀ c, AW.toL ev r j (AW.const j c) = ev c) ∧
    (∀ i < j, AW.toL ev r j (AW.gen j i) = r i) ∧
    (∀ cs e, AW.toL ev r j (AW.evalPoly qs bs j cs e) =
      (cs.zipIdx.map fun p => ev p.1 * AW.toL ev r j e ^ p.2).sum) ∧
    (∀ a, AW.isZero j a = true → AW.toL ev r j a = 0) := by
  have hmul := toL_mul ev r qs bs j hq hb
  refine ⟨toL_add ev r j, hmul, toL_const ev r j, toL_gen ev r j, ?_, toL_isZero ev r j⟩
  intro cs e
  suffices ∀ n, AW.toL ev r j (AW.evalPoly qs bs j cs e) * AW.toL ev r j e ^ n =
      ((cs.zipIdx n).map fun p => ev p.1 * AW.toL ev r j e ^ p.2).sum by
    simpa using this 0
  induction cs with
  | nil => intro n; simp [AW.evalPoly, toL_zero]
  | cons c cs ih =>
    intro n
    have h1 := ih (n + 1)
    simp only [AW.evalPoly, List.foldr_cons] at h1 ⊢
    rw [toL_add, toL_const, hmul, List.zipIdx_cons, List.map_cons, List.sum_cons, ← h1]
    ring

end S1

end Risch.G0F
