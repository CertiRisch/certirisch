import Risch.GCRoute.Deg

/-!
# ADR 0045 (R1): `ℚ(x)[w]` at a root of `wⁿ − T`

For a ring map `φ : ℚ(x) → A` and `t ∈ A` with `tⁿ = φ(T)`, a `WP` is read as the polynomial
`wP φ a ∈ A[X]` evaluated at `t`. `wAdd`, `wNeg`, `wMul`, `wPow` are `+`, `−`, `·`, powers there;
`wRed` keeps the value (`eval_wP_wRed`), so `wZero a` gives value `0` (`eval_wP_of_wZero`); with the
powers `1, …, tⁿ⁻¹` independent over `φ`, a nonzero reduction has a nonzero value
(`eval_wP_ne_zero`). `fracGC`'s `N/M` is then the source's value, with `M`'s value nonzero
(`fracGC_eval`).
-/

set_option linter.unusedSectionVars false

open Polynomial

namespace Risch.GCRoute

open Risch Risch.G0

section WEval

variable {A : Type*} [CommRing A] (φ : Lvl 0 →+* A)

/-- `a ∈ ℚ(x)[w]` as a polynomial over `A`. -/
noncomputable def wP (a : WP) : A[X] := ∑ i ∈ Finset.range a.length, monomial i (φ (wGet a i))

lemma wGet_of_le {a : WP} {i : ℕ} (h : a.length ≤ i) : wGet a i = 0 := by
  simp [wGet, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma wP_coeff (a : WP) (k : ℕ) : (wP φ a).coeff k = φ (wGet a k) := by
  simp only [wP, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [wGet_of_le (by simpa using h), map_zero]

lemma wP_ext {a b : WP} (h : ∀ k, φ (wGet a k) = φ (wGet b k)) : wP φ a = wP φ b := by
  ext k; rw [wP_coeff, wP_coeff, h]

lemma wGet_wAdd (a b : WP) (k : ℕ) : wGet (wAdd a b) k = wGet a k + wGet b k := by
  by_cases hk : k < max a.length b.length
  · simp [wAdd, wGet, List.getD_eq_getElem?_getD, hk]
  · rw [wGet_of_le (by simpa [wAdd] using hk), wGet_of_le (by omega), wGet_of_le (by omega),
      add_zero]

lemma wP_wAdd (a b : WP) : wP φ (wAdd a b) = wP φ a + wP φ b := by
  ext k; rw [coeff_add, wP_coeff, wP_coeff, wP_coeff, wGet_wAdd, map_add]

lemma wP_wNeg (a : WP) : wP φ (wNeg a) = -wP φ a := by
  ext k
  rw [coeff_neg, wP_coeff, wP_coeff]
  by_cases hk : k < a.length
  · simp [wNeg, wGet, List.getD_eq_getElem?_getD, hk]
  · rw [wGet_of_le (by simpa [wNeg] using hk), wGet_of_le (by omega), map_zero, neg_zero]

lemma list_sum_range_map' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma wGet_wMul (a b : WP) (k : ℕ) :
    wGet (wMul a b) k = ∑ i ∈ Finset.range (k + 1), wGet a i * wGet b (k - i) := by
  by_cases hk : k < a.length + b.length - 1
  · simp only [wMul, wGet, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    exact list_sum_range_map' _ _
  · rw [wGet_of_le (by simpa [wMul] using hk)]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases ha : i < a.length
    · rw [wGet_of_le (a := b) (by omega), mul_zero]
    · rw [wGet_of_le (by omega), zero_mul]

lemma wP_wMul (a b : WP) : wP φ (wMul a b) = wP φ a * wP φ b := by
  ext k
  rw [wP_coeff, wGet_wMul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, wP_coeff, wP_coeff]

lemma wP_one : wP φ [1] = 1 := by
  ext k; rw [wP_coeff, coeff_one]
  cases k with
  | zero => simp [wGet]
  | succ k => simp [wGet]

lemma wP_wPow (a : WP) (k : ℕ) : wP φ (wPow a k) = wP φ a ^ k := by
  induction k with
  | zero => exact wP_one φ
  | succ k ih => rw [wPow, wP_wMul, ih, pow_succ]

lemma wP_single (c : Lvl 0) : wP φ [c] = Polynomial.C (φ c) := by
  ext k; rw [wP_coeff, coeff_C]
  cases k with
  | zero => simp [wGet]
  | succ k => simp [wGet]

/-! ### Reduction modulo `wⁿ − T` -/

lemma wGet_wStep (n : ℕ) (T : Lvl 0) (b : WP) (k i : ℕ) :
    wGet (wStep n T b k) i =
      if i = k then 0 else if i = k - n then wGet b i + wGet b k * T else wGet b i := by
  by_cases hi : i < max b.length (k + 1)
  · simp only [wStep, wGet, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  · rw [wGet_of_le (by simpa [wStep] using hi), ite_eq_right (by omega), ite_eq_right (by omega),
      wGet_of_le (by omega)]

variable {n : ℕ} {T : Lvl 0} {t : A}

lemma wP_wStep (hn : 1 ≤ n) (b : WP) (k : ℕ) (hk : n ≤ k) :
    wP φ (wStep n T b k) =
      wP φ b - Polynomial.C (φ (wGet b k)) * X ^ (k - n) * (X ^ n - Polynomial.C (φ T)) := by
  ext i
  rw [coeff_sub, wP_coeff, wP_coeff, wGet_wStep, mul_assoc, coeff_C_mul, mul_sub, coeff_sub,
    ← pow_add, show k - n + n = k by omega, coeff_X_pow, ← mul_comm (Polynomial.C (φ T)),
    coeff_C_mul, coeff_X_pow]
  by_cases h1 : i = k
  · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega)]; simp
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i = k - n
    · rw [ite_eq_left h2, ite_eq_left h2, map_add, map_mul]; ring
    · rw [ite_eq_right h2, ite_eq_right h2]; ring

lemma eval_wP_foldl_wStep (hn : 1 ≤ n) (ht : t ^ n = φ T) (ks : List ℕ)
    (hks : ∀ k ∈ ks, n ≤ k) (a : WP) :
    (wP φ (ks.foldl (wStep n T) a)).eval t = (wP φ a).eval t := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')),
      wP_wStep φ hn a k (hks k List.mem_cons_self), eval_sub, eval_mul, eval_sub, eval_pow,
      eval_X, eval_C, ht, sub_self, mul_zero, sub_zero]

lemma wGet_foldl_wStep (hn : 1 ≤ n) (m : ℕ) (a : WP) (ha : ∀ i, m ≤ i → wGet a i = 0) (i : ℕ)
    (hi : n ≤ i) :
    wGet (((List.range m).reverse.filter (n ≤ ·)).foldl (wStep n T) a) i = 0 := by
  induction m generalizing a with
  | zero => simpa using ha i (Nat.zero_le _)
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons]
    by_cases hm : n ≤ m
    · rw [ite_eq_left (by simpa using hm), List.foldl_cons]
      refine ih _ (fun j hj => ?_)
      rw [wGet_wStep]
      by_cases hjm : j = m
      · rw [ite_eq_left hjm]
      · rw [ite_eq_right hjm, ite_eq_right (by omega)]; exact ha j (by omega)
    · rw [ite_eq_right (by simpa using hm)]
      have hnil : (List.range m).reverse.filter (n ≤ ·) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        simp only [List.mem_reverse, List.mem_range] at hk
        simp only [decide_eq_true_eq]
        omega
      rw [hnil, List.foldl_nil]
      exact ha i (by omega)

/-- **Reduction keeps the value at a root of `wⁿ − T`.** -/
theorem eval_wP_wRed (hn : 1 ≤ n) (ht : t ^ n = φ T) (a : WP) :
    (wP φ (wRed n T a)).eval t = (wP φ a).eval t := by
  set ks := (List.range a.length).reverse.filter (n ≤ ·) with hks
  have hmem : ∀ k ∈ ks, n ≤ k := fun k hk => by
    rw [hks, List.mem_filter] at hk; simpa using hk.2
  rw [← eval_wP_foldl_wStep φ hn ht ks hmem a]
  have e : wRed n T a = (List.range n).map (wGet (ks.foldl (wStep n T) a)) := by
    unfold wRed; dsimp only; rw [ite_eq_right (by omega)]
  rw [e]
  congr 1
  apply wP_ext
  intro k
  by_cases hk : k < n
  · simp [wGet, List.getD_eq_getElem?_getD, hk]
  · rw [wGet_of_le (by simpa using hk),
      wGet_foldl_wStep hn a.length a (fun i hi => wGet_of_le hi) k (by omega)]

lemma wRed_length (hn : 1 ≤ n) (a : WP) : (wRed n T a).length = n := by
  unfold wRed; dsimp only; rw [ite_eq_right (by omega)]; simp

/-- **`wZero` means value `0`.** -/
theorem eval_wP_of_wZero (hn : 1 ≤ n) (ht : t ^ n = φ T) {a : WP} (h : wZero n T a = true) :
    (wP φ a).eval t = 0 := by
  rw [← eval_wP_wRed φ hn ht a]
  have h0 : ∀ k, wGet (wRed n T a) k = 0 := fun k => by
    unfold wZero at h
    rw [List.all_eq_true] at h
    by_cases hk : k < (wRed n T a).length
    · have := h _ (List.getElem_mem hk)
      simpa [wGet, List.getD_eq_getElem?_getD, hk] using this
    · exact wGet_of_le (by omega)
  have : wP φ (wRed n T a) = 0 := by ext k; rw [wP_coeff, h0, map_zero, coeff_zero]
  rw [this, eval_zero]

/-- **A nonzero reduction has a nonzero value**, when `1, …, tⁿ⁻¹` are independent over `φ`. -/
theorem eval_wP_ne_zero (hn : 1 ≤ n) (ht : t ^ n = φ T)
    (hind : ∀ c : ℕ → Lvl 0, ∑ i ∈ Finset.range n, φ (c i) * t ^ i = 0 → ∀ i < n, c i = 0)
    {a : WP} (h : wZero n T a = false) : (wP φ a).eval t ≠ 0 := by
  intro h0
  rw [← eval_wP_wRed φ hn ht a] at h0
  have hsum : (wP φ (wRed n T a)).eval t =
      ∑ i ∈ Finset.range n, φ (wGet (wRed n T a) i) * t ^ i := by
    rw [wP, eval_finsetSum, wRed_length hn]
    simp only [eval_monomial]
  rw [hsum] at h0
  have hc := hind _ h0
  have : wZero n T a = true := by
    unfold wZero
    rw [List.all_eq_true]
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
    have hi' : i < n := by rwa [wRed_length hn] at hi
    have := hc i hi'
    simp only [wGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at this
    simp [this]
  rw [this] at h; cases h

end WEval

/-! ### The source as a fraction -/

section Frac

variable {L : Type*} [Field L] (φ : Lvl 0 →+* L) {n : ℕ} {T Q : Lvl 0} {t : L}

lemma eval_wP_single (c : Lvl 0) : (wP φ [c]).eval t = φ c := by
  rw [wP_single, eval_C]

lemma eval_wP_w : (wP φ [0, 1]).eval t = t := by
  simp [wP, wGet, Finset.sum_range_succ, eval_monomial]

/-- **`fracGC`'s fraction is the source's value** (`y` read as `t/Q`), with a nonzero
denominator. -/
theorem fracGC_eval (hn : 1 ≤ n) (ht : t ^ n = φ T)
    (hind : ∀ c : ℕ → Lvl 0, ∑ i ∈ Finset.range n, φ (c i) * t ^ i = 0 → ∀ i < n, c i = 0)
    (hQ : φ Q ≠ 0) (x : L) (hx : φ (Lvl.x 0) = x) (θ : ℕ → L) :
    ∀ (f : XYExpr) (N M : WP), fracGC n T Q f = some (N, M) →
      (wP φ M).eval t ≠ 0 ∧ f.eval x (t / φ Q) θ = (wP φ N).eval t / (wP φ M).eval t := by
  intro f
  induction f with
  | x =>
    intro N M h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eval_wP_single, eval_wP_single, map_one, div_one, hx]
    exact ⟨one_ne_zero, rfl⟩
  | y =>
    intro N M h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eval_wP_w, eval_wP_single]
    exact ⟨hQ, rfl⟩
  | gen i => intro N M h; simp [fracGC] at h
  | rat q =>
    intro N M h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eval_wP_single, eval_wP_single, map_one, div_one, map_ratCast]
    exact ⟨one_ne_zero, rfl⟩
  | add a b iha ihb =>
    intro N M h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;>
      rcases hb : fracGC n T Q b with _ | ⟨nb, mb⟩ <;> simp [fracGC, ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma ha
    obtain ⟨hmb, eb⟩ := ihb nb mb hb
    rw [wP_wMul, eval_mul]
    refine ⟨mul_ne_zero hma hmb, ?_⟩
    rw [XYExpr.eval, ea, eb, wP_wAdd, wP_wMul, wP_wMul, eval_add, eval_mul, eval_mul]
    field_simp
  | neg a iha =>
    intro N M h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;> simp [fracGC, ha] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma ha
    refine ⟨hma, ?_⟩
    rw [XYExpr.eval, ea, wP_wNeg, eval_neg, neg_div]
  | mul a b iha ihb =>
    intro N M h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;>
      rcases hb : fracGC n T Q b with _ | ⟨nb, mb⟩ <;> simp [fracGC, ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma ha
    obtain ⟨hmb, eb⟩ := ihb nb mb hb
    rw [wP_wMul, eval_mul]
    refine ⟨mul_ne_zero hma hmb, ?_⟩
    rw [XYExpr.eval, ea, eb, wP_wMul, eval_mul]
    field_simp
  | inv a iha =>
    intro N M h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩
    · simp [fracGC, ha] at h
    cases hz : wZero n T na
    · simp [fracGC, ha, hz] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hma, ea⟩ := iha na ma ha
      have hna := eval_wP_ne_zero φ hn ht hind hz
      refine ⟨hna, ?_⟩
      rw [XYExpr.eval, ea, inv_div]
    · simp [fracGC, ha, hz] at h
  | pow a k iha =>
    intro N M h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;> simp [fracGC, ha] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma ha
    rw [wP_wPow, wP_wPow, eval_pow, eval_pow]
    exact ⟨pow_ne_zero _ hma, by rw [XYExpr.eval, ea, div_pow]⟩

end Frac

end Risch.GCRoute
