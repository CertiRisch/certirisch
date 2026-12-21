import Risch.Display.Core

/-!
# ADR 0074 part 2: the radical encoding `ℚ(x)[y]/(yⁿ − p)` (frozen v1, signed off 2026-12-20; proved)

`y` is the display's radical `p^(1/n)`, read as `rpow` (defined for `p > 0`, ADR 0072's F1-E2: the status says
"where p(x) > 0"). An element is its coefficients `c₀, …, c_{n−1} ∈ ℚ(x)`; products reduce by `yⁿ = p`. Inverses of
elements involving `y` are **witnesses** (`wit`), checked by multiplying (rule 9c: any witness that passes is
correct; no gcd in the check). The witnesses' denominators are denominators the encoding introduces (decision 2): the
reading theorem asks them to be nonzero (`witConds`), and the status line names them.

Definitions for sign-off: D-4 `RElt` and its operations, `encQ`, `radOf`, `encR`, `witConds`, D-5R `checkR`, and the
evaluations `evalQ`, `evalR`. Statements: D-S2R `encR_sound`, D-S3R `checkR_antiderivOn`.
-/

namespace Risch.Display

open Risch Risch.Printed

/-- **D-4.** An element of `ℚ(x)[y]/(yⁿ − p)`: coefficients of `1, y, …` (missing ones are `0`). -/
abbrev RElt := List (Lvl 0)

namespace RElt

def coef (v : RElt) (i : ℕ) : Lvl 0 := v.getD i 0

def add (v w : RElt) : RElt := (List.range (max v.length w.length)).map fun i => v.coef i + w.coef i

def neg (v : RElt) : RElt := v.map (- ·)

/-- The product, reduced by `yⁿ = p`: `yⁱ·yʲ = p·y^{i+j−n}` when `i + j ≥ n` (`i, j < n`). -/
def mul (n : ℕ) (p : Lvl 0) (v w : RElt) : RElt :=
  (List.range n).map fun k =>
    ((List.range n).map fun i => ((List.range n).map fun j =>
      if (i + j) % n = k then v.coef i * w.coef j * (if n ≤ i + j then p else 1) else 0).sum).sum

def pow (n : ℕ) (p : Lvl 0) (v : RElt) : ℕ → RElt
  | 0 => [1]
  | m + 1 => mul n p (pow n p v m) v

/-- Equality in the quotient: the first `n` coefficients agree (`n ≥ 1`). -/
def eqR (n : ℕ) (v w : RElt) : Bool := (List.range n).all fun i => v.coef i == w.coef i

/-- `y`-free: only `c₀` may be nonzero. -/
def yFree (n : ℕ) (v : RElt) : Bool := (List.range n).all fun i => i == 0 || v.coef i == 0

end RElt

/-- **D-4.** A rational function of `x` (no radical): `x`, constants, `+ · − ⁻¹`, integer powers. -/
def encQ : DExpr → Option (Lvl 0)
  | .x => some (Lvl.x 0)
  | .rat c => some (c : Lvl 0)
  | .add a b => do pure ((← encQ a) + (← encQ b))
  | .mul a b => do pure ((← encQ a) * (← encQ b))
  | .neg a => (- ·) <$> encQ a
  | .inv a => (·⁻¹) <$> encQ a
  | .zpow a k => (· ^ k) <$> encQ a
  | _ => none

/-- **D-4.** The radical of a formula: the first `rpow a q` with `a` rational in `x` and `q ∉ ℤ`, as `(p, n)` with
`n = q`'s denominator. -/
def radOf : DExpr → Option (Lvl 0 × ℕ)
  | .rpow a q => if q.den ≠ 1 then (encQ a).map (·, q.den) else radOf a
  | .add a b | .mul a b => (radOf a).orElse fun _ => radOf b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .abs a | .arctan a | .arcsin a => radOf a
  | _ => none

/-- **D-4.** The encoding into `ℚ(x)[y]/(yⁿ − p)`: rational functions of `x`, `+ · −`, integer powers, `p^(m/n)` as
`p^⌊m/n⌋·y^(m mod n)`, and inverses (of a `y`-free element in `ℚ(x)`; of any other through a witness in `wit` whose
product with it is `1`); `none` otherwise. -/
def encR (n : ℕ) (p : Lvl 0) (wit : List RElt) : DExpr → Option RElt
  | .x => some [Lvl.x 0]
  | .rat c => some [(c : Lvl 0)]
  | .add a b => do pure (RElt.add (← encR n p wit a) (← encR n p wit b))
  | .mul a b => do pure (RElt.mul n p (← encR n p wit a) (← encR n p wit b))
  | .neg a => RElt.neg <$> encR n p wit a
  | .inv a => do
      let u ← encR n p wit a
      if RElt.yFree n u then pure [(u.coef 0)⁻¹]
      else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]
  | .zpow a k => do
      let u ← encR n p wit a
      if 0 ≤ k then pure (RElt.pow n p u k.toNat)
      else
        let v ← if RElt.yFree n u then some [(u.coef 0)⁻¹] else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]
        pure (RElt.pow n p v (-k).toNat)
  | .rpow a q => do
      let c ← encQ a
      if c = p ∧ (q * n).den = 1 then
        let m := (q * n).num
        pure ((List.range (m % n).toNat).map (fun _ => (0 : Lvl 0)) ++ [p ^ (m / n)])
      else if q.den = 1 then pure [c ^ q.num] else none
  | _ => none

/-- **D-4.** The denominators the witnesses introduce: each coefficient's reduced denominator must not vanish
(decision 2; for Chebyshev's answer the witness is the conjugate unit, whose coefficients are polynomials). -/
def witConds (wit : List RElt) : List Cond := wit.flatMap fun v => v.map Cond.denNe0

/-- **D-5R.** The radical check: no root sums, a radical `p^(1/n)` (`n ≥ 2`, `p ≠ 0`) from the display or the
integrand, and the display's derivative and the integrand with the same encoding. -/
def checkR (d : DForm) (fD : DExpr) (wit : List RElt) : Bool :=
  d.sums.isEmpty &&
    match (radOf (derivD d.main)).orElse fun _ => radOf fD with
    | none => false
    | some (p, n) =>
      decide (2 ≤ n) && decide (p ≠ 0) &&
      match encR n p wit (derivD d.main), encR n p wit fD with
      | some u, some v => RElt.eqR n u v
      | _, _ => false

/-- The value of `c ∈ ℚ(x)` at `t`: reduced numerator over reduced denominator. -/
noncomputable def evalQ (c : Lvl 0) (t : ℝ) : ℝ :=
  ((show Frac ℚ from c).1.num : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t /
    ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t

/-- The value of `v` at `t`, with `y = p(t)^(1/n)`. -/
noncomputable def evalR (n : ℕ) (p : Lvl 0) (t : ℝ) (v : RElt) : ℝ :=
  ((List.range n).map fun i => evalQ (v.coef i) t * Real.rpow (evalQ p t) ((1 : ℝ) / n) ^ i).sum

/-! ## Evaluation of a rational function at a point, generic -/

section GenEv
open Polynomial
variable {K L : Type} [Field K] [Field L] (f : K →+* L) (z : L)

def GoodG (x : RatFunc K) : Prop := x.denom.eval₂ f z ≠ 0

theorem goodG_of_dvd {x : RatFunc K} {p : K[X]} (hd : x.denom ∣ p) (hp : p.eval₂ f z ≠ 0) : GoodG f z x := by
  obtain ⟨c, rfl⟩ := hd; intro h; apply hp; rw [eval₂_mul, h, zero_mul]

theorem goodG_add {x y : RatFunc K} (hx : GoodG f z x) (hy : GoodG f z y) :
    GoodG f z (x + y) ∧ RatFunc.eval f z (x + y) = RatFunc.eval f z x + RatFunc.eval f z y :=
  ⟨goodG_of_dvd f z (RatFunc.denom_add_dvd x y) (by rw [eval₂_mul]; exact mul_ne_zero hx hy), RatFunc.eval_add f z hx hy⟩

theorem goodG_mul {x y : RatFunc K} (hx : GoodG f z x) (hy : GoodG f z y) :
    GoodG f z (x * y) ∧ RatFunc.eval f z (x * y) = RatFunc.eval f z x * RatFunc.eval f z y :=
  ⟨goodG_of_dvd f z (RatFunc.denom_mul_dvd x y) (by rw [eval₂_mul]; exact mul_ne_zero hx hy), RatFunc.eval_mul f z hx hy⟩

theorem goodG_C (c : K) : GoodG f z (RatFunc.C c) ∧ RatFunc.eval f z (RatFunc.C c) = f c := by
  simp [GoodG, RatFunc.denom_C, RatFunc.eval_C]

theorem goodG_neg {x : RatFunc K} (hx : GoodG f z x) : GoodG f z (-x) ∧ RatFunc.eval f z (-x) = -RatFunc.eval f z x := by
  obtain ⟨g, e⟩ := goodG_mul f z (goodG_C f z (-1)).1 hx
  rw [show RatFunc.C (-1 : K) * x = -x by rw [map_neg, map_one]; ring] at g e
  exact ⟨g, by rw [e, (goodG_C f z _).2]; simp⟩

theorem goodG_inv {x : RatFunc K} (hx : GoodG f z x) (h0 : RatFunc.eval f z x ≠ 0) :
    GoodG f z x⁻¹ ∧ RatFunc.eval f z x⁻¹ = (RatFunc.eval f z x)⁻¹ := by
  have hn : x.num.eval₂ f z ≠ 0 := by
    intro h; apply h0; change x.num.eval₂ f z / x.denom.eval₂ f z = 0; rw [h, zero_div]
  have hxi : x⁻¹ = algebraMap K[X] (RatFunc K) x.denom / algebraMap K[X] (RatFunc K) x.num := by
    conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [inv_div]
  have hg : GoodG f z x⁻¹ := goodG_of_dvd f z (by rw [hxi]; exact RatFunc.denom_div_dvd _ _) hn
  refine ⟨hg, ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact h0 (RatFunc.eval_zero f z)
  have := (goodG_mul f z hx hg).2
  rw [mul_inv_cancel₀ hx0, RatFunc.eval_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem goodG_pow {x : RatFunc K} (hx : GoodG f z x) : ∀ n : ℕ,
    GoodG f z (x ^ n) ∧ RatFunc.eval f z (x ^ n) = RatFunc.eval f z x ^ n := by
  intro n
  induction n with
  | zero => simpa using (goodG_C f z 1)
  | succ n ih =>
    obtain ⟨g, e⟩ := goodG_mul f z ih.1 hx
    rw [← pow_succ] at g e
    exact ⟨g, by rw [e, ih.2, pow_succ]⟩

theorem goodG_zpow {x : RatFunc K} (hx : GoodG f z x) (k : ℤ) (hk : k < 0 → RatFunc.eval f z x ≠ 0) :
    GoodG f z (x ^ k) ∧ RatFunc.eval f z (x ^ k) = RatFunc.eval f z x ^ k := by
  rcases le_or_gt 0 k with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using goodG_pow f z hx n
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h.le
    subst hn
    have hp := goodG_pow f z hx n
    have h0 : RatFunc.eval f z (x ^ n) ≠ 0 := by rw [hp.2]; exact pow_ne_zero _ (hk h)
    obtain ⟨g, e⟩ := goodG_inv f z hp.1 h0
    refine ⟨by simpa [zpow_neg] using g, ?_⟩
    simp only [zpow_neg, zpow_natCast]; rw [e, hp.2]

theorem goodG_X : GoodG f z RatFunc.X ∧ RatFunc.eval f z RatFunc.X = z := by
  simp [GoodG, RatFunc.denom_X, RatFunc.eval_X]

end GenEv


/-! ## Part 2's proofs -/

section P2
open Polynomial Risch.G0K

/-- A coefficient is good at `t`: its reduced denominator does not vanish there. -/
def GoodQ (t : ℝ) (c : Lvl 0) : Prop := GoodG (algebraMap ℚ ℝ) t (toRK c)

theorem evalQ_eq (c : Lvl 0) (t : ℝ) : evalQ c t = RatFunc.eval (algebraMap ℚ ℝ) t (toRK c) := by
  obtain ⟨hn, hd⟩ := toRK_num_denom c
  simp only [evalQ, RatFunc.eval, hn, hd]

theorem goodQ_iff_denNe0 (env : ℕ → ℝ) (c : Lvl 0) (t : ℝ) : GoodQ t c ↔ Cond.Holds env t (.denNe0 c) := by
  obtain ⟨hn, hd⟩ := toRK_num_denom c
  simp only [GoodQ, GoodG, hd, Cond.Holds]

theorem lsum (n : ℕ) {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### `encQ` -/

theorem encQ_sound (env : ℕ → ℝ) (t : ℝ) : ∀ (a : DExpr) (c : Lvl 0), encQ a = some c → CondsAt env t (defCond a) →
    GoodQ t c ∧ evalQ c t = a.val env t := by
  intro a
  induction a with
  | x =>
    intro c h _; simp only [encQ, Option.some.injEq] at h; subst h
    rw [evalQ_eq, GoodQ, toRK_x]; exact ⟨(goodG_X _ t).1, by rw [(goodG_X _ t).2]; rfl⟩
  | rat q =>
    intro c h _; simp only [encQ, Option.some.injEq] at h; subst h
    have e : toRK ((q : Lvl 0)) = RatFunc.C q := by
      rw [map_ratCast]; exact (map_ratCast (RatFunc.C (K := ℚ)) q).symm
    rw [evalQ_eq, GoodQ, e]; exact ⟨(goodG_C _ t q).1, by rw [(goodG_C _ t q).2]; simp [DExpr.val]⟩
  | add a b iha ihb =>
    intro c h hd; rw [defCond, condsAt_append] at hd; simp only [encQ] at h
    rcases ha : encQ a with _ | u <;> rcases hb : encQ b with _ | w <;> simp [ha, hb] at h
    subst h
    obtain ⟨g1, e1⟩ := iha u ha hd.1; obtain ⟨g2, e2⟩ := ihb w hb hd.2
    rw [GoodQ, map_add]; obtain ⟨g, e⟩ := goodG_add _ t g1 g2
    exact ⟨g, by rw [evalQ_eq, map_add, e, ← evalQ_eq, ← evalQ_eq, e1, e2]; rfl⟩
  | mul a b iha ihb =>
    intro c h hd; rw [defCond, condsAt_append] at hd; simp only [encQ] at h
    rcases ha : encQ a with _ | u <;> rcases hb : encQ b with _ | w <;> simp [ha, hb] at h
    subst h
    obtain ⟨g1, e1⟩ := iha u ha hd.1; obtain ⟨g2, e2⟩ := ihb w hb hd.2
    rw [GoodQ, map_mul]; obtain ⟨g, e⟩ := goodG_mul _ t g1 g2
    exact ⟨g, by rw [evalQ_eq, map_mul, e, ← evalQ_eq, ← evalQ_eq, e1, e2]; rfl⟩
  | neg a ih =>
    intro c h hd; simp only [encQ] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, e1⟩ := ih u hu hd
    rw [GoodQ, map_neg]; obtain ⟨g, e⟩ := goodG_neg _ t g1
    exact ⟨g, by rw [evalQ_eq, map_neg, e, ← evalQ_eq, e1]; rfl⟩
  | inv a ih =>
    intro c h hd; rw [defCond, condsAt_cons] at hd; simp only [encQ] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, e1⟩ := ih u hu hd.2
    have h0 : RatFunc.eval (algebraMap ℚ ℝ) t (toRK u) ≠ 0 := by rw [← evalQ_eq, e1]; exact hd.1
    rw [GoodQ, map_inv₀]; obtain ⟨g, e⟩ := goodG_inv _ t g1 h0
    exact ⟨g, by rw [evalQ_eq, map_inv₀, e, ← evalQ_eq, e1]; rfl⟩
  | zpow a k ih =>
    intro c h hd; rw [defCond, condsAt_append] at hd; simp only [encQ] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, e1⟩ := ih u hu hd.2
    have hk : k < 0 → RatFunc.eval (algebraMap ℚ ℝ) t (toRK u) ≠ 0 := fun hk => by
      rw [← evalQ_eq, e1]; exact hd.1 (.ne0 a) (by simp [hk])
    rw [GoodQ, map_zpow₀]; obtain ⟨g, e⟩ := goodG_zpow _ t g1 k hk
    exact ⟨g, by rw [evalQ_eq, map_zpow₀, e, ← evalQ_eq, e1]; rfl⟩
  | _ => intro c h; simp [encQ] at h


/-! ### `ℚ(x)[y]/(yⁿ − p)` at a point -/

section RE
open Polynomial Risch.G0K
variable (t : ℝ)

theorem goodQ_zero : GoodQ t 0 := by simp [GoodQ, GoodG, map_zero, RatFunc.denom_zero]

theorem evalQ_zero : evalQ 0 t = 0 := by rw [evalQ_eq, map_zero, RatFunc.eval_zero]

theorem goodQ_add {a b : Lvl 0} (ha : GoodQ t a) (hb : GoodQ t b) : GoodQ t (a + b) ∧ evalQ (a + b) t = evalQ a t + evalQ b t := by
  obtain ⟨g, e⟩ := goodG_add (algebraMap ℚ ℝ) t ha hb
  exact ⟨by rw [GoodQ, map_add]; exact g, by rw [evalQ_eq, evalQ_eq, evalQ_eq, map_add, e]⟩

theorem goodQ_mul {a b : Lvl 0} (ha : GoodQ t a) (hb : GoodQ t b) : GoodQ t (a * b) ∧ evalQ (a * b) t = evalQ a t * evalQ b t := by
  obtain ⟨g, e⟩ := goodG_mul (algebraMap ℚ ℝ) t ha hb
  exact ⟨by rw [GoodQ, map_mul]; exact g, by rw [evalQ_eq, evalQ_eq, evalQ_eq, map_mul, e]⟩

theorem goodQ_neg {a : Lvl 0} (ha : GoodQ t a) : GoodQ t (-a) ∧ evalQ (-a) t = -evalQ a t := by
  obtain ⟨g, e⟩ := goodG_neg (algebraMap ℚ ℝ) t ha
  exact ⟨by rw [GoodQ, map_neg]; exact g, by rw [evalQ_eq, evalQ_eq, map_neg, e]⟩

theorem goodQ_one : GoodQ t 1 ∧ evalQ 1 t = 1 := by
  have := goodG_C (algebraMap ℚ ℝ) t 1
  simp only [map_one] at this
  exact ⟨by rw [GoodQ, map_one]; exact this.1, by rw [evalQ_eq, map_one]; exact this.2⟩

theorem goodQ_sum (l : List (Lvl 0)) (h : ∀ a ∈ l, GoodQ t a) : GoodQ t l.sum ∧ evalQ l.sum t = (l.map (evalQ · t)).sum := by
  induction l with
  | nil => simp [goodQ_zero, evalQ_zero]
  | cons a l ih =>
    obtain ⟨g, e⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨g', e'⟩ := goodQ_add t (h a (List.mem_cons_self ..)) g
    exact ⟨by simpa using g', by simp [e', e]⟩

/-- Good: the first `n` coefficients are good at `t`. -/
def GoodR (n : ℕ) (v : RElt) : Prop := ∀ i < n, GoodQ t (v.coef i)

theorem coef_getD (l : RElt) (i : ℕ) : RElt.coef l i = l.getD i 0 := rfl

theorem coef_map_range (m : ℕ) (f : ℕ → Lvl 0) (i : ℕ) :
    RElt.coef ((List.range m).map f) i = if i < m then f i else 0 := by
  rw [coef_getD]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default]; simp; omega

theorem coef_beyond (l : RElt) {i : ℕ} (h : l.length ≤ i) : RElt.coef l i = 0 := by
  simp [RElt.coef, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem coef_add (v w : RElt) (i : ℕ) : (RElt.add v w).coef i = v.coef i + w.coef i := by
  rw [RElt.add, coef_map_range]
  split_ifs with h
  · rfl
  · rw [coef_beyond v (by omega), coef_beyond w (by omega), add_zero]

theorem coef_neg (v : RElt) (i : ℕ) : (RElt.neg v).coef i = -v.coef i := by
  simp only [RElt.neg, RElt.coef, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[i]? <;> simp

/-- The value of `y`: `p(t)^(1/n)`. -/
noncomputable def yAt (n : ℕ) (p : Lvl 0) : ℝ := Real.rpow (evalQ p t) ((1 : ℝ) / n)

theorem evalR_eq (n : ℕ) (p : Lvl 0) (v : RElt) :
    evalR n p t v = ∑ i ∈ Finset.range n, evalQ (v.coef i) t * yAt t n p ^ i := by
  rw [evalR, lsum]; rfl

theorem evalR_congr {n : ℕ} {p : Lvl 0} {v w : RElt} (h : ∀ i < n, v.coef i = w.coef i) :
    evalR n p t v = evalR n p t w := by
  rw [evalR_eq, evalR_eq]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem eqR_spec {n : ℕ} {v w : RElt} (h : RElt.eqR n v w = true) : ∀ i < n, v.coef i = w.coef i := by
  intro i hi
  simp only [RElt.eqR, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

theorem goodR_add {n : ℕ} {p : Lvl 0} {v w : RElt} (hv : GoodR t n v) (hw : GoodR t n w) :
    GoodR t n (RElt.add v w) ∧ evalR n p t (RElt.add v w) = evalR n p t v + evalR n p t w := by
  refine ⟨fun i hi => by rw [coef_add]; exact (goodQ_add t (hv i hi) (hw i hi)).1, ?_⟩
  rw [evalR_eq, evalR_eq, evalR_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by
    rw [coef_add, (goodQ_add t (hv i (Finset.mem_range.mp hi)) (hw i (Finset.mem_range.mp hi))).2]; ring

theorem goodR_neg {n : ℕ} {p : Lvl 0} {v : RElt} (hv : GoodR t n v) :
    GoodR t n (RElt.neg v) ∧ evalR n p t (RElt.neg v) = -evalR n p t v := by
  refine ⟨fun i hi => by rw [coef_neg]; exact (goodQ_neg t (hv i hi)).1, ?_⟩
  rw [evalR_eq, evalR_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [coef_neg, (goodQ_neg t (hv i (Finset.mem_range.mp hi))).2]; ring

theorem goodR_single {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} {c : Lvl 0} (hc : GoodQ t c) :
    GoodR t n [c] ∧ evalR n p t [c] = evalQ c t := by
  refine ⟨fun i _ => ?_, ?_⟩
  · rcases i with _ | i
    · exact hc
    · rw [coef_beyond _ (by simp)]; exact goodQ_zero t
  · rw [evalR_eq, Finset.sum_eq_single 0]
    · simp [RElt.coef]
    · intro i _ hi
      rw [coef_beyond _ (by simp; omega), evalQ_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem yAt_pow {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} (hpos : 0 < evalQ p t) : yAt t n p ^ n = evalQ p t := by
  rw [yAt, one_div]; exact Real.rpow_inv_natCast_pow hpos.le (by omega)

theorem goodQ_fsum (m : ℕ) (f : ℕ → Lvl 0) (h : ∀ i < m, GoodQ t (f i)) :
    GoodQ t ((List.range m).map f).sum ∧ evalQ ((List.range m).map f).sum t = ∑ i ∈ Finset.range m, evalQ (f i) t := by
  obtain ⟨g, e⟩ := goodQ_sum t _ (by
    intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact h i (List.mem_range.mp hi))
  refine ⟨g, ?_⟩; rw [e, List.map_map, lsum]; rfl

/-- The `(i, j)` term of the product's `k`-th coefficient. -/
theorem goodQ_term {n : ℕ} {p : Lvl 0} {v w : RElt} (hp : GoodQ t p) {i j : ℕ} (hi : GoodQ t (v.coef i))
    (hj : GoodQ t (w.coef j)) (k : ℕ) :
    GoodQ t (if (i + j) % n = k then v.coef i * w.coef j * (if n ≤ i + j then p else 1) else 0) ∧
    evalQ (if (i + j) % n = k then v.coef i * w.coef j * (if n ≤ i + j then p else 1) else 0) t =
      if (i + j) % n = k then evalQ (v.coef i) t * evalQ (w.coef j) t * (if n ≤ i + j then evalQ p t else 1) else 0 := by
  have hij := goodQ_mul t hi hj
  split_ifs
  · obtain ⟨g, e⟩ := goodQ_mul t hij.1 hp; exact ⟨g, by rw [e, hij.2]⟩
  · obtain ⟨g, e⟩ := goodQ_mul t hij.1 (goodQ_one t).1; exact ⟨g, by rw [e, hij.2, (goodQ_one t).2]⟩
  · exact ⟨goodQ_zero t, evalQ_zero t⟩

theorem goodR_mul {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} (hp : GoodQ t p) (hpos : 0 < evalQ p t) {v w : RElt}
    (hv : GoodR t n v) (hw : GoodR t n w) :
    GoodR t n (RElt.mul n p v w) ∧ evalR n p t (RElt.mul n p v w) = evalR n p t v * evalR n p t w := by
  -- the k-th coefficient, k < n
  have hc : ∀ k < n, GoodQ t ((RElt.mul n p v w).coef k) ∧ evalQ ((RElt.mul n p v w).coef k) t =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if (i + j) % n = k then evalQ (v.coef i) t * evalQ (w.coef j) t * (if n ≤ i + j then evalQ p t else 1)
        else 0 := by
    intro k hk
    rw [RElt.mul, coef_map_range, ite_eq_left hk]
    have hin : ∀ i < n, GoodQ t ((List.range n).map fun j =>
        if (i + j) % n = k then v.coef i * w.coef j * (if n ≤ i + j then p else 1) else 0).sum ∧
        evalQ ((List.range n).map fun j =>
          if (i + j) % n = k then v.coef i * w.coef j * (if n ≤ i + j then p else 1) else 0).sum t =
        ∑ j ∈ Finset.range n, if (i + j) % n = k then
          evalQ (v.coef i) t * evalQ (w.coef j) t * (if n ≤ i + j then evalQ p t else 1) else 0 := by
      intro i hi
      obtain ⟨g, e⟩ := goodQ_fsum t n _ fun j hj => (goodQ_term t hp (hv i hi) (hw j hj) k).1
      exact ⟨g, by rw [e]; exact Finset.sum_congr rfl fun j hj =>
        (goodQ_term t hp (hv i hi) (hw j (Finset.mem_range.mp hj)) k).2⟩
    obtain ⟨g, e⟩ := goodQ_fsum t n _ fun i hi => (hin i hi).1
    exact ⟨g, by rw [e]; exact Finset.sum_congr rfl fun i hi => (hin i (Finset.mem_range.mp hi)).2⟩
  refine ⟨fun k hk => (hc k hk).1, ?_⟩
  rw [evalR_eq, evalR_eq, evalR_eq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun k hk => by rw [(hc k (Finset.mem_range.mp hk)).2, Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range n) ((i + j) % n), ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))]
  split_ifs with hle
  · have hm : (i + j) % n = i + j - n := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    rw [hm, ← yAt_pow t hn hpos, mul_assoc, mul_assoc, ← pow_add, show n + (i + j - n) = i + j by omega, pow_add]
    ring
  · rw [Nat.mod_eq_of_lt (by omega), pow_add]; ring

theorem goodQ_inv {a : Lvl 0} (ha : GoodQ t a) (h0 : evalQ a t ≠ 0) : GoodQ t a⁻¹ ∧ evalQ a⁻¹ t = (evalQ a t)⁻¹ := by
  obtain ⟨g, e⟩ := goodG_inv (algebraMap ℚ ℝ) t ha (by rwa [← evalQ_eq])
  exact ⟨by rw [GoodQ, map_inv₀]; exact g, by rw [evalQ_eq, map_inv₀, e, ← evalQ_eq]⟩

theorem goodQ_zpow {a : Lvl 0} (ha : GoodQ t a) (k : ℤ) (hk : k < 0 → evalQ a t ≠ 0) :
    GoodQ t (a ^ k) ∧ evalQ (a ^ k) t = evalQ a t ^ k := by
  obtain ⟨g, e⟩ := goodG_zpow (algebraMap ℚ ℝ) t ha k (fun h => by rw [← evalQ_eq]; exact hk h)
  exact ⟨by rw [GoodQ, map_zpow₀]; exact g, by rw [evalQ_eq, map_zpow₀, e, ← evalQ_eq]⟩

theorem goodR_pow {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} (hp : GoodQ t p) (hpos : 0 < evalQ p t) {v : RElt}
    (hv : GoodR t n v) : ∀ m : ℕ, GoodR t n (RElt.pow n p v m) ∧ evalR n p t (RElt.pow n p v m) = evalR n p t v ^ m := by
  intro m
  induction m with
  | zero =>
    obtain ⟨g, e⟩ := goodR_single t hn (p := p) (goodQ_one t).1
    exact ⟨g, by rw [RElt.pow, e, (goodQ_one t).2, pow_zero]⟩
  | succ m ih =>
    obtain ⟨g, e⟩ := goodR_mul t hn hp hpos ih.1 hv
    exact ⟨g, by rw [RElt.pow, e, ih.2, pow_succ]⟩

theorem goodR_of_all {n : ℕ} {v : RElt} (h : ∀ c ∈ v, GoodQ t c) : GoodR t n v := by
  intro i _
  rw [coef_getD]
  rcases lt_or_ge i v.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact goodQ_zero t

theorem yFree_eval {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} {u : RElt} (hu : GoodR t n u) (hy : RElt.yFree n u = true) :
    evalR n p t u = evalQ (u.coef 0) t := by
  have hc : ∀ i < n, u.coef i = RElt.coef [u.coef 0] i := by
    intro i hi
    simp only [RElt.yFree, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hy
    rcases i with _ | i
    · rfl
    · rw [coef_beyond [u.coef 0] (by simp)]; exact (hy _ hi).resolve_left (by omega)
  rw [evalR_congr t hc]; exact (goodR_single t hn (hu 0 (by omega))).2

/-- An inverse step (of `inv`, or of a negative power): a `y`-free element's inverse in `ℚ(x)`, or a witness. -/
theorem invStep {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} (hp : GoodQ t p) (hpos : 0 < evalQ p t) {wit : List RElt}
    (hw : ∀ v ∈ wit, GoodR t n v) {u v : RElt} (hu : GoodR t n u) (hx : evalR n p t u ≠ 0)
    (h : (if RElt.yFree n u = true then some [(u.coef 0)⁻¹]
      else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]) = some v) :
    GoodR t n v ∧ evalR n p t v = (evalR n p t u)⁻¹ := by
  split at h
  · rename_i hy
    cases h
    rw [yFree_eval t hn hu hy] at hx ⊢
    obtain ⟨g, e⟩ := goodQ_inv t (hu 0 (by omega)) hx
    obtain ⟨g', e'⟩ := goodR_single t hn (p := p) g
    exact ⟨g', by rw [e', e]⟩
  · have hm := List.find?_some h
    have hv := hw v (List.mem_of_find?_eq_some h)
    obtain ⟨_, e⟩ := goodR_mul t hn hp hpos hu hv
    have e1 : evalR n p t (RElt.mul n p u v) = 1 := by
      rw [evalR_congr t (eqR_spec hm)]; rw [(goodR_single t hn (goodQ_one t).1).2, (goodQ_one t).2]
    exact ⟨hv, eq_inv_of_mul_eq_one_right (e ▸ e1)⟩

theorem coef_shift (r : ℕ) (c : Lvl 0) (i : ℕ) :
    RElt.coef ((List.range r).map (fun _ => (0 : Lvl 0)) ++ [c]) i = if i = r then c else 0 := by
  rw [coef_getD, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i r with h | rfl | h
  · rw [List.getElem?_append_left (by simpa using h)]; simp [h, h.ne]
  · rw [List.getElem?_append_right (by simp)]; simp
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [h.ne']
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- `p^(m/n)` (`m = q·n`) as `p^⌊m/n⌋ · y^(m mod n)`. -/
theorem rpow_step {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} (hp : GoodQ t p) (hpos : 0 < evalQ p t) {q : ℚ}
    (hq : (q * n).den = 1) :
    GoodR t n ((List.range ((q * n).num % n).toNat).map (fun _ => (0 : Lvl 0)) ++ [p ^ ((q * n).num / n)]) ∧
    evalR n p t ((List.range ((q * n).num % n).toNat).map (fun _ => (0 : Lvl 0)) ++ [p ^ ((q * n).num / n)]) =
      Real.rpow (evalQ p t) q := by
  set m := (q * n).num with hm
  set r := (m % n).toNat with hr
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr' : (r : ℤ) = m % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn0)
  have hrn : r < n := by
    have := Int.emod_lt_of_pos m (show (0 : ℤ) < n by exact_mod_cast (show 0 < n by omega)); omega
  have gz := goodQ_zpow t hp (m / n) (fun _ => hpos.ne')
  refine ⟨fun i _ => by rw [coef_shift]; split_ifs; exacts [gz.1, goodQ_zero t], ?_⟩
  rw [evalR_eq, Finset.sum_eq_single r]
  · rw [coef_shift, ite_eq_left rfl, gz.2, yAt, Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_intCast,
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    congr 1
    have hqn : (q : ℝ) * n = m := by
      have := Rat.coe_int_num_of_den_eq_one hq; rw [← hm] at this; exact_mod_cast this.symm
    have hdm : (m : ℝ) = n * ((m / n : ℤ) : ℝ) + r := by
      have := Int.mul_ediv_add_emod m n; rw [← hr'] at this; exact_mod_cast this.symm
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    linarith
  · intro i _ hi; rw [coef_shift, ite_eq_right hi, evalQ_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hrn) h

theorem encR_aux (env : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {p : Lvl 0} {wit : List RElt} (hw : ∀ v ∈ wit, GoodR t n v)
    (hp : GoodQ t p) (hpos : 0 < evalQ p t) :
    ∀ (a : DExpr) (v : RElt), encR n p wit a = some v → CondsAt env t (defCond a) →
      GoodR t n v ∧ evalR n p t v = a.val env t := by
  intro a
  induction a with
  | x =>
    intro v h hd; simp only [encR, Option.some.injEq] at h; subst h
    obtain ⟨g, e⟩ := encQ_sound env t .x _ rfl hd
    obtain ⟨g', e'⟩ := goodR_single t hn (p := p) g
    exact ⟨g', e'.trans e⟩
  | rat q =>
    intro v h hd; simp only [encR, Option.some.injEq] at h; subst h
    obtain ⟨g, e⟩ := encQ_sound env t (.rat q) _ rfl hd
    obtain ⟨g', e'⟩ := goodR_single t hn (p := p) g
    exact ⟨g', e'.trans e⟩
  | add a b iha ihb =>
    intro v h hd; rw [defCond, condsAt_append] at hd; simp only [encR] at h
    rcases ha : encR n p wit a with _ | u <;> rcases hb : encR n p wit b with _ | w <;> simp [ha, hb] at h
    subst h
    obtain ⟨g1, e1⟩ := iha u ha hd.1; obtain ⟨g2, e2⟩ := ihb w hb hd.2
    obtain ⟨g, e⟩ := goodR_add t g1 g2 (p := p)
    exact ⟨g, by rw [e, e1, e2]; rfl⟩
  | mul a b iha ihb =>
    intro v h hd; rw [defCond, condsAt_append] at hd; simp only [encR] at h
    rcases ha : encR n p wit a with _ | u <;> rcases hb : encR n p wit b with _ | w <;> simp [ha, hb] at h
    subst h
    obtain ⟨g1, e1⟩ := iha u ha hd.1; obtain ⟨g2, e2⟩ := ihb w hb hd.2
    obtain ⟨g, e⟩ := goodR_mul t hn hp hpos g1 g2
    exact ⟨g, by rw [e, e1, e2]; rfl⟩
  | neg a ih =>
    intro v h hd; simp only [encR] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, e1⟩ := ih u hu hd
    obtain ⟨g, e⟩ := goodR_neg t g1 (p := p)
    exact ⟨g, by rw [e, e1]; rfl⟩
  | inv a ih =>
    intro v h hd; rw [defCond, condsAt_cons] at hd; simp only [encR] at h
    rcases hu : encR n p wit a with _ | u <;> simp only [hu] at h
    · simp at h
    obtain ⟨g1, e1⟩ := ih u hu hd.2
    obtain ⟨g, e⟩ := invStep t hn hp hpos hw g1 (by rw [e1]; exact hd.1) h
    exact ⟨g, by rw [e, e1]; rfl⟩
  | zpow a k ih =>
    intro v h hd; rw [defCond, condsAt_append] at hd; simp only [encR] at h
    rcases hu : encR n p wit a with _ | u <;> simp only [hu] at h
    · simp at h
    obtain ⟨g1, e1⟩ := ih u hu hd.2
    split_ifs at h with hk
    · cases h
      obtain ⟨g, e⟩ := goodR_pow t hn hp hpos g1 k.toNat
      refine ⟨g, ?_⟩
      rw [e, e1]; show _ = (a.val env t) ^ k
      conv_rhs => rw [← Int.toNat_of_nonneg hk]
      rw [zpow_natCast]
    · have hx : a.val env t ≠ 0 := hd.1 (.ne0 a) (by simp [lt_of_not_ge hk])
      have fin : ∀ w, (if RElt.yFree n u = true then some [(u.coef 0)⁻¹]
          else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]) = some w →
          v = RElt.pow n p w (-k).toNat → GoodR t n v ∧ evalR n p t v = (DExpr.zpow a k).val env t := by
        intro w ho hv; subst hv
        obtain ⟨gw, ew⟩ := invStep t hn hp hpos hw g1 (by rw [e1]; exact hx) ho
        obtain ⟨g, e⟩ := goodR_pow t hn hp hpos gw (-k).toNat
        refine ⟨g, ?_⟩
        rw [e, ew, e1]; show _ = (a.val env t) ^ k
        rw [inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
      change (if RElt.yFree n u = true then some (RElt.pow n p [(u.coef 0)⁻¹] (-k).toNat)
          else (wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]).bind
            fun v => some (RElt.pow n p v (-k).toNat)) = some v at h
      by_cases hy : RElt.yFree n u = true
      · rw [ite_eq_left hy] at h; cases h; exact fin _ (by rw [ite_eq_left hy]) rfl
      · rw [ite_eq_right hy] at h
        obtain ⟨w, hw', hv⟩ := Option.bind_eq_some_iff.mp h
        exact fin w (by rw [ite_eq_right hy]; exact hw') (Option.some.inj hv).symm
  | rpow a q ih =>
    intro v h hd; rw [defCond, condsAt_cons] at hd; simp only [encR] at h
    rcases hc : encQ a with _ | c <;> simp only [hc] at h
    · simp at h
    obtain ⟨gc, ec⟩ := encQ_sound env t a c hc hd.2
    have hpa : 0 < a.val env t := hd.1
    change (if c = p ∧ (q * n).den = 1 then some _ else if q.den = 1 then some [c ^ q.num] else none) = some v at h
    by_cases h1 : c = p ∧ (q * n).den = 1
    · rw [ite_eq_left h1] at h
      obtain ⟨hcp, hq⟩ := h1
      subst hcp
      cases h
      obtain ⟨g, e⟩ := rpow_step t hn hp hpos hq
      exact ⟨g, by rw [e, ec]; rfl⟩
    rw [ite_eq_right h1] at h
    by_cases h2 : q.den = 1
    · rw [ite_eq_left h2] at h
      cases h
      obtain ⟨g, e⟩ := goodQ_zpow t gc q.num (fun _ => by rw [ec]; exact hpa.ne')
      obtain ⟨g', e'⟩ := goodR_single t hn (p := p) g
      refine ⟨g', ?_⟩
      have hqr : (q : ℝ) = ((q.num : ℤ) : ℝ) := by exact_mod_cast (Rat.coe_int_num_of_den_eq_one h2).symm
      rw [e', e, ec]; show _ = Real.rpow (a.val env t) (q : ℝ)
      rw [hqr, Real.rpow_eq_pow, Real.rpow_intCast]
    · rw [ite_eq_right h2] at h; simp at h
  | _ => intro v h; simp [encR] at h

theorem orElse_some {α : Type} {x y : Option α} {z : α} (h : (x.orElse fun _ => y) = some z) :
    x = some z ∨ y = some z := by
  cases x <;> simp_all [Option.orElse]

/-- The radical's base is positive (a rational power's base is, by `defCond`) and its denominator nonzero. -/
theorem radOf_conds (env : ℕ → ℝ) : ∀ (a : DExpr) (p : Lvl 0) (n : ℕ), radOf a = some (p, n) →
    CondsAt env t (defCond a) → GoodQ t p ∧ 0 < evalQ p t := by
  intro a
  induction a with
  | rpow b q ih =>
    intro p n h hd; rw [defCond, condsAt_cons] at hd; simp only [radOf] at h
    split_ifs at h
    · obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨g, e⟩ := encQ_sound env t b _ hc hd.2
      exact ⟨g, e ▸ hd.1⟩
    · exact ih p n h hd.2
  | add a b iha ihb =>
    intro p n h hd; rw [defCond, condsAt_append] at hd; simp only [radOf] at h
    rcases orElse_some h with h | h
    exacts [iha p n h hd.1, ihb p n h hd.2]
  | mul a b iha ihb =>
    intro p n h hd; rw [defCond, condsAt_append] at hd; simp only [radOf] at h
    rcases orElse_some h with h | h
    exacts [iha p n h hd.1, ihb p n h hd.2]
  | neg a ih => intro p n h hd; exact ih p n h hd
  | exp a ih => intro p n h hd; exact ih p n h hd
  | arctan a ih => intro p n h hd; exact ih p n h hd
  | inv a ih => intro p n h hd; rw [defCond, condsAt_cons] at hd; exact ih p n h hd.2
  | log a ih => intro p n h hd; rw [defCond, condsAt_cons] at hd; exact ih p n h hd.2
  | abs a ih => intro p n h hd; rw [defCond, condsAt_cons] at hd; exact ih p n h hd.2
  | arcsin a ih => intro p n h hd; rw [defCond, condsAt_cons] at hd; exact ih p n h hd.2
  | zpow a k ih => intro p n h hd; rw [defCond, condsAt_append] at hd; exact ih p n h hd.2
  | _ => intro p n h; simp [radOf] at h

end RE
end P2

/-- **D-S2R.** Where every condition of `a` and of the witnesses holds and `p(t) > 0`, the encoding's value is `a`'s. -/
theorem encR_sound (env : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) {p : Lvl 0} {wit : List RElt} {a : DExpr} {v : RElt}
    (h : encR n p wit a = some v) (t : ℝ) (hd : CondsAt env t (defCond a)) (hw : CondsAt env t (witConds wit))
    (hp : 0 < evalQ p t) (hpd : Cond.Holds env t (.denNe0 p)) : evalR n p t v = a.val env t := by
  have hw' : ∀ v ∈ wit, GoodR t n v := fun v hv => goodR_of_all t fun c hc =>
    (goodQ_iff_denNe0 env c t).mpr (hw _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨c, hc, rfl⟩⟩))
  exact (encR_aux t env (by omega) hw' ((goodQ_iff_denNe0 env p t).mpr hpd) hp a v h hd).2

/-- **D-S3R, the reading.** If the radical check passes, the display is an antiderivative of the integrand on every set
where the conditions of the display, of the integrand and of the witnesses hold. -/
theorem checkR_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {wit : List RElt} (h : checkR d fD wit = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD) ∧
      CondsAt env t (witConds wit)) :
    d.AntiderivOn env (fun t => fD.val env t) I := by
  obtain ⟨m, ss⟩ := d
  simp only [checkR, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hs, h2⟩ := h
  subst hs
  split at h2
  · exact absurd h2 (by simp)
  rename_i p n hrad
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨hn2, -⟩, h3⟩ := h2
  split at h3
  · rename_i u v hu hv
    refine ⟨fun s hs => by simp at hs, fun t => m.val env t, ⟨fun _ _ _ => 0, fun j => j.elim0, fun t _ => by simp⟩,
      fun t ht => ⟨conds_defined env t m (hI t ht).1, ?_⟩⟩
    have hdm := derivD_conds env t m (hI t ht).1
    obtain ⟨hpg, hpos⟩ : GoodQ t p ∧ 0 < evalQ p t := by
      rcases orElse_some hrad with h | h
      exacts [radOf_conds t env _ _ _ h hdm, radOf_conds t env _ _ _ h (hI t ht).2.1]
    have hpd := (goodQ_iff_denNe0 env p t).mp hpg
    have hd := derivD_hasDerivAt' env t m (hI t ht).1
    have e1 := encR_sound env hn2 hu t hdm (hI t ht).2.2 hpos hpd
    have e2 := encR_sound env hn2 hv t (hI t ht).2.1 (hI t ht).2.2 hpos hpd
    have : (derivD m).val env t = fD.val env t := by rw [← e1, ← e2]; exact evalR_congr t (eqR_spec h3)
    rwa [this] at hd
  · exact absurd h3 (by simp)

end Risch.Display
