import Risch.GC.K.OrderGlue
import Risch.AlgC.Spec

/-!
# ADR 0065 C7a, forms 1–2: the monic model (C7a-D5) and the read-back through `Y = a·y` (C7a-S5)

`F(x, y) = Σᵢ Fᵢ(x) yⁱ` with `a = F_n ≠ 0` (`n = deg_y F ≥ 2`). With `Y = a(x)·y`,
`F̃(x, Y) = a^(n−1)·F(x, Y/a) = Yⁿ + Σ_{i<n} Fᵢ·a^(n−1−i)·Yⁱ` is monic with coefficients in `ℚ[x]`. The integrand
`r = Σ rNumᵢ yⁱ / rDen` becomes `Σ rNumᵢ a^(m−i) Yⁱ / (rDen·a^m)` (`m = rNum.length − 1`), reduced mod `F̃`.

`monicModel`'s body (`monicBody`) is untrusted: `monicModel` recomputes the curve from `F` and checks the **round
trip** (`roundTrip`): `rDen·a^m·num(Y) − den·Σ rNumᵢ a^(m−i) Yⁱ ≡ 0 (mod F̃)`, by `yreduce` (ring operations only, no
gcd). `monic_reads` (S5) uses only these checks, never the body.

The general fact behind the round trip, `toPolyY_yreduce` (`u ≡ yreduce u` modulo the curve's polynomial, with an
explicit quotient in `ℚ[x][Y]`), is also what C7a's lemmas (a) and (c) for AC-4 read.
-/

namespace Risch.C7a

open CompPoly Risch.GC Risch.AlgC Polynomial
open scoped Differential

/-! ## `yreduce` is reduction modulo the curve, with a quotient in `K[x][Y]` -/

section Reduce

variable {𝕜 : Type} [Field 𝕜] [DecidableEq 𝕜]

lemma fold_quot (C : Curve 𝕜) (hv : C.low.length = C.n) :
    ∀ k (w : List (Poly 𝕜)), w.length = C.n + k →
      (∃ q : (Polynomial 𝕜)[X], K.toPolyY w =
          K.toPolyY ((List.range k).foldl (fun w _ => K.yrStep C.n C.low w) w) + q * C.toPoly) ∧
        ((List.range k).foldl (fun w _ => K.yrStep C.n C.low w) w).length = C.n := by
  intro k
  induction k with
  | zero => intro w hw; exact ⟨⟨0, by simp⟩, by simp [hw]⟩
  | succ k ih =>
    intro w hw
    rw [K.foldl_range_succ_const]
    obtain ⟨⟨q, hq⟩, h2⟩ := ih (K.yrStep C.n C.low w) (by rw [K.length_yrStep C hv w (by omega)]; omega)
    refine ⟨⟨q + Polynomial.C (CPolynomial.toPoly (lget w (w.length - 1))) * Polynomial.X ^ (w.length - 1 - C.n),
      ?_⟩, h2⟩
    rw [K.toPolyY_yrStep C hv w (by omega)] at hq
    linear_combination hq

/-- **`yreduce` is reduction modulo the curve:** `u = yreduce u + q·f` in `K[x][Y]`, for an explicit `q`. -/
theorem toPolyY_yreduce (C : Curve 𝕜) (hv : C.low.length = C.n) (u : List (Poly 𝕜)) :
    ∃ q : (Polynomial 𝕜)[X], K.toPolyY u = K.toPolyY (yreduce C.n C.low u) + q * C.toPoly := by
  rw [K.yreduce_eq]
  by_cases hu : u.length ≤ C.n
  · refine ⟨0, ?_⟩
    rw [show u.length - C.n = 0 by omega, List.range_zero, List.foldl_nil, K.toPolyY_trunc C.n u hu]
    ring
  · obtain ⟨⟨q, hq⟩, h2⟩ := fold_quot C hv (u.length - C.n) u (by omega)
    exact ⟨q, by rw [K.toPolyY_trunc C.n _ h2.le]; exact hq⟩

lemma toPolyY_eq_zero_of_all {u : List (Poly 𝕜)} (h : u.all (· == 0) = true) : K.toPolyY u = 0 := by
  have : K.toPolyY u = K.toPolyY [] := K.toPolyY_ext fun i => by
    rw [List.all_eq_true] at h
    by_cases hi : i < u.length
    · have := h _ (List.getElem_mem hi)
      simp only [beq_iff_eq] at this
      simp [lget, List.getD_eq_getElem?_getD, hi, this]
    · rw [K.lget_eq_zero (by omega), K.lget_eq_zero (by simp)]
  rw [this]; simp [K.toPolyY]

/-- **A reduced-to-zero list vanishes at every root of the curve** (any commutative ring, any evaluation). -/
theorem eval₂_of_yreduce_zero {A : Type*} [CommRing A] (ψ : Polynomial 𝕜 →+* A) {t : A} (C : Curve 𝕜)
    (hv : C.low.length = C.n) (ht : C.toPoly.eval₂ ψ t = 0) {u : List (Poly 𝕜)}
    (h : (yreduce C.n C.low u).all (· == 0) = true) : (K.toPolyY u).eval₂ ψ t = 0 := by
  obtain ⟨q, hq⟩ := toPolyY_yreduce C hv u
  rw [hq, toPolyY_eq_zero_of_all h, zero_add, eval₂_mul, ht, mul_zero]

end Reduce

/-! ## `x′ = 1`: nonzero rational polynomials do not vanish at `x` -/

section Transc

variable {L : Type} [Field L] [CharZero L] [Differential L]

lemma deriv_ratCast (q : ℚ) : (algebraMap ℚ L q)′ = 0 := by
  have hd : ((q.den : ℕ) : L) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h1 : algebraMap ℚ L q * (q.den : L) = algebraMap ℤ L q.num := by
    rw [eq_intCast, eq_ratCast, Rat.cast_def]; field_simp
  have h2 := congrArg (fun z : L => z′) h1
  simp only [Derivation.leibniz, Derivation.map_natCast, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
    zero_add] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast q.den_ne_zero)

lemma deriv_eval₂ (x : L) (p : ℚ[X]) :
    (p.eval₂ (algebraMap ℚ L) x)′ = (derivative p).eval₂ (algebraMap ℚ L) x * x′ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, derivative_add, eval₂_add, add_mul]
  | monomial n c =>
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial, Derivation.leibniz, deriv_ratCast,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- **`x′ = 1` makes `x` transcendental over `ℚ`:** `p(x) ≠ 0` for `p ≠ 0` (char 0; no hypothesis on constants). -/
theorem eval₂_ne_zero_of_deriv_one {x : L} (hx : x′ = 1) :
    ∀ (p : ℚ[X]), p ≠ 0 → p.eval₂ (algebraMap ℚ L) x ≠ 0 := by
  intro p
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    intro hp h0
    by_cases hk : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hk, eval₂_C] at h0
      rw [eq_C_of_natDegree_eq_zero hk, ne_eq, C_eq_zero] at hp
      exact hp ((algebraMap ℚ L).injective (h0.trans (map_zero _).symm))
    · have hd : derivative p ≠ 0 := fun h' => hk (Polynomial.derivative_eq_zero.mp h')
      have h1 := congrArg (fun z : L => z′) h0
      simp only [deriv_eval₂, hx, mul_one, Derivation.map_zero] at h1
      exact ih _ (h ▸ natDegree_derivative_lt hk) _ rfl hd h1

end Transc

/-! ## C7a-D5: the monic model -/

/-- The monic curve's lower coefficients `Fᵢ·a^(n−1−i)`, `i < n = F.length − 1` (problem data, from `F`). -/
def monicLow (F : List PQ) (a : PQ) : List PQ :=
  (List.range (F.length - 1)).map fun i => F.getD i 0 * a ^ (F.length - 2 - i)

/-- The integrand's numerator in `Y`: `rNumᵢ·a^(m−i)`, `m = rNum.length − 1`. -/
def scaledNum (rNum : List PQ) (a : PQ) : List PQ :=
  (List.range rNum.length).map fun i => rNum.getD i 0 * a ^ (rNum.length - 1 - i)

/-- The untrusted body: `a = F_n`, the monic curve, the numerator reduced mod `F̃`, `den = rDen·a^m`. -/
def monicBody (F rNum : List PQ) (rDen : PQ) : AlgInput × PQ :=
  let a := F.getD (F.length - 1) 0
  let C : Curve := ⟨F.length - 1, monicLow F a⟩
  (⟨C, yreduce C.n C.low (scaledNum rNum a), rDen * a ^ (rNum.length - 1)⟩, a)

/-- **The round trip:** `rDen·a^m·num(Y) − den·Σ rNumᵢ a^(m−i) Yⁱ ≡ 0 (mod F̃)`; at `Y = a·y` it says
`num(a·y)/den = r(x, y)`. -/
def roundTrip (F rNum : List PQ) (rDen : PQ) (inp : AlgInput) (a : PQ) : Bool :=
  (yreduce (F.length - 1) (monicLow F a)
    (ladd (lscale (rDen * a ^ (rNum.length - 1)) inp.num) (lscale (-inp.den) (scaledNum rNum a)))).all (· == 0)

/-- **C7a-D5 (forms 1–2). The monic model** of `F(x, y) = 0` with `a(x) = lc_y F ≠ 0`: `Y = a(x)·y`,
`F̃(x, Y) = a(x)^(n−1)·F(x, Y/a(x))`, and the integrand `r(x, y)` rewritten in `Y`, computed (untrusted body), with the
round trip checked: the rewritten integrand with `Y := a·y` equals `r` modulo `F` (and in the tool, the answer read back
through `Y = a·y` re-checked the same way). -/
def monicModel (F : List PQ) (rNum : List PQ) (rDen : PQ) : Option (AlgInput × PQ) :=
  let (inp, a) := monicBody F rNum rDen
  if 3 ≤ F.length ∧ a = F.getD (F.length - 1) 0 ∧ a ≠ 0 ∧ inp.C.n = F.length - 1 ∧ inp.C.low = monicLow F a ∧
      inp.den ≠ 0 ∧ rDen ≠ 0 ∧ roundTrip F rNum rDen inp a = true then some (inp, a) else none

/-! ## C7a-S5: the read-back through `Y = a·y` -/

section Reads

variable {L : Type} [Field L] [CharZero L]

omit [CharZero L] in
lemma lsum_range (f : ℕ → L) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma eval_toPolyY (x t : L) (u : List PQ) :
    (K.toPolyY u).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) t =
      ∑ i ∈ Finset.range u.length, (CPolynomial.toPoly (u.getD i 0)).eval₂ (algebraMap ℚ L) x * t ^ i := by
  simp [K.toPolyY, eval₂_finsetSum, lget]

lemma eval_curve (x t : L) (C : Curve) :
    C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) t =
      t ^ C.n + ∑ i ∈ Finset.range C.n, (CPolynomial.toPoly (C.low.getD i 0)).eval₂ (algebraMap ℚ L) x * t ^ i := by
  simp [Curve.toPoly, eval₂_finsetSum]

lemma eval₂_mem {C : Type} [Field C] [Algebra C L] (E : IntermediateField C L) {x : L} (hx : x ∈ E) (p : ℚ[X]) :
    p.eval₂ (algebraMap ℚ L) x ∈ E := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem E _) (pow_mem hx _)

end Reads

/-- **C7a-S5 (forms 1–2: the read-back through `Y = a·y`; review point 3).** A realization of `F` (any `x, y` in
`L` with `x′ = 1`, `F(x, y) = 0`, the constants `C`, `L = C(x, y)`) is a realization of the monic model with
`Y = a(x)·y` (`a(x) ≠ 0`: `x` is not algebraic over ℚ, since `x′ = 1`), whose integrand is `r(x, y)` when the round
trip checks. So the class runs' answers on the monic model are answers about `r(x, y)` for `y` any root of `F`. -/
theorem monic_reads (F : List PQ) (rNum : List PQ) (rDen : PQ) (inp : AlgInput) (a : PQ)
    (hm : monicModel F rNum rDen = some (inp, a)) {L : Type} [Field L] [Differential L] (C : Type) [Field C]
    [Algebra C L] [CharZero L] (x y : L) (hx : x′ = 1)
    (hF : ((List.range F.length).map fun i =>
      (CPolynomial.toPoly (F.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum = 0)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range)
    (hgen : IntermediateField.adjoin C {x, y} = ⊤) :
    ∃ R : AlgReal inp C L, R.x = x ∧ R.y = (CPolynomial.toPoly a).eval₂ (algebraMap ℚ L) x * y ∧
      R.gVal = ((List.range rNum.length).map fun i =>
        (CPolynomial.toPoly (rNum.getD i 0)).eval₂ (algebraMap ℚ L) x * y ^ i).sum /
        (CPolynomial.toPoly rDen).eval₂ (algebraMap ℚ L) x := by
  -- the checks (never the body)
  unfold monicModel at hm
  rcases hb : monicBody F rNum rDen with ⟨inp0, a0⟩
  rw [hb] at hm
  dsimp only at hm
  split_ifs at hm with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨e1, e2⟩ := hm
  subst inp0; subst a0
  obtain ⟨h3, ha, ha0, hn, hlow, hden, hrden, hrt⟩ := hc
  clear hb
  rcases inp with ⟨⟨Cn, Clow⟩, num, den⟩
  simp only at hn hlow hden hrt ⊢
  subst hn hlow
  -- notation
  set n := F.length - 1 with hn
  set vx : PQ → L := fun p => (CPolynomial.toPoly p).eval₂ (algebraMap ℚ L) x with hvx
  have vx_mul : ∀ p q : PQ, vx (p * q) = vx p * vx q := fun p q => by
    simp [hvx, CPolynomial.toPoly_mul, eval₂_mul]
  have vx_pow : ∀ (p : PQ) (k : ℕ), vx (p ^ k) = vx p ^ k := fun p k => by
    simp [hvx, CPolynomial.toPoly_pow, eval₂_pow]
  have vx_neg : ∀ p : PQ, vx (-p) = -vx p := fun p => by
    simp [hvx, CPolynomial.toPoly_neg, eval₂_neg]
  have vx_ne : ∀ p : PQ, p ≠ 0 → vx p ≠ 0 := fun p hp =>
    eval₂_ne_zero_of_deriv_one hx _ (Risch.Poly.toPoly_ne_zero hp)
  set ax := vx a with hax
  have hax0 : ax ≠ 0 := vx_ne a ha0
  have hn1 : 1 ≤ n := by omega
  have hlen : F.length = n + 1 := by omega
  -- the curve at `Y = a(x)·y`
  have hlowv : (monicLow F a).length = n := by simp [monicLow, hn]
  have hcurve : (Curve.toPoly ⟨n, monicLow F a⟩).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) (ax * y) = 0 := by
    rw [eval_curve]
    dsimp only
    have hF' := hF
    rw [lsum_range, hlen, Finset.sum_range_succ, show F.getD n 0 = a from ha.symm] at hF'
    have hterm : ∀ i ∈ Finset.range n,
        (CPolynomial.toPoly ((monicLow F a).getD i 0)).eval₂ (algebraMap ℚ L) x * (ax * y) ^ i =
          ax ^ (n - 1) * (vx (F.getD i 0) * y ^ i) := fun i hi => by
      have hi' : i < n := Finset.mem_range.1 hi
      have hg : (monicLow F a).getD i 0 = F.getD i 0 * a ^ (n - 1 - i) := by
        have hi2 : i < F.length - 1 := by omega
        simp only [monicLow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi2,
          Option.map_some, Option.getD_some]
        congr 2
      rw [hg]
      change vx (F.getD i 0 * a ^ (n - 1 - i)) * (ax * y) ^ i = _
      rw [vx_mul, vx_pow, mul_pow]
      have : ax ^ (n - 1 - i) * ax ^ i = ax ^ (n - 1) := by rw [← pow_add]; congr 1; omega
      rw [← this]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hpow : (ax * y) ^ n = ax ^ (n - 1) * (ax * y ^ n) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn1]
    rw [hpow, ← mul_add]
    have h0 : ∑ i ∈ Finset.range n, vx (F.getD i 0) * y ^ i + ax * y ^ n = 0 := hF'
    rw [add_comm] at h0
    rw [h0, mul_zero]
  -- the round trip at `Y = a(x)·y`
  have hrt0 := eval₂_of_yreduce_zero (Polynomial.eval₂RingHom (algebraMap ℚ L) x) (t := ax * y)
    ⟨n, monicLow F a⟩ hlowv hcurve hrt
  rw [K.toPolyY_ladd, K.toPolyY_lscale, K.toPolyY_lscale, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C,
    eval_toPolyY, eval_toPolyY] at hrt0
  set m := rNum.length - 1 with hm
  have hS : ∑ i ∈ Finset.range (scaledNum rNum a).length,
      (CPolynomial.toPoly ((scaledNum rNum a).getD i 0)).eval₂ (algebraMap ℚ L) x * (ax * y) ^ i =
        ax ^ m * ∑ i ∈ Finset.range rNum.length, vx (rNum.getD i 0) * y ^ i := by
    rw [Finset.mul_sum]
    have hl : (scaledNum rNum a).length = rNum.length := by simp [scaledNum]
    rw [hl]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < rNum.length := Finset.mem_range.1 hi
    have hg : (scaledNum rNum a).getD i 0 = rNum.getD i 0 * a ^ (m - i) := by
      simp [scaledNum, List.getD_eq_getElem?_getD, hi', hm]
    rw [hg]
    change vx (rNum.getD i 0 * a ^ (m - i)) * (ax * y) ^ i = _
    rw [vx_mul, vx_pow, mul_pow]
    have : ax ^ (m - i) * ax ^ i = ax ^ m := by rw [← pow_add]; congr 1; omega
    rw [← this]; ring
  rw [hS] at hrt0
  change vx (rDen * a ^ m) * _ + vx (-den) * (ax ^ m * _) = 0 at hrt0
  rw [vx_mul, vx_pow, vx_neg] at hrt0
  -- the realization
  refine ⟨⟨x, ax * y, hx, hcurve, hconst, hC, ?_⟩, rfl, rfl, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with h | h
    · rw [h]; exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      have hxm : x ∈ IntermediateField.adjoin C {x, ax * y} := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
      have hym : ax * y ∈ IntermediateField.adjoin C {x, ax * y} :=
        IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have ham : ax ∈ IntermediateField.adjoin C {x, ax * y} := eval₂_mem _ hxm _
      have hdv := div_mem hym ham
      rw [mul_div_cancel_left₀ y hax0] at hdv
      exact hdv
  · rw [AlgReal.gVal, lsum_range]
    have hd0 : vx den ≠ 0 := vx_ne den hden
    have hr0 : vx rDen ≠ 0 := vx_ne rDen hrden
    have hm0 : ax ^ m ≠ 0 := pow_ne_zero _ hax0
    change (∑ i ∈ Finset.range num.length, vx (num.getD i 0) * (ax * y) ^ i) / vx den = _ / vx rDen
    rw [div_eq_div_iff hd0 hr0]
    apply mul_left_cancel₀ hm0
    linear_combination hrt0

end Risch.C7a
