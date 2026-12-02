import Risch.Roots.FQ.Bound

/-!
# ADR 0059 stages 59-F5 and 59-F6: truncation, Newton's correctness, Hensel uniqueness

`Small m x` (`x ∈ (u)^m`: every coefficient of total degree `< m` vanishes) in Mathlib's
`MvPolynomial (Fin (k + 1)) ℚ`, through `polyRingEquiv`. The executable's `tr n` is the truncation
at `n` (`coeff_Φ_tr`); `evalZ` is Horner's scheme modulo `(u)^n` (`evalZ_spec`). R-S9: quadratic
Newton keeps `S(ρ)` and `S′(ρ)·inv − 1` in `(u)^prec` while `prec` doubles. R-S10: two approximate
roots modulo `(u)^N` with the same simple constant term agree modulo `(u)^N` (by the lowest-degree
coefficient of their difference; no homogeneous components, no monicity). R-S11: truncation and the
shifts fix a polynomial of total degree `< N`.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

/-! ### `(u)^m` by coefficients -/

section Small
variable {σ : Type*} {R : Type*} [CommRing R]

/-- The total degree of a monomial. -/
abbrev mdeg (d : σ →₀ ℕ) : ℕ := d.sum fun _ e => e

/-- `x ∈ (u)^m`: every coefficient of total degree `< m` vanishes. -/
def Small (m : ℕ) (x : MvPolynomial σ R) : Prop := ∀ d, mdeg d < m → x.coeff d = 0

theorem Small.zero (m : ℕ) : Small m (0 : MvPolynomial σ R) := fun _ _ => by simp
theorem Small.add {m : ℕ} {x y : MvPolynomial σ R} (hx : Small m x) (hy : Small m y) :
    Small m (x + y) := fun d hd => by rw [MvPolynomial.coeff_add, hx d hd, hy d hd, add_zero]
theorem Small.neg {m : ℕ} {x : MvPolynomial σ R} (hx : Small m x) : Small m (-x) :=
  fun d hd => by rw [MvPolynomial.coeff_neg, hx d hd, neg_zero]
theorem Small.sub {m : ℕ} {x y : MvPolynomial σ R} (hx : Small m x) (hy : Small m y) :
    Small m (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem Small.mono {m m' : ℕ} {x : MvPolynomial σ R} (h : m' ≤ m) (hx : Small m x) : Small m' x :=
  fun d hd => hx d (by omega)
theorem small_zero_left (x : MvPolynomial σ R) : Small 0 x := fun _ h => absurd h (Nat.not_lt_zero _)

theorem mdeg_add (d e : σ →₀ ℕ) : mdeg (d + e) = mdeg d + mdeg e :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem mdeg_eq_zero {d : σ →₀ ℕ} : mdeg d = 0 ↔ d = 0 := by
  constructor
  · intro h0
    unfold mdeg Finsupp.sum at h0
    rw [Finset.sum_eq_zero_iff] at h0
    exact Finsupp.ext fun i => by
      by_contra hi
      exact hi (h0 i (Finsupp.mem_support_iff.2 hi))
  · rintro rfl; simp [mdeg]

/-- **`(u)^m · (u)^m' ⊆ (u)^{m+m'}`.** -/
theorem Small.mul {m m' : ℕ} {x y : MvPolynomial σ R} (hx : Small m x) (hy : Small m' y) :
    Small (m + m') (x * y) := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : mdeg p.1 + mdeg p.2 < m + m' := by rw [← mdeg_add, hp]; exact hd
  rcases lt_or_ge (mdeg p.1) m with h | h
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

theorem Small.mul_right {m : ℕ} {x : MvPolynomial σ R} (hx : Small m x) (y : MvPolynomial σ R) :
    Small m (x * y) := by simpa using hx.mul (small_zero_left y)
theorem Small.mul_left {m : ℕ} {x : MvPolynomial σ R} (hx : Small m x) (y : MvPolynomial σ R) :
    Small m (y * x) := by rw [mul_comm]; exact hx.mul_right y

/-- `Small 1` is a vanishing constant term. -/
theorem small_one_iff (x : MvPolynomial σ R) : Small 1 x ↔ x.coeff 0 = 0 := by
  constructor
  · intro h; exact h 0 (by simp [mdeg])
  · intro h d hd
    have h0 : mdeg d = 0 := by omega
    unfold mdeg Finsupp.sum at h0
    rw [Finset.sum_eq_zero_iff] at h0
    have : d = 0 := Finsupp.ext fun i => by
      by_contra hi
      exact hi (h0 i (Finsupp.mem_support_iff.2 hi))
    rw [this, h]

end Small

/-! ### The executable's truncation, Horner and derivative, through `Φ` -/

section Exec
variable {k : ℕ}

theorem totalDegree_ofFinsupp {n : ℕ} (d : Fin n →₀ ℕ) :
    (CPoly.CMvMonomial.ofFinsupp d).totalDegree = mdeg d := by
  unfold CPoly.CMvMonomial.totalDegree CPoly.CMvMonomial.ofFinsupp mdeg
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [Vector.sum, Vector.toArray_ofFn, ← Array.sum_toList, Array.toList_ofFn, List.sum_ofFn]

theorem ofFinsupp_zero {n : ℕ} : CPoly.CMvMonomial.ofFinsupp (0 : Fin n →₀ ℕ) = 0 := by
  unfold CPoly.CMvMonomial.ofFinsupp
  ext i hi
  show (Vector.ofFn ⇑(0 : Fin n →₀ ℕ))[i] = (Vector.replicate n 0)[i]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Vector.getElem_ofFn, Vector.getElem_replicate]

theorem coeff_Φ (p : MQ k) (d : Fin (k + 1) →₀ ℕ) :
    (Φ k p).coeff d = p.coeff (CPoly.CMvMonomial.ofFinsupp d) := by
  rw [CPoly.coe_polyRingEquiv]; rfl

theorem coeff_zero_Φ (p : MQ k) : (Φ k p).coeff 0 = CPoly.CMvPolynomial.coeff 0 p := by
  rw [coeff_Φ, ofFinsupp_zero]

/-- **`tr n` is the truncation at total degree `n`.** -/
theorem coeff_Φ_tr (n : ℕ) (p : MQ k) (d : Fin (k + 1) →₀ ℕ) :
    (Φ k (tr n p)).coeff d = if mdeg d < n then (Φ k p).coeff d else 0 := by
  unfold tr
  split_ifs with h0 h1 h1
  · omega
  · simp
  · rw [coeff_Φ, coeff_Φ, CPoly.coeff_restrictTotalDegreeOf, totalDegree_ofFinsupp,
      if_pos (by omega)]
  · rw [coeff_Φ, CPoly.coeff_restrictTotalDegreeOf, totalDegree_ofFinsupp,
      if_neg (by omega)]

theorem small_tr_sub (n : ℕ) (p : MQ k) : Small n (Φ k (tr n p) - Φ k p) := fun d hd => by
  rw [MvPolynomial.coeff_sub, coeff_Φ_tr, if_pos hd, sub_self]

theorem tr_congr {n : ℕ} {p q : MQ k} (h : Small n (Φ k p - Φ k q)) : tr n p = tr n q := by
  apply (Φ k).injective
  ext d
  rw [coeff_Φ_tr, coeff_Φ_tr]
  split_ifs with hd
  · have := h d hd; rwa [MvPolynomial.coeff_sub, sub_eq_zero] at this
  · rfl

theorem tr_eq_zero_iff {n : ℕ} {p : MQ k} : tr n p = 0 ↔ Small n (Φ k p) := by
  constructor
  · intro h d hd
    have := congrArg (fun q => (Φ k q).coeff d) h
    simp only [coeff_Φ_tr, if_pos hd, map_zero, MvPolynomial.coeff_zero] at this
    exact this
  · intro h
    apply (Φ k).injective
    ext d
    rw [coeff_Φ_tr, map_zero, MvPolynomial.coeff_zero]
    split_ifs with hd
    · exact h d hd
    · rfl

/-- The polynomial in `z` of a coefficient list in `MQ k`, in Mathlib. -/
noncomputable def polyQ (S : List (MQ k)) : Polynomial (MvPolynomial (Fin (k + 1)) ℚ) :=
  polyOf (S.map (Φ k))

/-- **`evalZ` is Horner's scheme modulo `(u)^n`.** -/
theorem evalZ_spec (n : ℕ) (ρ : MQ k) :
    ∀ S : List (MQ k), Small n (Φ k (evalZ n S ρ) - (polyQ S).eval (Φ k ρ))
  | [] => by simp [evalZ, polyQ, polyOf_nil, Small.zero]
  | s :: S => by
    have ih := evalZ_spec n ρ S
    have : Φ k (evalZ n (s :: S) ρ) - (polyQ (s :: S)).eval (Φ k ρ) =
        (Φ k (tr n (evalZ n S ρ * ρ + s)) - Φ k (evalZ n S ρ * ρ + s)) +
          (Φ k (evalZ n S ρ) - (polyQ S).eval (Φ k ρ)) * Φ k ρ := by
      simp only [evalZ, List.foldr_cons, polyQ, List.map_cons, polyOf_cons, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, map_add, map_mul]
      ring
    rw [this]
    exact (small_tr_sub n _).add (ih.mul_right _)

/-- **`derivZ` is the derivative.** -/
theorem polyQ_derivZ (S : List (MQ k)) : polyQ (derivZ S) = Polynomial.derivative (polyQ S) := by
  ext i d
  rw [Polynomial.coeff_derivative, polyQ, polyQ, coeff_polyOf, coeff_polyOf, derivZ]
  by_cases hi : i + 1 < S.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_drop,
      CPoly.CMvPolynomial.smul_def, map_mul]
    rw [CPoly.coe_polyRingEquiv, CPoly.CMvPolynomial.fromCMvPolynomial_C, ← CPoly.coe_polyRingEquiv,
      mul_comm]
    have h1 : S[1 + i] = S[i + 1] := by congr 1; omega
    rw [h1]
    congr 1
    push_cast
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

end Exec

/-! ### R-S9: quadratic Newton -/

section Newton
variable {k : ℕ}

/-- One Newton step keeps the invariants at the new precision `prec' ∈ [prec, 2·prec]`. -/
theorem newton_step (Su : List (MQ k)) (prec prec' : ℕ) (hp : prec ≤ prec') (hp2 : prec' ≤ 2 * prec)
    (ρ inv : MQ k) (hf : Small prec ((polyQ Su).eval (Φ k ρ)))
    (hi : Small prec ((Polynomial.derivative (polyQ Su)).eval (Φ k ρ) * Φ k inv - 1)) :
    let ρ' := tr prec' (ρ - tr prec' (evalZ prec' Su ρ) * inv)
    let d := tr prec' (evalZ prec' (derivZ Su) ρ')
    let inv' := tr prec' (inv * (2 - tr prec' (d * inv)))
    Small prec' ((polyQ Su).eval (Φ k ρ')) ∧
      Small prec' ((Polynomial.derivative (polyQ Su)).eval (Φ k ρ') * Φ k inv' - 1) ∧
      Small prec (Φ k ρ' - Φ k ρ) := by
  intro ρ' d inv'
  set F := polyQ Su
  set x := Φ k ρ
  set i := Φ k inv
  set f := F.eval x
  set f' := (Polynomial.derivative F).eval x
  set Ev := evalZ prec' Su ρ
  -- the new root
  set e1 := Φ k ρ' - (x - f * i) with he1
  have he1s : Small prec' e1 := by
    have : e1 = (Φ k ρ' - Φ k (ρ - tr prec' Ev * inv)) - (Φ k (tr prec' Ev) - Φ k Ev) * i -
        (Φ k Ev - f) * i := by
      rw [he1]; simp only [map_sub, map_mul]; ring
    rw [this]
    exact ((small_tr_sub _ _).sub ((small_tr_sub _ _).mul_right _)).sub
      ((evalZ_spec prec' ρ Su).mul_right _)
  set h := Φ k ρ' - x with hh
  have hhs : Small prec h := by
    have : h = e1 - f * i := by rw [hh, he1]; ring
    rw [this]; exact (he1s.mono hp).sub (hf.mul_right _)
  -- Taylor for `F`
  obtain ⟨K, hK⟩ := Polynomial.binomExpansion F x h
  have hFρ' : F.eval (Φ k ρ') = f * (1 - f' * i) + f' * e1 + K * h ^ 2 := by
    have : Φ k ρ' = x + h := by rw [hh]; ring
    rw [this, hK, he1, hh]; ring
  have hfi : Small prec (1 - f' * i) := by
    have : 1 - f' * i = -(f' * i - 1) := by ring
    rw [this]; exact hi.neg
  refine ⟨?_, ?_, hhs⟩
  · rw [hFρ']
    refine ((((hf.mul hfi).mono (by omega))).add (he1s.mul_left _)).add ?_
    rw [pow_two]
    exact ((hhs.mul hhs).mono (by omega)).mul_left _
  · set g' := (Polynomial.derivative F).eval (Φ k ρ')
    have hg's : Small prec (g' - f') := by
      obtain ⟨w, hw⟩ := Polynomial.sub_dvd_eval_sub (Φ k ρ') x (Polynomial.derivative F)
      rw [hw]; exact hhs.mul_right w
    set Dd := Φ k d
    have he2 : Small prec' (Dd - g') := by
      have : Dd - g' = (Φ k d - Φ k (evalZ prec' (derivZ Su) ρ')) +
          (Φ k (evalZ prec' (derivZ Su) ρ') - (polyQ (derivZ Su)).eval (Φ k ρ')) := by
        rw [polyQ_derivZ]; ring
      rw [this]
      exact (small_tr_sub _ _).add (evalZ_spec prec' ρ' (derivZ Su))
    set e3 := Φ k inv' - i * (2 - Dd * i) with he3
    have he3s : Small prec' e3 := by
      have : e3 = (Φ k inv' - Φ k (inv * (2 - tr prec' (d * inv)))) -
          i * (Φ k (tr prec' (d * inv)) - Φ k (d * inv)) := by
        have h2 : (Φ k) (2 : MQ k) = 2 := by
          show (Φ k) (CPoly.CMvPolynomial.C 2) = _
          rw [CPoly.coe_polyRingEquiv, CPoly.CMvPolynomial.fromCMvPolynomial_C]
          rfl
        rw [he3]; simp only [map_mul, map_sub, h2]; ring
      rw [this]
      exact (small_tr_sub _ _).sub ((small_tr_sub _ _).mul_left _)
    have : g' * Φ k inv' - 1 = -((f' * i - 1) + (g' - f') * i) ^ 2 - g' * i * ((Dd - g') * i) +
        g' * e3 := by
      rw [he3]; ring
    rw [this]
    refine ((Small.neg ?_).sub ?_).add (he3s.mul_left _)
    · rw [pow_two]
      have h1 : Small prec ((f' * i - 1) + (g' - f') * i) := hi.add (hg's.mul_right _)
      exact (h1.mul h1).mono (by omega)
    · exact (he2.mul_right _).mul_left _

/-- **The Newton loop:** from the invariants at `prec ≥ 1` with enough fuel, the result is a root
modulo `(u)^N` with the same constant term. -/
theorem newton_go_spec (N : ℕ) (Su : List (MQ k)) : ∀ (fuel prec : ℕ) (ρ inv : MQ k), 1 ≤ prec →
    N + 1 ≤ fuel + prec → Small prec ((polyQ Su).eval (Φ k ρ)) →
    Small prec ((Polynomial.derivative (polyQ Su)).eval (Φ k ρ) * Φ k inv - 1) →
    Small N ((polyQ Su).eval (Φ k (newton.go N Su (derivZ Su) fuel prec ρ inv))) ∧
      (Φ k (newton.go N Su (derivZ Su) fuel prec ρ inv)).coeff 0 = (Φ k ρ).coeff 0
  | 0, prec, ρ, inv, _, hfuel, hf, _ => by
    unfold newton.go
    exact ⟨hf.mono (by omega), rfl⟩
  | fuel + 1, prec, ρ, inv, h1, hfuel, hf, hi => by
    unfold newton.go
    split_ifs with hN
    · exact ⟨hf.mono hN, rfl⟩
    · obtain ⟨hf', hi', hρ⟩ := newton_step Su prec (min (2 * prec) N) (by omega) (by omega) ρ inv hf hi
      obtain ⟨ih1, ih2⟩ := newton_go_spec N Su fuel (min (2 * prec) N) _ _ (by omega) (by omega)
        hf' hi'
      refine ⟨ih1, ih2.trans ?_⟩
      have := ((small_one_iff _).1 (hρ.mono h1))
      rwa [MvPolynomial.coeff_sub, sub_eq_zero] at this

theorem Φ_C (q : ℚ) : Φ k (CPoly.CMvPolynomial.C q) = MvPolynomial.C q := by
  rw [CPoly.coe_polyRingEquiv, CPoly.CMvPolynomial.fromCMvPolynomial_C]

/-- **R-S9 (Newton's correctness).** From a simple root `ρ₀` of the specialization
(`S̃ᵤ(ρ₀)` and `S̃ᵤ′(ρ₀)` read off the constant terms), `newton` returns `ρ_N` with
`tr N (S̃ᵤ(ρ_N)) = 0` and constant term `ρ₀`. -/
theorem newton_spec (N : ℕ) (Su : List (MQ k)) (ρ₀ : ℚ)
    (h0 : CPoly.CMvPolynomial.coeff 0 (evalZ 1 Su (CPoly.CMvPolynomial.C ρ₀)) = 0)
    (h1 : CPoly.CMvPolynomial.coeff 0 (evalZ 1 (derivZ Su) (CPoly.CMvPolynomial.C ρ₀)) ≠ 0) :
    tr N (evalZ N Su (newton N Su ρ₀ (1 / CPoly.CMvPolynomial.coeff 0
      (evalZ 1 (derivZ Su) (CPoly.CMvPolynomial.C ρ₀))))) = 0 ∧
      CPoly.CMvPolynomial.coeff 0 (newton N Su ρ₀ (1 / CPoly.CMvPolynomial.coeff 0
        (evalZ 1 (derivZ Su) (CPoly.CMvPolynomial.C ρ₀)))) = ρ₀ := by
  set c := CPoly.CMvPolynomial.coeff 0 (evalZ 1 (derivZ Su) (CPoly.CMvPolynomial.C ρ₀))
  -- the invariants at precision 1
  have hf : Small 1 ((polyQ Su).eval (Φ k (CPoly.CMvPolynomial.C ρ₀))) := by
    have := (evalZ_spec 1 (CPoly.CMvPolynomial.C ρ₀) Su)
    rw [small_one_iff, MvPolynomial.coeff_sub, coeff_zero_Φ, h0, zero_sub, neg_eq_zero] at this
    exact (small_one_iff _).2 this
  have hi : Small 1 ((Polynomial.derivative (polyQ Su)).eval (Φ k (CPoly.CMvPolynomial.C ρ₀)) *
      Φ k (CPoly.CMvPolynomial.C (1 / c)) - 1) := by
    have := (evalZ_spec 1 (CPoly.CMvPolynomial.C ρ₀) (derivZ Su))
    rw [small_one_iff, MvPolynomial.coeff_sub, coeff_zero_Φ, polyQ_derivZ, sub_eq_zero] at this
    rw [small_one_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_one, if_pos rfl,
      show Φ k (CPoly.CMvPolynomial.C (1 / c)) = MvPolynomial.C (1 / c) from Φ_C _, mul_comm,
      MvPolynomial.coeff_C_mul, ← this]
    field_simp
    rw [mul_zero]; exact sub_self c
  obtain ⟨hN, hc⟩ := newton_go_spec N Su (N + 1) 1 _ _ le_rfl (by omega) hf hi
  refine ⟨tr_eq_zero_iff.2 ?_, ?_⟩
  · have hN' : Small N ((polyQ Su).eval (Φ k (newton N Su ρ₀ (1 / c)))) := hN
    have h' := (evalZ_spec N (newton N Su ρ₀ (1 / c)) Su).add hN'
    rwa [sub_add_cancel] at h'
  · rw [← coeff_zero_Φ]
    show (Φ k (newton.go N Su (derivZ Su) (N + 1) 1 _ _)).coeff 0 = ρ₀
    rw [hc, Φ_C, MvPolynomial.coeff_C, if_pos rfl]

end Newton

/-! ### R-S10: Hensel uniqueness modulo `(u)^N` -/

section Hensel
variable {k : ℕ}

/-- `Small` in the draft's form. -/
theorem small_iff (N : ℕ) (x : MvPolynomial (Fin (k + 1)) ℚ) :
    Small N x ↔ ∀ d : Fin (k + 1) →₀ ℕ, d.sum (fun _ e => e) < N → x.coeff d = 0 := Iff.rfl

/-- **R-S10 (Hensel uniqueness modulo `(u)^N`; review L-3: without `M.Monic`).** Two approximate
roots of `M` modulo `(u)^N` with the same constant term, simple there, agree modulo `(u)^N`. With
`δ = P − Q` and Taylor `M(Q) = M(P) − M′(P)·δ + δ²·K`, `M(P) − M(Q) = δ·W` where
`W(0) = M′(P)(0) ≠ 0`; if `δ ∈ (u)^m` with `m < N`, the degree-`m` coefficients of `δ·W` are
`δ_d·W(0)`, so `δ ∈ (u)^{m+1}`. -/
theorem hensel_unique (N : ℕ) (M : _root_.Polynomial (_root_.MvPolynomial (Fin (k + 1)) ℚ))
    (P Q : _root_.MvPolynomial (Fin (k + 1)) ℚ) (hPQ : P.coeff 0 = Q.coeff 0)
    (hs : (M.derivative.eval P).coeff 0 ≠ 0)
    (hP : ∀ d : Fin (k + 1) →₀ ℕ, d.sum (fun _ e => e) < N → (M.eval P).coeff d = 0)
    (hQ : ∀ d : Fin (k + 1) →₀ ℕ, d.sum (fun _ e => e) < N → (M.eval Q).coeff d = 0) :
    ∀ d : Fin (k + 1) →₀ ℕ, d.sum (fun _ e => e) < N → P.coeff d = Q.coeff d := by
  classical
  set δ := P - Q with hδ
  obtain ⟨K, hK⟩ := Polynomial.binomExpansion M P (-δ)
  have hQδ : P + -δ = Q := by rw [hδ]; ring
  rw [hQδ] at hK
  set W := M.derivative.eval P - δ * K with hW
  have hdiff : M.eval P - M.eval Q = δ * W := by rw [hK, hW]; ring
  have hsmall : Small N (δ * W) := by rw [← hdiff]; exact (show Small N _ from hP).sub hQ
  have hδ0 : δ.coeff 0 = 0 := by rw [hδ, MvPolynomial.coeff_sub, hPQ, sub_self]
  have hδK : (δ * K).coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq, hδ0, zero_mul]
  have hW0 : W.coeff 0 = (M.derivative.eval P).coeff 0 := by
    rw [hW, MvPolynomial.coeff_sub, hδK, sub_zero]
  have key : ∀ m, m ≤ N → Small m δ := by
    intro m
    induction m with
    | zero => exact fun _ => small_zero_left δ
    | succ m ih =>
      intro hm d hd
      have ihm := ih (by omega)
      rcases lt_or_ge (mdeg d) m with h | h
      · exact ihm d h
      have hdm : mdeg d = m := by omega
      have hc := hsmall d (by omega)
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (d, 0)] at hc
      · rw [hW0] at hc
        exact (mul_eq_zero.1 hc).resolve_right hs
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp2 : p.2 ≠ 0 := by
          intro h0; apply hne; rw [h0, add_zero] at hp; ext <;> simp [hp, h0]
        have : 1 ≤ mdeg p.2 := by
          by_contra hlt
          exact hp2 (mdeg_eq_zero.1 (by omega))
        have : mdeg p.1 + mdeg p.2 = m := by rw [← mdeg_add, hp, hdm]
        rw [ihm p.1 (by omega), zero_mul]
      · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero d)) h0
  intro d hd
  have := key N le_rfl d hd
  rwa [hδ, MvPolynomial.coeff_sub, sub_eq_zero] at this

end Hensel

/-! ### R-S11: truncation and the shifts -/

section Shift
variable {k : ℕ}

/-- The substitution `cᵢ ↦ cᵢ + s·aᵢ`. -/
noncomputable def shiftM (a : Fin (k + 1) → ℤ) (s : ℚ) :
    MvPolynomial (Fin (k + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (k + 1)) ℚ :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (s * a i)

theorem Φ_eval₂_shift (a : Fin (k + 1) → ℤ) (s : ℚ) (p : MQ k)
    (g : Fin (k + 1) → MQ k) (hg : ∀ i, Φ k (g i) = MvPolynomial.X i + MvPolynomial.C (s * a i)) :
    Φ k (CPoly.CMvPolynomial.eval₂ CPoly.CMvPolynomial.CHom g p) = shiftM a s (Φ k p) := by
  rw [CPoly.eval₂_equiv, ← CPoly.coe_polyRingEquiv]
  change (Φ k).toRingHom (MvPolynomial.eval₂ CPoly.CMvPolynomial.CHom g (Φ k p)) = _
  rw [MvPolynomial.eval₂_comp_left, shiftM, MvPolynomial.aeval_def]
  congr 1
  · ext q
    simp [Φ_C]
  · funext i
    exact hg i

theorem Φ_shiftTo (a : Fin (k + 1) → ℤ) (p : MQ k) : Φ k (shiftTo a p) = shiftM a 1 (Φ k p) :=
  Φ_eval₂_shift a 1 p _ fun i => by
    rw [map_add, CPoly.coe_polyRingEquiv, CPoly.CMvPolynomial.fromCMvPolynomial_X,
      ← CPoly.coe_polyRingEquiv, Φ_C, one_mul]

theorem Φ_shiftBack (a : Fin (k + 1) → ℤ) (p : MQ k) :
    Φ k (shiftBack a p) = shiftM a (-1) (Φ k p) :=
  Φ_eval₂_shift a (-1) p _ fun i => by
    rw [map_sub, CPoly.coe_polyRingEquiv, CPoly.CMvPolynomial.fromCMvPolynomial_X,
      ← CPoly.coe_polyRingEquiv, Φ_C, sub_eq_add_neg, ← MvPolynomial.C_neg, neg_one_mul]

theorem shiftM_shiftM (a : Fin (k + 1) → ℤ) (p : MvPolynomial (Fin (k + 1)) ℚ) :
    shiftM a (-1) (shiftM a 1 p) = p := by
  have h : (shiftM a (-1)).comp (shiftM a 1) = AlgHom.id ℚ _ :=
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      simp only [shiftM, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      rw [add_assoc, ← MvPolynomial.C_add]
      simp
  exact congrArg (fun φ => φ p) h

/-- A substitution of degree-one polynomials does not raise the total degree. -/
theorem totalDegree_shiftM_le (a : Fin (k + 1) → ℤ) (s : ℚ) (p : MvPolynomial (Fin (k + 1)) ℚ) :
    (shiftM a s p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [shiftM, MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (Finset.le_sup (f := fun s => s.sum fun _ e => e) hd)
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by rfl)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have : (MvPolynomial.X i + MvPolynomial.C (s * a i) : MvPolynomial (Fin (k + 1)) ℚ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; omega))
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ this
    _ = d i := mul_one _

/-- **R-S11 (truncation determines a bounded polynomial).** -/
theorem tr_shift_eq (N : ℕ) (a : Fin (k + 1) → ℤ) (p : MQ k)
    (hp : CPoly.CMvPolynomial.totalDegree p < N) : shiftBack a (tr N (shiftTo a p)) = p := by
  have hp' : (Φ k p).totalDegree < N := by
    rw [CPoly.totalDegree_equiv (S := ℚ), ← CPoly.coe_polyRingEquiv] at hp; exact hp
  have htr : tr N (shiftTo a p) = shiftTo a p := by
    apply (Φ k).injective
    ext d
    rw [coeff_Φ_tr]
    split_ifs with hd
    · rfl
    · rw [Φ_shiftTo]
      refine (MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_).symm
      exact lt_of_le_of_lt (totalDegree_shiftM_le a 1 _) (lt_of_lt_of_le hp' (by
        unfold mdeg at hd; push_neg at hd; exact hd))
  apply (Φ k).injective
  rw [htr, Φ_shiftBack, Φ_shiftTo, shiftM_shiftM]

end Shift

end Risch.Roots
