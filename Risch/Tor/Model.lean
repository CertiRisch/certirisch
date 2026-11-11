import Risch.Tor.Defs

/-!
# The Weierstrass model and its group law (ADR 0020, U1 and U2)

* **U1** `model_spec`: for a checked cubic `P = c₃x³ + c₂x² + c₁x + c₀`, the model
  `Y² = X³ + c₂X² + c₁c₃X + c₀c₃²` has `Δ = 16 c₃² disc(P) ≠ 0` (`P` is separable:
  `checkCurve_separable`), and `ψ(x, y) = (c₃x, c₃y)` maps the curve's points to the model's.
* **U2** `toPoint_addPt`: on valid points (`O` or nonsingular), `addPt` is Mathlib's addition;
  the stronger `addPt_valid` also keeps validity. Hence `nsmulPt`, `zsmulPt` and `pointS` are
  Mathlib's multiples and sums (`toPoint_nsmulPt`, `toPoint_zsmulPt`).
-/

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Polynomial

/-! ## U1 -/

/-- The cubic `numQ P` as Mathlib's `Cubic`. -/
noncomputable def cubicOf (P : Lvl 0) : Cubic ℚ :=
  ⟨(numQ P).coeff 3, (numQ P).coeff 2, (numQ P).coeff 1, (numQ P).coeff 0⟩

lemma cubicOf_toPoly {P : Lvl 0} (h3 : pdeg P = 3) : (cubicOf P).toPoly = numQ P := by
  rw [pdeg_eq] at h3
  ext n
  rcases n with _ | _ | _ | _ | n
  · exact Cubic.coeff_eq_d
  · exact Cubic.coeff_eq_c
  · exact Cubic.coeff_eq_b
  · exact Cubic.coeff_eq_a
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma model_Δ (P : Lvl 0) :
    (model P).toW.Δ = 16 * (model P).c₃ ^ 2 * (cubicOf P).discr := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Model.toW, model, cubicOf, Cubic.discr, pcoeff_eq]
  ring

/-- **U1 (the model).** For a checked curve of degree 3, the model is an elliptic curve (`Δ ≠ 0`),
and `ψ(x, y) = (c₃x, c₃y)` maps the curve's points over any field of characteristic 0 to the
model's. -/
theorem model_spec {inp : HypInput} {c : TorCert} (h : checkTorCurve inp c = true)
    (F : Type*) [Field F] [CharZero F] :
    (model inp.P).toW.Δ ≠ 0 ∧
    ∀ x y : F, y ^ 2 = Polynomial.eval₂ (algebraMap ℚ F) x ((numQ inp.P)) →
      ((model inp.P).toW.baseChange F).toAffine.Equation
        ((model inp.P).c₃ * x) ((model inp.P).c₃ * y) := by
  simp only [checkTorCurve, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, h3⟩ := h
  have hQ := cubicOf_toPoly h3
  have ha : (cubicOf inp.P).a ≠ 0 := by
    intro h0
    have := Cubic.natDegree_of_a_eq_zero h0
    rw [hQ, ← pdeg_eq, h3] at this
    omega
  refine ⟨?_, ?_⟩
  · rw [model_Δ]
    have hc3 : (model inp.P).c₃ ≠ 0 := by simpa [model, cubicOf, pcoeff_eq] using ha
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc3)) ?_
    let φ := algebraMap ℚ (AlgebraicClosure ℚ)
    rw [Cubic.discr_ne_zero_iff_roots_nodup (φ := φ) ha (IsAlgClosed.splits _), Cubic.map_roots,
      hQ]
    exact nodup_roots (checkCurve_separable hc (AlgebraicClosure ℚ)).1
  · intro x y hy
    rw [← hQ] at hy
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [Cubic.toPoly, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, cubicOf] at hy
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW, model, pcoeff_eq,
      map_zero, map_mul, map_pow, zero_mul, add_zero, eq_ratCast]
    simp only [eq_ratCast] at hy
    linear_combination ((numQ inp.P).coeff 3 : F) ^ 2 * hy

/-! ## U2 -/

section U2

open WeierstrassCurve

variable {d : ℚ} [Fact (¬ IsSquare d)]

/-- A computable point is valid if it is `O` or a nonsingular point of the model over `QF d`. -/
def Valid (M : Model) (P : Pt d) : Prop :=
  ∀ x y, P = some (x, y) → (M.toW.baseChange (QF d)).toAffine.Nonsingular x y

lemma valid_none (M : Model) : Valid M (none : Pt d) := fun _ _ h => by cases h

lemma toPoint_some (M : Model) {x y : QF d} (h : (M.toW.baseChange (QF d)).toAffine.Nonsingular x y) :
    toPoint M (some (x, y)) = .some x y h := by
  simp only [toPoint, mkPt, dite_eq_left h]

lemma toPoint_none (M : Model) : toPoint M (none : Pt d) = 0 := rfl

lemma bc_a₁ (M : Model) : (M.toW.baseChange (QF d)).a₁ = 0 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW]

lemma bc_a₃ (M : Model) : (M.toW.baseChange (QF d)).a₃ = 0 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW]

lemma bc_a₂ (M : Model) : (M.toW.baseChange (QF d)).a₂ = (M.a₂ : QF d) := rfl

lemma bc_a₄ (M : Model) : (M.toW.baseChange (QF d)).a₄ = (M.a₄ : QF d) := rfl

lemma bc_negY (M : Model) (x y : QF d) : (M.toW.baseChange (QF d)).toAffine.negY x y = -y := by
  simp only [Affine.negY, bc_a₁, bc_a₃]; ring

/-- **U2, with validity.** On valid points, `addPt` is valid and is Mathlib's addition. -/
theorem addPt_valid (M : Model) {P Q : Pt d} (hP : Valid M P) (hQ : Valid M Q) :
    Valid M (addPt M P Q) ∧ toPoint M (addPt M P Q) = toPoint M P + toPoint M Q := by
  rcases P with _ | ⟨x₁, y₁⟩
  · exact ⟨hQ, by rw [toPoint_none, zero_add]; rfl⟩
  rcases Q with _ | ⟨x₂, y₂⟩
  · exact ⟨hP, by rw [toPoint_none, add_zero]; rfl⟩
  have h₁ := hP x₁ y₁ rfl
  have h₂ := hQ x₂ y₂ rfl
  rw [toPoint_some M h₁, toPoint_some M h₂]
  set W := M.toW.baseChange (QF d)
  have ha1 : W.toAffine.a₁ = 0 := bc_a₁ M
  have ha3 : W.toAffine.a₃ = 0 := bc_a₃ M
  have ha2 : W.toAffine.a₂ = (M.a₂ : QF d) := rfl
  have ha4 : W.toAffine.a₄ = (M.a₄ : QF d) := rfl
  have hneg : ∀ x y : QF d, W.toAffine.negY x y = -y := bc_negY M
  -- the shape of Mathlib's sum
  have hsum : ∀ (x₃ y₃ : QF d), ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) →
      x₃ = W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) →
      y₃ = W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) →
      Valid M (some (x₃, y₃)) ∧
        toPoint M (some (x₃, y₃)) = Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ := by
    intro x₃ y₃ hxy hx₃ hy₃
    have hn := Affine.nonsingular_add h₁ h₂ hxy
    rw [← hx₃, ← hy₃] at hn
    refine ⟨fun x y h => by cases h; exact hn, ?_⟩
    rw [toPoint_some M hn, Affine.Point.add_some hxy]
    subst hx₃ hy₃; rfl
  simp only [addPt]
  by_cases hx : x₁ = x₂
  · rw [ite_eq_left hx]
    by_cases hy : y₁ + y₂ = 0
    · rw [ite_eq_left hy]
      refine ⟨valid_none M, ?_⟩
      rw [toPoint_none, Affine.Point.add_of_Y_eq hx (by rw [hneg]; linear_combination hy)]
    · rw [ite_eq_right hy]
      have hny : y₁ ≠ W.toAffine.negY x₂ y₂ := by
        rw [hneg]; intro h; exact hy (by linear_combination h)
      have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hny h.2
      have hy2 := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hny
      have hsl : W.toAffine.slope x₁ x₂ y₁ y₂ =
          (3 * x₁ ^ 2 + 2 * (M.a₂ : QF d) * x₁ + (M.a₄ : QF d)) / (2 * y₁) := by
        rw [Affine.slope_of_Y_ne hx hny, hneg]
        simp only [ha1, ha2, ha4, zero_mul, sub_zero]
        congr 1; ring
      apply hsum _ _ hxy
      · simp only [Affine.addX, hsl, ha1, ha2, zero_mul, add_zero]
      · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, hsl, ha1, ha2, ha3,
          zero_mul, add_zero, sub_zero]
        ring
  · rw [ite_eq_right hx]
    have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hx h.1
    have hsl : W.toAffine.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
      rw [Affine.slope_of_X_ne hx]
      rw [← neg_sub x₂ x₁, ← neg_sub y₂ y₁, neg_div_neg_eq]
    apply hsum _ _ hxy
    · simp only [Affine.addX, hsl, ha1, ha2, zero_mul, add_zero]
    · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, hsl, ha1, ha2, ha3,
        zero_mul, add_zero, sub_zero]
      ring

end U2

open Classical in
/-- **U2 (the computable law).** On points of the model, `addPt` is Mathlib's addition. -/
theorem toPoint_addPt {d : ℚ} [Fact (¬ IsSquare d)] (M : Model) (hΔ : M.toW.Δ ≠ 0)
    {P Q : Pt d} (hP : ∀ x y, P = some (x, y) →
      (M.toW.baseChange (QF d)).toAffine.Nonsingular x y)
    (hQ : ∀ x y, Q = some (x, y) → (M.toW.baseChange (QF d)).toAffine.Nonsingular x y) :
    toPoint M (addPt M P Q) = toPoint M P + toPoint M Q := by
  have _ := hΔ
  exact (addPt_valid M hP hQ).2

/-! ## Multiples, negation and the divisor's point -/

section Multiples

open WeierstrassCurve

variable {d : ℚ} [Fact (¬ IsSquare d)]

lemma negPt_valid (M : Model) {P : Pt d} (hP : Valid M P) :
    Valid M (negPt P) ∧ toPoint M (negPt P) = -toPoint M P := by
  rcases P with _ | ⟨x, y⟩
  · exact ⟨valid_none M, by rw [negPt, toPoint_none, neg_zero]⟩
  have h := hP x y rfl
  have h' : (M.toW.baseChange (QF d)).toAffine.Nonsingular x (-y) := by
    rw [← bc_negY M x y]; exact (Affine.nonsingular_neg x y).mpr h
  refine ⟨fun x' y' e => by cases e; exact h', ?_⟩
  simp only [negPt]
  rw [toPoint_some M h', toPoint_some M h, Affine.Point.neg_some]
  simp only [bc_negY]

/-- `nsmulPt` is Mathlib's `k •`, and keeps validity. -/
theorem nsmulPt_valid (M : Model) (k : ℕ) :
    ∀ P : Pt d, Valid M P → Valid M (nsmulPt M P k) ∧ toPoint M (nsmulPt M P k) = k • toPoint M P := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hP
  rcases k with _ | k
  · rw [nsmulPt, zero_nsmul]; exact ⟨valid_none M, rfl⟩
  rw [nsmulPt]
  have hPP := addPt_valid M hP hP
  obtain ⟨hQv, hQe⟩ := ih ((k + 1) / 2) (by omega) _ hPP.1
  rw [hPP.2, ← two_nsmul, ← mul_nsmul'] at hQe
  split_ifs with hev
  · refine ⟨hQv, ?_⟩
    rw [hQe]; congr 1; omega
  · obtain ⟨hv, he⟩ := addPt_valid M hQv hP
    refine ⟨hv, ?_⟩
    rw [he, hQe, ← succ_nsmul]; congr 1; omega

/-- `zsmulPt` is Mathlib's `n •`, and keeps validity. -/
theorem zsmulPt_valid (M : Model) {P : Pt d} (hP : Valid M P) (n : ℤ) :
    Valid M (zsmulPt M P n) ∧ toPoint M (zsmulPt M P n) = n • toPoint M P := by
  unfold zsmulPt
  split_ifs with hn
  · obtain ⟨hv, he⟩ := nsmulPt_valid M n.toNat P hP
    refine ⟨hv, ?_⟩
    rw [he, ← natCast_zsmul, Int.toNat_of_nonneg hn]
  · obtain ⟨hv, he⟩ := nsmulPt_valid M (-n).toNat P hP
    obtain ⟨hv', he'⟩ := negPt_valid M hv
    refine ⟨hv', ?_⟩
    rw [he', he, ← natCast_zsmul, Int.toNat_of_nonneg (by omega), ← neg_zsmul, neg_neg]

/-- The point `ψ(α, β) = (c₃α, c₃β)` of a place. -/
def psiPt (M : Model) (pl : TorPlace d) : Pt d :=
  some ((M.c₃ : QF d) * pl.α, (M.c₃ : QF d) * pl.β)

/-- The fold of `pointS`: valid, and the sum `Σ 2nᵢ·ψᵢ` in Mathlib's group. -/
theorem foldS_valid (M : Model) (L : List (TorPlace d)) (hL : ∀ pl ∈ L, Valid M (psiPt M pl)) :
    ∀ acc : Pt d, Valid M acc →
      Valid M (L.foldl (fun acc pl => addPt M acc (zsmulPt M (psiPt M pl) (2 * pl.n))) acc) ∧
      toPoint M (L.foldl (fun acc pl => addPt M acc (zsmulPt M (psiPt M pl) (2 * pl.n))) acc) =
        toPoint M acc + (L.map fun pl => (2 * pl.n) • toPoint M (psiPt M pl)).sum := by
  induction L with
  | nil => intro acc h; simp [h]
  | cons pl L ih =>
    intro acc hacc
    have hpl := hL pl (List.mem_cons_self ..)
    obtain ⟨hz, hze⟩ := zsmulPt_valid M hpl (2 * pl.n)
    obtain ⟨ha, hae⟩ := addPt_valid M hacc hz
    obtain ⟨hv, he⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ ha
    refine ⟨hv, ?_⟩
    rw [List.foldl_cons, he, hae, hze, List.map_cons, List.sum_cons, add_assoc]

end Multiples

/-! ## The divisor's point of a checked certificate -/

lemma list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma evNum_eq {d : ℚ} (g : Lvl 0) (a : QF d) :
    evNum g a = Polynomial.eval₂ (algebraMap ℚ (QF d)) a (numQ g) := by
  rw [evNum, list_sum_range, eval₂_eq_sum_range, ← pdeg_eq]
  simp only [pcoeff_eq]; rfl

/-- A checked certificate's places give valid points `ψ(αᵢ, βᵢ)` (U1 and `Δ ≠ 0`). -/
theorem psiPt_valid {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) :
    haveI := checkTor_fact h
    ∀ pl ∈ c.places, Valid (model inp.P) (psiPt (model inp.P) pl) := by
  have := checkTor_fact h
  intro pl hpl x y e
  have hc : checkTorCurve inp c = true := by
    simp only [checkTor, Bool.and_eq_true] at h; exact h.1.1.1
  have hdv : checkDivisor inp c = true := by
    simp only [checkTor, Bool.and_eq_true] at h; exact h.1.2
  simp only [checkDivisor, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdv
  have hβ := (hdv.2 pl hpl).1.2
  obtain ⟨hΔ, heq⟩ := model_spec hc (QF c.d)
  have he := heq pl.α pl.β (by rw [hβ, evNum_eq])
  simp only [psiPt, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have : ((model inp.P).toW.baseChange (QF c.d)).IsElliptic := ⟨by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (isUnit_iff_ne_zero.mpr hΔ).map _⟩
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by exact_mod_cast he)

/-- A checked certificate's `S` is valid, and `S = Σ 2nᵢ·ψ(αᵢ, βᵢ)` in Mathlib's group. -/
theorem pointS_valid {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) :
    haveI := checkTor_fact h
    Valid (model inp.P) (pointS inp c) ∧
      toPoint (model inp.P) (pointS inp c) =
        (c.places.map fun pl => (2 * pl.n) • toPoint (model inp.P) (psiPt (model inp.P) pl)).sum := by
  have := checkTor_fact h
  obtain ⟨hv, he⟩ := foldS_valid (model inp.P) c.places (psiPt_valid h) none (valid_none _)
  exact ⟨hv, by rw [toPoint_none, zero_add] at he; exact he⟩

end Risch.Tor
