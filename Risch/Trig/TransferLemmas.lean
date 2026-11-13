import Risch.Trig.Run

/-!
# Trig descent: lemmas for S2 (ADR 0022, stage S2)

Proof support for `toTrig_sound` (`Risch/Trig/Transfer.lean`). Not signed off (proof support).

* **Transcendence from a nonzero derivative:** with constants read by `τ`, `y′ ≠ 0` makes `y`
  transcendental over `τ`'s image (`eval₂_ne_zero_of_deriv`: the minimal-degree argument, by
  differentiating `p(y) = 0`), so `x ↦ y` is a ring hom `evK τ y` out of `K(x)`.
* `E (k • a) = (E a) ^ k` on `S.A`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route Polynomial
open scoped Differential

variable {L : Type u} [Field L] [Differential L]

/-! ## Transcendence from a nonzero derivative -/

section Trans

variable {F : Type} [Field F]

/-- The chain rule for a polynomial with constant coefficients. -/
theorem deriv_eval₂ (τ : F →+* L) (hτ : ∀ c, (τ c)′ = 0) (y : L) (p : F[X]) :
    (p.eval₂ τ y)′ = (derivative p).eval₂ τ y * y′ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, derivative_add, eval₂_add, add_mul]
  | monomial n a =>
    rw [derivative_monomial, eval₂_monomial, eval₂_monomial, Derivation.leibniz, hτ,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

/-- **Transcendence:** in characteristic `0`, if `y′ ≠ 0` and `τ` lands in the constants, no
nonzero polynomial over `F` vanishes at `y` through `τ`. -/
theorem eval₂_ne_zero_of_deriv [CharZero F] (τ : F →+* L) (hτ : ∀ c, (τ c)′ = 0) {y : L}
    (hy : y′ ≠ 0) : ∀ p : F[X], p ≠ 0 → p.eval₂ τ y ≠ 0 := by
  intro p
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  intro hp h0
  by_cases hn : n = 0
  · have hp0 := eq_C_of_natDegree_eq_zero (h.trans hn)
    rw [hp0, eval₂_C] at h0
    have hc : p.coeff 0 = 0 := τ.injective (h0.trans (map_zero τ).symm)
    rw [hc, map_zero] at hp0
    exact hp hp0
  · have hn' : p.natDegree ≠ 0 := h ▸ hn
    have hd := natDegree_derivative_lt hn'
    have hd0 : derivative p ≠ 0 := derivative_ne_zero.mpr hn'
    refine ih _ (h ▸ hd) (derivative p) rfl hd0 ?_
    have h1 : (p.eval₂ τ y)′ = 0 := by rw [h0, map_zero]
    rw [deriv_eval₂ τ hτ] at h1
    exact (mul_eq_zero.mp h1).resolve_right hy

/-- `F(x) → L`, `x ↦ y`, for `y` transcendental over `τ`'s image. -/
noncomputable def evRF (τ : F →+* L) (y : L) (h : ∀ p : F[X], p ≠ 0 → p.eval₂ τ y ≠ 0) :
    RatFunc F →+* L :=
  RatFunc.liftRingHom (eval₂RingHom τ y) fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, coe_eval₂RingHom] at hp ⊢
    exact h p hp

variable (τ : F →+* L) (y : L) (h : ∀ p : F[X], p ≠ 0 → p.eval₂ τ y ≠ 0)

lemma evRF_algebraMap (p : F[X]) : evRF τ y h (algebraMap F[X] (RatFunc F) p) = p.eval₂ τ y := by
  rw [evRF, ← div_one (algebraMap F[X] (RatFunc F) p), ← map_one (algebraMap F[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma evRF_div (p q : F[X]) :
    evRF τ y h (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      p.eval₂ τ y / q.eval₂ τ y := by
  rw [evRF, RatFunc.liftRingHom_apply_div]
  rfl

lemma evRF_C (c : F) : evRF τ y h (RatFunc.C c) = τ c := by
  rw [← RatFunc.algebraMap_C, evRF_algebraMap, eval₂_C]

lemma evRF_X : evRF τ y h RatFunc.X = y := by
  rw [← RatFunc.algebraMap_X, evRF_algebraMap, eval₂_X]

lemma evRF_comp_algebraMap : (evRF τ y h).comp (algebraMap F (RatFunc F)) = τ := by
  ext c
  rw [RingHom.comp_apply, RatFunc.algebraMap_eq_C, evRF_C]

variable [DecidableEq F] [CharZero F]

/-- `F(x) → L`, `x ↦ y`, on the executable level `0`. -/
noncomputable def evK : LvlK F 0 →+* L := (evRF τ y h).comp toRK

lemma evK_const (c : F) : evK τ y h (LvlK.const c) = τ c := by
  rw [evK, RingHom.comp_apply, toRK_const, evRF_C]

lemma evK_x : evK τ y h (LvlK.x 0) = y := by
  rw [evK, RingHom.comp_apply, toRK_x, evRF_X]

lemma evK_eq (g : LvlK F 0) :
    evK τ y h g = ((show Frac F from g).1.num : F[X]).eval₂ τ y /
      ((show Frac F from g).1.den : F[X]).eval₂ τ y := by
  rw [evK, RingHom.comp_apply, toRK_eq, evRF_div]

lemma evK_eval₂ (p : Poly F) (z : LvlK F 0) :
    evK τ y h (p.eval₂ (Frac.C : F →+* Frac F) z) = (p : F[X]).eval₂ τ (evK τ y h z) := by
  rw [evK, RingHom.comp_apply, toRK_eval₂, aeval_def, hom_eval₂, evRF_comp_algebraMap]
  rfl

include h in
/-- The reduced denominator does not vanish at `y`. -/
lemma den_eval₂_ne_zero (g : LvlK F 0) : ((show Frac F from g).1.den : F[X]).eval₂ τ y ≠ 0 :=
  h _ (by
    intro h0
    apply (show Frac F from g).1.den_ne_zero
    exact (CompPoly.CPolynomial.toPoly_eq_zero_iff _).mp h0)

end Trans

/-! ## `E` on integer multiples -/

theorem E_zsmul (S : ExpLog L) {a : L} (ha : a ∈ S.A) (k : ℤ) : S.E (k • a) = S.E a ^ k := by
  have hnat : ∀ n : ℕ, S.E (n • a) = S.E a ^ n := by
    intro n
    induction n with
    | zero => rw [zero_smul, pow_zero, S.E_zero]
    | succ n ih => rw [succ_nsmul, S.E_add _ (S.A.nsmul_mem ha n) _ ha, ih, pow_succ]
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, hnat, zpow_natCast]
  | negSucc n =>
    rw [negSucc_zsmul, zpow_negSucc, ← hnat]
    exact eq_inv_of_mul_eq_one_left (S.E_neg_mul (S.A.nsmul_mem ha _))

/-! ## The syntactic parts: subterms, `linK`, nodes, `chooseQ` -/

section Syntax

variable {K : Type} [Field K] [DecidableEq K]

lemma ExprK.mem_ins' {s e : ExprK K} {acc : List (ExprK K)} (h : s ∈ ExprK.ins e acc) :
    s ∈ acc ∨ s = e := by
  unfold ExprK.ins at h
  split_ifs at h
  · exact Or.inl h
  · simpa using h

lemma ExprK.mem_post_defined (σ : K →+* L) (S : ExpLog L) (X : L) {s : ExprK K} (e : ExprK K) :
    ∀ acc, s ∈ e.post acc → s ∈ acc ∨ (e.Defined σ S X → s.Defined σ S X) := by
  induction e with
  | x => intro acc h; rcases ExprK.mem_ins' h with h | rfl <;> simp_all
  | cst c => intro acc h; rcases ExprK.mem_ins' h with h | rfl <;> simp_all
  | add a b iha ihb =>
    intro acc h
    rcases ExprK.mem_ins' h with h | rfl
    · rcases ihb _ h with h | h
      · rcases iha _ h with h | h
        · exact Or.inl h
        · exact Or.inr fun hd => h hd.1
      · exact Or.inr fun hd => h hd.2
    · exact Or.inr id
  | mul a b iha ihb =>
    intro acc h
    rcases ExprK.mem_ins' h with h | rfl
    · rcases ihb _ h with h | h
      · rcases iha _ h with h | h
        · exact Or.inl h
        · exact Or.inr fun hd => h hd.1
      · exact Or.inr fun hd => h hd.2
    · exact Or.inr id
  | neg a ih =>
    intro acc h
    rcases ExprK.mem_ins' h with h | rfl
    · rcases ih _ h with h | h
      · exact Or.inl h
      · exact Or.inr fun hd => h hd
    · exact Or.inr id
  | inv a ih =>
    intro acc h
    rcases ExprK.mem_ins' h with h | rfl
    · rcases ih _ h with h | h
      · exact Or.inl h
      · exact Or.inr fun hd => h hd.1
    · exact Or.inr id
  | zpow a k ih =>
    intro acc h
    rcases ExprK.mem_ins' h with h | rfl
    · rcases ih _ h with h | h
      · exact Or.inl h
      · exact Or.inr fun hd => h hd.1
    · exact Or.inr id
  | exp a ih =>
    intro acc h
    rcases ExprK.mem_ins' h with h | rfl
    · rcases ih _ h with h | h
      · exact Or.inl h
      · exact Or.inr fun hd => h hd.1
    · exact Or.inr id
  | log a ih =>
    intro acc h
    rcases ExprK.mem_ins' h with h | rfl
    · rcases ih _ h with h | h
      · exact Or.inl h
      · exact Or.inr fun hd => h hd.1
    · exact Or.inr id

/-- Every subterm of a defined expression is defined. -/
theorem ExprK.defined_of_mem_subterms {σ : K →+* L} {S : ExpLog L} {X : L} {e s : ExprK K}
    (hs : s ∈ e.subterms) (he : e.Defined σ S X) : s.Defined σ S X := by
  rcases ExprK.mem_post_defined σ S X e [] hs with h | h
  · simp at h
  · exact h he

end Syntax

/-- **`linK` is sound:** `a·x + b`. -/
theorem linK_eval (σ : QI →+* L) (S : ExpLog L) (X : L) :
    ∀ (e : ExprK QI) (c b : QI), linK e = some (c, b) → e.eval σ S X = σ c * X + σ b := by
  intro e
  induction e with
  | x => intro c b h; simp [linK] at h; obtain ⟨rfl, rfl⟩ := h; simp [ExprK.eval]
  | cst c => intro c' b h; simp [linK] at h; obtain ⟨rfl, rfl⟩ := h; simp [ExprK.eval]
  | add a b iha ihb =>
    intro c d h
    rcases ha : linK a with _ | ⟨a₁, b₁⟩ <;> rcases hb : linK b with _ | ⟨a₂, b₂⟩ <;>
      simp [linK, ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ExprK.eval, iha _ _ ha, ihb _ _ hb, map_add]
    ring
  | mul a b iha ihb =>
    intro c d h
    rcases ha : linK a with _ | ⟨a₁, b₁⟩ <;> rcases hb : linK b with _ | ⟨a₂, b₂⟩ <;>
      simp [linK, ha, hb] at h
    simp only [ExprK.eval, iha _ _ ha, ihb _ _ hb]
    split_ifs at h with h1 h2
    · simp at h; obtain ⟨rfl, rfl⟩ := h; subst h1; simp only [map_mul, map_zero]; ring
    · simp at h; obtain ⟨rfl, rfl⟩ := h; subst h2; simp only [map_mul, map_zero]; ring
  | neg a ih =>
    intro c d h
    rcases ha : linK a with _ | ⟨a₁, b₁⟩ <;> simp [linK, ha] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ExprK.eval, ih _ _ ha, map_neg]
    ring
  | inv a ih =>
    intro c d h
    rcases ha : linK a with _ | ⟨a₁, b₁⟩ <;> simp [linK, ha] at h
    obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := h
    simp [ExprK.eval, ih _ _ ha, map_inv₀]
  | zpow a k ih => intro c d h; simp [linK] at h
  | exp a ih => intro c d h; simp [linK] at h
  | log a ih => intro c d h; simp [linK] at h

lemma iota_mul_rat (r : ℚ) : ι * (r : QI) = ⟨0, r⟩ := by
  ext <;> simp [ι, QF.ω]

/-- A trig node: `exp(i·r·x)`. -/
lemma trigNode?_spec {s : ExprK QI} {r : ℚ} (h : trigNode? s = some r) :
    ∃ a, s = .exp a ∧ linK a = some (ι * (r : QI), 0) ∧ r ≠ 0 := by
  match s, h with
  | .exp a, h =>
    rcases ha : linK a with _ | ⟨c, b⟩ <;> simp [trigNode?, ha] at h
    obtain ⟨⟨rfl, hre, him⟩, rfl⟩ := h
    refine ⟨a, rfl, ?_, him⟩
    rw [ha, iota_mul_rat]
    congr
    ext <;> simp [hre]

/-- A radical node: `exp(c·log A)` (either order). -/
lemma radNodeK?_spec {s a : ExprK QI} {c : ℚ} (h : radNodeK? s = some (c, a)) :
    s = .exp (.mul (.cst (c : QI)) (.log a)) ∨ s = .exp (.mul (.log a) (.cst (c : QI))) := by
  unfold radNodeK? at h
  split at h
  · split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left
    congr
    ext <;> simp [hc.1]
  · split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    right
    congr
    ext <;> simp [hc.1]
  · simp at h

lemma foldl_mem {g : Option ℚ → ℚ → Option ℚ} (hg : ∀ acc x, g acc x = acc ∨ g acc x = some x)
    {q : ℚ} : ∀ (l : List ℚ) (acc : Option ℚ), l.foldl g acc = some q → acc = some q ∨ q ∈ l := by
  intro l
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons x l ih =>
    intro acc h
    rcases ih _ h with h | h
    · rcases hg acc x with h' | h'
      · exact Or.inl (h' ▸ h)
      · rw [h'] at h; cases h; exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- `chooseQ` returns one of the exponents, and it divides them all. -/
theorem chooseQ_spec {rs : List ℚ} {q : ℚ} (h : chooseQ rs = some q) :
    q ∈ rs ∧ ∀ r ∈ rs, (r / q).den = 1 := by
  unfold chooseQ at h
  rcases foldl_mem (fun acc x => by
      rcases acc with _ | p
      · exact Or.inr rfl
      · simp only
        split_ifs <;> simp) _ _ h with h | h
  · simp at h
  · rw [List.mem_filter] at h
    refine ⟨h.1, fun r hr => ?_⟩
    have := List.all_eq_true.mp h.2 r hr
    simpa using this

/-! ## The generator `u` and the point `t` -/

lemma iota_mul_iota : ι * ι = -1 := by
  ext <;> simp [ι, QF.ω]

section Mobius

variable (σ : QI →+* L) (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) {q : ℚ}

include σ in
lemma charZero_of_sigma : CharZero L := charZero_of_injective_ringHom σ.injective

lemma sigma_iota_sq : σ ι * σ ι = -1 := by rw [← map_mul, iota_mul_iota, map_neg, map_one]

lemma sigma_iota_mul (q : ℚ) : σ (ι * (q : QI)) = σ ι * (q : L) := by rw [map_mul, map_ratCast]

include hσ hX in
lemma uOf_deriv (hA : σ (ι * (q : QI)) * X ∈ S.A) :
    (uOf σ S X q)′ = σ ι * (q : L) * uOf σ S X q := by
  rw [uOf, S.deriv_E _ hA, Derivation.leibniz, hσ, hX, sigma_iota_mul]
  simp

include hσ hX in
/-- `u ≠ 0`, `u + 1 ≠ 0`, `t′ = (q/2)(1 + t²) ≠ 0`, and `u = (1 + i·t)/(1 − i·t)`. -/
theorem uOf_tOf (hq : q ≠ 0) (hA : σ (ι * (q : QI)) * X ∈ S.A) :
    let u := uOf σ S X q
    let t := tOf σ u
    u ≠ 0 ∧ u + 1 ≠ 0 ∧ t′ = ((q / 2 : ℚ) : L) * (1 + t ^ 2) ∧ t′ ≠ 0 ∧
      1 + t ^ 2 ≠ 0 ∧ 1 - σ ι * t ≠ 0 ∧ u = (1 + σ ι * t) / (1 - σ ι * t) := by
  intro u t
  have _ : CharZero L := charZero_of_sigma σ
  have hu0 : u ≠ 0 := S.P_ne_zero _ (S.E_mem _ hA)
  have hj := sigma_iota_sq σ
  have hj0 : σ ι ≠ 0 := by
    intro h; rw [h, zero_mul] at hj; exact zero_ne_one (by linear_combination -hj)
  have hq' : (q : L) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hu' : u′ = σ ι * (q : L) * u := uOf_deriv σ hσ S X hX hA
  have hu1 : u + 1 ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination h
    have h2 : u′ = 0 := by rw [this, map_neg, Derivation.map_one_eq_zero, neg_zero]
    rw [hu'] at h2
    exact mul_ne_zero (mul_ne_zero hj0 hq') hu0 h2
  have ht' : t′ = 2 * (q : L) * u / (u + 1) ^ 2 := by
    change (-(σ ι) * (u - 1) / (u + 1))′ = _
    rw [Derivation.leibniz_div, Derivation.leibniz, map_neg, hσ, map_sub,
      Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero, hu']
    simp only [smul_eq_mul]
    field_simp
    linear_combination (-2 * u * q) * hj
  have h1t : 1 + t ^ 2 = 4 * u / (u + 1) ^ 2 := by
    change 1 + (-(σ ι) * (u - 1) / (u + 1)) ^ 2 = _
    field_simp
    linear_combination (u - 1) ^ 2 * hj
  have hden : 1 - σ ι * t = 2 / (u + 1) := by
    change 1 - σ ι * (-(σ ι) * (u - 1) / (u + 1)) = _
    field_simp
    linear_combination (u - 1) * hj
  have hnum : 1 + σ ι * t = 2 * u / (u + 1) := by
    change 1 + σ ι * (-(σ ι) * (u - 1) / (u + 1)) = _
    field_simp
    linear_combination -(u - 1) * hj
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  refine ⟨hu0, hu1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht', h1t]; push_cast; field_simp; ring
  · rw [ht']; exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hq') hu0) (pow_ne_zero _ hu1)
  · rw [h1t]; exact div_ne_zero (mul_ne_zero (by norm_num) hu0) (pow_ne_zero _ hu1)
  · rw [hden]; exact div_ne_zero h2 hu1
  · rw [hnum, hden]; field_simp

end Mobius

end Risch.Trig
