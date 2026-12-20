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

lemma evK_eval₂_x (p : Poly F) :
    evK τ y h (p.eval₂ (Frac.C : F →+* Frac F) (LvlK.x 0 : LvlK F 0)) = (p : F[X]).eval₂ τ y := by
  rw [evK_eval₂, evK_x]

/-- `evK` on a quotient written in `Frac F`. -/
lemma evK_div_frac (a b : Frac F) :
    evK τ y h (a / b : Frac F) = evK τ y h a / evK τ y h b := map_div₀ (evK τ y h) a b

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

/-! ### T2-gcd: the rational gcd, S-T2a, S-T2b (ADR 0022 amendment, signed off 2026-12-19) -/

lemma ratGcd_eq_cross (a b : ℚ) : a = ((a.num * b.den : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) := by
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  push_cast
  rw [mul_div_mul_right _ _ hb]
  exact (Rat.num_div_den a).symm

lemma ratGcd_nonneg (a b : ℚ) : 0 ≤ ratGcd a b := by
  unfold ratGcd; positivity

/-- `a` is an integer multiple of `ratGcd a b`. -/
lemma ratGcd_dvd_left (a b : ℚ) : a ∈ AddSubgroup.zmultiples (ratGcd a b) := by
  obtain ⟨k, hk⟩ := Int.gcd_dvd_left (a.num * b.den) (b.num * a.den)
  refine ⟨k, ?_⟩
  show k • ratGcd a b = a
  rw [zsmul_eq_mul]
  conv_rhs => rw [ratGcd_eq_cross a b]
  unfold ratGcd
  generalize Int.gcd (a.num * b.den) (b.num * a.den) = G at hk ⊢
  rw [hk]; push_cast; ring

lemma ratGcd_comm (a b : ℚ) : ratGcd a b = ratGcd b a := by
  unfold ratGcd; rw [Int.gcd_comm, Nat.mul_comm]

lemma ratGcd_dvd_right (a b : ℚ) : b ∈ AddSubgroup.zmultiples (ratGcd a b) := by
  rw [ratGcd_comm]; exact ratGcd_dvd_left b a

/-- Bézout: `ratGcd a b` is an integer combination of `a` and `b`. -/
lemma ratGcd_mem {H : AddSubgroup ℚ} {a b : ℚ} (ha : a ∈ H) (hb : b ∈ H) : ratGcd a b ∈ H := by
  have hbz := Int.gcd_eq_gcd_ab (a.num * b.den) (b.num * a.den)
  have e : ratGcd a b = (Int.gcdA (a.num * b.den) (b.num * a.den)) • a +
      (Int.gcdB (a.num * b.den) (b.num * a.den)) • b := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    unfold ratGcd
    have hab : ((a.den * b.den : ℕ) : ℚ) ≠ 0 := by
      have := a.den_nz; have := b.den_nz; positivity
    rw [div_eq_iff hab]
    have h1 : ((Int.gcd (a.num * b.den) (b.num * a.den) : ℕ) : ℚ) =
        (((a.num * b.den) * Int.gcdA (a.num * b.den) (b.num * a.den) +
          (b.num * a.den) * Int.gcdB (a.num * b.den) (b.num * a.den) : ℤ) : ℚ) := by
      rw [← hbz]; push_cast; rfl
    rw [h1]
    have ea := ratGcd_eq_cross a b
    have eb := ratGcd_eq_cross b a
    rw [Nat.mul_comm b.den a.den] at eb
    rw [eq_div_iff hab] at ea eb
    push_cast at ea eb ⊢
    linear_combination (-(↑(Int.gcdA (a.num * ↑b.den) (b.num * ↑a.den)) : ℚ)) * ea +
      (-(↑(Int.gcdB (a.num * ↑b.den) (b.num * ↑a.den)) : ℚ)) * eb
  rw [e]
  exact H.add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)

/-! ### the fold -/

lemma zmultiples_trans {x g h : ℚ} (hx : x ∈ AddSubgroup.zmultiples g) (hg : g ∈ AddSubgroup.zmultiples h) :
    x ∈ AddSubgroup.zmultiples h :=
  (AddSubgroup.zmultiples_le_of_mem hg) hx

lemma ratGcd_fold_spec : ∀ (l : List ℚ) (g0 : ℚ),
    0 ≤ g0 → (0 ≤ l.foldl ratGcd g0) ∧
    (g0 ∈ AddSubgroup.zmultiples (l.foldl ratGcd g0)) ∧
    (∀ r ∈ l, r ∈ AddSubgroup.zmultiples (l.foldl ratGcd g0)) ∧
    (∀ H : AddSubgroup ℚ, g0 ∈ H → (∀ r ∈ l, r ∈ H) → l.foldl ratGcd g0 ∈ H) := by
  intro l
  induction l with
  | nil => intro g0 h0; simp [h0]
  | cons x l ih =>
    intro g0 _
    obtain ⟨h1, h2, h3, h4⟩ := ih (ratGcd g0 x) (ratGcd_nonneg _ _)
    simp only [List.foldl_cons]
    refine ⟨h1, zmultiples_trans (ratGcd_dvd_left _ _) h2, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact zmultiples_trans (ratGcd_dvd_right _ _) h2
      · exact h3 r hr
    · intro H hg hl
      exact h4 H (ratGcd_mem hg (hl x List.mem_cons_self)) (fun r hr => hl r (List.mem_cons_of_mem _ hr))

/-! ### S-T2a -/

lemma den_one_of_mem_zmultiples {r q : ℚ} (hq : q ≠ 0) (h : r ∈ AddSubgroup.zmultiples q) : (r / q).den = 1 := by
  obtain ⟨n, rfl⟩ := h
  change (n • q / q).den = 1
  rw [zsmul_eq_mul, mul_div_assoc, div_self hq, mul_one]
  exact Rat.den_intCast n

/-- **S-T2a** (ADR 0022 amendment T2-gcd, signed off 2026-12-19; replaces the former `q ∈ rs`): `q` is
nonzero, an integer combination of the exponents, and divides each of them. -/
theorem chooseQ_spec {rs : List ℚ} {q : ℚ} (h : chooseQ rs = some q) :
    q ≠ 0 ∧ q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs} ∧ ∀ r ∈ rs, (r / q).den = 1 := by
  unfold chooseQ at h
  dsimp only at h
  obtain ⟨-, -, hdiv, hmem⟩ := ratGcd_fold_spec rs 0 le_rfl
  set g := rs.foldl ratGcd 0 with hg
  split_ifs at h with hg0
  split at h
  · simp at h
  · rename_i m _
    simp only [Option.some.injEq] at h
    subst h
    have hgq : g ∈ AddSubgroup.closure {r : ℚ | r ∈ rs} :=
      hmem _ (AddSubgroup.zero_mem _) (fun r hr => AddSubgroup.subset_closure hr)
    refine ⟨by split_ifs <;> simp [hg0], ?_, ?_⟩
    · split_ifs
      · exact AddSubgroup.neg_mem _ hgq
      · exact hgq
    · intro r hr
      have := hdiv r hr
      split_ifs
      · refine den_one_of_mem_zmultiples (neg_ne_zero.mpr hg0) ?_
        rw [← AddSubgroup.zmultiples_neg] at this
        · exact this
      · exact den_one_of_mem_zmultiples hg0 this

/-- **S-T2b** (ADR 0022 amendment T2-gcd): `e^{iqx}` is reached as an integer combination of the nodes' exponents:
`r ↦ σ(ι·r)·X` is additive and `S.A` is an `AddSubgroup`. -/
theorem sigma_mul_mem_of_closure {L : Type*} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L)
    {rs : List ℚ} (h : ∀ r ∈ rs, σ (ι * (r : QI)) * X ∈ S.A)
    {q : ℚ} (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs}) :
    σ (ι * (q : QI)) * X ∈ S.A := by
  let f : ℚ →+ L :=
    { toFun := fun r => σ (ι * (r : QI)) * X
      map_zero' := by simp
      map_add' := fun a b => by push_cast; rw [mul_add, map_add, add_mul] }
  have : AddSubgroup.closure {r : ℚ | r ∈ rs} ≤ S.A.comap f :=
    (AddSubgroup.closure_le _).mpr fun r hr => h r hr
  exact this hq

/-- **S-T2b, NLM's twin** (ADR 0022 amendment T2-gcd; `θ = E(qX)`, ADR 0028). -/
theorem ratCast_mul_mem_of_closure {L : Type*} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)
    {rs : List ℚ} (h : ∀ r ∈ rs, (r : L) * X ∈ S.A)
    {q : ℚ} (hq : q ∈ AddSubgroup.closure {r : ℚ | r ∈ rs}) :
    (q : L) * X ∈ S.A := by
  let f : ℚ →+ L :=
    { toFun := fun r => (r : L) * X
      map_zero' := by simp
      map_add' := fun a b => by push_cast; rw [add_mul] }
  have : AddSubgroup.closure {r : ℚ | r ∈ rs} ≤ S.A.comap f :=
    (AddSubgroup.closure_le _).mpr fun r hr => h r hr
  exact this hq

/-! ## The generator `u` and the point `t` -/

lemma iota_mul_iota : ι * ι = -1 := by
  ext <;> simp [ι, QF.ω]

section Mobius

variable (σ : QI →+* L) (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) {q : ℚ}

include σ in
lemma charZero_of_sigma : CharZero L := charZero_of_injective_ringHom σ.injective

lemma sigma_iota_sq : σ ι * σ ι = -1 := by rw [← map_mul, iota_mul_iota, map_neg, map_one]

lemma sigma_iota_mul (q : ℚ) : σ (ι * (q : QI)) = σ ι * (q : L) := by rw [map_mul, map_ratCast]

lemma sigma_iota_ne_zero : σ ι ≠ 0 := fun h => by
  have hj := sigma_iota_sq σ
  rw [h, zero_mul] at hj
  exact zero_ne_one (by linear_combination -hj)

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

/-! ## Sums of terms `Σ φ(c)·w(γ)` -/

section Sums

variable (φ : LvlK QI 0 →+* L) (w : ℚ → L) (G : ℚ → Prop)

/-- The value of a sum of terms: `Σ φ(c)·w(γ)`. -/
def tval (s : List Term) : L := (s.map fun p => φ p.2 * w p.1).sum

/-- Every key is good, and the keys are distinct. -/
def TOk (s : List Term) : Prop := (∀ p ∈ s, G p.1) ∧ (s.map Prod.fst).Nodup

variable {φ w G}

@[simp] lemma tval_nil : tval φ w [] = 0 := rfl

@[simp] lemma tval_cons (a : Term) (s : List Term) :
    tval φ w (a :: s) = φ a.2 * w a.1 + tval φ w s := by
  simp [tval]

@[simp] lemma tval_append (s t : List Term) : tval φ w (s ++ t) = tval φ w s + tval φ w t := by
  simp [tval]

lemma tval_neg (s : List Term) :
    tval φ w (s.map fun t => (t.1, -t.2)) = -tval φ w s := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.map_cons, tval_cons, tval_cons, ih, map_neg]; ring

lemma tval_filter_ne_zero (s : List Term) : tval φ w (s.filter (·.2 ≠ 0)) = tval φ w s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases ha : a.2 = 0
    · rw [List.filter_cons_of_neg (by simp [ha]), ih, tval_cons, ha, map_zero, zero_mul, zero_add]
    · rw [List.filter_cons_of_pos (by simp [ha]), tval_cons, tval_cons, ih]

lemma tval_split (s : List Term) (hs : (s.map Prod.fst).Nodup) (p : Term) (hp : p ∈ s) :
    tval φ w s = tval φ w (s.filter (·.1 ≠ p.1)) + φ p.2 * w p.1 := by
  induction s with
  | nil => simp at hp
  | cons a s ih =>
    rw [List.map_cons, List.nodup_cons] at hs
    by_cases ha : a.1 = p.1
    · have hpa : p = a := by
        rcases List.mem_cons.mp hp with h | h
        · exact h
        · exact absurd (ha ▸ List.mem_map_of_mem h : a.1 ∈ s.map Prod.fst) hs.1
      subst hpa
      have hf : s.filter (·.1 ≠ p.1) = s := by
        rw [List.filter_eq_self]
        intro b hb
        have : b.1 ≠ p.1 := fun h => hs.1 (h ▸ List.mem_map_of_mem hb)
        simpa using this
      rw [List.filter_cons_of_neg (by simp), hf, tval_cons, add_comm]
    · have hps : p ∈ s := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd (h ▸ rfl) ha
        · exact h
      rw [List.filter_cons_of_pos (by simpa using ha), tval_cons, tval_cons, ih hs.2 hps]
      ring

lemma map_fst_filter_nodup (s : List Term) (f : Term → Bool) (hs : (s.map Prod.fst).Nodup) :
    ((s.filter f).map Prod.fst).Nodup :=
  hs.sublist (List.filter_sublist.map Prod.fst)

lemma addTerm_spec (s : List Term) (t : Term) (hs : TOk G s) (ht : G t.1) :
    TOk G (addTerm s t) ∧ tval φ w (addTerm s t) = tval φ w s + φ t.2 * w t.1 := by
  unfold addTerm
  split
  · rename_i p hp
    have hps : p ∈ s := List.mem_of_find?_eq_some hp
    have hpt : p.1 = t.1 := by simpa using List.find?_some hp
    refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
    · rw [List.mem_filter, List.mem_append, List.mem_filter, List.mem_singleton] at hx
      rcases hx.1 with h | rfl
      · exact hs.1 x h.1
      · exact ht
    · refine map_fst_filter_nodup _ _ ?_
      rw [List.map_append, List.nodup_append]
      refine ⟨map_fst_filter_nodup _ _ hs.2, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      simpa using (List.mem_filter.mp hx).2
    · rw [tval_filter_ne_zero, tval_append, tval_split s hs.2 p hps, hpt]
      simp only [tval_cons, tval_nil, map_add]
      ring
  · rename_i hp
    split_ifs with h0
    · refine ⟨hs, ?_⟩
      rw [h0, map_zero, zero_mul, add_zero]
    · refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
      · rcases List.mem_append.mp hx with h | h
        · exact hs.1 x h
        · rw [List.mem_singleton.mp h]; exact ht
      · rw [List.map_append, List.nodup_append]
        refine ⟨hs.2, List.nodup_singleton _, ?_⟩
        intro a ha b hb
        rw [List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        have := List.find?_eq_none.mp hp x hx
        simpa using this
      · simp

lemma addSum_spec : ∀ (t s : List Term), TOk G s → (∀ p ∈ t, G p.1) →
    TOk G (addSum s t) ∧ tval φ w (addSum s t) = tval φ w s + tval φ w t := by
  intro t
  induction t with
  | nil => intro s hs _; exact ⟨hs, by simp [addSum]⟩
  | cons a t ih =>
    intro s hs ht
    obtain ⟨h1, h2⟩ := addTerm_spec (φ := φ) (w := w) s a hs (ht a (List.mem_cons_self ..))
    obtain ⟨h3, h4⟩ := ih (addTerm s a) h1 (fun p hp => ht p (List.mem_cons_of_mem _ hp))
    refine ⟨h3, ?_⟩
    change tval φ w (addSum (addTerm s a) t) = _
    rw [h4, h2, tval_cons]
    ring

variable (hw : ∀ a b, G a → G b → w (a + b) = w a * w b) (hG : ∀ a b, G a → G b → G (a + b))
include hw hG

lemma mulSum_inner (a : Term) (ha : G a.1) : ∀ (t acc : List Term), TOk G acc →
    (∀ b ∈ t, G b.1) →
    TOk G (t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) ∧
    tval φ w (t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) =
      tval φ w acc + φ a.2 * w a.1 * tval φ w t := by
  intro t
  induction t with
  | nil => intro acc hacc _; exact ⟨hacc, by simp⟩
  | cons b t ih =>
    intro acc hacc ht
    have hb := ht b (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := addTerm_spec (φ := φ) (w := w) acc (a.1 + b.1, a.2 * b.2) hacc
      (hG _ _ ha hb)
    obtain ⟨h3, h4⟩ := ih _ h1 (fun p hp => ht p (List.mem_cons_of_mem _ hp))
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, tval_cons, hw _ _ ha hb, map_mul]
    ring

lemma mulSum_outer (t : List Term) (ht : ∀ b ∈ t, G b.1) : ∀ (s acc : List Term), TOk G acc →
    (∀ a ∈ s, G a.1) →
    TOk G (s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc)
      acc) ∧
    tval φ w (s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc)
      acc) = tval φ w acc + tval φ w s * tval φ w t := by
  intro s
  induction s with
  | nil => intro acc hacc _; exact ⟨hacc, by simp⟩
  | cons a s ih =>
    intro acc hacc hs
    have ha := hs a (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := mulSum_inner hw hG a ha t acc hacc ht
    obtain ⟨h3, h4⟩ := ih _ h1 (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, tval_cons]
    ring

lemma mulSum_spec (s t : List Term) (hs : ∀ a ∈ s, G a.1) (ht : ∀ b ∈ t, G b.1) :
    TOk G (mulSum s t) ∧ tval φ w (mulSum s t) = tval φ w s * tval φ w t := by
  obtain ⟨h1, h2⟩ := mulSum_outer hw hG t ht s [] ⟨by simp, by simp⟩ hs
  exact ⟨h1, by rw [mulSum, h2, tval_nil, zero_add]⟩

end Sums

/-! ## The normal form evaluates to `e` -/

section NF

variable [CharZero L] (σ : QI →+* L) (S : ExpLog L) (X : L) (Aexp : ExprK QI)

/-- A good exponent: `γ·Lg A ∈ S.A`. -/
def GA (γ : ℚ) : Prop := (γ : L) * S.Lg (Aexp.eval σ S X) ∈ S.A

/-- `A^γ = E(γ·Lg A)`. -/
def wA (γ : ℚ) : L := S.E ((γ : L) * S.Lg (Aexp.eval σ S X))

variable {σ S X Aexp}

lemma GA_add {a b : ℚ} (ha : GA σ S X Aexp a) (hb : GA σ S X Aexp b) : GA σ S X Aexp (a + b) := by
  unfold GA at *; rw [Rat.cast_add, add_mul]; exact S.A.add_mem ha hb

lemma wA_add {a b : ℚ} (ha : GA σ S X Aexp a) (hb : GA σ S X Aexp b) :
    wA σ S X Aexp (a + b) = wA σ S X Aexp a * wA σ S X Aexp b := by
  unfold wA; rw [Rat.cast_add, add_mul]; exact S.E_add _ ha _ hb

lemma GA_zero : GA σ S X Aexp 0 := by unfold GA; rw [Rat.cast_zero, zero_mul]; exact S.A.zero_mem

lemma wA_zero : wA σ S X Aexp 0 = 1 := by unfold wA; rw [Rat.cast_zero, zero_mul, S.E_zero]

lemma GA_zmul {a : ℚ} (ha : GA σ S X Aexp a) (k : ℤ) : GA σ S X Aexp (a * k) := by
  unfold GA at *
  have : ((a * k : ℚ) : L) * S.Lg (Aexp.eval σ S X) = k • ((a : L) * S.Lg (Aexp.eval σ S X)) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this]; exact S.A.zsmul_mem ha k

lemma wA_zmul {a : ℚ} (ha : GA σ S X Aexp a) (k : ℤ) :
    wA σ S X Aexp (a * k) = wA σ S X Aexp a ^ k := by
  unfold wA
  have : ((a * k : ℚ) : L) * S.Lg (Aexp.eval σ S X) = k • ((a : L) * S.Lg (Aexp.eval σ S X)) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this, E_zsmul S ha]

lemma GA_neg {a : ℚ} (ha : GA σ S X Aexp a) : GA σ S X Aexp (-a) := by
  have := GA_zmul ha (-1); simpa using this

lemma wA_neg {a : ℚ} (ha : GA σ S X Aexp a) : wA σ S X Aexp (-a) = (wA σ S X Aexp a)⁻¹ := by
  have := wA_zmul ha (-1); simpa using this

lemma tOk_single {γ : ℚ} (c : LvlK QI 0) (h : GA σ S X Aexp γ) : TOk (GA σ S X Aexp) [(γ, c)] :=
  ⟨by simpa using h, by simp⟩

lemma foldl_range_mulSum (φ : LvlK QI 0 →+* L) (s : List Term) (hs : ∀ a ∈ s, GA σ S X Aexp a.1) :
    ∀ n : ℕ, TOk (GA σ S X Aexp) ((List.range n).foldl (fun acc _ => mulSum acc s) [(0, 1)]) ∧
      tval φ (wA σ S X Aexp) ((List.range n).foldl (fun acc _ => mulSum acc s) [(0, 1)]) =
        tval φ (wA σ S X Aexp) s ^ n := by
  intro n
  induction n with
  | zero => exact ⟨tOk_single _ GA_zero, by simp [wA_zero]⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := mulSum_spec (φ := φ) (fun a b ha hb => wA_add ha hb)
      (fun a b ha hb => GA_add ha hb) _ s ih.1.1 hs
    exact ⟨h1, by rw [h2, ih.2, pow_succ]⟩

variable (hσ : ∀ c : QI, (σ c)′ = 0) {q : ℚ} (hq : q ≠ 0) (hA : σ (ι * (q : QI)) * X ∈ S.A)
  (φ : LvlK QI 0 →+* L) (hφx : φ (LvlK.x 0) = uOf σ S X q)
  (hφc : ∀ c, φ (LvlK.const c) = σ c)
include hq hA hφx hφc

/-- **The normal form is sound:** for a defined `e` with `nf q A e = some s`, every exponent `γ`
of `s` has `γ·Lg A ∈ S.A`, the exponents are distinct, and `e = Σ φ(c)·E(γ·Lg A)` with `φ` the
evaluation `x ↦ u`. -/
theorem nf_sound : ∀ (e : ExprK QI) (s : List Term), nf q Aexp e = some s → e.Defined σ S X →
    TOk (GA σ S X Aexp) s ∧ e.eval σ S X = tval φ (wA σ S X Aexp) s := by
  intro e
  induction e with
  | x => intro s h _; simp [nf] at h
  | log a _ => intro s h _; simp [nf] at h
  | cst c =>
    intro s h _
    simp only [nf, Option.some.injEq] at h
    subst h
    split_ifs with hc
    · exact ⟨⟨by simp, by simp⟩, by simp [ExprK.eval, hc]⟩
    · exact ⟨tOk_single _ GA_zero, by simp [ExprK.eval, hφc, wA_zero]⟩
  | add a b iha ihb =>
    intro s h hd
    rcases ha : nf q Aexp a with _ | sa <;> rcases hb : nf q Aexp b with _ | sb <;>
      simp [nf, ha, hb] at h
    subst h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    obtain ⟨hb1, hb2⟩ := ihb sb hb hd.2
    obtain ⟨h1, h2⟩ := addSum_spec (φ := φ) (w := wA σ S X Aexp) sb sa ha1 hb1.1
    exact ⟨h1, by rw [ExprK.eval, ha2, hb2, h2]⟩
  | mul a b iha ihb =>
    intro s h hd
    rcases ha : nf q Aexp a with _ | sa <;> rcases hb : nf q Aexp b with _ | sb <;>
      simp [nf, ha, hb] at h
    subst h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    obtain ⟨hb1, hb2⟩ := ihb sb hb hd.2
    obtain ⟨h1, h2⟩ := mulSum_spec (φ := φ) (fun a b ha hb => wA_add ha hb)
      (fun a b ha hb => GA_add ha hb) sa sb ha1.1 hb1.1
    exact ⟨h1, by rw [ExprK.eval, ha2, hb2, h2]⟩
  | neg a iha =>
    intro s h hd
    rcases ha : nf q Aexp a with _ | sa <;> simp [nf, ha] at h
    subst h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd
    refine ⟨⟨fun p hp => ?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ha1.1 x hx
    · rw [List.map_map]; exact ha1.2
    · rw [ExprK.eval, ha2, tval_neg]
  | inv a iha =>
    intro s h hd
    rcases ha : nf q Aexp a with _ | sa <;> simp [nf, ha] at h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
    · simp at h
    swap
    · simp at h
    · dsimp only at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h
      subst h
      have hγ : GA σ S X Aexp γ := ha1.1 _ (List.mem_singleton_self _)
      refine ⟨tOk_single _ (GA_neg hγ), ?_⟩
      rw [ExprK.eval, ha2]
      simp [wA_neg hγ, map_inv₀]; ring
  | zpow a k iha =>
    intro s h hd
    rcases ha : nf q Aexp a with _ | sa <;> simp [nf, ha] at h
    obtain ⟨ha1, ha2⟩ := iha sa ha hd.1
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := foldl_range_mulSum φ sa ha1.1 k.toNat
      refine ⟨h1, ?_⟩
      rw [ExprK.eval, h2, ha2, ← zpow_natCast, Int.toNat_of_nonneg hk]
    · simp only [hk, ↓reduceIte] at h
      rcases sa with _ | ⟨⟨γ, c⟩, _ | ⟨b, t⟩⟩
      · simp at h
      swap
      · simp at h
      · dsimp only at h
        split_ifs at h with hc
        simp only [Option.some.injEq] at h
        subst h
        have hγ : GA σ S X Aexp γ := ha1.1 _ (List.mem_singleton_self _)
        refine ⟨tOk_single _ (GA_zmul hγ k), ?_⟩
        rw [ExprK.eval, ha2]
        simp [wA_zmul hγ, map_zpow₀, mul_zpow]
  | exp a _ =>
    intro s h hd
    rw [nf] at h
    rcases ht : trigNode? (ExprK.exp a) with _ | r
    · rcases hr : radNodeK? (ExprK.exp a) with _ | ⟨c, a'⟩
      · simp [ht, hr] at h
      · simp only [ht, hr] at h
        split_ifs at h with haa
        simp only [Option.some.injEq] at h
        subst h haa
        have hval : (ExprK.exp a).eval σ S X = wA σ S X a' c ∧ GA σ S X a' c := by
          rcases radNodeK?_spec hr with he | he <;> cases he
          · refine ⟨?_, ?_⟩
            · simp [ExprK.eval, wA]
            · have := hd.2; simpa [ExprK.eval, GA] using this
          · refine ⟨?_, ?_⟩
            · simp [ExprK.eval, wA, mul_comm]
            · have := hd.2; simp only [ExprK.eval, map_ratCast] at this
              unfold GA; rw [mul_comm]; exact this
        refine ⟨tOk_single _ hval.2, ?_⟩
        rw [hval.1, tval_cons, tval_nil, map_one, one_mul, add_zero]
    · simp only [ht] at h
      split_ifs at h with hden
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨a', he, hlin, hr0⟩ := trigNode?_spec ht
      simp only [ExprK.exp.injEq] at he
      subst he
      refine ⟨tOk_single _ GA_zero, ?_⟩
      have hk : r = ((r / q).num : ℚ) * q := by
        rw [(Rat.den_eq_one_iff _).mp hden, div_mul_cancel₀ _ hq]
      have harg : a.eval σ S X = ((r / q).num : ℤ) • (σ (ι * (q : QI)) * X) := by
        rw [linK_eval σ S X a _ _ hlin, map_zero, add_zero, zsmul_eq_mul, sigma_iota_mul,
          sigma_iota_mul]
        conv_lhs => rw [hk]
        push_cast; ring
      rw [ExprK.eval, harg, E_zsmul S hA, tval_cons, tval_nil, wA_zero, map_zpow₀, hφx, uOf]
      ring

end NF

/-! ## Realness and the expressions in `t` -/

section Real

lemma realPoly_map {p : Poly QI} {n : Poly ℚ} (h : realPoly p = some n) :
    (n : ℚ[X]).map (algebraMap ℚ QI) = (p : QI[X]) := by
  unfold realPoly at h
  simp only at h
  split_ifs at h with hall
  simp only [Option.some.injEq] at h
  subst h
  refine Polynomial.ext fun i => ?_
  rw [coeff_map, ← CompPoly.CPolynomial.coeff_toPoly, ← CompPoly.CPolynomial.coeff_toPoly,
    CompPoly.CPolynomial.coeff_ofArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  by_cases hi : i < p.natDegree + 1
  · rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    have him : (p.coeff i).im = 0 := by
      have := List.all_eq_true.mp hall (p.coeff i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      simpa using this
    generalize p.coeff i = c at him ⊢
    exact QuadraticAlgebra.ext (by simp) (by simp [him])
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none, map_zero]
    rw [CompPoly.CPolynomial.coeff_toPoly]
    refine (coeff_eq_zero_of_natDegree_lt ?_).symm
    rw [← CompPoly.CPolynomial.natDegree_toPoly]
    omega

variable [CharZero L] (σ : QI →+* L) {t : L} (htK : ∀ p : QI[X], p ≠ 0 → p.eval₂ σ t ≠ 0)
  (htQ : ∀ p : ℚ[X], p ≠ 0 → p.eval₂ (Rat.castHom L) t ≠ 0)

lemma castHom_eq : σ.comp (algebraMap ℚ QI) = Rat.castHom L := RingHom.ext_rat _ _

/-- **Realness:** `realQ c = some g` reads `g` at `t` as `c` at `t`. -/
theorem realQ_eval {c : LvlK QI 0} {g : Lvl 0} (h : realQ c = some g) :
    evK (Rat.castHom L) t htQ g = evK σ t htK c := by
  unfold realQ at h
  rcases hn : realPoly (show Frac QI from c).1.num with _ | n <;>
    rcases hd : realPoly (show Frac QI from c).1.den with _ | d <;> simp [hn, hd] at h
  injection h with h
  subst h
  rw [evK_eq σ t htK c, ← realPoly_map hn, ← realPoly_map hd, eval₂_map, eval₂_map, castHom_eq,
    evK_div_frac]
  exact congrArg₂ (· / ·) (evK_eval₂_x (Rat.castHom L) t htQ n) (evK_eval₂_x _ _ _ d)

end Real

section Horner

variable [CharZero L] (S : ExpLog L) (t : L)

lemma polyExpr_foldl (p : Poly ℚ) : ∀ (m : ℕ) (acc : Expr), acc.Defined S t →
    ((List.range m).reverse.foldl
      (fun acc i => Expr.add (.mul acc .x) (.rat (p.coeff i))) acc).Defined S t ∧
    ((List.range m).reverse.foldl
      (fun acc i => Expr.add (.mul acc .x) (.rat (p.coeff i))) acc).eval S t =
      acc.eval S t * t ^ m + ∑ i ∈ Finset.range m, (p.coeff i : L) * t ^ i := by
  intro m
  induction m with
  | zero => intro acc h; simp [h]
  | succ m ih =>
    intro acc h
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih _
      (show Expr.Defined S t (Expr.add (.mul acc .x) (.rat (p.coeff m))) from ⟨⟨h, trivial⟩, trivial⟩)
    refine ⟨h1, ?_⟩
    rw [h2, Finset.sum_range_succ]
    simp only [Expr.eval]
    ring

lemma polyExpr_spec (p : Poly ℚ) :
    (polyExpr p).Defined S t ∧ (polyExpr p).eval S t = (p : ℚ[X]).eval₂ (Rat.castHom L) t := by
  obtain ⟨h1, h2⟩ := polyExpr_foldl S t p (p.natDegree + 1) (.rat 0) trivial
  refine ⟨h1, ?_⟩
  change Expr.eval S t (List.foldl _ (Expr.rat 0) _) = _
  rw [h2, eval₂_eq_sum_range' (Rat.castHom L) (p := (p : ℚ[X])) (n := p.natDegree + 1)
    (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; omega)]
  simp only [Expr.eval, Rat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CompPoly.CPolynomial.coeff_toPoly]
  rfl

variable {t} (htQ : ∀ p : ℚ[X], p ≠ 0 → p.eval₂ (Rat.castHom L) t ≠ 0)

lemma lvlExpr_spec (g : Lvl 0) :
    (lvlExpr g).Defined S t ∧ (lvlExpr g).eval S t = evK (Rat.castHom L) t htQ g := by
  obtain ⟨n1, n2⟩ := polyExpr_spec S t (show Frac ℚ from g).1.num
  obtain ⟨d1, d2⟩ := polyExpr_spec S t (show Frac ℚ from g).1.den
  refine ⟨⟨n1, d1, ?_⟩, ?_⟩
  · rw [d2]; exact den_eval₂_ne_zero _ t htQ g
  · rw [lvlExpr, Expr.eval, Expr.eval, n2, d2, evK_eq, div_eq_mul_inv]

end Horner

/-! ## The Möbius change, `1/t′`, the radicand, and `e_t` -/

section Assemble

variable [CharZero L] (σ : QI →+* L) {u t : L} (htU : ∀ p : QI[X], p ≠ 0 → p.eval₂ σ u ≠ 0)
  (htK : ∀ p : QI[X], p ≠ 0 → p.eval₂ σ t ≠ 0)

include htU in
/-- **The Möbius change:** reading `toT c` at `t` is reading `c` at `u = (1 + i·t)/(1 − i·t)`. -/
lemma evK_toT (hmob : u = (1 + σ ι * t) / (1 - σ ι * t)) (c : LvlK QI 0) :
    evK σ t htK (toT c) = evK σ u htU c := by
  have hm : evK σ t htK mobU = u := by
    rw [mobU, map_div₀, map_add, map_sub, map_one, map_mul, evK_const, evK_x, hmob]
  have h1 := evK_eval₂ σ t htK (show Frac QI from c).1.num mobU
  have h2 := evK_eval₂ σ t htK (show Frac QI from c).1.den mobU
  rw [hm] at h1 h2
  rw [toT, substK, evK_div_frac, evK_eq σ u htU c]
  exact congrArg₂ (· / ·) h1 h2

lemma evK_invTp (q : ℚ) : evK σ t htK (invTp q) = ((2 / q : ℚ) : L) / (1 + t ^ 2) := by
  rw [invTp, map_div₀, evK_const, map_ratCast, map_add, map_one, map_pow, evK_x]

end Assemble

lemma mapM_forall₂ {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → List.Forall₂ (fun a b => f a = some b) l l' := by
  intro l
  induction l with
  | nil => intro l' h; simp at h; subst h; exact List.Forall₂.nil
  | cons a l ih =>
    intro l' h
    rw [List.mapM_cons] at h
    rcases ha : f a with _ | b <;> rcases hl : l.mapM f with _ | bs <;> simp [ha, hl] at h
    subst h
    exact List.Forall₂.cons ha (ih bs hl)

lemma radicandK_spec {e a : ExprK QI} (h : radicandK e = some a) :
    ∃ s ∈ e.subterms, ∃ c, radNodeK? s = some (c, a) := by
  unfold radicandK at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hx
  have hmem : x ∈ e.subterms.filterMap radNodeK? := by rw [hys]; exact List.mem_cons_self ..
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hmem
  exact ⟨s, hs, x.1, hsx⟩

/-- The radicand of a defined `e` is defined and in `P`. -/
lemma radicandK_defined {σ : QI →+* L} {S : ExpLog L} {X : L} {e a : ExprK QI}
    (hdef : e.Defined σ S X) (h : radicandK e = some a) :
    a.Defined σ S X ∧ a.eval σ S X ∈ S.P := by
  obtain ⟨s, hs, c, hsc⟩ := radicandK_spec h
  have hd := ExprK.defined_of_mem_subterms hs hdef
  rcases radNodeK?_spec hsc with rfl | rfl
  · exact hd.1.2
  · exact hd.1.1

section EtOf

variable [CharZero L] (S : ExpLog L) {t : L} (htQ : ∀ p : ℚ[X], p ≠ 0 → p.eval₂ (Rat.castHom L) t ≠ 0)

/-- **`e_t` evaluates:** with each `c_t` read at `t` equal to `φ(c)/t′`, `e_t` is defined at `t` and
`t′·e_t(t) = Σ φ(c)·A^γ`. -/
lemma etOf_sound {σ : QI →+* L} {X : L} {Aexp : ExprK QI} (φ : LvlK QI 0 →+* L) (tp : L)
    (aT : Lvl 0) (hAT : evK (Rat.castHom L) t htQ aT = Aexp.eval σ S X)
    (hP : Aexp.eval σ S X ∈ S.P) :
    ∀ (s : List Term) (terms : List (ℚ × Lvl 0)),
    List.Forall₂ (fun a b => b.1 = a.1 ∧ tp * evK (Rat.castHom L) t htQ b.2 = φ a.2) s terms →
    (∀ p ∈ s, GA σ S X Aexp p.1) → ∀ acc : Expr, acc.Defined S t →
    (terms.foldl (fun acc p => .add acc
      (if p.1 = 0 then lvlExpr p.2
       else .mul (lvlExpr p.2) (.exp (.mul (.rat p.1) (.log (lvlExpr aT)))))) acc).Defined S t ∧
    tp * (terms.foldl (fun acc p => .add acc
      (if p.1 = 0 then lvlExpr p.2
       else .mul (lvlExpr p.2) (.exp (.mul (.rat p.1) (.log (lvlExpr aT)))))) acc).eval S t =
      tp * acc.eval S t + tval φ (wA σ S X Aexp) s := by
  intro s terms hR
  induction hR with
  | nil => intro _ acc h; exact ⟨h, by simp⟩
  | @cons a b s terms hab hR ih =>
    intro hG acc hacc
    obtain ⟨hb1, hb2⟩ := hab
    obtain ⟨aD, aE⟩ := lvlExpr_spec S htQ aT
    obtain ⟨bD, bE⟩ := lvlExpr_spec S htQ b.2
    have hGa := hG a (List.mem_cons_self ..)
    have hterm : (if b.1 = 0 then lvlExpr b.2
        else Expr.mul (lvlExpr b.2) (.exp (.mul (.rat b.1) (.log (lvlExpr aT))))).Defined S t ∧
        tp * (if b.1 = 0 then lvlExpr b.2
        else Expr.mul (lvlExpr b.2) (.exp (.mul (.rat b.1) (.log (lvlExpr aT))))).eval S t =
          φ a.2 * wA σ S X Aexp a.1 := by
      by_cases h0 : b.1 = 0
      · simp only [h0, ↓reduceIte]
        refine ⟨bD, ?_⟩
        rw [bE, hb2, ← hb1, h0, wA_zero, mul_one]
      · simp only [h0, ↓reduceIte]
        refine ⟨⟨bD, ⟨trivial, aD, by rw [aE, hAT]; exact hP⟩, ?_⟩, ?_⟩
        · simp only [Expr.eval, aE, hAT, hb1]; exact hGa
        · simp only [Expr.eval, aE, hAT, hb1, wA]
          rw [← mul_assoc, bE, hb2]
    obtain ⟨h1, h2⟩ := ih (fun p hp => hG p (List.mem_cons_of_mem _ hp)) _
      (show Expr.Defined S t (.add acc _) from ⟨hacc, hterm.1⟩)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, tval_cons]
    simp only [Expr.eval, mul_add, hterm.2]
    ring

end EtOf

end Risch.Trig
