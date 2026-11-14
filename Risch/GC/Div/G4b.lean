import Risch.GC.Div.G4a

/-!
# ADR 0029 stage G4b: reduced representatives (D-S7–D-S9)

* **The residue lemma.** At a rational place `A`, an element with `v_A(z) ≤ 1` is congruent to a
  rational constant (Mathlib's `exists_valuation_sub_lt_of_integer`, then rationality). So if `D` is
  maximally reduced along `A` (`D ≥ 0`, `L(D − A) = 0`, hence `D(A) = 0`), every `z ∈ L(D)` is a
  rational constant: `z − q ∈ L(D − A) = 0`.
* **Transport.** `D = E + (a)` maps `L(D) → L(E)`, `z ↦ z·a`.
* **D-S8** (the uniqueness half of Hess Prop. 8.2): if `r₁ > r₂`, transporting
  `1 ∈ L(D₁ + (r₁ − r₂ − 1)A)` puts `a` in `L(D₂ − A) = 0`; so `r₁ = r₂`, and then `a ∈ L(D₂)` is a
  nonzero rational constant, whose divisor is `0`.
* **D-S9:** `r < 0` puts `a⁻¹` in `L(D − A) = 0`; `r ≥ 0` puts `a` in `L(−rA) ⊆ L(D)`, so `a` is a
  nonzero constant, and its divisor `D + rA` is `0`.

No Riemann–Roch, no genus, no constants lemma beyond the residue lemma (T7 not reached).
-/

namespace Risch.GC

open Polynomial CompPoly IsDedekindDomain

/-! ## Valuations -/

section Val

lemma le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1) := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  · rw [← WithZero.exp_log hx0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

/-- **The residue lemma** (one Dedekind domain): at a rational prime, an element with `v(x) ≤ 1` is
congruent to a rational constant. -/
lemma residue_rat (D : Curve) [Fact (Irreducible D.toPolyK)] (v : HeightOneSpectrum (OC D))
    (hrat : ∀ z : OC D, ∃ q : ℚ, z - algebraMap (Polynomial ℚ) (OC D) (Polynomial.C q) ∈ v.asIdeal)
    (x : FF D) (hx : v.valuation (FF D) x ≤ 1) :
    ∃ q : ℚ, v.valuation (FF D) (x - algebraMap ℚ (FF D) q) < 1 := by
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer (K := FF D) hx 1
  obtain ⟨q, hq⟩ := hrat r
  refine ⟨q, ?_⟩
  have h2 := (v.valuation_lt_one_iff_mem (K := FF D) _).2 hq
  rw [algebraMap_rat_eq]
  have e : x - algebraMap (Polynomial ℚ) (FF D) (Polynomial.C q) =
      -(algebraMap (OC D) (FF D) r - x) +
        (algebraMap (OC D) (FF D) r - algebraMap (OC D) (FF D) (algebraMap (Polynomial ℚ) (OC D) (Polynomial.C q))) := by
    rw [show algebraMap (OC D) (FF D) (algebraMap (Polynomial ℚ) (OC D) (Polynomial.C q)) =
      algebraMap (Polynomial ℚ) (FF D) (Polynomial.C q) from rfl]
    ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ h2
  rw [Valuation.map_neg]
  simpa using hr

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma phiInf_rat (q : ℚ) : phiInf C (algebraMap ℚ (FF C) q) = algebraMap ℚ (FF C.atInf) q :=
  RingHom.congr_fun (Subsingleton.elim ((phiInf C : FF C →+* FF C.atInf).comp (algebraMap ℚ (FF C)))
    (algebraMap ℚ (FF C.atInf))) q

/-- **The residue lemma** at a place of `FF C`. -/
lemma Place.exists_rat_sub_lt_one (A : Place C) (hA : Place.IsRational C A) (z : FF C)
    (hz : Place.val C A z ≤ 1) : ∃ q : ℚ, Place.val C A (z - algebraMap ℚ (FF C) q) < 1 := by
  cases A with
  | inl v => exact residue_rat C v hA z hz
  | inr w =>
    obtain ⟨q, hq⟩ := residue_rat C.atInf w.1 hA (phiInf C z) hz
    exact ⟨q, by simp only [Place.val, map_sub, phiInf_rat]; exact hq⟩

lemma Place.val_one (p : Place C) : Place.val C p 1 = 1 := by
  cases p <;> simp [Place.val]

lemma Place.val_inv (p : Place C) (a : FF C) : Place.val C p a⁻¹ = (Place.val C p a)⁻¹ := by
  cases p <;> simp [Place.val]

lemma Place.val_neg (p : Place C) (a : FF C) : Place.val C p (-a) = Place.val C p a := by
  cases p <;> simp [Place.val]

/-- A nonzero rational constant has valuation `1` everywhere. -/
lemma Place.val_rat_eq_one (p : Place C) {q : ℚ} (hq : q ≠ 0) : Place.val C p (algebraMap ℚ (FF C) q) = 1 :=
  val_eq_one_of_le (val_rat_le_one C p q) (val_rat_le_one C p q⁻¹)
    (by rw [← Place.val_mul, ← map_mul, mul_inv_cancel₀ hq, map_one, Place.val_one])

end Val

/-! ## `L(D)`, transport and reduction -/

section Reduce

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- **Transport.** `F = G + (a)` maps `L(F)` into `L(G)` by `z ↦ z·a`. -/
lemma mul_mem_of_rel {F G : Divisor C} {a z : FF C} (ha : PrincipalRel C F G a) (hz : z ∈ LSpace C F) :
    z * a ∈ LSpace C G := fun p => by
  rw [Place.val_mul, ha.2 p]
  calc Place.val C p z * WithZero.exp (G p - F p) ≤ WithZero.exp (F p) * WithZero.exp (G p - F p) :=
        mul_le_mul' (hz p) le_rfl
    _ = WithZero.exp (G p) := by rw [← WithZero.exp_add]; congr 1; ring

lemma rel_symm {F G : Divisor C} {a : FF C} (ha : PrincipalRel C F G a) : PrincipalRel C G F a⁻¹ :=
  ⟨inv_ne_zero ha.1, fun p => by rw [Place.val_inv, ha.2 p, ← WithZero.exp_neg]; congr 1; ring⟩

lemma rel_add {F G : Divisor C} {a : FF C} (ha : PrincipalRel C F G a) (c : Divisor C) :
    PrincipalRel C (F + c) (G + c) a :=
  ⟨ha.1, fun p => by rw [ha.2 p, Finsupp.add_apply, Finsupp.add_apply]; congr 1; ring⟩

lemma one_mem_LSpace {F : Divisor C} (hF : 0 ≤ F) : (1 : FF C) ∈ LSpace C F := fun p => by
  rw [Place.val_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
  exact Finsupp.le_def.1 hF p

lemma LSpace_mono {F G : Divisor C} (h : F ≤ G) : LSpace C F ⊆ LSpace C G := fun _ hz p =>
  (hz p).trans (WithZero.exp_le_exp.2 (Finsupp.le_def.1 h p))

lemma single_apply_nonneg (A p : Place C) : 0 ≤ (Finsupp.single A (1 : ℤ)) p := by
  classical
  rw [Finsupp.single_apply]; split_ifs <;> omega

lemma single_apply_le_one (A p : Place C) : (Finsupp.single A (1 : ℤ)) p ≤ 1 := by
  classical
  rw [Finsupp.single_apply]; split_ifs <;> omega

/-- A maximally reduced divisor vanishes at `A`. -/
lemma IsReducedAlong.apply_eq_zero {A : Place C} {D : Divisor C} (hD : IsReducedAlong C A D) : D A = 0 := by
  classical
  by_contra hne
  have hpos : 0 < D A := lt_of_le_of_ne (Finsupp.le_def.1 hD.1 A) (Ne.symm hne)
  have hnn : 0 ≤ D - Finsupp.single A 1 := Finsupp.le_def.2 fun p => by
    rw [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · have := Finsupp.le_def.1 hD.1 p; simpa using this
  have h1 := one_mem_LSpace hnn
  rw [hD.2] at h1
  exact one_ne_zero h1

/-- Along a rational place, every element of `L(D)` for a maximally reduced `D` is a rational
constant (the residue map at `A` has kernel `L(D − A) = 0`). -/
lemma IsReducedAlong.eq_rat {A : Place C} (hA : Place.IsRational C A) {D : Divisor C}
    (hD : IsReducedAlong C A D) {z : FF C} (hz : z ∈ LSpace C D) : ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  classical
  have hDA := hD.apply_eq_zero
  have h1 : Place.val C A z ≤ 1 := by have := hz A; rwa [hDA, WithZero.exp_zero] at this
  obtain ⟨q, hq⟩ := Place.exists_rat_sub_lt_one C A hA z h1
  refine ⟨q, ?_⟩
  have hmem : z - algebraMap ℚ (FF C) q ∈ LSpace C (D - Finsupp.single A 1) := fun p => by
    by_cases hp : p = A
    · subst hp
      rw [Finsupp.sub_apply, hDA, Finsupp.single_eq_same, zero_sub]
      exact le_exp_neg_one_of_lt_one hq
    · rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hp), sub_zero, sub_eq_add_neg]
      refine Place.val_add_le C p (hz p) ?_
      rw [Place.val_neg]
      exact (val_rat_le_one C p q).trans (by
        rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact Finsupp.le_def.1 hD.1 p)
  rw [hD.2] at hmem
  exact sub_eq_zero.1 hmem

end Reduce

/-! ## D-S8 and D-S9 -/

section Unique

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- One half of the comparison of `r`: `r₁ > r₂` is impossible. -/
lemma not_lt_of_rel {A : Place C} {F₁ F₂ : Divisor C} (h₁ : IsReducedAlong C A F₁) (h₂ : IsReducedAlong C A F₂)
    {s₁ s₂ : ℤ} {b : FF C}
    (hb : PrincipalRel C (F₁ + s₁ • Finsupp.single A 1) (F₂ + s₂ • Finsupp.single A 1) b) : ¬ s₂ < s₁ := by
  intro hlt
  have hb' := rel_add hb (-(s₂ + 1) • Finsupp.single A 1)
  have hnn : 0 ≤ F₁ + s₁ • Finsupp.single A 1 + -(s₂ + 1) • Finsupp.single A 1 := Finsupp.le_def.2 fun p => by
    have h0 := Finsupp.le_def.1 h₁.1 p
    have h1 := single_apply_nonneg A p
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0 ⊢
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  have hm := mul_mem_of_rel hb' (one_mem_LSpace hnn)
  have e : F₂ + s₂ • Finsupp.single A 1 + -(s₂ + 1) • Finsupp.single A 1 = F₂ - Finsupp.single A 1 := by
    ext p; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  rw [e, h₂.2, one_mul] at hm
  exact hb.1 hm

/-- **D-S8 (G4b), uniqueness of reduced representatives**: the uniqueness half of Hess Prop. 8.2
(p.438), proved directly (the G3 prototype's report §5; Hess's proof uses existence, i.e. Riemann's
inequality). Along a rational place, `D₁ + r₁A ~ D₂ + r₂A` with both `Dᵢ` maximally reduced forces
`D₁ = D₂` and `r₁ = r₂` (v2, review L-4). -/
theorem reduced_unique (A : Place C) (hA : Place.IsRational C A) (D₁ D₂ : Divisor C)
    (h₁ : IsReducedAlong C A D₁) (h₂ : IsReducedAlong C A D₂) (r₁ r₂ : ℤ) (a : FF C)
    (ha : PrincipalRel C (D₁ + r₁ • Finsupp.single A 1) (D₂ + r₂ • Finsupp.single A 1) a) :
    D₁ = D₂ ∧ r₁ = r₂ := by
  have hr : r₁ = r₂ := le_antisymm (not_lt.1 (not_lt_of_rel C h₁ h₂ ha))
    (not_lt.1 (not_lt_of_rel C h₂ h₁ (rel_symm ha)))
  subst hr
  have ha' := rel_add ha (-r₁ • Finsupp.single A 1)
  have e : ∀ F : Divisor C, F + r₁ • Finsupp.single A 1 + -r₁ • Finsupp.single A 1 = F := fun F => by
    ext p; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  rw [e, e] at ha'
  have hm := mul_mem_of_rel ha' (one_mem_LSpace h₁.1)
  rw [one_mul] at hm
  obtain ⟨q, hq⟩ := h₂.eq_rat hA hm
  have hq0 : q ≠ 0 := by rintro rfl; exact ha'.1 (by rw [hq, map_zero])
  refine ⟨Finsupp.ext fun p => ?_, rfl⟩
  have := ha'.2 p
  rw [hq, Place.val_rat_eq_one C p hq0, ← WithZero.exp_zero, WithZero.exp_inj] at this
  omega

/-- **D-S9 (G4b), the analogue of `reduced_principal`.** A maximally reduced `D` with `D + rA`
principal is `0`, and `r = 0`. -/
theorem reduced_principal (A : Place C) (hA : Place.IsRational C A) (D : Divisor C)
    (hD : IsReducedAlong C A D) (r : ℤ) (a : FF C)
    (ha : PrincipalRel C (D + r • Finsupp.single A 1) 0 a) : D = 0 ∧ r = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · -- `a⁻¹ ∈ L(D + rA) ⊆ L(D − A) = 0`
    exfalso
    have hm := mul_mem_of_rel (rel_symm ha) (one_mem_LSpace le_rfl)
    have hle : D + r • Finsupp.single A 1 ≤ D - Finsupp.single A 1 := Finsupp.le_def.2 fun p => by
      have h1 := single_apply_nonneg A p
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    have h0 := LSpace_mono hle hm
    rw [hD.2, one_mul] at h0
    exact inv_ne_zero ha.1 h0
  · -- `a ∈ L(−rA) ⊆ L(D)`: a nonzero constant
    have ha' := rel_add ha (-r • Finsupp.single A 1)
    have e : D + r • Finsupp.single A 1 + -r • Finsupp.single A 1 = D := by
      ext p; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [e, zero_add] at ha'
    have hm := mul_mem_of_rel ha' (one_mem_LSpace hD.1)
    rw [one_mul] at hm
    have hle : -r • Finsupp.single A (1 : ℤ) ≤ D := Finsupp.le_def.2 fun p => by
      have h0 := Finsupp.le_def.1 hD.1 p
      have h1 := single_apply_nonneg A p
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
      simp only [Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    obtain ⟨q, hq⟩ := hD.eq_rat hA (LSpace_mono hle hm)
    have hq0 : q ≠ 0 := by rintro rfl; exact ha.1 (by rw [hq, map_zero])
    have hval : ∀ p, (0 : ℤ) - (D + r • Finsupp.single A 1 : Divisor C) p = 0 := fun p => by
      have := ha.2 p
      rw [hq, Place.val_rat_eq_one C p hq0, ← WithZero.exp_zero, WithZero.exp_inj] at this
      rw [Finsupp.coe_zero, Pi.zero_apply] at this
      exact this.symm
    have hr0 : r = 0 := by
      have := hval A
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
        hD.apply_eq_zero] at this
      omega
    subst hr0
    refine ⟨Finsupp.ext fun p => ?_, rfl⟩
    have := hval p
    simp only [Finsupp.add_apply, zero_smul, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega

end Unique

/-! ## D-S7: the reduction check -/

section Rational

/-- At a checked place with `deg μ = 1`, every integral element is congruent to a rational constant:
the constant coefficient of its expansion lies in `ℚ(θ) = ℚ`. -/
lemma rational_of_deg_one {D : Curve} [Fact (Irreducible D.toPolyK)] {w : PlaceW}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
    (hdeg : (CPolynomial.toPoly w.μ).natDegree = 1)
    {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε)
    (v : HeightOneSpectrum (OC D))
    (hbr : ∀ (z : FF D) (k : ℤ), v.valuation (FF D) z ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ (ε z).orderTop) :
    ∀ z : OC D, ∃ q : ℚ, z - algebraMap (Polynomial ℚ) (OC D) (Polynomial.C q) ∈ v.asIdeal := by
  intro z
  set μ := CPolynomial.toPoly w.μ
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective ((ε z.1).coeff 0)
  set a := (p %ₘ μ).coeff 0
  have hμ1 : μ ≠ 1 := fun h => by rw [h, natDegree_one] at hdeg; exact zero_ne_one hdeg
  have hc : (ε z.1).coeff 0 = algebraMap ℚ (Kμ w.μ) a := by
    rw [← hp, AdjoinRoot.mk_eq_mk.2 ⟨p /ₘ μ, by
      conv_lhs => rw [← modByMonic_add_div p μ]
      ring⟩]
    have h0 : (p %ₘ μ).natDegree = 0 := by have := natDegree_modByMonic_lt p hμm hμ1; omega
    rw [eq_C_of_natDegree_eq_zero h0, AdjoinRoot.mk_C]; rfl
  refine ⟨a, ?_⟩
  rw [← v.valuation_lt_one_iff_mem (K := FF D)]
  refine lt_of_le_of_lt ((hbr _ (-1)).2 ?_) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hconst : ε (algebraMap (Polynomial ℚ) (FF D) (Polynomial.C a)) =
      HahnSeries.single 0 (algebraMap ℚ (Kμ w.μ) a) := by
    rw [← algebraMap_rat_eq, ← HahnSeries.C_apply]
    exact RingHom.congr_fun (Subsingleton.elim (ε.comp (algebraMap ℚ (FF D)))
      ((HahnSeries.C : Kμ w.μ →+* LaurentSeries (Kμ w.μ)).comp (algebraMap ℚ (Kμ w.μ)))) a
  have hz0 := orderTop_nonneg hε z
  rw [neg_neg, le_orderTop_iff_coeff]
  intro i hi
  change (ε (z.1 - algebraMap (Polynomial ℚ) (FF D) (Polynomial.C a))).coeff i = 0
  rw [map_sub, HahnSeries.coeff_sub, hconst]
  rcases lt_or_eq_of_le (show i ≤ 0 by omega) with hlt | rfl
  · rw [HahnSeries.coeff_single_of_ne hlt.ne, sub_zero]
    exact (le_orderTop_iff_coeff _ 0).1 hz0 i hlt
  · rw [HahnSeries.coeff_single_same, hc, sub_self]

lemma getD_modify {α : Type*} (l : List α) (n : ℕ) (f : α → α) (k : ℕ) (d : α) (hk : k < l.length) :
    (l.modify n f).getD k d = if n = k then f (l.getD k d) else l.getD k d := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_modify]), List.getElem_modify,
    List.getD_eq_getElem _ _ hk]

end Rational

end Risch.GC
