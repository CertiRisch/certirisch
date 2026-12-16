import Risch.GC.K.G4a
import Risch.GC.K.Sep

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

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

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
lemma residue_rat (D : Curve K) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] (v : HeightOneSpectrum (OC D))
    (hrat : ∀ z : OC D, ∃ q : K, z - algebraMap (Polynomial K) (OC D) (Polynomial.C q) ∈ v.asIdeal)
    (x : FF D) (hx : v.valuation (FF D) x ≤ 1) :
    ∃ q : K, v.valuation (FF D) (x - algebraMap K (FF D) q) < 1 := by
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer (K := FF D) hx 1
  obtain ⟨q, hq⟩ := hrat r
  refine ⟨q, ?_⟩
  have h2 := (v.valuation_lt_one_iff_mem (K := FF D) _).2 hq
  rw [algebraMap_rat_eq]
  have e : x - algebraMap (Polynomial K) (FF D) (Polynomial.C q) =
      -(algebraMap (OC D) (FF D) r - x) +
        (algebraMap (OC D) (FF D) r - algebraMap (OC D) (FF D) (algebraMap (Polynomial K) (OC D) (Polynomial.C q))) := by
    rw [show algebraMap (OC D) (FF D) (algebraMap (Polynomial K) (OC D) (Polynomial.C q)) =
      algebraMap (Polynomial K) (FF D) (Polynomial.C q) from rfl]
    ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ h2
  rw [Valuation.map_neg]
  simpa using hr

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

lemma phiInf_rat (q : K) : phiInf C (algebraMap K (FF C) q) = algebraMap K (FF C.atInf) q :=
  phiInf_const C q

/-- **The residue lemma** at a place of `FF C`. -/
lemma Place.exists_rat_sub_lt_one (A : Place C) (hA : Place.IsRational C A) (z : FF C)
    (hz : Place.val C A z ≤ 1) : ∃ q : K, Place.val C A (z - algebraMap K (FF C) q) < 1 := by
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
lemma Place.val_rat_eq_one (p : Place C) {q : K} (hq : q ≠ 0) : Place.val C p (algebraMap K (FF C) q) = 1 :=
  val_eq_one_of_le (val_rat_le_one C p q) (val_rat_le_one C p q⁻¹)
    (by rw [← Place.val_mul, ← map_mul, mul_inv_cancel₀ hq, map_one, Place.val_one])

end Val

/-! ## `L(D)`, transport and reduction -/

section Reduce

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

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
    (hD : IsReducedAlong C A D) {z : FF C} (hz : z ∈ LSpace C D) : ∃ q : K, z = algebraMap K (FF C) q := by
  classical
  have hDA := hD.apply_eq_zero
  have h1 : Place.val C A z ≤ 1 := by have := hz A; rwa [hDA, WithZero.exp_zero] at this
  obtain ⟨q, hq⟩ := Place.exists_rat_sub_lt_one C A hA z h1
  refine ⟨q, ?_⟩
  have hmem : z - algebraMap K (FF C) q ∈ LSpace C (D - Finsupp.single A 1) := fun p => by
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

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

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
the constant coefficient of its expansion lies in `K(θ) = K`. -/
lemma rational_of_deg_one {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)] {w : (PlaceWK K W)}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
    (hdeg : (CPolynomial.toPoly w.μ).natDegree = 1)
    {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε)
    (v : HeightOneSpectrum (OC D))
    (hbr : ∀ (z : FF D) (k : ℤ), v.valuation (FF D) z ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ (ε z).orderTop) :
    ∀ z : OC D, ∃ q : K, z - algebraMap (Polynomial K) (OC D) (Polynomial.C q) ∈ v.asIdeal := by
  intro z
  set μ := CPolynomial.toPoly w.μ
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective ((ε z.1).coeff 0)
  set a := (p %ₘ μ).coeff 0
  have hμ1 : μ ≠ 1 := fun h => by rw [h, natDegree_one] at hdeg; exact zero_ne_one hdeg
  have hc : (ε z.1).coeff 0 = algebraMap K (Kμ w.μ) a := by
    rw [← hp, AdjoinRoot.mk_eq_mk.2 ⟨p /ₘ μ, by
      conv_lhs => rw [← modByMonic_add_div p μ]
      ring⟩]
    have h0 : (p %ₘ μ).natDegree = 0 := by have := natDegree_modByMonic_lt p hμm hμ1; omega
    rw [eq_C_of_natDegree_eq_zero h0, AdjoinRoot.mk_C]; rfl
  refine ⟨a, ?_⟩
  rw [← v.valuation_lt_one_iff_mem (K := FF D)]
  refine lt_of_le_of_lt ((hbr _ (-1)).2 ?_) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hconst : ε (algebraMap (Polynomial K) (FF D) (Polynomial.C a)) =
      HahnSeries.single 0 (algebraMap K (Kμ w.μ) a) := by
    rw [← algebraMap_rat_eq, ← HahnSeries.C_apply]
    exact hε.2.2.2 a
  have hz0 := orderTop_nonneg hε z
  rw [neg_neg, le_orderTop_iff_coeff]
  intro i hi
  change (ε (z.1 - algebraMap (Polynomial K) (FF D) (Polynomial.C a))).coeff i = 0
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

section Red

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
  {mci : MaxCert K} {s : (WSuppK K W)} {m : Mults}

lemma checkMults_of_spec (h1 : m.fin.length = s.fins.length)
    (h2 : ∀ k (hk : k < s.fins.length), (m.fin.getD k []).length = s.fins[k].places.length)
    (h3 : m.inf.length = s.inf.places.length) : checkMults s m = true := by
  simp only [checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨h1, fun fm hfm => ?_⟩, h3⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfm
  rw [List.length_zip] at hk
  have hk1 : k < s.fins.length := by omega
  have := h2 k hk1
  rw [List.getD_eq_getElem _ _ (by omega)] at this
  simpa [List.getElem_zip] using this

lemma checkMults_of_subA {A : Bool × ℕ × ℕ} (h : checkMults s (m.subA A) = true) : checkMults s m = true := by
  obtain ⟨h1, h2, h3⟩ := checkMults_spec h
  unfold Mults.subA at h1 h2 h3
  split_ifs at h1 h2 h3 with hA
  · exact checkMults_of_spec h1 h2 (by rwa [List.length_modify] at h3)
  · rw [List.length_modify] at h1
    refine checkMults_of_spec h1 (fun k hk => ?_) h3
    have := h2 k hk
    rw [getD_modify _ _ _ _ _ (by omega)] at this
    split_ifs at this
    · rwa [List.length_modify] at this
    · exact this

lemma wdivFun_nonneg (h0 : ∀ l ∈ m.fin, ∀ x ∈ l, 0 ≤ x) (h1 : ∀ x ∈ m.inf, 0 ≤ x) (q : Place C) :
    0 ≤ wdivFun C s m q := by
  classical
  cases q with
  | inl v =>
    simp only [wdivFun]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨fm, hfm, hwk'⟩ := List.mem_flatMap.1 hwk
    split_ifs
    · exact h0 _ (List.of_mem_zip hfm).2 _ (List.of_mem_zip hwk').2
    · exact le_rfl
  | inr w =>
    simp only [wdivFun]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨wk, hwk, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact h1 _ (List.of_mem_zip hwk).2
    · exact le_rfl

/-- Lowering a finite listed place's multiplicity subtracts that place. -/
lemma wdivFun_subA_fin (hs : SuppFacts S C B mc Bi mci s) (hm : checkMults s m = true)
    {A : Bool × ℕ × ℕ} (hm' : checkMults s (m.subA A) = true) (hA : A.1 = false)
    (hk : A.2.1 < s.fins.length) (hi : A.2.2 < s.fins[A.2.1].places.length) (v₀ : HeightOneSpectrum (OC C))
    (hv₀ : PlaceIs C s.fins[A.2.1].places[A.2.2] v₀.asIdeal) (q : Place C) :
    wdivFun C s (m.subA A) q = wdivFun C s m q - Finsupp.single (.inl v₀ : Place C) 1 q := by
  classical
  obtain ⟨hBF, hBspan, -, hfib, -, -, hdist⟩ := id hs
  have hmax := hBF
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hm
  have hfin : (m.subA A).fin = m.fin.modify A.2.1 (·.modify A.2.2 (· - 1)) := by
    simp [Mults.subA, hA]
  have hinf : (m.subA A).inf = m.inf := by simp [Mults.subA, hA]
  cases q with
  | inr w =>
    obtain ⟨i', hi', hPl⟩ := inf_listed_of C hs w
    rw [wdivFun_inr_of C hs hm' i' hi' w hPl, wdivFun_inr_of C hs hm i' hi' w hPl, hinf,
      Finsupp.single_apply, if_neg (by simp)]
    ring
  | inl v =>
    by_cases hn : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal
    · obtain ⟨fw, hfw, w, hw, hPl⟩ := hn
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hw
      rw [wdivFun_inl_of C hs hm' k hk' i' hi' v hPl, wdivFun_inl_of C hs hm k hk' i' hi' v hPl, hfin,
        getD_modify _ _ _ _ _ (by omega)]
      -- the place `A` names is `v` iff the indices agree
      have hiff : v₀ = v ↔ A.2.1 = k ∧ A.2.2 = i' := by
        constructor
        · rintro rfl
          by_contra hne
          haveI := v₀.isPrime
          by_cases hkk : A.2.1 = k
          · subst hkk
            have hii : (⟨A.2.2, hi⟩ : Fin s.fins[A.2.1].places.length) ≠ ⟨i', hi'⟩ :=
              fun h => hne ⟨rfl, Fin.mk.inj_iff.1 h⟩
            exact placeIs_inj hmax _ (hfib _ (List.getElem_mem hk)) hii hv₀ hPl
          · have hne' : s.fins[A.2.1].π ≠ s.fins[k].π := by
              have := hdist A.2.1 k hk hk' hkk
              simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] using this
            exact placeIs_disjoint (hfib _ (List.getElem_mem hk)) (hfib _ (List.getElem_mem hk')) hne'
              (List.getElem_mem hi) (List.getElem_mem hi') hv₀ hPl
        · rintro ⟨rfl, rfl⟩
          obtain ⟨vc, -, -, -, huniq, -, -⟩ := fibre_place B mc hmax s.fins[A.2.1]
            (hfib _ (List.getElem_mem hk)) ⟨A.2.2, hi⟩
          exact ((huniq v₀).1 hv₀).trans ((huniq v).1 hPl).symm
      rw [Finsupp.single_apply]
      have hlen : i' < (m.fin.getD k []).length := by rw [hl2 k hk']; exact hi'
      by_cases hk2 : A.2.1 = k
      · rw [if_pos hk2, getD_modify _ _ _ _ _ hlen]
        by_cases hi2 : A.2.2 = i'
        · rw [if_pos hi2, if_pos (Sum.inl_injective.eq_iff.2 (hiff.2 ⟨hk2, hi2⟩))]
        · rw [if_neg hi2, if_neg (fun h => hi2 (hiff.1 (Sum.inl_injective h)).2), sub_zero]
      · rw [if_neg hk2, if_neg (fun h => hk2 (hiff.1 (Sum.inl_injective h)).1), sub_zero]
    · push Not at hn
      rw [wdivFun_inl_zero C v hn, wdivFun_inl_zero C v hn, Finsupp.single_apply, if_neg]
      · ring
      · intro h
        obtain rfl := Sum.inl_injective h
        exact hn _ (List.getElem_mem hk) _ (List.getElem_mem hi) hv₀

/-- Lowering an infinite listed place's multiplicity subtracts that place. -/
lemma wdivFun_subA_inf (hs : SuppFacts S C B mc Bi mci s) (hm : checkMults s m = true)
    {A : Bool × ℕ × ℕ} (hm' : checkMults s (m.subA A) = true) (hA : A.1 = true)
    (hi : A.2.2 < s.inf.places.length) (w₀ : InfPlace C)
    (hw₀ : PlaceIs C.atInf s.inf.places[A.2.2] w₀.1.asIdeal) (q : Place C) :
    wdivFun C s (m.subA A) q = wdivFun C s m q - Finsupp.single (.inr w₀ : Place C) 1 q := by
  classical
  obtain ⟨-, -, hBi, -, hfi, -, -⟩ := id hs
  obtain ⟨-, -, hl3⟩ := checkMults_spec hm
  have hfin : (m.subA A).fin = m.fin := by simp [Mults.subA, hA]
  have hinf : (m.subA A).inf = m.inf.modify A.2.2 (· - 1) := by simp [Mults.subA, hA]
  cases q with
  | inl v =>
    have e : ∀ m' : Mults, m'.fin = m.fin → wdivFun C s m' (.inl v) = wdivFun C s m (.inl v) := by
      intro m' h; simp only [wdivFun, h]
    rw [e _ hfin, Finsupp.single_apply, if_neg (by simp)]
    ring
  | inr w =>
    obtain ⟨i', hi', hPl⟩ := inf_listed_of C hs w
    rw [wdivFun_inr_of C hs hm' i' hi' w hPl, wdivFun_inr_of C hs hm i' hi' w hPl, hinf,
      getD_modify _ _ _ _ _ (by omega), Finsupp.single_apply]
    have hiff : w₀ = w ↔ A.2.2 = i' := by
      constructor
      · rintro rfl
        by_contra hne
        have hii : (⟨A.2.2, hi⟩ : Fin s.inf.places.length) ≠ ⟨i', hi'⟩ := fun h => hne (Fin.mk.inj_iff.1 h)
        exact placeIs_inj hBi _ hfi hii hw₀ hPl
      · rintro rfl
        obtain ⟨vc, -, -, -, huniq, -, -⟩ := fibre_place Bi mci hBi s.inf hfi ⟨A.2.2, hi⟩
        exact Subtype.ext (((huniq w₀.1).1 hw₀).trans ((huniq w.1).1 hPl).symm)
    by_cases hi2 : A.2.2 = i'
    · rw [if_pos hi2, if_pos (Sum.inr_injective.eq_iff.2 (hiff.2 hi2))]
    · rw [if_neg hi2, if_neg (fun h => hi2 (hiff.1 (Sum.inr_injective h))), sub_zero]

end Red

section Check

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

variable (S) in
/-- **D-S7 (G4b).** A passing reduction certificate: the divisor is maximally reduced along the
place `A` names, on the side `A.1` names (v2, review M-3), and that place is rational. -/
theorem reduced_of_check (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : (WSuppK K W)) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert K)
    (h : checkRedK S C B mc Bi mci s m A lc = true) :
    ∃ (D : Divisor C) (p : Place C), ⇑D = wdivFun C s m ∧
      (if A.1 then ∃ w : InfPlace C, p = .inr w ∧ PlaceIs C.atInf (s.placeAt A) w.1.asIdeal
       else ∃ v, p = .inl v ∧ PlaceIs C (s.placeAt A) v.asIdeal) ∧
      Place.IsRational C p ∧ IsReducedAlong C p D := by
  simp only [checkRedK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hfin0, hinf0⟩, hidx⟩, hdeg⟩, hL⟩, hd⟩ := h
  have sp := checkL_spec C B mc Bi mci s (m.subA A) lc hL
  have hm := checkMults_of_subA sp.mults
  obtain ⟨hBF, hBspan, hBi, hfib, hfi, hπ, -⟩ := sp.supp
  have hmax := hBF
  obtain ⟨D, hD⟩ := wdiv_exists_of C B mc Bi mci s m sp.supp hm
  obtain ⟨D', hD', hL0⟩ := L_eq_bot S C B mc Bi mci s (m.subA A) lc hL hd
  have hnn : 0 ≤ D := Finsupp.le_def.2 fun q => by
    rw [show D q = wdivFun C s m q from congrFun hD q]
    exact wdivFun_nonneg C hfin0 hinf0 q
  cases hA : A.1 with
  | false =>
    rw [hA] at hidx
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at hidx
    obtain ⟨hk, hi⟩ := hidx
    rw [List.getD_eq_getElem _ _ hk] at hi
    have hfw := hfib _ (List.getElem_mem hk)
    obtain ⟨v₀, ε₀, hε₀, -, huniq, hbr, -⟩ := fibre_place B mc hmax s.fins[A.2.1] hfw ⟨A.2.2, hi⟩
    have hPA : s.placeAt A = s.fins[A.2.1].places[A.2.2] := by
      simp only [WSuppK.placeAt, hA, Bool.false_eq_true, if_false]
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi]
    have hv₀ : PlaceIs C s.fins[A.2.1].places[A.2.2] v₀.asIdeal := (huniq v₀).2 rfl
    have pcw := placeCheck_of ((checkFibre_spec hfw).1 _ (List.getElem_mem hi))
    have : Fact (Irreducible (CPolynomial.toPoly s.fins[A.2.1].places[A.2.2].μ)) :=
      ⟨S.sound _ _ pcw.μIrr⟩
    refine ⟨D, .inl v₀, hD, ⟨v₀, rfl, hPA ▸ hv₀⟩, ?_, hnn, ?_⟩
    · rw [hPA, CPolynomial.natDegree_toPoly] at hdeg
      exact rational_of_deg_one (monic_of_lc pcw.μlc) hdeg hε₀ v₀ hbr
    · have e : D - Finsupp.single (.inl v₀ : Place C) 1 = D' := Finsupp.ext fun q => by
        rw [Finsupp.sub_apply, show D q = wdivFun C s m q from congrFun hD q,
          show D' q = wdivFun C s (m.subA A) q from congrFun hD' q,
          wdivFun_subA_fin C sp.supp hm sp.mults hA hk hi v₀ hv₀ q]
      rw [e, hL0]
  | true =>
    rw [hA] at hidx
    simp only [if_true, decide_eq_true_eq] at hidx
    obtain ⟨v₀, ε₀, hε₀, -, huniq, hbr, hmem⟩ := fibre_place Bi mci hBi s.inf hfi ⟨A.2.2, hidx⟩
    have hX : algebraMap (Polynomial K) (OC C.atInf) Polynomial.X ∈ v₀.asIdeal := by
      rwa [hπ, pXK, CPolynomial.X_toPoly] at hmem
    set w₀ : InfPlace C := ⟨v₀, hX⟩
    have hPA : s.placeAt A = s.inf.places[A.2.2] := by
      simp only [WSuppK.placeAt, hA, if_true]
      rw [List.getD_eq_getElem _ _ hidx]
    have hw₀ : PlaceIs C.atInf s.inf.places[A.2.2] w₀.1.asIdeal := (huniq v₀).2 rfl
    have pcw := placeCheck_of ((checkFibre_spec hfi).1 _ (List.getElem_mem hidx))
    have : Fact (Irreducible (CPolynomial.toPoly s.inf.places[A.2.2].μ)) :=
      ⟨S.sound _ _ pcw.μIrr⟩
    refine ⟨D, .inr w₀, hD, ⟨w₀, rfl, hPA ▸ hw₀⟩, ?_, hnn, ?_⟩
    · rw [hPA, CPolynomial.natDegree_toPoly] at hdeg
      exact rational_of_deg_one (monic_of_lc pcw.μlc) hdeg hε₀ v₀ hbr
    · have e : D - Finsupp.single (.inr w₀ : Place C) 1 = D' := Finsupp.ext fun q => by
        rw [Finsupp.sub_apply, show D q = wdivFun C s m q from congrFun hD q,
          show D' q = wdivFun C s (m.subA A) q from congrFun hD' q,
          wdivFun_subA_inf C sp.supp hm sp.mults hA hidx w₀ hw₀ q]
      rw [e, hL0]

end Check

end Risch.GC.K
