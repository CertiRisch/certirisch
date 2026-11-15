import Risch.JacK.MumDiv

/-!
# ADR 0027 K6 (F5 foundations): the coordinate ring and its point valuations

`CR P = k[x][Y]/(Y² − P)`, the coordinate ring of `y² = P` (a genuine commutative ring, so Cantor's
generator identities hold by `linear_combination`). At a non-Weierstrass point `(a, b)` the ring
hom `homPt : CR P → k⟦t⟧` (`x ↦ a + t`, `y ↦` the branch) has `order ∘ homPt = ordAt`
(`ordCR_ofAB`): F1's orders are valuations (multiplicative, ultrametric) on `CR P`.
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type*} [Field k]

/-- The coordinate ring of `y² = P`. -/
abbrev CR (P : k[X]) := AdjoinRoot (X ^ 2 - C P : (k[X])[X])

/-- `A + B·y` in `CR P`. -/
noncomputable def ofAB (P A B : k[X]) : CR P :=
  AdjoinRoot.of _ A + AdjoinRoot.of _ B * AdjoinRoot.root _

/-- `k[x] → k⟦t⟧`, `A ↦ A(a + t)`. -/
noncomputable def shHom (a : k) : k[X] →+* PowerSeries k :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.compRingHom (X + C a))

lemma shHom_apply (a : k) (A : k[X]) : shHom a A = sh a A := rfl

/-- The point hom at `(a, b)`, `b ≠ 0` (`y ↦` the branch). -/
noncomputable def homPt (P : k[X]) (a b : k) (hY : br P a b ^ 2 = sh a P) : CR P →+* PowerSeries k :=
  AdjoinRoot.lift (shHom a) (br P a b) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, shHom_apply, hY, sub_self])

lemma homPt_ofAB (P : k[X]) (a b : k) (hY : br P a b ^ 2 = sh a P) (A B : k[X]) :
    homPt P a b hY (ofAB P A B) = sh a A + sh a B * br P a b := by
  simp only [ofAB, map_add, map_mul, homPt, AdjoinRoot.lift_of, AdjoinRoot.lift_root, shHom_apply]

/-- **`ordAt` is the order of the point hom** (non-Weierstrass points). -/
lemma ordAt_eq_homPt (h2 : (2 : k) ≠ 0) (P A B : k[X]) {a b : k} (hb : b ≠ 0)
    (hab : b ^ 2 = P.eval a) :
    ordAt P A B a b = (homPt P a b (br_spec h2 P hb hab).1 (ofAB P A B)).order := by
  rw [homPt_ofAB]; simp only [ordAt, hb, ↓reduceIte]

/-! ## Weierstrass points -/

lemma order_le_order_rescale (c : k) (φ : PowerSeries k) : φ.order ≤ (PowerSeries.rescale c φ).order := by
  refine PowerSeries.le_order _ _ fun i hi => ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_of_lt_order i hi, mul_zero]

lemma order_rescale_neg_one (φ : PowerSeries k) : (PowerSeries.rescale (-1 : k) φ).order = φ.order := by
  refine le_antisymm ?_ (order_le_order_rescale _ _)
  have h := order_le_order_rescale (-1 : k) (PowerSeries.rescale (-1 : k) φ)
  rwa [PowerSeries.rescale_rescale, show (-1 : k) * -1 = 1 by ring, PowerSeries.rescale_one,
    RingHom.id_apply] at h

lemma mem_span_X_iff (s : PowerSeries k) :
    s ∈ Ideal.span {(PowerSeries.X : PowerSeries k)} ↔ PowerSeries.constantCoeff s = 0 := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

lemma aeval_eq_eval_map_C (x : PowerSeries k) (P : k[X]) : aeval x P = (P.map PowerSeries.C).eval x := by
  rw [aeval_def, eval₂_eq_eval_map]; rfl

lemma constantCoeff_aeval (x : PowerSeries k) (P : k[X]) :
    PowerSeries.constantCoeff (aeval x P) = P.eval (PowerSeries.constantCoeff x) := by
  rw [aeval_def, hom_eval₂]
  have : (PowerSeries.constantCoeff (R := k)).comp (algebraMap k (PowerSeries k)) = RingHom.id k :=
    RingHom.ext fun c => by simp
  rw [this]; rfl

/-- **The Weierstrass parameter**: `x(t)` with `P(x(t)) = t²`, `x(0) = a` (a simple root). -/
lemma exists_wpar {P : k[X]} {a : k} (ha : P.eval a = 0) (hd : P.derivative.eval a ≠ 0) :
    ∃ x : PowerSeries k, aeval x P = PowerSeries.X ^ 2 ∧ PowerSeries.constantCoeff x = a := by
  set F : (PowerSeries k)[X] := P.map PowerSeries.C - C (PowerSeries.X ^ 2)
  have hev : ∀ G : k[X], (G.map PowerSeries.C).eval (PowerSeries.C a) = PowerSeries.C (G.eval a) :=
    fun G => by rw [eval_map, eval₂_at_apply]
  obtain ⟨x, hx, hx0⟩ := Risch.GC.exists_isRoot_of_isAdicComplete (Ideal.span {PowerSeries.X}) F
    (PowerSeries.C a) (by
      rw [mem_span_X_iff, eval_sub, hev, eval_C, ha, map_zero, zero_sub, map_neg, map_pow,
        PowerSeries.constantCoeff_X, zero_pow two_ne_zero, neg_zero]) (by
      apply IsUnit.map
      rw [derivative_sub, derivative_C, sub_zero, derivative_map, hev,
        PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
      exact isUnit_iff_ne_zero.2 hd)
  refine ⟨x, ?_, ?_⟩
  · have := hx; rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at this
    rw [aeval_eq_eval_map_C]; exact this
  · have := (mem_span_X_iff _).1 hx0
    rwa [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at this

lemma rescale_aeval (c : k) (x : PowerSeries k) (A : k[X]) :
    PowerSeries.rescale c (aeval x A) = aeval (PowerSeries.rescale c x) A := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  refine RingHom.ext fun r => ?_
  have hc : (algebraMap k (PowerSeries k)) r = PowerSeries.C r := rfl
  ext n
  simp only [RingHom.comp_apply, hc, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

/-- **The Weierstrass parameter is even** (uniqueness of the Hensel root). -/
lemma wpar_even {P : k[X]} {a : k} (hd : P.derivative.eval a ≠ 0) {x : PowerSeries k}
    (hx : aeval x P = PowerSeries.X ^ 2) (hx0 : PowerSeries.constantCoeff x = a) :
    PowerSeries.rescale (-1 : k) x = x := by
  set x' := PowerSeries.rescale (-1 : k) x
  have hx' : aeval x' P = PowerSeries.X ^ 2 := by
    rw [← rescale_aeval, hx, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, neg_one_sq,
      map_one, one_mul]
  have hx'0 : PowerSeries.constantCoeff x' = a := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hx0]
  set δ := x - x'
  obtain ⟨K, hK⟩ := Polynomial.binomExpansion (P.map PowerSeries.C) x' δ
  rw [show x' + δ = x by ring, ← aeval_eq_eval_map_C, ← aeval_eq_eval_map_C, hx, hx',
    derivative_map, ← aeval_eq_eval_map_C] at hK
  have hprod : δ * (aeval x' (derivative P) + K * δ) = 0 := by linear_combination -hK
  have hne : aeval x' (derivative P) + K * δ ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_add, map_mul, constantCoeff_aeval, hx'0, map_zero] at this
    have hδ0 : PowerSeries.constantCoeff δ = 0 := by
      rw [map_sub, hx0, hx'0, sub_self]
    rw [hδ0, mul_zero, add_zero] at this
    exact hd this
  have := (mul_eq_zero.1 hprod).resolve_right hne
  exact (sub_eq_zero.1 this).symm

/-- The point hom at a Weierstrass point (`x ↦ x(t)`, `y ↦ t`). -/
noncomputable def homW (P : k[X]) (x : PowerSeries k) (hx : aeval x P = PowerSeries.X ^ 2) :
    CR P →+* PowerSeries k :=
  AdjoinRoot.lift (aeval x).toRingHom PowerSeries.X (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    show PowerSeries.X ^ 2 - aeval x P = 0
    rw [hx, sub_self])

lemma homW_ofAB (P : k[X]) (x : PowerSeries k) (hx : aeval x P = PowerSeries.X ^ 2) (A B : k[X]) :
    homW P x hx (ofAB P A B) = aeval x A + aeval x B * PowerSeries.X := by
  simp only [ofAB, map_add, map_mul, homW, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  rfl

lemma add_self_eq_two_mul_iff {o : ℕ∞} {e : ℕ} : o + o = ((2 * e : ℕ) : ℕ∞) ↔ o = e := by
  induction o using ENat.recTopCoe with
  | top =>
    exact ⟨fun h => absurd h (by rw [top_add]; exact ENat.top_ne_natCast _),
      fun h => absurd h (ENat.top_ne_natCast _)⟩
  | coe n => norm_cast; omega

/-- **`ordAt` is the order of the point hom** (Weierstrass points). -/
lemma ordAt_eq_homW {P : k[X]} {a : k} (ha : P.eval a = 0) (hd : P.derivative.eval a ≠ 0)
    {x : PowerSeries k} (hx : aeval x P = PowerSeries.X ^ 2) (hx0 : PowerSeries.constantCoeff x = a)
    (A B : k[X]) : ordAt P A B a 0 = (homW P x hx (ofAB P A B)).order := by
  rw [homW_ofAB]
  simp only [ordAt, ↓reduceIte]
  set φ := aeval x A + aeval x B * PowerSeries.X
  set φm := aeval x A - aeval x B * PowerSeries.X
  have hprod : φ * φm = aeval x (nrm P A B) := by
    simp only [φ, φm, nrm, map_sub, map_mul, map_pow, hx]; ring
  have hres : PowerSeries.rescale (-1 : k) φ = φm := by
    simp only [φ, φm, map_add, map_mul, rescale_aeval, wpar_even hd hx hx0, PowerSeries.rescale_X,
      map_neg, map_one]
    ring
  have hom : φm.order = φ.order := by rw [← hres, order_rescale_neg_one]
  by_cases hN : nrm P A B = 0
  · have h0 : φ * φm = 0 := by rw [hprod, hN, map_zero]
    have hφ : φ = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · have : φm.order = ⊤ := by rw [h, PowerSeries.order_zero]
        rw [hom] at this; exact PowerSeries.order_eq_top.1 this
    rw [hN, hφ, PowerSeries.order_zero, sh, Polynomial.zero_comp, Polynomial.coe_zero,
      PowerSeries.order_zero]
  · set e := rootMultiplicity a (nrm P A B)
    obtain ⟨q, hq, hqa⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hN a
    have hqa' : q.eval a ≠ 0 := fun h => hqa (dvd_iff_isRoot.2 h)
    -- `x − a` has order `2`
    obtain ⟨P1, hP1⟩ : ∃ P1 : k[X], P = (X - C a) * P1 :=
      ⟨P /ₘ (X - C a), ((mul_divByMonic_eq_iff_isRoot).2 ha).symm⟩
    have hP1a : P1.eval a ≠ 0 := by
      intro h0
      apply hd
      rw [hP1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, h0]
    have hxa : (x - algebraMap k (PowerSeries k) a).order = 2 := by
      have h := congrArg PowerSeries.order hx
      rw [hP1, map_mul, map_sub, aeval_X, aeval_C, PowerSeries.order_mul,
        PowerSeries.order_zero_of_isUnit (f := aeval x P1) (by
          rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_aeval, hx0]
          exact isUnit_iff_ne_zero.2 hP1a), add_zero, PowerSeries.order_X_pow] at h
      simpa using h
    have hNx : (aeval x (nrm P A B)).order = ((2 * e : ℕ) : ℕ∞) := by
      rw [hq, map_mul, map_pow, map_sub, aeval_X, aeval_C, PowerSeries.order_mul,
        PowerSeries.order_pow, hxa, PowerSeries.order_zero_of_isUnit (f := aeval x q) (by
          rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_aeval, hx0]
          exact isUnit_iff_ne_zero.2 hqa'), add_zero, nsmul_eq_mul]
      push_cast; ring
    rw [← hprod, PowerSeries.order_mul, hom] at hNx
    rw [order_sh_eq _ hN a, (add_self_eq_two_mul_iff).1 hNx]

end Risch.JacK.Mum
