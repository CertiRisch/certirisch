import Risch.Analytic.Tau

/-! # ADR 0069 §28 (the τ step): controls, probes and non-vacuity

* **C1–C3** (§28.4): τ-N without `NonConstAt`, τ-E and τ-NC without `t ∉ range ℂ`; each genuinely false.
* **C4** (§28.4, added at the build): τ-HK without `hc` is false. Over `ℚ(i)`, the honest hom for `σC` read against
  the conjugate embedding gives `I = -I`.
* **C5** (§28.9): the signed-off pointwise `rootFn_rational` is false. `S = (1/x)·T + 1`, `α = 1` gives
  `rootFn = 1 + z⁻¹` (Lean's `0⁻¹ = 0`), which is no `p/q` everywhere.
* **Probes:** a pole of `τ` (`τ = 1/z` at `0`); a critical point (`τ = z²` at `0`, `τ′(0) = 0`): τ-H, τ-NC and τ-N
  hold; the trivial witness (the empty certificate reads as `0`).
* **Non-vacuity** (checklist 10): `homAt`, `homAtK` exist for every non-constant germ; shown at `z²`.
-/

namespace Risch.Analytic.Tau.Test

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6e Risch.Analytic.Tau Risch.Trig
open Polynomial Filter Topology
open scoped Differential

/-! ## Controls -/

/-- **C1** (genuinely false): τ-N without `NonConstAt`, at `τ ≡ 0`, `p = X`, `q = 1`. -/
theorem ctl_comp_without_nonconst :
    ¬ (∀ (τ : ℂ → ℂ) (s : ℂ), MeromorphicAt τ s → ∀ {p q : ℂ[X]}, p ≠ 0 → q ≠ 0 →
        ∀ᶠ w in 𝓝[≠] s, p.eval (τ w) / q.eval (τ w) ≠ 0) := by
  intro h
  have := h (fun _ => 0) 0 (MeromorphicAt.const 0 0) (p := Polynomial.X) (q := 1) Polynomial.X_ne_zero one_ne_zero
  obtain ⟨w, hw⟩ := this.exists
  simp at hw

/-- **C2** (genuinely false): τ-E without `ht`, at `t = 0` (no ring hom out of `ℚ(x)` sends `x` to `0`). -/
theorem ctl_evalAt_without_ht :
    ¬ (∀ (s : ℂ) (t : M s), ∃ φ : Lvl 0 →+* M s, φ (Lvl.x 0) = t ∧
        ∀ g : Lvl 0, Risch.Sqrt.evalAt ℂ t g = φ g) := by
  intro h
  obtain ⟨φ, hφ, -⟩ := h 0 0
  have hx : (Lvl.x 0 : Lvl 0) ≠ 0 := Lvl.x_ne_zero 0
  exact hx (by simpa using (map_eq_zero φ).1 hφ)

/-- **C3** (genuinely false): τ-NC without `ht` (a constant germ). -/
theorem ctl_nonConst_without_ht :
    ¬ (∀ (s : ℂ) (τ : ℂ → ℂ) (t : M s), GermOf s τ t → NonConstAt s τ) := by
  intro h
  have := h 0 (fun _ => 0) 0 GermOf.zero 0
  simp [NonConstAt] at this

/-- **C4** (genuinely false): τ-HK without `hc`. Over `ℚ(i)`, `ψ` honest for `σC` but read against `conj ∘ σC`. -/
theorem ctl_lvlKFn_without_hc :
    ¬ (∀ (σ : QI →+* ℂ) (ψ : LvlK QI 0 →+* M 0), GermOf 0 id (ψ (LvlK.x 0)) →
        ∀ a : LvlK QI 0, GermOf 0 (fun w => lvlKFn σ a (id w)) (ψ a)) := by
  intro h
  have hX := Analytic.X_not_const (0 : ℂ)
  have hX' : Analytic.X (0 : ℂ) ∉ (algebraMap ℂ (M 0)).range := fun ⟨c, hc⟩ => hX ⟨c, hc⟩
  set σ' : QI →+* ℂ := (starRingEnd ℂ).comp σC
  have h1 := germ_lvlKFn_comp σ' (homAtK σ' _ hX') (homAtK_const σ' hX') (by rw [homAtK_x]; exact GermOf.X)
    (LvlK.const ι)
  have h2 := h σ' (homAtK σC _ hX') (by rw [homAtK_x]; exact GermOf.X) (LvlK.const ι)
  have h3 := GermOf.unique h1 h2
  rw [homAtK_const, homAtK_const, σC_ι] at h3
  have h4 := (algebraMap ℂ (M 0)).injective h3
  simp only [σ', RingHom.comp_apply] at h4
  rw [σC_ι, Complex.conj_I] at h4
  have := congrArg Complex.im h4
  norm_num at this

/-! ## C5: the pointwise `rootFn_rational` is false -/

/-- `lvlFn (1/x)` is `z ↦ z⁻¹` everywhere (`0` at `0`). -/
theorem lvlFn_inv_x (z : ℂ) : lvlFn (Lvl.x 0)⁻¹ z = z⁻¹ := by
  rw [lvlFn_eq, map_inv₀, eRF_x]
  set N := (RatFunc.X⁻¹ : RatFunc ℚ).num
  set D := (RatFunc.X⁻¹ : RatFunc ℚ).denom
  have hD : D ≠ 0 := RatFunc.denom_ne_zero _
  have hXD : Polynomial.X * N = D := by
    have h := RatFunc.num_div_denom (RatFunc.X⁻¹ : RatFunc ℚ)
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    have hD' : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hD
    have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    rw [map_mul, RatFunc.algebraMap_X]
    rw [div_eq_iff hD'] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hX0, one_mul]
  have hu : IsUnit N := (RatFunc.isCoprime_num_denom _).isUnit_of_dvd' dvd_rfl ⟨Polynomial.X, by rw [mul_comm]; exact hXD.symm⟩
  obtain ⟨c, hc, hcN⟩ := Polynomial.isUnit_iff.1 hu
  rw [← hXD, ← hcN]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne_zero
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, eval_mul, eval_X, eval_C, eq_ratCast]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · field_simp

/-- The root sum `S = (1/x)·T + 1` (other fields unused by `rootFn`). -/
noncomputable def rsC5 : RootSumX 0 :=
  { R := 0, S := CompPoly.CPolynomial.ringEquiv.symm (Polynomial.C (Lvl.x 0)⁻¹ * Polynomial.X + Polynomial.C 1),
    u := 0, v := 0, A := 0, B := 0, Q := 0, e := 0, g := 0, H := 0 }

theorem rootFn_rsC5 (z : ℂ) : rootFn rsC5 1 z = 1 + z⁻¹ := by
  have hS : CompPoly.CPolynomial.toPoly rsC5.S =
      Polynomial.C (Lvl.x 0)⁻¹ * Polynomial.X + Polynomial.C 1 := by
    rw [← CompPoly.CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
  have hdeg : (Polynomial.C (Lvl.x 0 : Lvl 0)⁻¹ * Polynomial.X + Polynomial.C 1).natDegree = 1 :=
    Polynomial.natDegree_linear (inv_ne_zero (Lvl.x_ne_zero 0))
  rw [rootFn, hS, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true, ite_false,
    one_ne_zero, zero_ne_one, add_zero, zero_add, one_pow, mul_one, lvlFn_inv_x]
  rw [show lvlFn (1 : Lvl 0) z = 1 by rw [lvlFn_eq, map_one, RatFunc.num_one, RatFunc.denom_one]; simp]

/-- **C5.** The signed-off `rootFn_rational` (pointwise) is false; `rootFn_rational'` (off the poles) replaces it. -/
theorem ctl_rootFn_rational_false :
    ¬ ∀ (rs : RootSumX 0) (α : ℂ), ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, rootFn rs α z = p.eval z / q.eval z := by
  intro h
  obtain ⟨p, q, hq, hpq⟩ := h rsC5 1
  simp only [rootFn_rsC5] at hpq
  -- off `0` and the roots of `q`: `z·p = (z+1)·q`
  have hpoly : Polynomial.X * p - (Polynomial.X + 1) * q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hfin : ((q.roots.toFinset : Set ℂ) ∪ {0}).Finite := (Finset.finite_toSet _).union (Set.finite_singleton 0)
    refine (hfin.infinite_compl).mono fun z hz => ?_
    simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_singleton_iff,
      not_or] at hz
    have hqz : q.eval z ≠ 0 := fun h0 => hz.1 ((Polynomial.mem_roots hq).2 h0)
    have := hpq z
    rw [eq_div_iff hqz] at this
    show IsRoot _ z
    simp only [IsRoot, eval_sub, eval_mul, eval_X, eval_add, eval_one]
    rw [← this]
    linear_combination (q.eval z) * mul_inv_cancel₀ hz.2
  have h0 := congrArg (Polynomial.eval 0) hpoly
  simp only [eval_sub, eval_mul, eval_X, eval_add, eval_one, zero_mul, zero_add, one_mul, zero_sub, eval_zero,
    neg_eq_zero] at h0
  have := hpq 0
  rw [h0, div_zero, inv_zero, add_zero] at this
  exact one_ne_zero this

/-! ## Probes and non-vacuity -/

/-- Probe (pole at `s`): `τ = 1/z` at `0`; the composition stays meromorphic. -/
example (a : Lvl 0) : MeromorphicAt (fun w => lvlFn a ((fun z : ℂ => z⁻¹) w)) 0 :=
  lvlFn_comp_mero a (MeromorphicAt.id 0).inv

/-- Probe (trivial witness): the empty certificate reads as the germ of `0`, so the identity says `certValAt = 0`. -/
example {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t) (ht : t ∉ (algebraMap ℂ (M s)).range) :
    Risch.Sqrt.certValAt ℂ t 0 [] [] = 0 := by
  have h := germ_certValAt_comp hτ ht 0 [] []
  refine GermOf.unique h (GermOf.zero.congr fun w => ?_)
  simp [termsComp, baseTerms, lvlFn_eq]

/-- The germ of `z²` at `0` is not constant (`(X²)′ = 2X ≠ 0`). -/
theorem sq_not_const : Analytic.X (0 : ℂ) ^ 2 ∉ (algebraMap ℂ (M 0)).range := by
  rintro ⟨c, hc⟩
  have h := congrArg (fun a : M 0 => a′) hc
  simp only [Analytic.const_deriv, Derivation.leibniz_pow, Analytic.X_deriv] at h
  have hX := Analytic.X_ne_zero 0
  exact hX (by simpa [nsmul_eq_mul] using h.symm)

theorem germ_sq : GermOf 0 (fun w : ℂ => w ^ 2) (Analytic.X 0 ^ 2) := GermOf.X.pow 2

/-- Probe (critical point, `τ = z²` at `0`) and non-vacuity of τ-H: `homAt` exists; τ-H, τ-NC, τ-N hold. -/
example (a : Lvl 0) : GermOf 0 (fun w => lvlFn a ((fun z : ℂ => z ^ 2) w)) (homAt _ sq_not_const a) := by
  refine germ_lvlFn_comp _ ?_ a
  rw [homAt_apply, eRF_x, ← RatFunc.algebraMap_X, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X),
    ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
  simpa using germ_sq

example : NonConstAt 0 (fun z : ℂ => z ^ 2) := nonConst_of_germ germ_sq sq_not_const

example {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), p.eval (w ^ 2) / q.eval (w ^ 2) ≠ 0 :=
  comp_eventually_ne ((MeromorphicAt.id 0).pow 2) (nonConst_of_germ germ_sq sq_not_const) hp hq

/-- Non-vacuity of τ-HK at `z²`: `homAtK` satisfies `hc` and `hτ`. -/
example (a : LvlK QI 0) :
    GermOf 0 (fun w => lvlKFn σC a ((fun z : ℂ => z ^ 2) w)) (homAtK σC _ sq_not_const a) :=
  germ_lvlKFn_comp σC _ (homAtK_const σC sq_not_const) (by rw [homAtK_x]; exact germ_sq) a

/-- τ-C at a real coordinate: τ-T's hypothesis from a parametrization identity (`X(t) = t²` at `τ = √`-free
`z ↦ z`, i.e. `evalAt ℂ X x = X` for `X = x`). -/
example : Analytic.X (0 : ℂ) ∉ (algebraMap ℂ (M 0)).range :=
  not_const_of_param (Lvl.x 0) (by
    obtain ⟨φ, hφ, hev⟩ := evalAt_eq_hom (s := 0) (fun ⟨c, hc⟩ => Analytic.X_not_const 0 ⟨c, hc⟩)
    rw [hev, hφ])

/-! ## §28.10: which `q` (the lead's probe), and `q ≠ 0` (condition 2) -/

/-- A coefficient with a simple pole at `0`: if `a·x = P` then off `0` it reads `P(z)/z`, and at `0` (when
`P(0) ≠ 0`) its reduced denominator vanishes, so `lvlFn` reads `0` there. -/
theorem lvlFn_simplePole (a : Lvl 0) (P : ℚ[X]) (hP : eRF a * RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) P) :
    (∀ z : ℂ, z ≠ 0 → lvlFn a z = (P.map (algebraMap ℚ ℂ)).eval z / z) ∧
      (P.eval 0 ≠ 0 → lvlFn a 0 = 0) := by
  set Nn := (eRF a).num
  set Dn := (eRF a).denom
  have hD : Dn ≠ 0 := RatFunc.denom_ne_zero _
  have hD' : algebraMap ℚ[X] (RatFunc ℚ) Dn ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hD
  have h : Nn * Polynomial.X = P * Dn := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    have e : algebraMap ℚ[X] (RatFunc ℚ) Nn = eRF a * algebraMap ℚ[X] (RatFunc ℚ) Dn := by
      rw [eq_comm, ← eq_div_iff hD']; exact (RatFunc.num_div_denom (eRF a)).symm
    rw [map_mul, map_mul, RatFunc.algebraMap_X, ← hP, e]
    ring
  have hdvd : Dn ∣ Polynomial.X :=
    (RatFunc.isCoprime_num_denom (eRF a)).symm.dvd_of_dvd_mul_left ⟨P, by rw [h, mul_comm]⟩
  have hC : ∀ z : ℂ, (Nn.map (algebraMap ℚ ℂ)).eval z * z = (P.map (algebraMap ℚ ℂ)).eval z *
      (Dn.map (algebraMap ℚ ℂ)).eval z := fun z => by
    have := congrArg (fun r => (r.map (algebraMap ℚ ℂ)).eval z) h
    simpa using this
  refine ⟨fun z hz => ?_, fun h0 => ?_⟩
  · obtain ⟨r, hr⟩ := hdvd
    have hDz : (Dn.map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
      intro h0
      have := congrArg (fun r => (r.map (algebraMap ℚ ℂ)).eval z) hr
      simp only [Polynomial.map_X, eval_X, Polynomial.map_mul, eval_mul] at this
      rw [h0, zero_mul] at this
      exact hz this
    rw [lvlFn_eq, div_eq_div_iff hDz hz]
    exact hC z
  · have h00 := hC 0
    rw [mul_zero] at h00
    have hP0 : (P.map (algebraMap ℚ ℂ)).eval 0 ≠ 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      simpa using h0
    have hD0 : (Dn.map (algebraMap ℚ ℂ)).eval 0 = 0 :=
      (mul_eq_zero.1 h00.symm).resolve_left hP0
    rw [lvlFn_eq, hD0, div_zero]

/-- The lead's probe: `S = (−1/x)·T + (1+x)/x`, `α = 1`. The coefficients sum to `1` (reduced fraction `1/1`). -/
noncomputable def rsP : RootSumX 0 :=
  { R := 0, S := CompPoly.CPolynomial.ringEquiv.symm
      (Polynomial.C (-(Lvl.x 0)⁻¹) * Polynomial.X + Polynomial.C (1 + (Lvl.x 0)⁻¹)),
    u := 0, v := 0, A := 0, B := 0, Q := 0, e := 0, g := 0, H := 0 }

theorem rootFn_rsP (z : ℂ) : rootFn rsP 1 z = lvlFn (1 + (Lvl.x 0)⁻¹) z + lvlFn (-(Lvl.x 0)⁻¹) z := by
  have hS : CompPoly.CPolynomial.toPoly rsP.S =
      Polynomial.C (-(Lvl.x 0)⁻¹) * Polynomial.X + Polynomial.C (1 + (Lvl.x 0)⁻¹) := by
    rw [← CompPoly.CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
  have hdeg : (Polynomial.C (-(Lvl.x 0 : Lvl 0)⁻¹) * Polynomial.X + Polynomial.C (1 + (Lvl.x 0)⁻¹)).natDegree = 1 :=
    Polynomial.natDegree_linear (neg_ne_zero.2 (inv_ne_zero (Lvl.x_ne_zero 0)))
  rw [rootFn, hS, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true, ite_false,
    one_ne_zero, zero_ne_one, add_zero, zero_add, one_pow, mul_one]

theorem eRF_c0 : eRF (1 + (Lvl.x 0)⁻¹) * RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1) := by
  rw [map_add, map_one, map_inv₀, eRF_x, map_add, map_one, RatFunc.algebraMap_X, add_mul, one_mul,
    inv_mul_cancel₀ RatFunc.X_ne_zero]

theorem eRF_c1 : eRF (-(Lvl.x 0)⁻¹) * RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) (-1) := by
  rw [map_neg, map_inv₀, eRF_x, neg_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_neg, map_one]

/-- Off `0` the probe's `rootFn` is `1`; at `0` it is `0` (each coefficient reads `0` at its pole). -/
theorem rootFn_rsP_ne {z : ℂ} (hz : z ≠ 0) : rootFn rsP 1 z = 1 := by
  rw [rootFn_rsP, (lvlFn_simplePole _ _ eRF_c0).1 z hz, (lvlFn_simplePole _ _ eRF_c1).1 z hz]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_neg, eval_add, eval_X,
    eval_one, eval_neg]
  field_simp
  ring

theorem rootFn_rsP_zero : rootFn rsP 1 0 = 0 := by
  rw [rootFn_rsP, (lvlFn_simplePole _ _ eRF_c0).2 (by simp), (lvlFn_simplePole _ _ eRF_c1).2 (by simp), add_zero]

/-- With `q` the **reduced** denominator of the sum (`1`, `p = 1`), the identity is false at `0`. -/
theorem probe_reduced_den_false :
    ¬ ∀ z : ℂ, (1 : ℂ[X]).eval z ≠ 0 → rootFn rsP 1 z = (1 : ℂ[X]).eval z / (1 : ℂ[X]).eval z := by
  intro h
  have := h 0 (by simp)
  rw [rootFn_rsP_zero] at this
  simp at this

/-- With the **unreduced** common denominator (`rootFn_rational_den`: `Q = x·x`, which excludes `0`) the statement
holds, as proved; here with the explicit witness `p = q = X·X`. -/
theorem probe_unreduced_den :
    ∀ z : ℂ, (Polynomial.X * Polynomial.X : ℂ[X]).eval z ≠ 0 →
      rootFn rsP 1 z = (Polynomial.X * Polynomial.X : ℂ[X]).eval z / (Polynomial.X * Polynomial.X : ℂ[X]).eval z := by
  intro z hz
  rw [div_self hz]
  refine rootFn_rsP_ne fun h0 => hz ?_
  simp [h0]

example : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → rootFn rsP 1 z = p.eval z / q.eval z :=
  rootFn_rational' rsP 1

/-- **Condition 2.** `q ≠ 0` is a hypothesis of `rootFn_rational'` (and of `comp_hnz'`'s `hU`), so only the finitely
many roots of `q` are excluded. Without it the form is vacuous: `q = 0` excludes every point, so every function,
`Complex.exp` included, would be "rational". -/
theorem ctl_ratOff_without_q_ne_zero :
    ∀ U : ℂ → ℂ, ∃ p q : ℂ[X], ∀ z, q.eval z ≠ 0 → U z = p.eval z / q.eval z :=
  fun _ => ⟨0, 0, fun z h => absurd (eval_zero (x := z)) h⟩

end Risch.Analytic.Tau.Test
