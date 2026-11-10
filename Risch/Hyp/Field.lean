import Risch.Hyp.Checks

/-!
# ADR 0011 S2: the field of a realization

In a realization `R` of a checked curve `y² = P` over `C` (algebraically closed, characteristic
0), `L = C(x) ⊕ C(x)·y`:
- `x` is transcendental over `C` (`x′ = 1`, constants `C`), so `C(X)` embeds (`psi`), and
  `ev = psi ∘ iota` on `ℚ(x)`;
- `y ∉ C(x)` (H1: `P` is not a square), and every element is `psi a + psi b · y`, uniquely;
- `liftH`: a ring hom out of `C(X)` and a square root of `P` in the target extend to `L`. It gives
  the automorphism `y ↦ −y` (H4) and the local expansions at the places (S2).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Risch.Run Risch.G0 Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : HypInput}

/-! ## `x` is transcendental; the embedding of `C(X)` -/

/-- The coordinate `x` of a realization. -/
def HypRealization.x (R : HypRealization inp C L) : L := R.ev (Lvl.x 0)

/-- `x` is transcendental over `C`: an algebraic `x` would lie in `C` (algebraically closed),
so `x′ = 0 ≠ 1`. -/
lemma HypRealization.x_transcendental (R : HypRealization inp C L) : Transcendental C R.x := by
  intro halg
  have hint : IsIntegral C R.x := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C R.x hdeg
  have h := R.x_deriv
  rw [← HypRealization.x, ← hc, R.const] at h
  exact zero_ne_one h

/-- The embedding `C(X) → L`, `X ↦ x`. -/
noncomputable def HypRealization.psi (R : HypRealization inp C L) : RatFunc C →+* L :=
  RatFunc.liftRingHom (Polynomial.aeval R.x).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact fun h => R.x_transcendental ⟨_, hp, h⟩

lemma HypRealization.psi_algebraMap (R : HypRealization inp C L) (p : C[X]) :
    R.psi (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval R.x p := by
  rw [HypRealization.psi, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma HypRealization.psi_X (R : HypRealization inp C L) : R.psi RatFunc.X = R.x := by
  rw [← RatFunc.algebraMap_X, R.psi_algebraMap, aeval_X]

lemma HypRealization.psi_C (R : HypRealization inp C L) (c : C) :
    R.psi (RatFunc.C c) = algebraMap C L c := by
  rw [← RatFunc.algebraMap_C, R.psi_algebraMap, aeval_C]

/-- `ℚ(x) → C(X)`, `x ↦ X`. -/
noncomputable def iota : Lvl 0 →+* RatFunc C :=
  (RatFunc.liftRingHom ((algebraMap C[X] (RatFunc C)).comp (Polynomial.mapRingHom (algebraMap ℚ C)))
    fun p hp => by
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.coe_comp,
        Function.comp_apply, coe_mapRingHom] at hp ⊢
      rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective C)]
      exact (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr hp).comp toR0

lemma iota_algebraMap (p : ℚ[X]) {g : Lvl 0} (hg : toR0 g = algebraMap ℚ[X] (RatFunc ℚ) p) :
    iota (C := C) g = algebraMap C[X] (RatFunc C) (p.map (algebraMap ℚ C)) := by
  rw [iota, RingHom.comp_apply, hg, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) p),
    ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), RatFunc.liftRingHom_apply_div]
  simp

lemma iota_x : iota (C := C) (Lvl.x 0) = RatFunc.X := by
  rw [iota_algebraMap Polynomial.X (by rw [toR0_x, RatFunc.algebraMap_X]), Polynomial.map_X,
    RatFunc.algebraMap_X]

/-- `ev = psi ∘ iota`. -/
lemma HypRealization.ev_eq (R : HypRealization inp C L) (g : Lvl 0) :
    R.ev g = R.psi (iota g) := by
  have h : R.ev = R.psi.comp iota := by
    apply ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0)
    · intro q; simp
    · rintro s ⟨i, rfl⟩
      simp [Lvl.gens, LvlK.gens, iota_x, R.psi_X, HypRealization.x]
  rw [h, RingHom.comp_apply]

/-! ## Derivations out of `C(X)` -/

/-- A derivation along a ring hom out of `C(X)` that kills the constants is fixed by its value on
`X`. -/
lemma ratFunc_deriv_eq {M : Type*} [Field M] (f : RatFunc C →+* M) (D : M → M)
    (hadd : ∀ a b, D (a + b) = D a + D b) (hmul : ∀ a b, D (a * b) = a * D b + b * D a)
    (hC : ∀ c, D (f (RatFunc.C c)) = 0) (g : RatFunc C) :
    D (f g) = f (ratDeriv g) * D (f RatFunc.X) := by
  have hS : IntermediateField.adjoin C ({RatFunc.X} : Set (RatFunc C)) = ⊤ := RatFunc.adjoin_X
  have h := deriv_eq_of_adjoin (F := C) hS f (fun g => D (f g))
    (fun g => f (ratDeriv g) * D (f RatFunc.X))
    (fun a b => by rw [map_add, hadd]) (fun a b => by rw [map_mul, hmul])
    (fun a b => by rw [ratDeriv_add, map_add, add_mul])
    (fun a b => by rw [ratDeriv_mul, map_add, map_mul, map_mul]; ring)
    (fun c => by rw [RatFunc.algebraMap_eq_C, hC])
    (fun c => by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap, derivative_C,
        map_zero, map_zero, zero_mul])
    (fun s hs => by
      rw [Set.mem_singleton_iff.mp hs, ← RatFunc.algebraMap_X, ratDeriv_algebraMap,
        derivative_X, map_one, map_one, one_mul])
  exact congrFun h g

/-- The derivation of a realization on `C(x)` is `d/dX`. -/
lemma HypRealization.psi_deriv (R : HypRealization inp C L) (g : RatFunc C) :
    (R.psi g)′ = R.psi (ratDeriv g) := by
  rw [ratFunc_deriv_eq R.psi (fun z => z′) (fun a b => Derivation.map_add _ a b)
    (fun a b => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun c => by rw [R.psi_C, R.const]), R.psi_X, HypRealization.x, R.x_deriv, mul_one]

/-! ## `P` in `C(X)`; `y ∉ C(x)` -/

/-- `P` in `C(X)`. -/
noncomputable def Pc (inp : HypInput) : RatFunc C := iota inp.P

lemma Pc_eq {c : HypCert} (hc : checkCurve inp c = true) :
    Pc (C := C) inp = algebraMap C[X] (RatFunc C) ((numQ inp.P).map (algebraMap ℚ C)) := by
  have hP : isPoly inp.P = true := by
    simp only [checkCurve, Bool.and_eq_true] at hc; exact hc.1.1.1.1
  exact iota_algebraMap _ (toRF_of_isPoly hP)

/-- `P` is not a square in `C(X)` (H1). -/
lemma Pc_not_sq {c : HypCert} (hc : checkCurve inp c = true) (f : RatFunc C) :
    f ^ 2 ≠ Pc inp := by
  obtain ⟨hsep, h3⟩ := checkCurve_separable hc C
  rw [Pc_eq hc]
  exact not_sq_of_squarefree hsep.squarefree (by omega) f

lemma HypRealization.y_sq (R : HypRealization inp C L) : R.y ^ 2 = R.psi (Pc inp) := by
  rw [R.rad, R.ev_eq, Pc]

lemma HypRealization.y_ne_psi {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) (a : RatFunc C) : R.y ≠ R.psi a := by
  intro h
  apply Pc_not_sq hc a
  apply R.psi.injective
  rw [map_pow, ← h, R.y_sq]

/-! ## `L = C(x) ⊕ C(x)·y` -/

/-- The norm `a² − b²P` vanishes only at `a = b = 0`. -/
lemma norm_ne_zero {c : HypCert} (hc : checkCurve inp c = true) {a b : RatFunc C}
    (hab : ¬ (a = 0 ∧ b = 0)) : a ^ 2 - b ^ 2 * Pc inp ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · apply hab; refine ⟨?_, hb⟩
    rw [hb] at h; simpa using h
  · apply Pc_not_sq hc (a / b)
    rw [div_pow]; field_simp; linear_combination h

/-- Every element of `L` is `a + b·y` with `a, b ∈ C(x)`. -/
lemma HypRealization.exists_decomp {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) (z : L) : ∃ a b : RatFunc C, z = R.psi a + R.psi b * R.y := by
  let S : IntermediateField C L :=
    { carrier := {z | ∃ a b : RatFunc C, z = R.psi a + R.psi b * R.y}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        refine ⟨a * a' + b * b' * Pc inp, a * b' + b * a', ?_⟩
        simp only [map_add, map_mul, ← R.y_sq]; ring
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
      algebraMap_mem' := fun c' => ⟨RatFunc.C c', 0, by rw [R.psi_C, map_zero, zero_mul, add_zero]⟩
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases hab : a = 0 ∧ b = 0
        · refine ⟨0, 0, ?_⟩; rw [hab.1, hab.2]; simp
        have hn := norm_ne_zero hc hab
        refine ⟨a / (a ^ 2 - b ^ 2 * Pc inp), -b / (a ^ 2 - b ^ 2 * Pc inp), ?_⟩
        have hn' : R.psi a ^ 2 - R.psi b ^ 2 * R.y ^ 2 ≠ 0 := by
          rw [R.y_sq, ← map_pow, ← map_pow, ← map_mul, ← map_sub]
          exact (map_ne_zero R.psi).mpr hn
        apply inv_eq_of_mul_eq_one_right
        simp only [map_div₀, map_neg, map_sub, map_mul, map_pow, ← R.y_sq]
        field_simp
        ring }
  have hle : IntermediateField.adjoin C (Set.range R.ev ∪ {R.y}) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨g, rfl⟩ | h)
    · exact ⟨iota g, 0, by rw [R.ev_eq, map_zero, zero_mul, add_zero]⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨0, 1, by rw [map_zero, map_one, zero_add, one_mul]⟩
  rw [R.gen] at hle
  exact hle (IntermediateField.mem_top (x := z))

/-- The decomposition is unique. -/
lemma HypRealization.decomp_unique {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {a b a' b' : RatFunc C}
    (h : R.psi a + R.psi b * R.y = R.psi a' + R.psi b' * R.y) : a = a' ∧ b = b' := by
  by_cases hb : b = b'
  · subst hb
    exact ⟨R.psi.injective (by linear_combination h), rfl⟩
  · exfalso
    apply R.y_ne_psi hc ((a' - a) / (b - b'))
    have hb' : R.psi b - R.psi b' ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero R.psi).mpr (sub_ne_zero.mpr hb)
    rw [map_div₀, map_sub, map_sub, eq_div_iff hb']
    linear_combination h

/-! ## Coordinates and the lift -/

section Lift

variable {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)

/-- The coordinates `(a, b)` of `z = a + b·y`. -/
noncomputable def HypRealization.co (z : L) : RatFunc C × RatFunc C :=
  ⟨(R.exists_decomp hc z).choose, (R.exists_decomp hc z).choose_spec.choose⟩

lemma HypRealization.co_spec (z : L) :
    z = R.psi (R.co hc z).1 + R.psi (R.co hc z).2 * R.y :=
  (R.exists_decomp hc z).choose_spec.choose_spec

lemma HypRealization.co_eq {z : L} {a b : RatFunc C} (h : z = R.psi a + R.psi b * R.y) :
    R.co hc z = (a, b) := by
  obtain ⟨h1, h2⟩ := R.decomp_unique hc ((R.co_spec hc z).symm.trans h)
  exact Prod.ext h1 h2

/-- **The lift**: a ring hom `Φ` out of `C(X)` and a square root `yM` of `Φ P` extend to `L`
(`a + b·y ↦ Φ a + Φ b · yM`). -/
noncomputable def HypRealization.liftH {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) (yM : M)
    (hy : yM ^ 2 = Φ (Pc inp)) : L →+* M where
  toFun z := Φ (R.co hc z).1 + Φ (R.co hc z).2 * yM
  map_one' := by
    rw [R.co_eq hc (a := 1) (b := 0) (by simp)]; simp
  map_mul' z w := by
    have hz := R.co_spec hc z
    have hw := R.co_spec hc w
    set a := (R.co hc z).1; set b := (R.co hc z).2
    set a' := (R.co hc w).1; set b' := (R.co hc w).2
    rw [R.co_eq hc (a := a * a' + b * b' * Pc inp) (b := a * b' + b * a') (by
      rw [hz, hw]; simp only [map_add, map_mul, ← R.y_sq]; ring)]
    simp only [map_add, map_mul, ← hy]; ring
  map_zero' := by
    rw [R.co_eq hc (a := 0) (b := 0) (by simp)]; simp
  map_add' z w := by
    have hz := R.co_spec hc z
    have hw := R.co_spec hc w
    rw [R.co_eq hc (a := (R.co hc z).1 + (R.co hc w).1) (b := (R.co hc z).2 + (R.co hc w).2) (by
      nth_rewrite 1 [hz]; nth_rewrite 1 [hw]; simp only [map_add]; ring)]
    simp only [map_add]; ring

lemma HypRealization.liftH_apply {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) (yM : M)
    (hy : yM ^ 2 = Φ (Pc inp)) (a b : RatFunc C) :
    R.liftH hc Φ yM hy (R.psi a + R.psi b * R.y) = Φ a + Φ b * yM := by
  change Φ (R.co hc _).1 + Φ (R.co hc _).2 * yM = _
  rw [R.co_eq hc rfl]

lemma HypRealization.liftH_psi {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) (yM : M)
    (hy : yM ^ 2 = Φ (Pc inp)) (a : RatFunc C) : R.liftH hc Φ yM hy (R.psi a) = Φ a := by
  have := R.liftH_apply hc Φ yM hy a 0
  simpa using this

lemma HypRealization.liftH_y {M : Type*} [CommRing M] (Φ : RatFunc C →+* M) (yM : M)
    (hy : yM ^ 2 = Φ (Pc inp)) : R.liftH hc Φ yM hy R.y = yM := by
  have := R.liftH_apply hc Φ yM hy 0 1
  simpa using this

end Lift

end Risch.Hyp
