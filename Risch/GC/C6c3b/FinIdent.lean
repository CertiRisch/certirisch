import Risch.GC.C6c3b.Transport
import Risch.GC.C6.C5c.RedS10
import Risch.GC.K.G3a

/-!
# ADR 0065 C6c-3b C1–C3: the π-identity and the counting at a finite place

For `f ∈ K[x]` integral with `f̄ ≠ 0` and a finite place `Q'` of `C̄`, `redDivK (div f) = div f̄` (S7,
`redDiv_divOf_poly`) read at `Q'` is `Σ_P ord_P(f)·r_P(Q') = ord_{Q'}(f̄)`, every term `≥ 0` (finite `P`: `f` is
integral; infinite `P`: `r_P(Q') = 0`). So:

* **C1** `sum_redPlace_le`: every finite partial sum is `≤ ord_{Q'}(f̄)`.
* **C3** `redPlace_eq_one_of`: if `ord_{P₀}(f) = ord_{Q'}(f̄)` and `r_{P₀}(Q') ≥ 1` (B3–B5), then `r_{P₀}(Q') = 1` and
  `r_P(Q') = 0` for every other `P` with `ord_P(f) > 0`; `redPlace_eq_zero_of`: if `ord_{Q'}(f̄) = 0`, every
  `P` with `ord_P(f) > 0` has `r_P(Q') = 0` (the other fibres).
* **C2** (the two orders): `divOf_pi_eq_e` (`ord_P(π) = e` at the place of a checked witness over `π`, any perfect
  field), `divOf_mul_coprime_eq_e` (the same for `π·g` with `g` coprime to `π`), and `divOf_map_eq` (the valuation
  condition moves `ord` of a polynomial over `𝔽_p` from `C₀` to `C̄`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C5c Polynomial IsDedekindDomain
open Risch.GC.C6c.Ord (RelMap0)
open Risch.GC.C5c.OverK (redCurveK redK IntP redPlaceK redDivK)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## C2: orders of polynomials at the place of a checked witness -/

/-- Exact membership gives the adic valuation. -/
lemma intValuation_eq_of_mem {A : Type} [CommRing A] [IsDedekindDomain A] (v : HeightOneSpectrum A) {r : A}
    (hr : r ≠ 0) (k : ℕ) (h1 : r ∈ v.asIdeal ^ k) (h2 : r ∉ v.asIdeal ^ (k + 1)) :
    v.intValuation r = WithZero.exp (-(k : ℤ)) := by
  have a := (v.intValuation_le_pow_iff_mem r k).2 h1
  have b := mt (v.intValuation_le_pow_iff_mem r (k + 1)).1 h2
  rw [v.intValuation_eq_exp_neg_multiplicity hr, WithZero.exp_le_exp] at a b
  rw [v.intValuation_eq_exp_neg_multiplicity hr]
  push_cast at b
  congr 1
  omega

section Generic

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {W' : Type} [Inhabited W'] {S : IrrCertSystem F W'}
  {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]

lemma divOf_eq_iff {a : FF D} (ha : a ≠ 0) (P : Risch.GC.K.Place D) (n : ℤ) :
    divOf D a ha P = n ↔ Risch.GC.K.Place.val D P a = WithZero.exp (-n) := by
  rw [val_divOf ha P]
  constructor
  · rintro rfl; rfl
  · intro h; exact neg_inj.1 (WithZero.exp_injective h)

/-- The value of a polynomial at a finite place, through `OC`. -/
lemma val_inl_poly (v : HeightOneSpectrum (Risch.GC.K.OC D)) (g : F[X]) :
    Risch.GC.K.Place.val D (.inl v) (algebraMap F[X] (FF D) g) =
      v.intValuation (algebraMap F[X] (Risch.GC.K.OC D) g) := by
  show v.valuation (FF D) _ = _
  rw [IsScalarTower.algebraMap_apply F[X] (Risch.GC.K.OC D) (FF D), HeightOneSpectrum.valuation_of_algebraMap]

/-- **`ord_P(π) = e`** at the place of a checked witness over `π`. -/
theorem divOf_pi_eq_e {B : OrderBasis F} {π : Poly F}
    {w : Risch.GC.K.PlaceWK F W'} (hw : Risch.GC.K.checkPlaceK S D B π w = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hP : Risch.GC.K.PlaceIs D w v.asIdeal)
    (h0 : algebraMap F[X] (FF D) (tp π) ≠ 0) :
    divOf D (algebraMap F[X] (FF D) (tp π)) h0 (.inl v) = w.e := by
  have pc := Risch.GC.K.placeCheck_of hw
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hv⟩ := hP
  have key : ∀ k, algebraMap F[X] (Risch.GC.K.OC D) (tp π) ∈ v.asIdeal ^ k ↔ k ≤ w.e := fun k => by
    rw [X_pow_dvd_of_mem_pow hε hv, Risch.GC.K.sigma_algebraMap, Risch.GC.K.X_pow_dvd_rho_pi pc]
  rw [divOf_eq_iff, val_inl_poly]
  have hr : algebraMap F[X] (Risch.GC.K.OC D) (tp π) ≠ 0 := fun h => h0 (by
    rw [IsScalarTower.algebraMap_apply F[X] (Risch.GC.K.OC D) (FF D), h, map_zero])
  exact intValuation_eq_of_mem v hr w.e ((key _).2 le_rfl) (fun h => by have := (key _).1 h; omega)

/-- A polynomial coprime to `π` is a unit at the place of a checked witness over `π`. -/
lemma intValuation_coprime_eq_one {B : OrderBasis F} {π : Poly F} {w : Risch.GC.K.PlaceWK F W'}
    (hw : Risch.GC.K.checkPlaceK S D B π w = true) (v : HeightOneSpectrum (Risch.GC.K.OC D))
    (hP : Risch.GC.K.PlaceIs D w v.asIdeal) {g : F[X]} (hg : IsCoprime (tp π) g) :
    v.intValuation (algebraMap F[X] (Risch.GC.K.OC D) g) = 1 := by
  rw [v.intValuation_eq_one_iff]
  intro hmem
  have hπ := Risch.GC.K.pi_mem_of_placeIs hw hP
  obtain ⟨a, b, hab⟩ := hg
  have h1 : algebraMap F[X] (Risch.GC.K.OC D) (a * tp π + b * g) ∈ v.asIdeal := by
    rw [map_add, map_mul, map_mul]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hπ) (v.asIdeal.mul_mem_left _ hmem)
  rw [hab, map_one] at h1
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- **`ord_P(π·g) = e`** for `g` coprime to `π` (the reduced `π̄₀ = πⱼ·g` at a place over `πⱼ`). -/
theorem divOf_mul_coprime_eq_e {B : OrderBasis F}
    {π : Poly F} {w : Risch.GC.K.PlaceWK F W'} (hw : Risch.GC.K.checkPlaceK S D B π w = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) (hP : Risch.GC.K.PlaceIs D w v.asIdeal) {g : F[X]}
    (hg : IsCoprime (tp π) g) (h0 : algebraMap F[X] (FF D) (tp π * g) ≠ 0) :
    divOf D (algebraMap F[X] (FF D) (tp π * g)) h0 (.inl v) = w.e := by
  have hπ0 : algebraMap F[X] (FF D) (tp π) ≠ 0 := fun h => h0 (by rw [map_mul, h, zero_mul])
  have he := divOf_pi_eq_e hw v hP hπ0
  rw [divOf_eq_iff, val_inl_poly] at he ⊢
  rw [map_mul, map_mul, intValuation_coprime_eq_one hw v hP hg, mul_one]
  exact he

end Generic

/-! ## C2: the valuation condition on polynomials over `𝔽_p` -/

section Map

variable {K : Type} [Field K] [DecidableEq K] (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- **`ord_{Q'}(f̄) = ord_Q(f̄₀)`**: the valuation condition at `z = f̄₀(x)`. -/
theorem divOf_map_eq (C0 : Curve (ZMod R.p)) [Fact (Irreducible C0.toPolyK)]
    [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)] (Cb : Curve (Kbar R.p)) [Fact (Irreducible Cb.toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF Cb)] (ιF : FF C0 →+* FF Cb)
    (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 Cb ιF) (Q' : Risch.GC.K.Place Cb) (Q : Risch.GC.K.Place C0)
    (hv : ∀ z, Risch.GC.K.Place.val _ Q' (ιF z) = Risch.GC.K.Place.val C0 Q z) (f0 : (ZMod R.p)[X])
    (h0 : algebraMap (ZMod R.p)[X] (FF C0) f0 ≠ 0)
    (h0' : algebraMap (Kbar R.p)[X] (FF Cb) (f0.map (algebraMap (ZMod R.p) (Kbar R.p))) ≠ 0) :
    divOf Cb (algebraMap (Kbar R.p)[X] (FF Cb) (f0.map (algebraMap (ZMod R.p) (Kbar R.p)))) h0' Q' =
      divOf C0 (algebraMap (ZMod R.p)[X] (FF C0) f0) h0 Q := by
  rw [divOf_eq_iff, ← relMap_algPoly hι, hv, val_divOf h0]

/-- **C2 `ord_eq_fin`.** At a finite place: `ord_P(π) = ord_{Q'}(π̄)`, where `P` is the `K`-place of the checked
witness `w` over `π`, `Q` the place of `C₀` named by the checked reduced witness `redPlaceAt R w μk πj` over `πj`, `Q'`
satisfies the valuation condition over `Q`, and `π̄₀ = πj·g` with `g` coprime to `πj` (from the gate's factorization,
A3, supplied here as a hypothesis). Both orders are `e = w.e`. -/
theorem ord_eq_fin [CharZero K] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {W : Type} [Inhabited W]
    (S : IrrCertSystem K W) {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B : OrderBasis K} {π : Poly K} {w : Risch.GC.K.PlaceWK K W} (hw : Risch.GC.K.checkPlaceK S C B π w = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hP : Risch.GC.K.PlaceIs C w v.asIdeal)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    {B0 : OrderBasis (ZMod R.p)} {μk πj : Poly (ZMod R.p)}
    (hw0 : Risch.GC.K.checkPlaceK (Risch.GC.C6c.Ord.irrZp R.p) C0 B0 πj (Risch.GC.C6c.Ord.redPlaceAt R w μk πj) = true)
    (Q : HeightOneSpectrum (Risch.GC.K.OC C0))
    (hQ : Risch.GC.K.PlaceIs C0 (Risch.GC.C6c.Ord.redPlaceAt R w μk πj) Q.asIdeal)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (ιF : FF C0 →+* FF (redCurveK R C)) (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C)))
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inl Q') (ιF z) = Risch.GC.K.Place.val C0 (.inl Q) z)
    {g : (ZMod R.p)[X]} (hfac : tp (Risch.GC.C6.rc (Risch.GC.C6.RedData.ofPrime R hR) π) = tp πj * g)
    (hcop : IsCoprime (tp πj) g) (h0 : algebraMap K[X] (FF C) (tp π) ≠ 0)
    (h0' : algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (tp π)) ≠ 0) :
    divOf C (algebraMap K[X] (FF C) (tp π)) h0 (.inl v) =
      divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (tp π))) h0' (.inl Q') := by
  have hred : redK R (tp π) = (tp πj * g).map (algebraMap (ZMod R.p) (Kbar R.p)) := by
    rw [← Risch.GC.C5c.OverK.tp_pm_rc (hR := hR), CM.toPoly_pm, hfac]
  have h00 : algebraMap (ZMod R.p)[X] (FF C0) (tp πj * g) ≠ 0 := by
    refine algebraMap_poly_ne_zero (mul_ne_zero ?_ ?_)
    · intro h; rw [h, zero_mul] at hred; rw [hred] at h0'; simp at h0'
    · intro h; rw [h, mul_zero] at hred; rw [hred] at h0'; simp at h0'
  have hK := divOf_pi_eq_e hw v hP h0
  have h0'' : algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) ((tp πj * g).map (algebraMap (ZMod R.p) (Kbar R.p))) ≠ 0 :=
    by rw [← hred]; exact h0'
  have hmap := divOf_map_eq R C0 (redCurveK R C) ιF hι (.inl Q') (.inl Q) hv (tp πj * g) h00 h0''
  have h0e := divOf_mul_coprime_eq_e hw0 Q hQ hcop h00
  rw [hK]
  have e1 : divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (tp π))) h0' (.inl Q') =
      divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C))
        ((tp πj * g).map (algebraMap (ZMod R.p) (Kbar R.p)))) h0'' (.inl Q') := by
    congr 2
    rw [hred]
  rw [e1, hmap, h0e]
  rfl

end Map

/-! ## C1, C3: the counting -/

section Count

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K}
  [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

lemma redPlace_nonneg_at (P : Risch.GC.K.Place C) (Q : Risch.GC.K.Place (redCurveK R C)) :
    0 ≤ redPlaceK R C B Bi P Q :=
  Risch.GC.C5c.OverK.redPlace_nonneg (R := R) (B := B) (Bi := Bi) P Q

/-- Every term of `redDivK (div f)` at a finite place of `C̄` is `≥ 0`, for `f` integral. -/
lemma redDiv_term_nonneg {f : K[X]} (hf : f ≠ 0) (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C)))
    (P : Risch.GC.K.Place C) :
    0 ≤ divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) P * redPlaceK R C B Bi P (.inl Q') := by
  rcases P with v | w
  · refine mul_nonneg ?_ (redPlace_nonneg_at _ (.inl Q'))
    have h := val_divOf (algebraMap_poly_ne_zero hf) (.inl v)
    have hle : Risch.GC.K.Place.val C (.inl v) (algebraMap K[X] (FF C) f) ≤ 1 := by
      rw [val_inl_poly]; exact v.intValuation_le_one _
    rw [h, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    omega
  · rw [Risch.GC.C5c.OverK.redPlace_inr_inl, mul_zero]

include hR in
/-- **C1 `sum_redPlace_le`.** Every finite partial sum of `Σ_P ord_P(f)·r_P(Q')` is at most `ord_{Q'}(f̄)`. -/
theorem sum_redPlace_le (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) {f : K[X]} (hfI : IntP hR f) (hf : f ≠ 0)
    (hr : redK R f ≠ 0) (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C))) (T : Finset (Risch.GC.K.Place C)) :
    ∑ P ∈ T, divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) P * redPlaceK R C B Bi P (.inl Q') ≤
      divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R f))
        (algebraMap_poly_ne_zero hr) (.inl Q') := by
  classical
  rw [← Risch.GC.C5c.OverK.redDiv_divOf_poly hR hA hg hfI hf hr, Risch.GC.C5c.OverK.redDiv_apply]
  set E := divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf)
  rw [Finsupp.sum_of_support_subset E (Finset.subset_union_left (s₂ := T))
    (fun P m => m * redPlaceK R C B Bi P (.inl Q')) (fun _ _ => zero_mul _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun P _ _ => redDiv_term_nonneg hf Q' P)

include hR in
/-- **C3 `redPlace_eq_one_of`.** If `ord_{P₀}(f) = ord_{Q'}(f̄) > 0` and `r_{P₀}(Q') ≥ 1`, then `r_{P₀}(Q') = 1`, and
`r_P(Q') = 0` at every other place `P` where `f` vanishes. -/
theorem redPlace_eq_one_of (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) {f : K[X]} (hfI : IntP hR f) (hf : f ≠ 0)
    (hr : redK R f ≠ 0) (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C))) (P0 : Risch.GC.K.Place C)
    (he : divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) P0 =
      divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R f))
        (algebraMap_poly_ne_zero hr) (.inl Q'))
    (hpos : 0 < divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) P0)
    (h1 : 1 ≤ redPlaceK R C B Bi P0 (.inl Q')) :
    redPlaceK R C B Bi P0 (.inl Q') = 1 ∧
      ∀ P, P ≠ P0 → 0 < divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) P →
        redPlaceK R C B Bi P (.inl Q') = 0 := by
  classical
  set E := divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf)
  have h0 := sum_redPlace_le hR hA hg hfI hf hr Q' {P0}
  rw [Finset.sum_singleton, ← he] at h0
  refine ⟨?_, fun P hP hPpos => ?_⟩
  · nlinarith
  · have h2 := sum_redPlace_le hR hA hg hfI hf hr Q' {P0, P}
    rw [Finset.sum_pair hP.symm, ← he] at h2
    have hrP : 0 ≤ redPlaceK R C B Bi P (.inl Q') := redPlace_nonneg_at P _
    nlinarith

include hR in
/-- **C3 `redPlace_eq_zero_of`.** If `f̄` does not vanish at `Q'`, then `r_P(Q') = 0` at every place `P` where `f`
vanishes (a fibre other than `Q'`'s). -/
theorem redPlace_eq_zero_of (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) {f : K[X]} (hfI : IntP hR f) (hf : f ≠ 0)
    (hr : redK R f ≠ 0) (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C)))
    (h0 : divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R f))
        (algebraMap_poly_ne_zero hr) (.inl Q') = 0)
    (P : Risch.GC.K.Place C) (hPpos : 0 < divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) P) :
    redPlaceK R C B Bi P (.inl Q') = 0 := by
  classical
  have h2 := sum_redPlace_le hR hA hg hfI hf hr Q' {P}
  rw [Finset.sum_singleton, h0] at h2
  have hrP : 0 ≤ redPlaceK R C B Bi P (.inl Q') := redPlace_nonneg_at P _
  nlinarith

end Count

end Risch.GC.C6c3b
