import Risch.GC.C2.ThetaEps
import Risch.GC.K.InfLocal
import Risch.GC.K.G4a

/-!
# ADR 0065 C2, transport item 4: coordinates and readings

* `toB v = Σ vᵢ·powC u i`: an element `Σ vᵢ(x) θⁱ` (`powBK` coordinates on the θ-model) in `B`'s coordinates;
  **`vecL_toB`**.
* **`readings_of_check`**: a place witness checked on a curve's power basis has uniformizer series of order exactly `1`
  and residue-generator series with constant term `z` (the checker's `sord` readings with denominator `1`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

section Exec

variable {K : Type} [Field K] [DecidableEq K]

/-- **`powBK`-coordinates on the θ-model to `B`-coordinates.** -/
def toB (n : ℕ) (mc : MaxCert K) (u v : List (Poly K)) : List (Poly K) :=
  (List.range n).foldl (fun acc i => ladd acc (lscale (lget v i) (powC n mc u i))) []

end Exec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- **`toB`'s value.** -/
lemma vecL_toB (hmax : Risch.GC.K.BasisFacts C B mc) (u v : List (Poly K)) :
    Risch.GC.K.vecL B C (toB C.n mc u v) =
      ∑ i ∈ Finset.range C.n, algebraMap K[X] (FF C) (tp (lget v i)) * thetaF hmax u ^ i := by
  have key : ∀ m, Risch.GC.K.vecL B C ((List.range m).foldl
      (fun acc i => ladd acc (lscale (lget v i) (powC C.n mc u i))) []) =
      ∑ i ∈ Finset.range m, algebraMap K[X] (FF C) (tp (lget v i)) * thetaF hmax u ^ i := by
    intro m
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      simp [Risch.GC.K.vecL, lget]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Risch.GC.K.vecL_laddC4, ih,
        Risch.GC.K.vecL_lscale, Finset.sum_range_succ]
      congr 2
      have := congrArg Subtype.val (zOC_powC hmax u m)
      simp only [Risch.GC.K.zOC, SubmonoidClass.coe_pow] at this
      rw [this]
      rfl
  exact key C.n

section Readings

variable {W : Type} [Inhabited W] (S : Risch.AlgC.IrrCertSystem K W)

/-- **What a check on the power basis says about the true series** of the uniformizer and residue generator. -/
theorem readings_of_check (D : Curve K) (π : Poly K) (w : Risch.GC.K.PlaceWK K W)
    [Fact (Irreducible (tp w.μ))] (h : Risch.GC.K.checkPlaceK S D (powBK D.n) π w = true)
    (Y : PowerSeries (Risch.GC.K.Kμ w.μ)) (hY : ∀ k < w.ys.length, PowerSeries.coeff k Y = Risch.GC.K.ev w.μ (lget w.ys k)) :
    PowerSeries.coeff 0 (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget w.unif i)) * Y ^ i) = 0 ∧
      PowerSeries.coeff 1 (∑ i ∈ Finset.range D.n,
        Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget w.unif i)) * Y ^ i) ≠ 0 ∧
      PowerSeries.constantCoeff (∑ i ∈ Finset.range D.n,
        Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget w.resgen i)) * Y ^ i) = AdjoinRoot.root (tp w.μ) := by
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hμlc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hNM⟩, _⟩, hU⟩, hR⟩ := h
  have hμ := Risch.GC.K.monic_of_lc hμlc
  set T := max (w.M + 1) (w.ys.length + 1)
  have hY' : ∀ k < w.ys.length, Risch.GC.K.ev w.μ (lget w.ys k) = PowerSeries.coeff k Y := fun k hk => (hY k hk).symm
  have hnum : ∀ v, Risch.GC.K.Approx w.μ w.ys.length (w.elemSeries D (powBK D.n) T v).1
      (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget v i)) * Y ^ i) := by
    intro v
    have h1 := Risch.GC.K.approx_elem_num (C := D) (B := powBK D.n) (w := w) hμ (T := T) (le_max_right _ _ |>.trans' (Nat.le_succ _)) hY' v
    have hsum : (∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w)
        (tp (lget (numPolyL (powBK D.n) D.n v) i)) * Y ^ i) =
        ∑ i ∈ Finset.range D.n, Polynomial.aeval (Risch.GC.K.xPS w) (tp (lget v i)) * Y ^ i :=
      Finset.sum_congr rfl fun i hi => by rw [Risch.GC.K.lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]
    rw [← hsum]
    exact h1
  have hden1 : ∀ v, Risch.GC.K.Approx w.μ T (w.elemSeries D (powBK D.n) T v).2 1 := by
    intro v
    have := Risch.GC.K.approx_elem_den (C := D) (B := powBK D.n) (w := w) hμ T v
    rwa [Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one] at this
  have hden : ∀ v, sord w.μ T (w.elemSeries D (powBK D.n) T v).2 = 0 := fun v =>
    Risch.G5.K.sord_eq_of_coeff hμ (hden1 v) (fun j hj => absurd hj (Nat.not_lt_zero _))
      (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]; exact one_ne_zero) (by omega) (by omega)
  obtain ⟨hU1, hU2⟩ := hU
  rw [hden] at hU1 hU2
  obtain ⟨hs0, hso⟩ := Risch.GC.K.sord_approx hμ (T := T) (hnum w.unif)
  rw [hU2] at hs0 hso
  refine ⟨hs0 0 (by omega) (by omega), hso (by omega) (by omega), ?_⟩
  obtain ⟨-, hR3⟩ := hR
  rw [hden] at hR3
  rw [← Risch.GC.K.ev_nred_eq_zero hμ, Risch.GC.K.ev_nred hμ, map_sub, map_mul, hnum w.resgen 0 (by omega),
    hden1 w.resgen 0 (by omega), sub_eq_zero] at hR3
  have hpX : Risch.GC.K.ev w.μ pXK = AdjoinRoot.root (tp w.μ) := by
    rw [Risch.GC.K.ev_apply, pXK, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hR3, hpX, PowerSeries.coeff_one, if_pos rfl, mul_one]

end Readings

end Risch.GC.C2
