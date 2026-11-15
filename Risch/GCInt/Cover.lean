import Risch.GCInt.PlaceOf

/-!
# ADR 0032 stage GI2: the cover check, off the listed fibres

`checkCover` (GI-D2) checks `A·f + Bc·f_y = Π πₖ^{exₖ}` in `ℚ[x][Y]` (`checkCover_spec`). So at a
point `(a, b)` of the curve with every listed `πₖ(a) ≠ 0`, `f_y(a, b) ≠ 0` (`cover_fy_ne`): every
root of `f(α, Y)` off the listed fibres is simple, and gives a Hensel place (`exists_henselPlace`).
Generic in the field of values.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly

namespace Risch.GCInt

open Risch.GC

lemma toPolyY_eq_of_leqY {u v : List PQ} (h : leqY u v = true) : toPolyY u = toPolyY v := by
  simp only [leqY, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  refine toPolyY_ext fun i => ?_
  by_cases hi : i < max u.length v.length
  · exact h i hi
  · rw [lget_eq_zero (by omega), lget_eq_zero (by omega)]

lemma toPolyY_ldy (u : List PQ) : toPolyY (ldy u) = derivative (toPolyY u) := by
  ext i : 1
  rw [coeff_toPolyY, coeff_derivative, coeff_toPolyY, lget_ldy, CPolynomial.toPoly_mul, pC,
    CPolynomial.C_toPoly, mul_comm]
  simp

lemma toPolyY_single (p : PQ) : toPolyY [p] = Polynomial.C (CPolynomial.toPoly p) := by
  simp [toPolyY, lget]

lemma toPoly_piPow (ps : List PQ) (ex : List ℕ) :
    CPolynomial.toPoly (piPow ps ex) = ((ps.zip ex).map fun pk => CPolynomial.toPoly pk.1 ^ pk.2).prod := by
  unfold piPow
  induction ps generalizing ex with
  | nil => simp
  | cons p ps ih =>
    cases ex with
    | nil => simp
    | cons e ex =>
      simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, CPolynomial.toPoly_mul, ih]
      rw [CPolynomial.toPoly_pow]

/-- **The cover identity:** `A·f + Bc·f_y = Π πₖ^{exₖ}` in `ℚ[x][Y]`. -/
theorem checkCover_spec {C : Curve} {s : WSupp} {w : CoverW} (hv : C.low.length = C.n)
    (h : checkCover C s w = true) :
    toPolyY w.A * C.toPoly + toPolyY w.Bc * derivative C.toPoly =
      Polynomial.C (CPolynomial.toPoly (piPow (s.fins.map (·.π)) w.ex)) := by
  simp only [checkCover, Bool.and_eq_true] at h
  have e := toPolyY_eq_of_leqY h.2
  rwa [toPolyY_ladd, toPolyY_lmul, toPolyY_lmul, toPolyY_ldy, toPolyY_fL C hv, toPolyY_single] at e

/-- **Off the listed fibres, roots are simple:** at `(a, b)` with `f(a, b) = 0` and every listed
`πₖ(a) ≠ 0`, `f_y(a, b) ≠ 0`. -/
theorem cover_fy_ne {K : Type*} [Field K] [Algebra ℚ K] {C : Curve} {s : WSupp} {w : CoverW}
    (hv : C.low.length = C.n) (h : checkCover C s w = true) (a b : K)
    (hf : C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) a) b = 0)
    (hπ : ∀ fw ∈ s.fins, (CPolynomial.toPoly fw.π).eval₂ (algebraMap ℚ K) a ≠ 0) :
    (derivative C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) a) b ≠ 0 := by
  have e := congrArg (fun P => P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) a) b)
    (checkCover_spec hv h)
  simp only [eval₂_add, eval₂_mul, hf, mul_zero, zero_add, eval₂_C, coe_eval₂RingHom,
    toPoly_piPow] at e
  intro h0
  rw [h0, mul_zero, eq_comm, Polynomial.eval₂_list_prod, List.prod_eq_zero_iff] at e
  obtain ⟨z, hz, hz0⟩ := List.mem_map.1 e
  obtain ⟨⟨π, k⟩, hmem, rfl⟩ := List.mem_map.1 hz
  rw [eval₂_pow] at hz0
  have hπmem : π ∈ s.fins.map (·.π) := (List.of_mem_zip hmem).1
  obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hπmem
  exact hπ fw hfw (pow_eq_zero_iff'.1 hz0).1

/-- **The generic places:** over `α ∈ Ck` off the listed fibres, every root `β` of `f(α, Y)` gives a
Hensel place (`x ↦ α + t`, `y ↦ Y(t)`, `Y(0) = β`, `w = 1`). -/
theorem GReal.exists_henselPlace_of_cover {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)
    {s : WSupp} {w : CoverW} (hv : inp.C.low.length = inp.C.n) (hcov : checkCover inp.C s w = true)
    (α : Ck) (hα : ∀ fw ∈ s.fins, (CPolynomial.toPoly fw.π).eval₂ (algebraMap ℚ Ck) α ≠ 0) (β : Ck)
    (hβ : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ Ck) α) β = 0) :
    ∃ (p : DPlace Ck L) (Z : PowerSeries Ck), PowerSeries.constantCoeff Z = β ∧
      p.φ R.x = algebraMap Ck _ α + Risch.Hyp.T ∧ p.φ R.y = HahnSeries.ofPowerSeries ℤ Ck Z ∧ p.w = 1 :=
  R.exists_henselPlace α β hβ (cover_fy_ne hv hcov α β hβ hα)

end Risch.GCInt
