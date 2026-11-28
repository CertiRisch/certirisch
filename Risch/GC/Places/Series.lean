import Risch.GC.Places.Defs
import Risch.GC.Irreducible
import Risch.GC.K.Series
import Risch.K0.CompatPl

/-!
# Truncated series against `PowerSeries` (ADR 0025, stage G2a)

The place check (G2-E6) computes with `t`-truncated series over `ℚ(θ) = ℚ[z]/(μ)`: lists of
polynomials in `z` (`smul'`, `sadd`, `sevalQ`), and polynomials in `Z` with such coefficients (`SZ`,
`zadd`, `zmul`, `PlaceW.G`). This file reads them in `K⟦t⟧`, `K = AdjoinRoot μ`:
* `ev μ : PQ →+* K` is the residue map, and `nred` does not change it (`ev_nred`, `μ` monic);
* `Approx μ T u S`: the first `T` coefficients of `S` are those of `u`;
* `ZApprox μ T u P`: the same for every `Z`-coefficient.
Each computable operation approximates the matching ring operation, and `PlaceW.G` approximates
`Σ_{i ≤ n} aᵢ(x(t)) · (Y_N(t) + t^N Z)ⁱ` (`zapprox_G`).
-/

namespace Risch.GC

open CompPoly Polynomial

section Series

variable (μ : PQ)

/-- The residue field `ℚ(θ) = ℚ[z]/(μ)`. -/
abbrev Kμ := AdjoinRoot (CPolynomial.toPoly μ)

/-- The residue map `ℚ[z] → ℚ(θ)`. -/
noncomputable def ev : PQ →+* Kμ μ :=
  (AdjoinRoot.mk (CPolynomial.toPoly μ)).comp (CPolynomial.ringEquiv (R := ℚ)).toRingHom

lemma ev_apply (a : PQ) : ev μ a = AdjoinRoot.mk (CPolynomial.toPoly μ) (CPolynomial.toPoly a) := by
  k0wrap Risch.GC.K.ev_apply

lemma ev_pC (q : ℚ) : ev μ (pC q) = algebraMap ℚ (Kμ μ) q := by
  k0wrap Risch.GC.K.ev_pC

lemma ev_nred {μ : PQ} (hμ : (CPolynomial.toPoly μ).Monic) (a : PQ) : ev μ (nred μ a) = ev μ a := by
  k0wrap Risch.GC.K.ev_nred

/-- The first `T` coefficients of `S` are those of `u`. -/
def Approx (T : ℕ) (u : List PQ) (S : PowerSeries (Kμ μ)) : Prop :=
  ∀ k < T, ev μ (lget u k) = PowerSeries.coeff k S

/-- The same, for every `Z`-coefficient. -/
def ZApprox (T : ℕ) (u : SZ) (P : (PowerSeries (Kμ μ))[X]) : Prop :=
  ∀ i, Approx μ T (zget u i) (P.coeff i)

variable {μ}

lemma lget_map_range {T : ℕ} (g : ℕ → PQ) {k : ℕ} (hk : k < T) :
    lget ((List.range T).map g) k = g k := by
  k0wrap Risch.GC.K.lget_map_range

lemma approx_smul' (hμ : (CPolynomial.toPoly μ).Monic) {T' T : ℕ} (hT : T' ≤ T) {u v : List PQ}
    {S S' : PowerSeries (Kμ μ)} (hu : Approx μ T' u S) (hv : Approx μ T' v S') :
    Approx μ T' (smul' μ T u v) (S * S') := by
  k0wrap Risch.GC.K.approx_smul'

/-- `sevalQ` evaluates `a ∈ ℚ[x]` at `x(t)`. -/
lemma approx_sevalQ (hμ : (CPolynomial.toPoly μ).Monic) {T' T : ℕ} (hT : T' ≤ T) (a : PQ)
    {xs : List PQ} {X : PowerSeries (Kμ μ)} (hx : Approx μ T' xs X) :
    Approx μ T' (sevalQ μ T a xs) (Polynomial.aeval X (CPolynomial.toPoly a)) := by
  k0wrap Risch.GC.K.approx_sevalQ

/-! ## Polynomials in `Z` -/

/-! ## The place check's series -/

variable (μ) in
/-- `x(t) = α + c tᵉ` in `K⟦t⟧`. -/
noncomputable def xPS (w : PlaceW) : PowerSeries (Kμ w.μ) :=
  PowerSeries.C (ev w.μ w.α) + PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e

/-- `Y_N(t) = Σ_{i<N} ysᵢ tⁱ` in `K⟦t⟧`. -/
noncomputable def yPS (w : PlaceW) : PowerSeries (Kμ w.μ) :=
  PowerSeries.mk fun k => ev w.μ (lget w.ys k)

/-- `Y_N(t) + t^N Z`, a polynomial in `Z` over `K⟦t⟧`. -/
noncomputable def yZ (w : PlaceW) : (PowerSeries (Kμ w.μ))[X] :=
  Polynomial.C (yPS w) + Polynomial.C (PowerSeries.X ^ w.ys.length) * Polynomial.X

/-- The coefficient `aᵢ` of `f` (`a_n = 1`). -/
def coefA (C : Curve) (i : ℕ) : PQ := if i = C.n then 1 else C.low.getD i 0

/-- `f(x(t), Y_N(t) + t^N Z)`. -/
noncomputable def fPS (C : Curve) (w : PlaceW) : (PowerSeries (Kμ w.μ))[X] :=
  ((List.range (C.n + 1)).map fun i =>
    Polynomial.C (Polynomial.aeval (xPS w) (CPolynomial.toPoly (coefA C i))) * yZ w ^ i).sum

lemma approx_xs (w : PlaceW) (T : ℕ) : Approx w.μ T (w.xs T) (xPS w) := by
  exact Risch.GC.K.approx_xs (Risch.GC.K.PlaceW.toK w) T

/-- `ypow i` of `PlaceW.G`. -/
def ypowG (w : PlaceW) (T i : ℕ) : SZ :=
  (List.range i).foldl (fun p _ => zmul w.μ T p
    [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = w.ys.length then 1 else 0]) [[1]]

/-- **The bridge for `PlaceW.G`:** it approximates `f(x(t), Y_N(t) + t^N Z)`. -/
lemma zapprox_G (C : Curve) (w : PlaceW) (hμ : (CPolynomial.toPoly w.μ).Monic) (T : ℕ) :
    ZApprox w.μ T (w.G C T) (fPS C w) := by
  exact Risch.GC.K.zapprox_G C (Risch.GC.K.PlaceW.toK w) hμ T

end Series

end Risch.GC
