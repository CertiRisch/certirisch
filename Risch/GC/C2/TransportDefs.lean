import Risch.GC.C2.Assemble

/-!
# ADR 0065 C2, P3′: the transported place witness (executable) and its series

From a place witness `wθ` of the θ-model (`M4`'s producer) and the target precision `NC`:
* `ySeriesT`: `y`'s series `(Σ ρᵢ(x(t))·θ(t)ⁱ)·d(x(t))⁻¹`, truncated at `T = NC + 1`;
* `fySeriesT`: `F_y(x(t), y(t))`, truncated;
* **`placeTr`**: `wθ` with `ys`, `M = NC + s`, `z0`, `dinv` recomputed for `C` and `unif`, `resgen` in `B`'s coordinates
  (`toB`). `s` is read from `fySeriesT` by `sord`.
Approximation lemmas: `approx_powS`, `approx_ySeriesT`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

section Exec

variable {K : Type} [Field K] [DecidableEq K]

/-- Powers of a truncated series. -/
def powS (μ : Poly K) (T : ℕ) (s : List (Poly K)) : ℕ → List (Poly K)
  | 0 => [1]
  | i + 1 => smul' μ T s (powS μ T s i)

/-- `y`'s series through the θ-model, truncated at `T`. -/
def ySeriesT (n : ℕ) (mc : MaxCert K) (B : OrderBasis K) (u : List (Poly K)) (μ : Poly K) (T : ℕ)
    (xs thS : List (Poly K)) : List (Poly K) :=
  smul' μ T ((List.range n).foldl (fun acc i =>
      sadd T acc (smul' μ T (sevalQ μ T (lget (rhoNum n mc B u) i) xs) (powS μ T thS i))) [])
    (sinvT μ T (sevalQ μ T (thetaDet n mc u) xs))

/-- `F_y(x(t), y(t))`, truncated at `T` (`F_y = Σ_{i<n} (i+1)·a_{i+1} yⁱ`, `a_n = 1`). -/
def fySeriesT (C : Curve K) (μ : Poly K) (T : ℕ) (xs ys : List (Poly K)) : List (Poly K) :=
  (List.range C.n).foldl (fun acc i =>
    sadd T acc (smul' μ T (sevalQ μ T (pCK ((i + 1 : ℕ) : K) * Risch.GC.K.coefA C (i + 1)) xs) (powS μ T ys i))) []

/-- **The transported place witness.** -/
def placeTr {W : Type} (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (u : List (Poly K))
    (wθ : PlaceWK K W) (NC : ℕ) : PlaceWK K W :=
  let T := NC + 1
  let xs := wθ.xs T
  let thS := (List.range T).map (lget wθ.ys)
  let yF := ySeriesT C.n mc B u wθ.μ T xs thS
  let fy := fySeriesT C wθ.μ T xs yF
  let s := sord wθ.μ T fy
  { πIrr := wθ.πIrr, μ := wθ.μ, μIrr := wθ.μIrr, α := wθ.α, e := wθ.e, c := wθ.c, cinv := wθ.cinv,
    ys := yF.take NC, M := NC + s, z0 := lget yF NC,
    dinv := Risch.AlgC.M4.P6.invModK wθ.μ (lget fy s),
    unif := toB C.n mc u wθ.unif, resgen := toB C.n mc u wθ.resgen }

end Exec

section Approx

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {μ : Poly K} [Fact (Irreducible (tp μ))] (hμ : (tp μ).Monic)

include hμ in
lemma approx_powS {T' T : ℕ} (hT : T' ≤ T) {s : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)}
    (hs : Risch.GC.K.Approx μ T' s S) (i : ℕ) : Risch.GC.K.Approx μ T' (powS μ T s i) (S ^ i) := by
  induction i with
  | zero =>
    intro k _
    rcases k with _ | k <;> simp [powS, lget]
  | succ i ih => rw [powS, pow_succ']; exact Risch.GC.K.approx_smul' hμ hT hs ih

include hμ in
lemma approx_ySeriesT {T' T : ℕ} (hT1 : 1 ≤ T') (hT : T' ≤ T) (n : ℕ) (mc : MaxCert K) (B : OrderBasis K)
    (u : List (Poly K)) {xs thS : List (Poly K)} {X Yθ : PowerSeries (Risch.GC.K.Kμ μ)}
    (hx : Risch.GC.K.Approx μ T' xs X) (hth : Risch.GC.K.Approx μ T' thS Yθ)
    (hD0 : PowerSeries.constantCoeff (Polynomial.aeval X (tp (thetaDet n mc u))) ≠ 0) :
    Risch.GC.K.Approx μ T' (ySeriesT n mc B u μ T xs thS)
      ((∑ i ∈ Finset.range n, Polynomial.aeval X (tp (lget (rhoNum n mc B u) i)) * Yθ ^ i) *
        (Polynomial.aeval X (tp (thetaDet n mc u)))⁻¹) := by
  refine Risch.GC.K.approx_smul' hμ hT ?_ (approx_sinvT' hμ hT (Risch.GC.K.approx_sevalQ hμ hT _ hx) hD0 hT1)
  have h := Risch.GC.K.approx_foldl_sadd hT (fun i => smul' μ T (sevalQ μ T (lget (rhoNum n mc B u) i) xs)
      (powS μ T thS i)) (fun i => Polynomial.aeval X (tp (lget (rhoNum n mc B u) i)) * Yθ ^ i) (List.range n)
    (fun i _ => Risch.GC.K.approx_smul' hμ hT (Risch.GC.K.approx_sevalQ hμ hT _ hx) (approx_powS hμ hT hth i))
    (Risch.GC.K.approx_zero T')
  rwa [zero_add, Risch.GC.list_sum_range] at h

include hμ in
lemma approx_fySeriesT {T' T : ℕ} (hT : T' ≤ T) (C : Curve K) {xs ys : List (Poly K)}
    {X Y : PowerSeries (Risch.GC.K.Kμ μ)} (hx : Risch.GC.K.Approx μ T' xs X) (hy : Risch.GC.K.Approx μ T' ys Y) :
    Risch.GC.K.Approx μ T' (fySeriesT C μ T xs ys)
      (∑ i ∈ Finset.range C.n, Polynomial.aeval X (tp (pCK ((i + 1 : ℕ) : K) * Risch.GC.K.coefA C (i + 1))) * Y ^ i) := by
  have h := Risch.GC.K.approx_foldl_sadd hT (fun i => smul' μ T (sevalQ μ T (pCK ((i + 1 : ℕ) : K) *
      Risch.GC.K.coefA C (i + 1)) xs) (powS μ T ys i))
    (fun i => Polynomial.aeval X (tp (pCK ((i + 1 : ℕ) : K) * Risch.GC.K.coefA C (i + 1))) * Y ^ i) (List.range C.n)
    (fun i _ => Risch.GC.K.approx_smul' hμ hT (Risch.GC.K.approx_sevalQ hμ hT _ hx) (approx_powS hμ hT hy i))
    (Risch.GC.K.approx_zero T')
  rwa [zero_add, Risch.GC.list_sum_range] at h

end Approx

end Risch.GC.C2
