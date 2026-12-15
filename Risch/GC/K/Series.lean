import Risch.GC.K.Defs
import Risch.GC.K.Sep
import Risch.GC.K.Defs

/-!
# Truncated series against `PowerSeries` (ADR 0025, stage G2a)

The place check (G2-E6) computes with `t`-truncated series over `K(θ) = K[z]/(μ)`: lists of
polynomials in `z` (`smul'`, `sadd`, `sevalQ`), and polynomials in `Z` with such coefficients (`SZ K`,
`zadd`, `zmul`, `PlaceWK.G`). This file reads them in `K⟦t⟧`, `K = AdjoinRoot μ`:
* `ev μ : (Poly K) →+* K` is the residue map, and `nred` does not change it (`ev_nred`, `μ` monic);
* `Approx μ T u S`: the first `T` coefficients of `S` are those of `u`;
* `ZApprox μ T u P`: the same for every `Z`-coefficient.
Each computable operation approximates the matching ring operation, and `PlaceWK.G` approximates
`Σ_{i ≤ n} aᵢ(x(t)) · (Y_N(t) + t^N Z)ⁱ` (`zapprox_G`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W)

open CompPoly Polynomial

section Series

variable (μ : (Poly K))

/-- The residue field `K(θ) = K[z]/(μ)`. -/
abbrev Kμ := AdjoinRoot (CPolynomial.toPoly μ)

/-- The residue map `K[z] → K(θ)`. -/
noncomputable def ev : (Poly K) →+* Kμ μ :=
  (AdjoinRoot.mk (CPolynomial.toPoly μ)).comp (CPolynomial.ringEquiv (R := K)).toRingHom

lemma ev_apply (a : (Poly K)) : ev μ a = AdjoinRoot.mk (CPolynomial.toPoly μ) (CPolynomial.toPoly a) := rfl

lemma ev_pC (q : K) : ev μ (pCK q) = algebraMap K (Kμ μ) q := by
  rw [ev_apply, pCK, CPolynomial.C_toPoly]; rfl

lemma ev_nred {μ : (Poly K)} (hμ : (CPolynomial.toPoly μ).Monic) (a : (Poly K)) : ev μ (nred μ a) = ev μ a := by
  rw [ev_apply, ev_apply, nred, toPoly_mod_monic hμ, AdjoinRoot.mk_eq_mk]
  exact dvd_mod_sub _ _

/-- The first `T` coefficients of `S` are those of `u`. -/
def Approx (T : ℕ) (u : List (Poly K)) (S : PowerSeries (Kμ μ)) : Prop :=
  ∀ k < T, ev μ (lget u k) = PowerSeries.coeff k S

/-- The same, for every `Z`-coefficient. -/
def ZApprox (T : ℕ) (u : SZ K) (P : (PowerSeries (Kμ μ))[X]) : Prop :=
  ∀ i, Approx μ T (zget u i) (P.coeff i)

variable {μ}

lemma lget_nil (k : ℕ) : lget ([] : List (Poly K)) k = 0 := rfl

lemma lget_map_range {T : ℕ} (g : ℕ → (Poly K)) {k : ℕ} (hk : k < T) :
    lget ((List.range T).map g) k = g k := by
  simp [lget, hk]

lemma lget_map_range_ge {T : ℕ} (g : ℕ → (Poly K)) {k : ℕ} (hk : T ≤ k) :
    lget ((List.range T).map g) k = 0 := by
  simp [lget, List.getD_eq_getElem?_getD, hk]

lemma approx_mono {T' T : ℕ} (hT : T' ≤ T) {u : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (h : Approx μ T u S) : Approx μ T' u S := fun k hk => h k (lt_of_lt_of_le hk hT)

lemma approx_congr {T : ℕ} {u v : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (h : ∀ k < T, lget u k = lget v k) (hv : Approx μ T v S) : Approx μ T u S :=
  fun k hk => by rw [h k hk]; exact hv k hk

lemma approx_nil_iff {T : ℕ} {S : PowerSeries (Kμ μ)} :
    Approx μ T [] S ↔ ∀ k < T, PowerSeries.coeff k S = 0 := by
  simp only [Approx, lget_nil, map_zero]
  exact forall₂_congr fun _ _ => eq_comm

lemma approx_zero (T : ℕ) : Approx μ T [] 0 := approx_nil_iff.2 fun _ _ => by simp

lemma approx_nil_add {T : ℕ} {S S' : PowerSeries (Kμ μ)} (h : Approx μ T [] S) (h' : Approx μ T [] S') :
    Approx μ T [] (S + S') := by
  rw [approx_nil_iff] at *
  intro k hk; simp [h k hk, h' k hk]

lemma approx_nil_mul {T : ℕ} {S : PowerSeries (Kμ μ)} (h : Approx μ T [] S) (S' : PowerSeries (Kμ μ)) :
    Approx μ T [] (S * S') := by
  rw [approx_nil_iff] at *
  intro k hk
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.1 (by omega), zero_mul]

lemma approx_nil_sum {T : ℕ} {ι : Type*} (s : Finset ι) (S : ι → PowerSeries (Kμ μ))
    (h : ∀ i ∈ s, Approx μ T [] (S i)) : Approx μ T [] (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero T
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact approx_nil_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma approx_sadd {T' T : ℕ} (hT : T' ≤ T) {u v : List (Poly K)} {S S' : PowerSeries (Kμ μ)}
    (hu : Approx μ T' u S) (hv : Approx μ T' v S') : Approx μ T' (sadd T u v) (S + S') := by
  intro k hk
  rw [sadd, lget_map_range _ (lt_of_lt_of_le hk hT), map_add, hu k hk, hv k hk, map_add]

lemma approx_smul' (hμ : (CPolynomial.toPoly μ).Monic) {T' T : ℕ} (hT : T' ≤ T) {u v : List (Poly K)}
    {S S' : PowerSeries (Kμ μ)} (hu : Approx μ T' u S) (hv : Approx μ T' v S') :
    Approx μ T' (smul' μ T u v) (S * S') := by
  intro k hk
  rw [smul', lget_map_range _ (lt_of_lt_of_le hk hT), ev_nred hμ, list_sum_range, map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i S * PowerSeries.coeff j S')]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, hu i (by omega), hv (k - i) (by omega)]

lemma approx_const {T : ℕ} (q : K) : Approx μ T [pCK q] (PowerSeries.C (algebraMap K (Kμ μ) q)) := by
  intro k _
  rcases k with _ | k
  · simp [lget, ev_pC]
  · simp [lget]

/-- Horner's scheme, step by step: the computable fold approximates the same fold in `K⟦t⟧`. -/
lemma approx_horner (hμ : (CPolynomial.toPoly μ).Monic) {T' T : ℕ} (hT : T' ≤ T) (a : (Poly K))
    {xs : List (Poly K)} {X : PowerSeries (Kμ μ)} (hx : Approx μ T' xs X) (l : List ℕ) {A : List (Poly K)}
    {S : PowerSeries (Kμ μ)} (hA : Approx μ T' A S) :
    Approx μ T' (l.foldl (fun acc i => sadd T (smul' μ T acc xs) [pCK (a.coeff i)]) A)
      (l.foldl (fun s i => s * X + PowerSeries.C (algebraMap K (Kμ μ) (a.coeff i))) S) := by
  induction l generalizing A S with
  | nil => exact hA
  | cons i l ih => exact ih (approx_sadd hT (approx_smul' hμ hT hA hx) (approx_const _))

/-- Horner's scheme in a commutative ring: folding over `n−1, …, 0` from `0` evaluates. -/
lemma horner_fold {R : Type*} [CommRing R] (c : ℕ → R) (X : R) (n : ℕ) :
    ((List.range n).reverse.foldl (fun s i => s * X + c i) 0) = ∑ i ∈ Finset.range n, c i * X ^ i := by
  have key : ∀ (m : ℕ) (S : R), ((List.range m).reverse.foldl (fun s i => s * X + c i) S) =
      S * X ^ m + ∑ i ∈ Finset.range m, c i * X ^ i := by
    intro m
    induction m with
    | zero => intro S; simp
    | succ m ih =>
      intro S
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, ih, Finset.sum_range_succ]
      ring
  rw [key]; simp

/-- `sevalQ` evaluates `a ∈ K[x]` at `x(t)`. -/
lemma approx_sevalQ (hμ : (CPolynomial.toPoly μ).Monic) {T' T : ℕ} (hT : T' ≤ T) (a : (Poly K))
    {xs : List (Poly K)} {X : PowerSeries (Kμ μ)} (hx : Approx μ T' xs X) :
    Approx μ T' (sevalQ μ T a xs) (Polynomial.aeval X (CPolynomial.toPoly a)) := by
  have h := approx_horner hμ hT a hx ((List.range (a.natDegree + 1)).reverse) (approx_zero T')
  rw [horner_fold (fun i => PowerSeries.C (algebraMap K (Kμ μ) (a.coeff i))) X] at h
  convert h using 1
  · rfl
  rw [Polynomial.aeval_eq_sum_range' (n := a.natDegree + 1)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [CPolynomial.coeff_toPoly, Algebra.smul_def, PowerSeries.algebraMap_apply]
  · rw [← CPolynomial.natDegree_toPoly]; omega

lemma approx_foldl_sadd {T' T : ℕ} (hT : T' ≤ T) (g : ℕ → List (Poly K)) (G : ℕ → PowerSeries (Kμ μ))
    (l : List ℕ) (hg : ∀ i ∈ l, Approx μ T' (g i) (G i)) {A : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (hA : Approx μ T' A S) :
    Approx μ T' (l.foldl (fun acc i => sadd T acc (g i)) A) (S + (l.map G).sum) := by
  induction l generalizing A S with
  | nil => simpa using hA
  | cons i l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (approx_sadd hT hA (hg i (List.mem_cons_self ..)))

/-! ## Polynomials in `Z` -/

lemma zget_eq_nil {u : SZ K} {i : ℕ} (h : u.length ≤ i) : zget u i = [] := by
  simp [zget, List.getD_eq_getElem?_getD, h]

lemma zget_map_range {T : ℕ} (g : ℕ → List (Poly K)) {k : ℕ} (hk : k < T) :
    zget ((List.range T).map g) k = g k := by
  simp [zget, hk]

lemma zapprox_nil (T : ℕ) : ZApprox μ T [] 0 := fun i => by
  rw [zget_eq_nil (by simp), Polynomial.coeff_zero]; exact approx_zero T

lemma approx_of_zget_nil {T : ℕ} {u : SZ K} {P : (PowerSeries (Kμ μ))[X]} (hu : ZApprox μ T u P) {i : ℕ}
    (hi : u.length ≤ i) : Approx μ T [] (P.coeff i) := by
  have := hu i; rwa [zget_eq_nil hi] at this

lemma zapprox_zadd {T : ℕ} {u v : SZ K} {P Q : (PowerSeries (Kμ μ))[X]} (hu : ZApprox μ T u P)
    (hv : ZApprox μ T v Q) : ZApprox μ T (zadd T u v) (P + Q) := by
  intro i
  rw [Polynomial.coeff_add]
  by_cases hi : i < max u.length v.length
  · rw [zadd, zget_map_range _ hi]; exact approx_sadd le_rfl (hu i) (hv i)
  · rw [zget_eq_nil (by simp [zadd]; omega)]
    exact approx_nil_add (approx_of_zget_nil hu (by omega)) (approx_of_zget_nil hv (by omega))

lemma zapprox_zmul (hμ : (CPolynomial.toPoly μ).Monic) {T : ℕ} {u v : SZ K} {P Q : (PowerSeries (Kμ μ))[X]}
    (hu : ZApprox μ T u P) (hv : ZApprox μ T v Q) : ZApprox μ T (zmul μ T u v) (P * Q) := by
  intro k
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  by_cases hk : k < u.length + v.length - 1
  · rw [zmul, zget_map_range _ hk]
    have := approx_foldl_sadd le_rfl (fun i => smul' μ T (zget u i) (zget v (k - i)))
      (fun i => P.coeff i * Q.coeff (k - i)) (List.range (k + 1))
      (fun i _ => approx_smul' hμ le_rfl (hu i) (hv (k - i))) (approx_zero T)
    rwa [zero_add, list_sum_range] at this
  · rw [zget_eq_nil (by simp [zmul]; omega)]
    refine approx_nil_sum _ _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hiu : i < u.length
    · rw [mul_comm]; exact approx_nil_mul (approx_of_zget_nil hv (by omega)) _
    · exact approx_nil_mul (approx_of_zget_nil hu (by omega)) _

lemma zapprox_foldl_zadd {T : ℕ} (g : ℕ → SZ K) (G : ℕ → (PowerSeries (Kμ μ))[X]) (l : List ℕ)
    (hg : ∀ i ∈ l, ZApprox μ T (g i) (G i)) {A : SZ K} {S : (PowerSeries (Kμ μ))[X]}
    (hA : ZApprox μ T A S) :
    ZApprox μ T (l.foldl (fun acc i => zadd T acc (g i)) A) (S + (l.map G).sum) := by
  induction l generalizing A S with
  | nil => simpa using hA
  | cons i l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (zapprox_zadd hA (hg i (List.mem_cons_self ..)))

lemma zapprox_map_smul' (hμ : (CPolynomial.toPoly μ).Monic) {T : ℕ} {a : List (Poly K)}
    {A : PowerSeries (Kμ μ)} (ha : Approx μ T a A) {u : SZ K} {P : (PowerSeries (Kμ μ))[X]}
    (hu : ZApprox μ T u P) : ZApprox μ T (u.map fun s => smul' μ T a s) (Polynomial.C A * P) := by
  intro i
  rw [Polynomial.coeff_C_mul]
  by_cases hi : i < u.length
  · have : zget (u.map fun s => smul' μ T a s) i = smul' μ T a (zget u i) := by
      simp [zget, List.getD_eq_getElem?_getD, hi]
    rw [this]; exact approx_smul' hμ le_rfl ha (hu i)
  · rw [zget_eq_nil (by simp; omega), mul_comm]
    exact approx_nil_mul (approx_of_zget_nil hu (by omega)) _

lemma zapprox_one (T : ℕ) : ZApprox μ T [[1]] 1 := by
  intro i
  rcases i with _ | i
  · intro k _
    rcases k with _ | k <;> simp [zget, lget]
  · rw [zget_eq_nil (by simp), Polynomial.coeff_one]; simpa using approx_zero T

/-! ## The place check's series -/

variable (μ) in
/-- `x(t) = α + c tᵉ` in `K⟦t⟧`. -/
noncomputable def xPS (w : (PlaceWK K W)) : PowerSeries (Kμ w.μ) :=
  PowerSeries.C (ev w.μ w.α) + PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e

/-- `Y_N(t) = Σ_{i<N} ysᵢ tⁱ` in `K⟦t⟧`. -/
noncomputable def yPS (w : (PlaceWK K W)) : PowerSeries (Kμ w.μ) :=
  PowerSeries.mk fun k => ev w.μ (lget w.ys k)

/-- `Y_N(t) + t^N Z`, a polynomial in `Z` over `K⟦t⟧`. -/
noncomputable def yZ (w : (PlaceWK K W)) : (PowerSeries (Kμ w.μ))[X] :=
  Polynomial.C (yPS w) + Polynomial.C (PowerSeries.X ^ w.ys.length) * Polynomial.X

/-- The coefficient `aᵢ` of `f` (`a_n = 1`). -/
def coefA (C : Curve K) (i : ℕ) : (Poly K) := if i = C.n then 1 else C.low.getD i 0

/-- `f(x(t), Y_N(t) + t^N Z)`. -/
noncomputable def fPS (C : Curve K) (w : (PlaceWK K W)) : (PowerSeries (Kμ w.μ))[X] :=
  ((List.range (C.n + 1)).map fun i =>
    Polynomial.C (Polynomial.aeval (xPS w) (CPolynomial.toPoly (coefA C i))) * yZ w ^ i).sum

lemma approx_xs (w : (PlaceWK K W)) (T : ℕ) : Approx w.μ T (w.xs T) (xPS w) := by
  intro k hk
  rw [PlaceWK.xs, lget_map_range _ hk, xPS, map_add (PowerSeries.coeff k), PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul_X_pow, map_add]
  congr 1 <;> split_ifs <;> simp

lemma zapprox_yz (w : (PlaceWK K W)) (T : ℕ) :
    ZApprox w.μ T [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = w.ys.length then 1 else 0]
      (yZ w) := by
  intro i
  rcases i with _ | _ | i
  · intro k hk
    simp [zget, yZ, yPS, lget_map_range _ hk]
  · intro k hk
    rw [show zget _ 1 = (List.range T).map fun k => if k = w.ys.length then (1 : (Poly K)) else 0 from rfl,
      lget_map_range _ hk, yZ, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simp only [zero_add, one_ne_zero, ite_false, ite_true, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  · rw [zget_eq_nil (by simp), yZ, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    simpa using approx_zero (μ := w.μ) T

lemma zapprox_ypow (w : (PlaceWK K W)) (hμ : (CPolynomial.toPoly w.μ).Monic) (T : ℕ) (i : ℕ) :
    ZApprox w.μ T ((List.range i).foldl (fun p _ => zmul w.μ T p
      [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = w.ys.length then 1 else 0]) [[1]])
      (yZ w ^ i) := by
  induction i with
  | zero => simpa using zapprox_one T
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact zapprox_zmul hμ ih (zapprox_yz w T)

/-- `ypow i` of `PlaceWK.G`. -/
def ypowG (w : (PlaceWK K W)) (T i : ℕ) : SZ K :=
  (List.range i).foldl (fun p _ => zmul w.μ T p
    [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = w.ys.length then 1 else 0]) [[1]]

set_option maxHeartbeats 800000 in
/-- **The bridge for `PlaceWK.G`:** it approximates `f(x(t), Y_N(t) + t^N Z)`. -/
lemma zapprox_G (C : Curve K) (w : (PlaceWK K W)) (hμ : (CPolynomial.toPoly w.μ).Monic) (T : ℕ) :
    ZApprox w.μ T (w.G C T) (fPS C w) := by
  have hG : w.G C T = (List.range (C.n + 1)).foldl (fun acc i => zadd T acc
      ((ypowG w T i).map fun s => smul' w.μ T (sevalQ w.μ T (coefA C i) (w.xs T)) s)) [] := rfl
  have := zapprox_foldl_zadd (μ := w.μ) (T := T) _ (fun i =>
      Polynomial.C (Polynomial.aeval (xPS w) (CPolynomial.toPoly (coefA C i))) * yZ w ^ i)
    (List.range (C.n + 1))
    (fun i _ => zapprox_map_smul' hμ (approx_sevalQ hμ le_rfl _ (approx_xs w T)) (zapprox_ypow w hμ T i))
    (zapprox_nil T)
  rw [zero_add] at this
  rw [hG, fPS]; exact this

end Series

end Risch.GC.K
