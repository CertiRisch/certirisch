import Risch.AlgC.M4.P6.PrinLinP
import Risch.AlgC.M2.RB.PrinKRep
import Risch.GC.K.Elem
import Risch.GC.K.InfLocal

/-!
# ADR 0062 §2.29.25 (g): `prinOfP`'s columns by a recurrence in `x` (compiled code only)

The column of the unknown `xˡyᵏ` at a place is read off the series `x(t)ˡ·y(t)ᵏ`. `prinOfPF` (§2.29.23 (e)) builds
it per unknown: Horner for `xˡ` (`l` products by `x(t)`), then a dense product with `y(t)ᵏ`. `prinOfPG` keeps, per
place and per `k`, the table `x(t)ʲ·y(t)ᵏ`, `j ≤ M`, each entry the previous one times `x(t) = α + c·tᵉ` (two terms,
`mulXP`). At infinity the unknown `xˡyᵏ` reads entry `M − k − l` (`uStarP_monoUK`).

The new entries agree with the old ones modulo `μ` (both approximate `x(t)ʲ·y(t)ᵏ` in `K(θ)⟦t⟧`, `approx_*`), and
`resCoords` reads only the residue mod `μ`. That needs `μ` monic (CompPoly's `%` scales by the leading coefficient),
so a place whose `μ` is not monic keeps the old column: `prinOfP = prinOfPG` holds for every input (`prinOfP_eq_G`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open CompPoly Risch Risch.GC Risch.GC.K Risch.Linear

local notation "tp" => CPolynomial.toPoly

/- No `CharZero K` here: `prinOfP` is defined over any field, so `prinOfP_eq_G` must hold over any field. The series
lemmas of `Risch.GC.K` carry a `CharZero K` they do not use (a section variable); the char-free copies below
(`cf…`) repeat their proofs. -/
variable {K : Type} [Field K] [DecidableEq K] {W : Type}

/-! ### The product by `x(t)` and the tables -/

/-- `x(t)·S` truncated at `T`, for `x(t) = α + c·tᵉ` (two terms). -/
def mulXP (w : PlaceWK K W) (T : ℕ) (S : List (Poly K)) : List (Poly K) :=
  let A := S.toArray
  (List.range T).map fun j => nred w.μ (w.α * A.getD j 0 + if w.e ≤ j then w.c * A.getD (j - w.e) 0 else 0)

/-- `a, f a, …, f^[J] a` in an array (each entry computed once). -/
def iterArr {α : Type} (f : α → α) (a : α) (J : ℕ) : Array α :=
  ((List.range J).foldl (fun p _ => (p.1.push (f p.2), f p.2)) (#[a], a)).1

/-- At a cached place: for `k < n`, the entries `x(t)ʲ·y(t)ᵏ`, `j ≤ J`. -/
def tabP (n J : ℕ) (pc : PlCacheP K W) : Array (Array (List (Poly K))) :=
  ((List.range n).map fun k =>
    iterArr (mulXP pc.w pc.T) ((List.range pc.T).map fun j => lget (pc.yp.getD k []) j) J).toArray

/-- The conditions read from a series: the residue coordinates of its first `t` coefficients. -/
def condOfS (pc : PlCacheP K W) (E : List (Poly K)) : List K :=
  (List.range pc.t).flatMap fun i => resCoords pc.w.μ (lget E i)

/-- A finite place's column of `xˡyᵏ`: from the table when `μ` is monic and `(k, l)` is in range, else as before. -/
def colFinP (C : Curve K) (J : ℕ) (pt : PlCacheP K W × Array (Array (List (Poly K)))) (k l : ℕ) : List K :=
  if pt.1.w.μ.leadingCoeff = 1 ∧ k < C.n ∧ l ≤ J then condOfS pt.1 ((pt.2.getD k #[]).getD l [])
  else condVecCP C pt.1 (M2.monoUK C.n k l)

/-- A place at infinity's column of `xˡyᵏ` (on `C.atInf`, coordinates `uStarP M`): entry `M − k − l`. -/
def colInfP (C : Curve K) (M : ℕ) (pt : PlCacheP K W × Array (Array (List (Poly K)))) (k l : ℕ) : List K :=
  if pt.1.w.μ.leadingCoeff = 1 ∧ k < C.n ∧ k + l ≤ M then condOfS pt.1 ((pt.2.getD k #[]).getD (M - k - l) [])
  else condVecCP C.atInf pt.1 (uStarP C.n M (M2.monoUK C.n k l))


/-! ### Char-free copies of the series lemmas (`Risch.GC.K`, `Series.lean`, `Elem.lean`, `InfLocal.lean`) -/

section CF

open Polynomial

variable {μ : Poly K}

lemma cfLgetMR {T : ℕ} (g : ℕ → Poly K) {k : ℕ} (hk : k < T) : lget ((List.range T).map g) k = g k := by
  simp [lget, hk]

lemma cfLgetMR_ge {T : ℕ} (g : ℕ → Poly K) {k : ℕ} (hk : T ≤ k) : lget ((List.range T).map g) k = 0 := by
  simp [lget, List.getD_eq_getElem?_getD, hk]

lemma cfLgetEqZero {u : List (Poly K)} {i : ℕ} (h : u.length ≤ i) : lget u i = 0 := by
  rw [lget, List.getD_eq_default _ _ h]

lemma cfEvApply (μ a : Poly K) : GC.K.ev μ a = AdjoinRoot.mk (tp μ) (tp a) := rfl

lemma cfEvNred (hμ : (tp μ).Monic) (a : Poly K) : GC.K.ev μ (nred μ a) = GC.K.ev μ a := by
  rw [cfEvApply, cfEvApply, nred, toPoly_mod_monic hμ, AdjoinRoot.mk_eq_mk]
  exact dvd_mod_sub _ _

lemma cfEvPC (q : K) : GC.K.ev μ (pCK q) = algebraMap K (Kμ μ) q := by
  rw [cfEvApply, pCK, CPolynomial.C_toPoly]; rfl

lemma cfApproxCongr {T : ℕ} {u v : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (h : ∀ k < T, lget u k = lget v k) (hv : Approx μ T v S) : Approx μ T u S :=
  fun k hk => by rw [h k hk]; exact hv k hk

lemma cfApproxMono {T' T : ℕ} (hT : T' ≤ T) {u : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (h : Approx μ T u S) : Approx μ T' u S := fun k hk => h k (lt_of_lt_of_le hk hT)

lemma cfApproxZero (T : ℕ) : Approx μ T [] 0 := fun k _ => by simp [lget]

lemma cfApproxOne (T : ℕ) : Approx μ T [1] 1 := by
  intro k _
  rcases k with _ | k <;> simp [lget]

lemma cfApproxSadd {T' T : ℕ} (hT : T' ≤ T) {u v : List (Poly K)} {S S' : PowerSeries (Kμ μ)}
    (hu : Approx μ T' u S) (hv : Approx μ T' v S') : Approx μ T' (sadd T u v) (S + S') := by
  intro k hk
  rw [sadd, cfLgetMR _ (lt_of_lt_of_le hk hT), map_add, hu k hk, hv k hk, map_add]

lemma cfApproxSmul (hμ : (tp μ).Monic) {T' T : ℕ} (hT : T' ≤ T) {u v : List (Poly K)}
    {S S' : PowerSeries (Kμ μ)} (hu : Approx μ T' u S) (hv : Approx μ T' v S') :
    Approx μ T' (smul' μ T u v) (S * S') := by
  intro k hk
  rw [smul', cfLgetMR _ (lt_of_lt_of_le hk hT), cfEvNred hμ, GC.list_sum_range, map_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i S * PowerSeries.coeff j S')]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, hu i (by omega), hv (k - i) (by omega)]

lemma cfApproxConst {T : ℕ} (q : K) : Approx μ T [pCK q] (PowerSeries.C (algebraMap K (Kμ μ) q)) := by
  intro k _
  rcases k with _ | k
  · simp [lget, cfEvPC]
  · simp [lget]

lemma cfApproxHorner (hμ : (tp μ).Monic) {T' T : ℕ} (hT : T' ≤ T) (a : Poly K)
    {xs : List (Poly K)} {X : PowerSeries (Kμ μ)} (hx : Approx μ T' xs X) (l : List ℕ) {A : List (Poly K)}
    {S : PowerSeries (Kμ μ)} (hA : Approx μ T' A S) :
    Approx μ T' (l.foldl (fun acc i => sadd T (smul' μ T acc xs) [pCK (a.coeff i)]) A)
      (l.foldl (fun s i => s * X + PowerSeries.C (algebraMap K (Kμ μ) (a.coeff i))) S) := by
  induction l generalizing A S with
  | nil => exact hA
  | cons i l ih => exact ih (cfApproxSadd hT (cfApproxSmul hμ hT hA hx) (cfApproxConst _))

lemma cfApproxSevalQ (hμ : (tp μ).Monic) {T' T : ℕ} (hT : T' ≤ T) (a : Poly K)
    {xs : List (Poly K)} {X : PowerSeries (Kμ μ)} (hx : Approx μ T' xs X) :
    Approx μ T' (sevalQ μ T a xs) (Polynomial.aeval X (tp a)) := by
  have h := cfApproxHorner hμ hT a hx ((List.range (a.natDegree + 1)).reverse) (cfApproxZero T')
  rw [GC.K.horner_fold (fun i => PowerSeries.C (algebraMap K (Kμ μ) (a.coeff i))) X] at h
  convert h using 1
  · rfl
  rw [Polynomial.aeval_eq_sum_range' (n := a.natDegree + 1)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [CPolynomial.coeff_toPoly, Algebra.smul_def, PowerSeries.algebraMap_apply]
  · rw [← CPolynomial.natDegree_toPoly]; omega

lemma cfApproxFoldlSadd {T' T : ℕ} (hT : T' ≤ T) (g : ℕ → List (Poly K)) (G : ℕ → PowerSeries (Kμ μ))
    (l : List ℕ) (hg : ∀ i ∈ l, Approx μ T' (g i) (G i)) {A : List (Poly K)} {S : PowerSeries (Kμ μ)}
    (hA : Approx μ T' A S) :
    Approx μ T' (l.foldl (fun acc i => sadd T acc (g i)) A) (S + (l.map G).sum) := by
  induction l generalizing A S with
  | nil => simpa using hA
  | cons i l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (cfApproxSadd hT hA (hg i (List.mem_cons_self ..)))

lemma cfApproxXs (w : PlaceWK K W) (T : ℕ) : Approx w.μ T (w.xs T) (xPS w) := by
  intro k hk
  rw [PlaceWK.xs, cfLgetMR _ hk, GC.K.xPS, map_add (PowerSeries.coeff k), PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul_X_pow, map_add]
  congr 1 <;> split_ifs <;> simp

lemma cfApproxYpowS {w : PlaceWK K W} (hμ : (tp w.μ).Monic) {N T : ℕ} (hNT : N ≤ T) {Y : PowerSeries (Kμ w.μ)}
    (hY : ∀ k < N, GC.K.ev w.μ (lget w.ys k) = PowerSeries.coeff k Y) (i : ℕ) :
    Approx w.μ N (ypowS w T i) (Y ^ i) := by
  have hy : Approx w.μ N ((List.range T).map (lget w.ys)) Y := fun k hk => by
    rw [cfLgetMR _ (lt_of_lt_of_le hk hNT)]; exact hY k hk
  induction i with
  | zero => simpa [GC.K.ypowS] using cfApproxOne N
  | succ i ih =>
    rw [GC.K.ypowS, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact cfApproxSmul hμ hNT ih hy

set_option maxHeartbeats 1000000 in
lemma cfElemSeries_eq (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) (T : ℕ) (u : List (Poly K)) :
    (w.elemSeries C B T u).1 = (List.range C.n).foldl (fun acc i => sadd T acc
      (smul' w.μ T (sevalQ w.μ T (lget (numPolyL B C.n u) i) (w.xs T)) (ypowS w T i))) [] := rfl

lemma cfApproxElemNum (C : Curve K) (B : OrderBasis K) {w : PlaceWK K W} (hμ : (tp w.μ).Monic) (T : ℕ)
    {Y : PowerSeries (Kμ w.μ)} (hY : ∀ k < T, GC.K.ev w.μ (lget w.ys k) = PowerSeries.coeff k Y) (u : List (Poly K)) :
    Approx w.μ T (w.elemSeries C B T u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xPS w) (tp (lget (numPolyL B C.n u) i)) * Y ^ i) := by
  rw [cfElemSeries_eq]
  have := cfApproxFoldlSadd le_rfl _ (fun i => Polynomial.aeval (xPS w)
      (tp (lget (numPolyL B C.n u) i)) * Y ^ i) (List.range C.n)
    (fun i _ => cfApproxSmul hμ le_rfl (cfApproxSevalQ hμ le_rfl _ (cfApproxXs w T))
      (cfApproxYpowS hμ le_rfl hY i)) (cfApproxZero T)
  rwa [zero_add, GC.list_sum_range] at this

lemma cfLgetLadd (u v : List (Poly K)) (i : ℕ) : lget (ladd u v) i = lget u i + lget v i := by
  by_cases hi : i < max u.length v.length
  · simp [ladd, lget, List.getD_eq_getElem?_getD, hi]
  · rw [cfLgetEqZero (by simp [ladd]; omega), cfLgetEqZero (by omega), cfLgetEqZero (by omega), add_zero]

lemma cfLgetLscale (a : Poly K) (u : List (Poly K)) (i : ℕ) : lget (lscale a u) i = a * lget u i := by
  by_cases hi : i < u.length
  · simp [lscale, lget, List.getD_eq_getElem?_getD, hi]
  · rw [cfLgetEqZero (by simp [lscale]; omega), cfLgetEqZero (by omega), mul_zero]

lemma cfDenExceptPowB (n j : ℕ) : denExcept (powBK (K := K) n) n j = 1 := by
  have h1 : ∀ k < n, lget (powBK (K := K) n).den k = 1 := fun k hk => by
    simp [powBK, lget, List.getD_eq_getElem?_getD, hk]
  unfold denExcept
  have : ∀ (l : List ℕ), (∀ k ∈ l, k < n) → ∀ a : Poly K,
      l.foldl (fun a k => a * lget (powBK (K := K) n).den k) a = a := by
    intro l hl a
    induction l generalizing a with
    | nil => rfl
    | cons k l ih =>
      rw [List.foldl_cons, h1 k (hl k (List.mem_cons_self ..)), mul_one]
      exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) a
  exact this _ (fun k hk => List.mem_range.1 (List.mem_of_mem_filter hk)) 1

lemma cfLgetNumPolyLPowB (n : ℕ) (a : List (Poly K)) (i : ℕ) (hi : i < n) :
    lget (numPolyL (powBK (K := K) n) n a) i = lget a i := by
  have key : ∀ m ≤ n, lget ((List.range m).foldl (fun acc j =>
      ladd acc (lscale (lget a j * denExcept (powBK (K := K) n) n j) ((powBK (K := K) n).num.getD j []))) []) i =
      if i < m then lget a i else 0 := by
    intro m hm
    induction m with
    | zero => simp [lget]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, cfLgetLadd, ih (by omega),
        cfLgetLscale, cfDenExceptPowB, mul_one]
      have hrow : lget ((powBK (K := K) n).num.getD m []) i = if m = i then 1 else 0 := by
        simp [powBK, lget, List.getD_eq_getElem?_getD, show m < n by omega, hi]
      rw [hrow]
      by_cases hmi : m = i
      · subst hmi; simp
      · by_cases h : i < m
        · simp [h, hmi, show i < m + 1 by omega]
        · simp [h, hmi, show ¬ i < m + 1 by omega]
  rw [numPolyL, key n le_rfl]
  simp only [hi, ↓reduceIte]

lemma cfTpRecip (a : Poly K) (k : ℕ) :
    tp (recip a k) = ∑ j ∈ Finset.range (k + 1), Polynomial.C ((tp a).coeff (k - j)) * X ^ j := by
  rw [recip, GC.toPoly_list_sum, List.map_map, GC.list_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, pXK,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, CPolynomial.toPoly_coeff]

lemma cfTpRecipCoeff (a : Poly K) (k j : ℕ) :
    (tp (recip a k)).coeff j = if j ≤ k then (tp a).coeff (k - j) else 0 := by
  rw [cfTpRecip, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun b _ hb => by simp only [Ne.symm hb, ↓reduceIte])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
    simp only [↓reduceIte]
  · exact Finset.sum_eq_zero fun b hb => by
      have := Finset.mem_range.1 hb
      simp only [show j ≠ b by omega, ↓reduceIte]

lemma cfUStarPMonoUK (n M k l : ℕ) (hkl : k + l ≤ M) :
    uStarP n M (M2.monoUK (K := K) n k l) = M2.monoUK n k (M - k - l) := by
  apply List.ext_getElem (by simp [uStarP, M2.monoUK])
  intro i hi hi2
  have hi' : i < n := by simpa [uStarP] using hi
  rw [← List.getD_eq_getElem _ (0 : Poly K) hi, ← List.getD_eq_getElem _ (0 : Poly K) hi2]
  apply CPolynomial.toPoly_injective
  rw [show (uStarP n M (M2.monoUK (K := K) n k l)).getD i 0 = lget (uStarP n M (M2.monoUK (K := K) n k l)) i from rfl,
    show (M2.monoUK (K := K) n k (M - k - l)).getD i 0 = lget (M2.monoUK (K := K) n k (M - k - l)) i from rfl,
    uStarP, cfLgetMR _ hi']
  ext j
  rw [cfTpRecipCoeff, M2.lget_monoUK _ _ _ _ hi', M2.lget_monoUK _ _ _ _ hi']
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    split_ifs <;> simp only [Polynomial.coeff_X_pow] <;> split_ifs <;> first | rfl | omega
  · simp [hik]

end CF

/-! ### The tables' entries -/

lemma arrGetD_push {α : Type} (A : Array α) (x d : α) (j : ℕ) :
    (A.push x).getD j d = if j < A.size then A.getD j d else if j = A.size then x else d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h : j < A.size
  · simp only [show j ≠ A.size by omega, ↓reduceIte, h, Array.getD_eq_getD_getElem?]
  · by_cases h' : j = A.size
    · simp [h']
    · simp only [h', ↓reduceIte, h]
      rw [Array.getElem?_eq_none (by omega), Option.getD_none]

lemma iterArr_spec {α : Type} (f : α → α) (a d : α) (J : ℕ) :
    ∀ j ≤ J, (iterArr f a J).getD j d = f^[j] a := by
  have key : ∀ J, ((List.range J).foldl (fun p _ => (p.1.push (f p.2), f p.2)) (#[a], a)).1.size = J + 1 ∧
      (∀ j ≤ J, ((List.range J).foldl (fun p _ => (p.1.push (f p.2), f p.2)) (#[a], a)).1.getD j d = f^[j] a) ∧
      ((List.range J).foldl (fun p _ => (p.1.push (f p.2), f p.2)) (#[a], a)).2 = f^[J] a := by
    intro J
    induction J with
    | zero =>
      refine ⟨rfl, fun j hj => ?_, rfl⟩
      obtain rfl : j = 0 := by omega
      rfl
    | succ J ih =>
      obtain ⟨hs, hg, h2⟩ := ih
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp [hs], fun j hj => ?_, by rw [h2, Function.iterate_succ_apply']⟩
      rw [arrGetD_push, hs]
      by_cases hjJ : j ≤ J
      · simp only [show j < J + 1 by omega, ↓reduceIte]; exact hg j hjJ
      · obtain rfl : j = J + 1 := by omega
        simp only [lt_irrefl, ↓reduceIte, h2, Function.iterate_succ_apply']
  exact (key J).2.1

lemma lget_mulXP_ge (w : PlaceWK K W) (T : ℕ) (S : List (Poly K)) {j : ℕ} (hj : T ≤ j) :
    lget (mulXP w T S) j = 0 :=
  cfLgetMR_ge _ hj

lemma approx_mulXP (w : PlaceWK K W) (hμ : (CPolynomial.toPoly w.μ).Monic) (T : ℕ) {S : List (Poly K)}
    {Sp : PowerSeries (Kμ w.μ)} (hS : Approx w.μ T S Sp) : Approx w.μ T (mulXP w T S) (xPS w * Sp) := by
  intro j hj
  simp only [mulXP, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  rw [cfEvNred hμ, array_getD_toArray', array_getD_toArray', GC.K.xPS, add_mul, map_add, map_mul, mul_assoc,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  have h1 : GC.K.ev w.μ (S.getD j 0) = _ := hS j hj
  rw [h1]
  congr 1
  split_ifs with he
  · have h2 : GC.K.ev w.μ (S.getD (j - w.e) 0) = _ := hS (j - w.e) (by omega)
    rw [map_mul, h2]
  · rw [map_zero, mul_zero]

lemma lget_iter_ge (w : PlaceWK K W) (T : ℕ) (g : ℕ → Poly K) (m : ℕ) {j : ℕ} (hj : T ≤ j) :
    lget ((mulXP w T)^[m] ((List.range T).map g)) j = 0 := by
  rcases m with _ | m
  · exact cfLgetMR_ge _ hj
  · rw [Function.iterate_succ_apply']; exact lget_mulXP_ge w T _ hj

lemma approx_iter (w : PlaceWK K W) (hμ : (CPolynomial.toPoly w.μ).Monic) (T : ℕ) {y : List (Poly K)}
    {Y : PowerSeries (Kμ w.μ)} (hy : Approx w.μ T y Y) (m : ℕ) :
    Approx w.μ T ((mulXP w T)^[m] y) (xPS w ^ m * Y) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (xPS w ^ m) (xPS w), mul_assoc]
    exact approx_mulXP w hμ T ih

lemma tabP_get (n J : ℕ) (pc : PlCacheP K W) {k j : ℕ} (hk : k < n) (hj : j ≤ J) :
    ((tabP n J pc).getD k #[]).getD j [] =
      (mulXP pc.w pc.T)^[j] ((List.range pc.T).map fun i => lget (pc.yp.getD k []) i) := by
  rw [tabP, array_getD_toArray' ((List.range n).map _) k #[], getD_map_range _ _ _ _ hk]
  exact iterArr_spec _ _ _ _ _ hj

lemma nred_eq_of_ev' {μ : Poly K} (hm : (CPolynomial.toPoly μ).Monic) {a b : Poly K}
    (h : GC.K.ev μ a = GC.K.ev μ b) : nred μ a = nred μ b := by
  apply CPolynomial.toPoly_injective
  rw [nred, nred, toPoly_mod_monic hm, toPoly_mod_monic hm, ← Polynomial.modByMonic_eq_mod _ hm,
    ← Polynomial.modByMonic_eq_mod _ hm]
  refine Polynomial.modByMonic_eq_of_dvd_sub hm ?_
  rw [cfEvApply, cfEvApply, AdjoinRoot.mk_eq_mk] at h
  exact h

lemma lget_foldl_sadd_ge (T : ℕ) (g : ℕ → List (Poly K)) (l : List ℕ) {A : List (Poly K)}
    (hA : ∀ j, T ≤ j → lget A j = 0) {j : ℕ} (hj : T ≤ j) :
    lget (l.foldl (fun acc i => sadd T acc (g i)) A) j = 0 := by
  induction l generalizing A with
  | nil => exact hA j hj
  | cons i l ih =>
    rw [List.foldl_cons]
    exact ih fun j hj => by rw [sadd]; exact cfLgetMR_ge _ hj

/-- **The core.** For `μ` monic, the table's entry `j` for `k` gives `condVecK`'s conditions for `xʲyᵏ`. -/
lemma condOfS_tab (C : Curve K) (J : ℕ) (w : PlaceWK K W) (t k j : ℕ) (hμ : (CPolynomial.toPoly w.μ).Monic)
    (hk : k < C.n) (hj : j ≤ J) :
    condOfS (mkPlCacheP C w t) (((tabP C.n J (mkPlCacheP C w t)).getD k #[]).getD j []) =
      M2.condVecK C w t (M2.monoUK C.n k j) := by
  rw [tabP_get _ _ _ hk hj]
  set T := max (w.M + 1) (w.ys.length + 1) with hT
  have hpcT : (mkPlCacheP C w t).T = T := rfl
  have hyp : (mkPlCacheP C w t).yp.getD k [] = ypowS w T k := by
    simp only [mkPlCacheP, array_getD_toArray']
    rw [getD_map_range _ _ _ _ hk]; rfl
  rw [hpcT, hyp]
  have hY : ∀ i < T, GC.K.ev w.μ (lget w.ys i) = PowerSeries.coeff i (yPS w) := fun i _ => by
    rw [GC.K.yPS, PowerSeries.coeff_mk]
  have hy : Approx w.μ T ((List.range T).map fun i => lget (ypowS w T k) i) (yPS w ^ k) :=
    cfApproxCongr (fun i hi => cfLgetMR _ hi) (cfApproxYpowS hμ le_rfl hY k)
  have hE := approx_iter w hμ T hy j
  have hN := cfApproxElemNum C (powBK C.n) hμ T hY (M2.monoUK C.n k j)
  have hsum : (∑ i ∈ Finset.range C.n, Polynomial.aeval (GC.K.xPS w)
      (CPolynomial.toPoly (lget (numPolyL (powBK (K := K) C.n) C.n (M2.monoUK C.n k j)) i)) * GC.K.yPS w ^ i) =
      GC.K.xPS w ^ j * GC.K.yPS w ^ k := by
    rw [Finset.sum_eq_single k]
    · rw [cfLgetNumPolyLPowB _ _ _ hk, M2.lget_monoUK _ _ _ _ hk]
      simp only [↓reduceIte, Polynomial.aeval_X_pow]
    · intro i hi hik
      rw [cfLgetNumPolyLPowB _ _ _ (Finset.mem_range.1 hi), M2.lget_monoUK _ _ _ _ (Finset.mem_range.1 hi)]
      simp only [hik, ↓reduceIte, map_zero, zero_mul]
    · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
  rw [hsum] at hN
  simp only [condOfS, M2.condVecK]
  refine congrArg (fun f => List.flatMap f (List.range t)) (funext fun i => ?_)
  simp only [mkPlCacheP]
  by_cases hi : i < T
  · rw [resCoords, resCoords, nred_eq_of_ev' hμ ((hE i hi).trans (hN i hi).symm)]
  · have h1 : lget ((mulXP w T)^[j] ((List.range T).map fun i => lget (ypowS w T k) i)) i = 0 :=
      lget_iter_ge w T _ j (by omega)
    have h2 : lget (w.elemSeries C (powBK C.n) T (M2.monoUK C.n k j)).1 i = 0 := by
      rw [cfElemSeries_eq]
      exact lget_foldl_sadd_ge T _ _ (fun j _ => rfl) (by omega)
    rw [h1, h2]

lemma monic_of_lc {μ : Poly K} (h : μ.leadingCoeff = 1) : (CPolynomial.toPoly μ).Monic := by
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly] at *; exact h

/-- A finite place's column, new form = old form. -/
lemma colFinP_eq (C : Curve K) (J : ℕ) (w : PlaceWK K W) (t k l : ℕ) :
    colFinP C J (mkPlCacheP C w t, tabP C.n J (mkPlCacheP C w t)) k l =
      condVecCP C (mkPlCacheP C w t) (M2.monoUK C.n k l) := by
  unfold colFinP
  split_ifs with h
  · rw [condVecCP_eq]
    exact condOfS_tab C J w t k l (monic_of_lc h.1) h.2.1 h.2.2
  · rfl

/-- A place at infinity's column, new form = old form. -/
lemma colInfP_eq (C : Curve K) (M : ℕ) (w : PlaceWK K W) (t k l : ℕ) :
    colInfP C M (mkPlCacheP C.atInf w t, tabP C.n M (mkPlCacheP C.atInf w t)) k l =
      condVecCP C.atInf (mkPlCacheP C.atInf w t) (uStarP C.n M (M2.monoUK C.n k l)) := by
  unfold colInfP
  split_ifs with h
  · rw [condVecCP_eq, cfUStarPMonoUK _ _ _ _ h.2.2]
    exact condOfS_tab C.atInf M w t k (M - k - l) (monic_of_lc h.1) h.2.1 (by omega)
  · rfl

/-! ### `prinOfP` with its columns as a parameter -/

/-- `prinOfP`'s body with the column map `colG M deg δ` as a parameter (a proof device). -/
def prinCoreP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (colG : ℕ → ℕ → ℕ × ℕ → List K) :
    Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundPrinP n δ.natDegree m
  let us := unkP n M
  let col : ℕ × ℕ → List K := colG M δ.natDegree
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfP C u δ δ' (boundPrinP n δ'.natDegree (M1.negM m)) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK n) (mcPowP C) s m (M2.zeroOnK s) pc then some pc else none

/-- **`prinOfPG`**: `prinOfP` with each place's table `x(t)ʲ·y(t)ᵏ` built once (`tabP`), each column read from it. -/
def prinOfPG (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundPrinP n δ.natDegree m
  let us := unkP n M
  let tF := (cachesFinP C s m).map fun pc => (pc, tabP n M pc)
  let tI := (cachesInfP C s m M δ.natDegree).map fun pc => (pc, tabP n M pc)
  let col : ℕ × ℕ → List K := fun c =>
    (tF.flatMap fun pt => colFinP C M pt c.1 c.2) ++ tI.flatMap fun pt => colInfP C M pt c.1 c.2
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfP C u δ δ' (boundPrinP n δ'.natDegree (M1.negM m)) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK n) (mcPowP C) s m (M2.zeroOnK s) pc then some pc else none

lemma col_eq_G (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (c : ℕ × ℕ) :
    (((cachesFinP C s m).map fun pc => (pc, tabP C.n M pc)).flatMap fun pt => colFinP C M pt c.1 c.2) ++
      (((cachesInfP C s m M dδ).map fun pc => (pc, tabP C.n M pc)).flatMap fun pt => colInfP C M pt c.1 c.2) =
    M2.condAllK C s m (M2.monoUK C.n c.1 c.2) ++ condInfP C s m M dδ (M2.monoUK C.n c.1 c.2) := by
  rw [condAllK_eq_C, condInfP_eq_C]
  simp only [cachesFinP, cachesInfP, List.flatMap_map, List.flatMap_assoc, List.map_flatMap, colFinP_eq, colInfP_eq]

/-- **`prinOfP = prinOfPG`** (ADR 0062 §2.29.25 (g); compiled code only). -/
@[csimp] theorem prinOfP_eq_G : @prinOfP = @prinOfPG := by
  funext K _ _ W C s m
  have h1 : prinOfP C s m = prinCoreP C s m fun M dδ c =>
      M2.condAllK C s m (M2.monoUK C.n c.1 c.2) ++ condInfP C s m M dδ (M2.monoUK C.n c.1 c.2) := rfl
  have h2 : prinOfPG C s m = prinCoreP C s m fun M dδ c =>
      (((cachesFinP C s m).map fun pc => (pc, tabP C.n M pc)).flatMap fun pt => colFinP C M pt c.1 c.2) ++
        (((cachesInfP C s m M dδ).map fun pc => (pc, tabP C.n M pc)).flatMap fun pt => colInfP C M pt c.1 c.2) := rfl
  rw [h1, h2]
  congr 1
  funext M dδ c
  exact (col_eq_G C s m M dδ c).symm

end Risch.AlgC.M4.P6
