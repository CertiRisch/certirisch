import Risch.AlgC.M1.PrinSpec

/-!
# ADR 0054 stage M1e: the linearity of `prinOf`'s conditions (for M1-S11's completeness)

`prinOf`'s matrix applied to `v` is `condAll` of `combU v` (`mulVec_condAll`): each condition is a
`θ`-coordinate of a coefficient of the true series of `vecL u` below the precision, a linear
function of `u` (as in `band_rows_zero`), and `vecL (combU v) = Σ v_c · vecL (monoU c)`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial

local notation "tp" => CPolynomial.toPoly

/-! ## `combU` -/

lemma lget_foldl_ladd (f : ℕ → List PQ) (init : List PQ) (N i : ℕ) :
    lget ((List.range N).foldl (fun acc c => ladd acc (f c)) init) i =
      lget init i + ∑ c ∈ Finset.range N, lget (f c) i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, lget_ladd, ih,
      Finset.sum_range_succ, add_assoc]

lemma length_foldl_ladd' (f : ℕ → List PQ) (init : List PQ) (n N : ℕ) (hi : init.length = n)
    (hf : ∀ c, (f c).length = n) : ((List.range N).foldl (fun acc c => ladd acc (f c)) init).length = n := by
  induction N with
  | zero => simpa using hi
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ladd, List.length_map,
      List.length_range, ih, hf, max_self]

lemma length_monoU (n i j : ℕ) : (monoU n i j).length = n := by simp [monoU]

lemma length_combU (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → ℚ) : (combU n us v).length = n :=
  length_foldl_ladd' _ _ n _ (by simp) fun c => by simp [lscale, length_monoU]

lemma lget_combU (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → ℚ) (i : ℕ) :
    lget (combU n us v) i = ∑ c ∈ Finset.range us.length,
      pC (v c) * lget (monoU n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) i := by
  unfold combU
  rw [lget_foldl_ladd]
  have h0 : lget ((List.range n).map fun _ => (0 : PQ)) i = 0 := by
    by_cases hi : i < n
    · simp [lget, List.getD_eq_getElem?_getD, hi]
    · exact lget_eq_zero (by simp; omega)
  rw [h0, zero_add]
  exact Finset.sum_congr rfl fun c _ => lget_lscale _ _ _

section VecL
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma vecL_combU (us : List (ℕ × ℕ)) (v : ℕ → ℚ) :
    vecL (powB C.n) C (combU C.n us v) = ∑ c ∈ Finset.range us.length,
      ιA (Polynomial.C (v c)) * vecL (powB C.n) C (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
  simp only [vecL_powB, lget_combU, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htp : ∀ (f : ℕ → PQ) (S : Finset ℕ), tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) := fun f S =>
    map_sum (CPolynomial.ringEquiv (R := ℚ)) f S
  rw [htp, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CPolynomial.toPoly_mul, Risch.NumField.toPoly_pC, map_mul, mul_assoc]
end VecL

/-! ## One place -/

lemma flatMap_range_map {α : Type*} (d : ℕ) (hd : 0 < d) (g : ℕ → ℕ → α) : ∀ t : ℕ,
    (List.range t).flatMap (fun k => (List.range d).map (g k)) =
      (List.range (t * d)).map fun r => g (r / d) (r % d)
  | 0 => by simp
  | t + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_map d hd g t, show (t + 1) * d = t * d + d by ring,
      List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    have hq' := List.mem_range.1 hq
    simp only [Function.comp_apply]
    rw [show t * d + q = q + d * t by ring, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hq', zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq']

lemma condVec_eq_map (C : Curve) (w : PlaceW) (t : ℕ) (u : List PQ) (hd : 0 < w.μ.natDegree) :
    condVec C w t u = (List.range (t * w.μ.natDegree)).map fun r =>
      (nred w.μ (lget (w.elemSeries C (powB C.n) (max (w.M + 1) (w.ys.length + 1)) u).1
        (r / w.μ.natDegree))).coeff (r % w.μ.natDegree) := by
  unfold condVec resCoords
  exact flatMap_range_map _ hd (fun k q => (nred w.μ (lget (w.elemSeries C (powB C.n)
    (max (w.M + 1) (w.ys.length + 1)) u).1 k)).coeff q) t

section PlaceLin
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- **The conditions at one checked place are linear** (below the precision). -/
lemma condVec_combU (hS : superM1 C = true) (w : PlaceW) (π : PQ)
    (hw : checkPlace C (powB C.n) π w = true) (t : ℕ) (ht : t ≤ w.ys.length) (us : List (ℕ × ℕ))
    (v : ℕ → ℚ) (r : ℕ) :
    (condVec C w t (combU C.n us v)).getD r 0 = ∑ c ∈ Finset.range us.length,
      v c * (condVec C w t (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).getD r 0 := by
  classical
  have hmax := checkC01_basis (checkC01_mcPow C hS)
  have pc := placeCheck_of hw
  have : Fact (Irreducible (tp w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hd : 0 < w.μ.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact (Fact.out : Irreducible (tp w.μ)).natDegree_pos
  obtain ⟨ε, hε, -⟩ := placeOf_spec hmax w hw
  set T := max (w.M + 1) (w.ys.length + 1)
  simp only [condVec_eq_map C w t _ hd]
  by_cases hr : r < t * w.μ.natDegree
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some,
      Option.getD_some]
    set k := r / w.μ.natDegree with hk
    have hkN : k < w.ys.length := by
      have : r / w.μ.natDegree < t := (Nat.div_lt_iff_lt_mul hd).2 hr
      omega
    -- the coefficient `k` of the true series, for any coordinates
    have happ : ∀ u, ev w.μ (lget (w.elemSeries C (powB C.n) T u).1 k) = PowerSeries.coeff k (numTrue hmax hε u) :=
      fun u => approx_num hmax hμm hε u k hkN
    -- `numTrue` is linear in the coordinates
    have hnum : numTrue hmax hε (combU C.n us v) = ∑ c ∈ Finset.range us.length,
        PowerSeries.C (algebraMap ℚ (Kμ w.μ) (v c)) *
          numTrue hmax hε (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
      have hz : zOC hmax (combU C.n us v) = ∑ c ∈ Finset.range us.length,
          algebraMap (Polynomial ℚ) (OC C) (Polynomial.C (v c)) *
            zOC hmax (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
        apply Subtype.ext
        rw [show (zOC hmax (combU C.n us v)).1 = vecL (powB C.n) C (combU C.n us v) from rfl, vecL_combU,
          AddSubmonoidClass.coe_finset_sum]
        exact Finset.sum_congr rfl fun c _ => rfl
      simp only [numTrue, denExcept_powB, CPolynomial.toPoly_one, map_one, mul_one, hz, map_sum, map_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show sigmaW hε (algebraMap (Polynomial ℚ) (OC C) (Polynomial.C (v c))) =
        rhoW w (Polynomial.C (v c)) from sigma_algebraMap ε (rhoW w) (eps_algebraMap hε) _]
      simp only [rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, PowerSeries.algebraMap_apply]
      rfl
    -- `mk` of the combination's coefficient is the combination of the `mk`s
    have hmk : AdjoinRoot.mk (tp w.μ) (tp (lget (w.elemSeries C (powB C.n) T (combU C.n us v)).1 k)) =
        AdjoinRoot.mk (tp w.μ) (∑ c ∈ Finset.range us.length, Polynomial.C (v c) *
          tp (lget (w.elemSeries C (powB C.n) T (monoU C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).1 k)) := by
      have h1 := happ (combU C.n us v)
      rw [ev_apply, hnum, map_sum] at h1
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [PowerSeries.coeff_C_mul, ← happ, ev_apply, map_mul, AdjoinRoot.mk_C]
      rfl
    have hmod := congrArg (AdjoinRoot.modByMonicHom hμm) hmk
    rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, sum_modByMonic] at hmod
    have hc := congrArg (fun p => Polynomial.coeff p (r % w.μ.natDegree)) hmod
    simp only [Polynomial.finsetSum_coeff] at hc
    rw [CPolynomial.coeff_toPoly, toPoly_nred hμm, hc]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [CPolynomial.coeff_toPoly, toPoly_nred hμm, ← smul_eq_C_mul, smul_modByMonic, Polynomial.coeff_smul,
      smul_eq_mul]
    rfl
  · have hnone : ∀ u : List PQ, ((List.range (t * w.μ.natDegree)).map fun r =>
        (nred w.μ (lget (w.elemSeries C (powB C.n) (max (w.M + 1) (w.ys.length + 1)) u).1
          (r / w.μ.natDegree))).coeff (r % w.μ.natDegree)).getD r 0 = 0 := fun u => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [hnone]
    exact (Finset.sum_eq_zero fun c _ => by rw [hnone, mul_zero]).symm

end PlaceLin

/-! ## All places -/

/-- A list-valued function of the coordinates, with fixed length and entrywise linear. -/
def LinL (n : ℕ) (us : List (ℕ × ℕ)) (P : List PQ → List ℚ) : Prop :=
  (∀ u u', (P u).length = (P u').length) ∧
  ∀ (v : ℕ → ℚ) (r : ℕ), (P (combU n us v)).getD r 0 = ∑ c ∈ Finset.range us.length,
    v c * (P (monoU n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).getD r 0

lemma LinL.flatMap {n : ℕ} {us : List (ℕ × ℕ)} {ι : Type*} (L : List ι) (P : ι → List PQ → List ℚ)
    (hP : ∀ i ∈ L, LinL n us (P i)) : LinL n us fun u => L.flatMap fun i => P i u := by
  induction L with
  | nil => exact ⟨fun _ _ => rfl, fun v r => by simp⟩
  | cons i L ih =>
    have hi := hP i List.mem_cons_self
    have hL := ih fun j hj => hP j (List.mem_cons_of_mem _ hj)
    refine ⟨fun u u' => by simp only [List.flatMap_cons, List.length_append, hi.1 u u', hL.1 u u'], fun v r => ?_⟩
    simp only [List.flatMap_cons]
    by_cases hr : r < (P i (combU n us v)).length
    · rw [List.getD_append _ _ _ _ hr, hi.2 v r]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [List.getD_append _ _ _ _ (by rw [hi.1]; exact hr)]
    · have hlen : ∀ c, (P i (monoU n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).length =
          (P i (combU n us v)).length := fun c => hi.1 _ _
      rw [List.getD_append_right _ _ _ _ (by omega), hL.2 v]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only []
      rw [List.getD_append_right _ _ _ _ (by rw [hlen c]; omega), hlen c]

section AllLin
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

lemma length_condVec (C : Curve) (w : PlaceW) (t : ℕ) (u : List PQ) :
    (condVec C w t u).length = t * w.μ.natDegree := by
  simp [condVec, resCoords, List.length_flatMap]

/-- **`condAll` is linear** under the precision hypothesis. -/
lemma linL_condAll (hS : superM1 C = true) (s : WSupp) (hs : checkSuppP C s = true) (mD : Mults)
    (hp : precPFin s mD = true) (us : List (ℕ × ℕ)) : LinL C.n us (condAll C s mD) := by
  have hF := checkSuppP_facts hs
  simp only [precPFin, List.all_eq_true, decide_eq_true_eq] at hp
  refine LinL.flatMap _ _ fun fd hfd => LinL.flatMap _ _ fun wd hwd => ⟨fun u u' => by
    rw [length_condVec, length_condVec], fun v r => ?_⟩
  have hw := (checkFibre_spec (hF.fibs fd.1 (List.of_mem_zip hfd).1)).1 wd.1 (List.of_mem_zip hwd).1
  obtain ⟨h1, -⟩ := hp fd hfd wd hwd
  exact condVec_combU hS wd.1 fd.1.π hw _ (by omega) us v r

end AllLin

end Risch.AlgC.M1
