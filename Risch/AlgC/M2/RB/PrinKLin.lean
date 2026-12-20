import Risch.AlgC.M2.RB.PrinKBasis
import Risch.AlgC.M2.RB.PrinKSound
import Risch.GC.K.Band
import Risch.GC.K.InfLocal
import Risch.G5.K.WFibre

/-!
# ADR 0058 part B, B3: the linearity of `prinOfK`'s conditions (M2-S11K completeness)

Milestone 1's `PrinLin` over `K`: `combUK`'s coordinates and value (`lget_combUK`, `vecL_combUK`),
the conditions at one place with an expansion are linear below the precision (`condVecK_combUK`),
and `condAllK` is linear under `precPK` on any `SuppFacts` support (`linL_condAllK`; the places'
expansions from `SuppFacts`, the coordinates in `powBK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-! ## `combUK` -/

omit [CharZero K] in
lemma lget_foldl_laddK (f : ℕ → List (Poly K)) (init : List (Poly K)) (N i : ℕ) :
    lget ((List.range N).foldl (fun acc c => ladd acc (f c)) init) i =
      lget init i + ∑ c ∈ Finset.range N, lget (f c) i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Risch.GC.K.lget_ladd, ih,
      Finset.sum_range_succ, add_assoc]

omit [CharZero K] in
lemma length_foldl_laddK (f : ℕ → List (Poly K)) (init : List (Poly K)) (n N : ℕ) (hi : init.length = n)
    (hf : ∀ c, (f c).length = n) : ((List.range N).foldl (fun acc c => ladd acc (f c)) init).length = n := by
  induction N with
  | zero => simpa using hi
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ladd, List.length_map,
      List.length_range, ih, hf, max_self]

omit [CharZero K] in
lemma length_monoUK (n i j : ℕ) : (monoUK (K := K) n i j).length = n := by simp [monoUK]

omit [CharZero K] in
lemma length_combUK (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → K) : (combUK n us v).length = n :=
  length_foldl_laddK _ _ n _ (by simp) fun c => by simp [lscale, length_monoUK]

omit [CharZero K] in
lemma lget_combUK (n : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → K) (i : ℕ) :
    lget (combUK n us v) i = ∑ c ∈ Finset.range us.length,
      pCK (v c) * lget (monoUK n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) i := by
  unfold combUK
  rw [lget_foldl_laddK]
  have h0 : lget ((List.range n).map fun _ => (0 : Poly K)) i = 0 := by
    by_cases hi : i < n
    · simp [lget, List.getD_eq_getElem?_getD, hi]
    · exact Risch.GC.K.lget_eq_zero (by simp; omega)
  rw [h0, zero_add]
  exact Finset.sum_congr rfl fun c _ => Risch.GC.K.lget_lscale _ _ _

section VecL
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma vecL_combUK (us : List (ℕ × ℕ)) (v : ℕ → K) :
    Risch.GC.K.vecL (powBK C.n) C (combUK C.n us v) = ∑ c ∈ Finset.range us.length,
      ιA (Polynomial.C (v c)) *
        Risch.GC.K.vecL (powBK C.n) C (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
  simp only [Risch.GC.K.vecL_powB, lget_combUK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htp : ∀ (f : ℕ → Poly K) (S : Finset ℕ), tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) := fun f S =>
    map_sum (CPolynomial.ringEquiv (R := K)) f S
  rw [htp, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CPolynomial.toPoly_mul, show tp (pCK (v c)) = Polynomial.C (v c) from CPolynomial.C_toPoly _,
    map_mul, mul_assoc]
end VecL

/-! ## One place -/

lemma flatMap_range_mapK {α : Type*} (d : ℕ) (hd : 0 < d) (g : ℕ → ℕ → α) : ∀ t : ℕ,
    (List.range t).flatMap (fun k => (List.range d).map (g k)) =
      (List.range (t * d)).map fun r => g (r / d) (r % d) :=
  M1.flatMap_range_map d hd g

variable {W : Type} [Inhabited W]

lemma condVecK_eq_map (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u : List (Poly K))
    (hd : 0 < w.μ.natDegree) :
    condVecK C w t u = (List.range (t * w.μ.natDegree)).map fun r =>
      (nred w.μ (lget (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) u).1
        (r / w.μ.natDegree))).coeff (r % w.μ.natDegree) := by
  unfold condVecK resCoords
  exact flatMap_range_mapK _ hd (fun k q => (nred w.μ (lget (w.elemSeries C (powBK C.n)
    (max (w.M + 1) (w.ys.length + 1)) u).1 k)).coeff q) t

section PlaceLin
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The conditions at a place with an expansion are linear** (below the precision). -/
lemma condVecK_combUK {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB)
    (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))] (hμm : (tp w.μ).Monic)
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    (t : ℕ) (ht : t ≤ w.ys.length) (us : List (ℕ × ℕ)) (v : ℕ → K) (r : ℕ) :
    (condVecK C w t (combUK C.n us v)).getD r 0 = ∑ c ∈ Finset.range us.length,
      v c * (condVecK C w t (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).getD r 0 := by
  classical
  have hd : 0 < w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (Fact.out : Irreducible (tp w.μ)).natDegree_pos
  set T := max (w.M + 1) (w.ys.length + 1)
  simp only [condVecK_eq_map C w t _ hd]
  by_cases hr : r < t * w.μ.natDegree
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some,
      Option.getD_some]
    set k := r / w.μ.natDegree with hk
    have hkN : k < w.ys.length := by
      have : r / w.μ.natDegree < t := (Nat.div_lt_iff_lt_mul hd).2 hr
      omega
    have happ : ∀ u, Risch.GC.K.ev w.μ (lget (w.elemSeries C (powBK C.n) T u).1 k) =
        PowerSeries.coeff k (Risch.GC.K.numTrue hmax hε u) :=
      fun u => Risch.GC.K.approx_num hmax hμm hε u k hkN
    have hnum : Risch.GC.K.numTrue hmax hε (combUK C.n us v) = ∑ c ∈ Finset.range us.length,
        PowerSeries.C (algebraMap K (Risch.GC.K.Kμ w.μ) (v c)) *
          Risch.GC.K.numTrue hmax hε (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
      have hz : Risch.GC.K.zOC hmax (combUK C.n us v) = ∑ c ∈ Finset.range us.length,
          algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C (v c)) *
            Risch.GC.K.zOC hmax (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
        apply Subtype.ext
        rw [show (Risch.GC.K.zOC hmax (combUK C.n us v)).1 =
          Risch.GC.K.vecL (powBK C.n) C (combUK C.n us v) from rfl, vecL_combUK,
          AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun c _ => rfl
      simp only [Risch.GC.K.numTrue, Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one, mul_one,
        hz, map_sum, map_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show Risch.GC.K.sigmaW hε (algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C (v c))) =
        Risch.GC.K.rhoW w (Polynomial.C (v c)) from
        Risch.GC.K.sigma_algebraMap ε (Risch.GC.K.rhoW w) (Risch.GC.K.eps_algebraMap hε) _]
      simp only [Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
        PowerSeries.algebraMap_apply]
    have hmk : AdjoinRoot.mk (tp w.μ) (tp (lget (w.elemSeries C (powBK C.n) T (combUK C.n us v)).1 k)) =
        AdjoinRoot.mk (tp w.μ) (∑ c ∈ Finset.range us.length, Polynomial.C (v c) *
          tp (lget (w.elemSeries C (powBK C.n) T
            (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).1 k)) := by
      have h1 := happ (combUK C.n us v)
      rw [Risch.GC.K.ev_apply, hnum, map_sum] at h1
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [PowerSeries.coeff_C_mul, ← happ, Risch.GC.K.ev_apply, map_mul, AdjoinRoot.mk_C]
      rfl
    have hmod := congrArg (AdjoinRoot.modByMonicHom hμm) hmk
    rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, Risch.GC.K.sum_modByMonic] at hmod
    have hc := congrArg (fun p => Polynomial.coeff p (r % w.μ.natDegree)) hmod
    simp only [Polynomial.finsetSum_coeff] at hc
    rw [CPolynomial.coeff_toPoly, Risch.GC.K.toPoly_nred hμm, hc]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [CPolynomial.coeff_toPoly, Risch.GC.K.toPoly_nred hμm, ← smul_eq_C_mul, smul_modByMonic,
      Polynomial.coeff_smul, smul_eq_mul]
    rfl
  · have hnone : ∀ u : List (Poly K), ((List.range (t * w.μ.natDegree)).map fun r =>
        (nred w.μ (lget (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) u).1
          (r / w.μ.natDegree))).coeff (r % w.μ.natDegree)).getD r 0 = 0 := fun u => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [hnone]
    exact (Finset.sum_eq_zero fun c _ => by rw [hnone, mul_zero]).symm

end PlaceLin

/-! ## All places -/

/-- A list-valued function of the coordinates, with fixed length and entrywise linear. -/
def LinLK (n : ℕ) (us : List (ℕ × ℕ)) (P : List (Poly K) → List K) : Prop :=
  (∀ u u', (P u).length = (P u').length) ∧
  ∀ (v : ℕ → K) (r : ℕ), (P (combUK n us v)).getD r 0 = ∑ c ∈ Finset.range us.length,
    v c * (P (monoUK n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).getD r 0

omit [CharZero K] in
lemma LinLK.flatMap {n : ℕ} {us : List (ℕ × ℕ)} {ι : Type*} (L : List ι) (P : ι → List (Poly K) → List K)
    (hP : ∀ i ∈ L, LinLK n us (P i)) : LinLK n us fun u => L.flatMap fun i => P i u := by
  induction L with
  | nil => exact ⟨fun _ _ => rfl, fun v r => by simp⟩
  | cons i L ih =>
    have hi := hP i List.mem_cons_self
    have hL := ih fun j hj => hP j (List.mem_cons_of_mem _ hj)
    refine ⟨fun u u' => by simp only [List.flatMap_cons, List.length_append, hi.1 u u', hL.1 u u'], fun v r => ?_⟩
    simp only [List.flatMap_cons]
    by_cases hr : r < (P i (combUK n us v)).length
    · rw [List.getD_append _ _ _ _ hr, hi.2 v r]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [List.getD_append _ _ _ _ (by rw [hi.1]; exact hr)]
    · have hlen : ∀ c, (P i (monoUK n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)).length =
          (P i (combUK n us v)).length := fun c => hi.1 _ _
      rw [List.getD_append_right _ _ _ _ (by omega), hL.2 v]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only []
      rw [List.getD_append_right _ _ _ _ (by rw [hlen c]; omega), hlen c]

lemma length_condVecK (C : Curve K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u : List (Poly K)) :
    (condVecK C w t u).length = t * w.μ.natDegree := by
  simp [condVecK, resCoords, List.length_flatMap]

/-- The data of a listed witness on a `SuppFacts` support: its check, and an expansion. -/
lemma listed_data {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {s : Risch.GC.K.WSuppK K W} (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {fw : Risch.GC.K.FibreWK K W} (hfw : fw ∈ s.fins) {w : Risch.GC.K.PlaceWK K W} (hw : w ∈ fw.places) :
    Risch.GC.K.PlaceCheck S C B fw.π w ∧ ∃ Q : Ideal (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C w Q := by
  have hc := (Risch.GC.K.checkFibre_spec (hs.fibs fw hfw)).1 w hw
  exact ⟨Risch.GC.K.placeCheck_of hc, Risch.G5.K.placeIs_of_check C B mc hs.fin hc⟩

/-- `precPK`'s finite conjunct alone (a proof helper: what `condAllK`'s lemmas read; `precPK3` has the same one). -/
def precPKFin {K : Type} [Field K] [DecidableEq K] {W : Type} (s : Risch.GC.K.WSuppK K W) (mD : Mults) : Bool :=
  (s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        clearExpK fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)

lemma precPKFin_of {C : Curve K} {s : Risch.GC.K.WSuppK K W} {mD : Mults} (hp : precPK C s mD = true) :
    precPKFin s mD = true := by
  simp only [precPK, Bool.and_eq_true] at hp; exact hp.1

/-- **`condAllK` is linear** under `precPK`, on any `SuppFacts` support. -/
lemma linL_condAllK {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {s : Risch.GC.K.WSuppK K W} (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB) (mD : Mults)
    (hp : precPKFin s mD = true) (us : List (ℕ × ℕ)) : LinLK C.n us (condAllK C s mD) := by
  simp only [precPKFin, List.all_eq_true, decide_eq_true_eq] at hp
  refine LinLK.flatMap _ _ fun fd hfd => LinLK.flatMap _ _ fun wd hwd => ⟨fun u u' => by
    rw [length_condVecK, length_condVecK], fun v r => ?_⟩
  obtain ⟨pc, Q, ε, hε, -⟩ := listed_data hs (List.of_mem_zip hfd).1 (List.of_mem_zip hwd).1
  have : Fact (Irreducible (tp wd.1.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨h1, -⟩ := hp fd hfd wd hwd
  exact condVecK_combUK hmax wd.1 (Risch.GC.K.monic_of_lc pc.μlc) hε _ (by omega) us v r

end Risch.AlgC.M2
