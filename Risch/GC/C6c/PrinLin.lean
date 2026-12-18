import Risch.GC.C6c.PrinPrec

/-!
# ADR 0065 C6c-2, toward S6: `prinOfC`'s columns are linear

Both kinds of condition read the first `t` coefficients of a numerator series (`condVecB`, any basis): at a finite
place on `B` (`condFinC`), at a place at infinity on the accepted `Bi` of `uStarC u` (`condAtInfC`). Below the
precision those coefficients are the true ones (`approx_num`), and the true numerator is linear in the element, so
the rows are linear in the coordinates (`condVecB_lin`); `uStarC` is linear (`recip` is). Hence `prinOfC`'s matrix
times a vector is the conditions of the combination (`mulVec_prinC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

section Defs

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- The `θ`-coordinates of the first `t` coefficients of `u`'s numerator series at `w` (basis `B` of `D`). -/
def condVecB (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u : List (Poly K)) : List K :=
  (List.range t).flatMap fun k =>
    resCoords w.μ (lget (w.elemSeries D B (max (w.M + 1) (w.ys.length + 1)) u).1 k)

lemma condFinC_eq (C : Curve K) (B : OrderBasis K) (δ : Poly K) (w : Risch.GC.K.PlaceWK K W) (m : ℤ)
    (u : List (Poly K)) :
    condFinC C B δ w m u = condVecB C B w (Risch.GC.K.finBand C B δ w (-m) []).1.toNat u := rfl

lemma condAtInfC_eq (D : Curve K) (Bi : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (lo : ℤ) (v : List (Poly K)) :
    condAtInfC D Bi w lo v = condVecB D Bi w
      (((sord w.μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries D Bi (max (w.M + 1) (w.ys.length + 1)) []).2 : ℕ) : ℤ) + lo).toNat v := rfl

lemma length_condVecB (D : Curve K) (B : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (t : ℕ) (u u' : List (Poly K)) :
    (condVecB D B w t u).length = (condVecB D B w t u').length := by
  simp [condVecB, resCoords, List.length_flatMap]

/-- `δ` of `prinOfC` and `precC`. -/
abbrev deltaC (s : Risch.GC.K.WSuppK K W) (m : Mults) : Poly K :=
  piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => Risch.AlgC.M2.clearExpK fd.1 fd.2)

/-- The column of `prinOfC`'s matrix. -/
def colC (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (u : List (Poly K)) : List K :=
  condAllC C B s m (deltaC s m) u ++
    condInfC C Bi δs s m (boundC (deltaC s m).natDegree m) (deltaC s m).natDegree u

end Defs

section Lin

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K] {W : Type} [Inhabited W]

open Risch.AlgC.M2 (combUK monoUK LinLK)

lemma vecL_combUK_B (D : Curve K) [Fact (Irreducible D.toPolyK)] (B : OrderBasis K) (n : ℕ) (hn : D.n = n)
    (us : List (ℕ × ℕ)) (v : ℕ → K) :
    Risch.GC.K.vecL B D (combUK n us v) = ∑ c ∈ Finset.range us.length,
      algebraMap (Polynomial K) (FF D) (Polynomial.C (v c)) *
        Risch.GC.K.vecL B D (monoUK n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) := by
  simp only [Risch.GC.K.vecL, Risch.AlgC.M2.lget_combUK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htp : ∀ (f : ℕ → Poly K) (S : Finset ℕ), tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) := fun f S =>
    map_sum (CPolynomial.ringEquiv (R := K)) f S
  rw [htp, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CPolynomial.toPoly_mul, show tp (pCK (v c)) = Polynomial.C (v c) from CPolynomial.C_toPoly _,
    mul_smul, Algebra.smul_def (Polynomial.C (v c))]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The rows are linear** below the precision, for any element relation. -/
lemma condVecB_lin {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]
    {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts D B mc)
    (w : Risch.GC.K.PlaceWK K W) [Fact (Irreducible (tp w.μ))] (hμm : (tp w.μ).Monic)
    {ε : FF D →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion D w (RingEquiv.refl _) ε)
    (t : ℕ) (ht : t ≤ w.ys.length) (u : List (Poly K)) (L : ℕ) (us : ℕ → List (Poly K)) (x : ℕ → K)
    (hlin : Risch.GC.K.vecL B D u = ∑ c ∈ Finset.range L,
      algebraMap (Polynomial K) (FF D) (Polynomial.C (x c)) * Risch.GC.K.vecL B D (us c)) (r : ℕ) :
    (condVecB D B w t u).getD r 0 = ∑ c ∈ Finset.range L, x c * (condVecB D B w t (us c)).getD r 0 := by
  classical
  have hd : 0 < w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (Fact.out : Irreducible (tp w.μ)).natDegree_pos
  set T := max (w.M + 1) (w.ys.length + 1)
  have hform : ∀ u', condVecB D B w t u' = (List.range (t * w.μ.natDegree)).map fun r =>
      (nred w.μ (lget (w.elemSeries D B T u').1 (r / w.μ.natDegree))).coeff (r % w.μ.natDegree) := fun u' => by
    unfold condVecB resCoords
    exact Risch.AlgC.M2.flatMap_range_mapK _ hd (fun k q => (nred w.μ (lget (w.elemSeries D B T u').1 k)).coeff q) t
  simp only [hform]
  by_cases hr : r < t * w.μ.natDegree
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some,
      Option.getD_some]
    set k := r / w.μ.natDegree with hk
    have hkN : k < w.ys.length := by
      have : r / w.μ.natDegree < t := (Nat.div_lt_iff_lt_mul hd).2 hr
      omega
    have happ : ∀ u', Risch.GC.K.ev w.μ (lget (w.elemSeries D B T u').1 k) =
        PowerSeries.coeff k (Risch.GC.K.numTrue hmax hε u') :=
      fun u' => Risch.GC.K.approx_num hmax hμm hε u' k hkN
    have hnum : Risch.GC.K.numTrue hmax hε u = ∑ c ∈ Finset.range L,
        PowerSeries.C (algebraMap K (Risch.GC.K.Kμ w.μ) (x c)) * Risch.GC.K.numTrue hmax hε (us c) := by
      have hz : Risch.GC.K.zOC hmax u = ∑ c ∈ Finset.range L,
          algebraMap (Polynomial K) (Risch.GC.K.OC D) (Polynomial.C (x c)) * Risch.GC.K.zOC hmax (us c) := by
        apply Subtype.ext
        rw [show (Risch.GC.K.zOC hmax u).1 = Risch.GC.K.vecL B D u from rfl, hlin,
          AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun c _ => rfl
      simp only [Risch.GC.K.numTrue, hz, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show Risch.GC.K.sigmaW hε (algebraMap (Polynomial K) (Risch.GC.K.OC D) (Polynomial.C (x c))) =
        Risch.GC.K.rhoW w (Polynomial.C (x c)) from
        Risch.GC.K.sigma_algebraMap ε (Risch.GC.K.rhoW w) (Risch.GC.K.eps_algebraMap hε) _]
      simp only [Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
        PowerSeries.algebraMap_apply, mul_assoc]
    have hmk : AdjoinRoot.mk (tp w.μ) (tp (lget (w.elemSeries D B T u).1 k)) =
        AdjoinRoot.mk (tp w.μ) (∑ c ∈ Finset.range L, Polynomial.C (x c) *
          tp (lget (w.elemSeries D B T (us c)).1 k)) := by
      have h1 := happ u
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
  · have hnone : ∀ u' : List (Poly K), ((List.range (t * w.μ.natDegree)).map fun r =>
        (nred w.μ (lget (w.elemSeries D B T u').1 (r / w.μ.natDegree))).coeff (r % w.μ.natDegree)).getD r 0 = 0 :=
      fun u' => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [hnone]
    exact (Finset.sum_eq_zero fun c _ => by rw [hnone, mul_zero]).symm

lemma tp_pCK (q : K) : tp (pCK q) = Polynomial.C q := CPolynomial.C_toPoly q

lemma tp_recip (a : Poly K) (k : ℕ) : tp (recip a k) =
    ∑ j ∈ Finset.range (k + 1), Polynomial.C ((tp a).coeff (k - j)) * Polynomial.X ^ j := by
  rw [recip, Risch.GC.list_sum_range]
  rw [show tp (∑ j ∈ Finset.range (k + 1), pCK (a.coeff (k - j)) * pXK ^ j) =
    ∑ j ∈ Finset.range (k + 1), tp (pCK (a.coeff (k - j)) * pXK ^ j) from
    map_sum (CPolynomial.ringEquiv (R := K)) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CPolynomial.toPoly_mul, tp_pCK, CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly,
    CPolynomial.coeff_toPoly]

lemma tp_sum (f : ℕ → Poly K) (S : Finset ℕ) : tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) :=
  map_sum (CPolynomial.ringEquiv (R := K)) f S

/-- `uStarC` of a combination. -/
lemma vecL_uStarC_combUK (C : Curve K) [Fact (Irreducible C.toPolyK)] (Bi : OrderBasis K) (M : ℕ) (δs : List ℤ)
    (us : List (ℕ × ℕ)) (v : ℕ → K) :
    Risch.GC.K.vecL Bi C.atInf (uStarC C.n M δs (combUK C.n us v)) = ∑ c ∈ Finset.range us.length,
      algebraMap (Polynomial K) (FF C.atInf) (Polynomial.C (v c)) *
        Risch.GC.K.vecL Bi C.atInf (uStarC C.n M δs (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) := by
  have hlget : ∀ (u : List (Poly K)) (j : ℕ), j < C.n →
      lget (uStarC C.n M δs u) j = recip (lget u j) (((M : ℤ) - δs.getD j 0).toNat) := fun u j hj => by
    unfold uStarC
    rw [lget, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  simp only [Risch.GC.K.vecL, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < C.n := i.2
  have key : tp (lget (uStarC C.n M δs (combUK C.n us v)) i) = ∑ c ∈ Finset.range us.length,
      Polynomial.C (v c) * tp (lget (uStarC C.n M δs (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) i) := by
    simp only [hlget _ _ hi, tp_recip, Risch.AlgC.M2.lget_combUK, tp_sum, CPolynomial.toPoly_mul, tp_pCK,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.mul_sum, Finset.sum_mul, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.C_mul]; ring
  rw [key, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, Algebra.smul_def (Polynomial.C (v c))]

/-! ### The columns -/

section Cols

variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δs : List ℤ} {Bs : OrderBasis K}
  {mcs : MaxCert K} {s : Risch.GC.K.WSuppK K W}

/-- `precC`, unpacked. -/
lemma precC_spec {m : Mults} (hp : precC C B Bi δs s m = true) :
    (∀ fd ∈ s.fins.zip m.fin, ∀ wd ∈ fd.1.places.zip fd.2,
      (Risch.GC.K.finBand C B (deltaC s m) wd.1 (-wd.2) []).2.2 = true ∧
      (Risch.GC.K.finBand C B (deltaC s m) wd.1 0 []).2.2 = true) ∧
    ∀ wm ∈ s.inf.places.zip m.inf,
      sord wm.1.μ (max (wm.1.M + 1) (wm.1.ys.length + 1))
          (wm.1.elemSeries C.atInf Bi (max (wm.1.M + 1) (wm.1.ys.length + 1)) []).2 <
        max (wm.1.M + 1) (wm.1.ys.length + 1) ∧
      ((sord wm.1.μ (max (wm.1.M + 1) (wm.1.ys.length + 1))
          (wm.1.elemSeries C.atInf Bi (max (wm.1.M + 1) (wm.1.ys.length + 1)) []).2 : ℕ) : ℤ) +
          wm.1.e * (((boundC (deltaC s m).natDegree m : ℕ) : ℤ) - (deltaC s m).natDegree) + wm.2 ≤
        wm.1.ys.length ∧
      (wm.1.e : ℤ) * ((kMaxC C B δs (boundC (deltaC s m).natDegree m) : ℤ) -
          ((deltaC s m) * denExcept B C.n C.n).natDegree) + wm.2 < wm.1.ys.length := by
  unfold precC at hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  exact ⟨hp.1, fun wm hwm => ⟨(hp.2 wm hwm).1.1, (hp.2 wm hwm).1.2, (hp.2 wm hwm).2⟩⟩

lemma finBand_ok_le {δ : Poly K} {w : Risch.GC.K.PlaceWK K W} {m : ℤ}
    (h : (Risch.GC.K.finBand C B δ w m []).2.2 = true) :
    (Risch.GC.K.finBand C B δ w m []).1 + w.e ≤ w.ys.length := by
  simp only [Risch.GC.K.finBand, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact h.2

lemma placeFacts_fin (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) {fw : Risch.GC.K.FibreWK K W} (hfw : fw ∈ s.fins)
    {w : Risch.GC.K.PlaceWK K W} (hw : w ∈ fw.places) : Risch.GC.K.checkPlaceK S C B fw.π w = true := by
  have h := hs.fibs fw hfw
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.1.1.1 w hw).1

lemma placeFacts_inf (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) {w : Risch.GC.K.PlaceWK K W}
    (hw : w ∈ s.inf.places) : Risch.GC.K.checkPlaceK S C.atInf Bs s.inf.π w = true := by
  have h := hs.fibInf
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.1.1.1 w hw).1

/-- The finite conditions at one checked place are linear (below the precision). -/
lemma linL_condVecB {D : Curve K} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF D)]
    {B' : OrderBasis K} {mc' : MaxCert K} (hmax : Risch.GC.K.BasisFacts D B' mc') {B'' : OrderBasis K} {π : Poly K}
    {w : Risch.GC.K.PlaceWK K W} (hc : Risch.GC.K.checkPlaceK S D B'' π w = true) (t : ℕ) (ht : t ≤ w.ys.length)
    (n : ℕ) (us : List (ℕ × ℕ)) (f : List (Poly K) → List (Poly K))
    (hf : ∀ v : ℕ → K, Risch.GC.K.vecL B' D (f (combUK n us v)) = ∑ c ∈ Finset.range us.length,
      algebraMap (Polynomial K) (FF D) (Polynomial.C (v c)) *
        Risch.GC.K.vecL B' D (f (monoUK n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2))) :
    LinLK n us fun u => condVecB D B' w t (f u) := by
  have pc := Risch.GC.K.placeCheck_of hc
  have : Fact (Irreducible (tp w.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε⟩ := Risch.GC.K.exists_expansion S D B'' π w hc
  exact ⟨fun u u' => length_condVecB D B' w t _ _, fun v r =>
    condVecB_lin hmax w (Risch.GC.K.monic_of_lc pc.μlc) hε t ht _ _ _ _ (hf v) r⟩

/-- **The columns of `prinOfC` are linear.** -/
theorem linL_colC (hA : AC.checkAccept C B mc Bi mci δs = true) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s)
    {m : Mults} (hp : precC C B Bi δs s m = true) (us : List (ℕ × ℕ)) :
    LinLK C.n us (colC C B Bi δs s m) := by
  obtain ⟨hpF, hpI⟩ := precC_spec hp
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (C5c.accept_checkMaxAt_inf hA)
  refine Risch.AlgC.M4.P6.linLK_append ?_ ?_
  · refine Risch.AlgC.M2.LinLK.flatMap _ _ fun fd hfd => Risch.AlgC.M2.LinLK.flatMap _ _ fun wd hwd => ?_
    have hfw := (List.of_mem_zip (show (fd.1, fd.2) ∈ s.fins.zip m.fin from hfd)).1
    have hw := (List.of_mem_zip (show (wd.1, wd.2) ∈ fd.1.places.zip fd.2 from hwd)).1
    have hok := finBand_ok_le (hpF fd hfd wd hwd).1
    have hepos := (Risch.GC.K.placeCheck_of (placeFacts_fin hs hfw hw)).e_pos
    show LinLK C.n us fun u => condVecB C B wd.1
      (Risch.GC.K.finBand C B (deltaC s m) wd.1 (-wd.2) []).1.toNat (id u)
    refine linL_condVecB hs.fin (placeFacts_fin hs hfw hw) _ ?_ C.n us id
      fun v => vecL_combUK_B C B C.n rfl us v
    omega
  · refine Risch.AlgC.M2.LinLK.flatMap _ _ fun wm hwm => ?_
    have hw := (List.of_mem_zip (show (wm.1, wm.2) ∈ s.inf.places.zip m.inf from hwm)).1
    obtain ⟨-, h2, -⟩ := hpI wm hwm
    show LinLK C.n us fun u => condVecB C.atInf Bi wm.1
      (((sord wm.1.μ (max (wm.1.M + 1) (wm.1.ys.length + 1))
        (wm.1.elemSeries C.atInf Bi (max (wm.1.M + 1) (wm.1.ys.length + 1)) []).2 : ℕ) : ℤ) +
        (wm.1.e * (((boundC (deltaC s m).natDegree m : ℕ) : ℤ) - (deltaC s m).natDegree) + wm.2)).toNat
        (uStarC C.n (boundC (deltaC s m).natDegree m) δs u)
    refine linL_condVecB hmaxI (placeFacts_inf hs hw) _ ?_ C.n us (uStarC C.n _ δs)
      fun v => vecL_uStarC_combUK C Bi _ δs us v
    omega

end Cols

end Lin

end Risch.GC.C6c
