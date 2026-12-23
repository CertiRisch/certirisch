import Risch.GK.BC.Data
/-!
# ADR 0058 part A, S3: a ℚ place witness's check over `K` (for bridge B2)

`checkPlaceK_bcAt`: a checked place witness of a ℚ-curve, base-changed at a monic `K`-irreducible factor
`μk` of its `μ`, in the fibre of a `K`-factor `πj` of its `π` with `πj(α) ≡ 0 mod μk`, passes the place
check over `K`. Every conjunct is a congruence mod `μ` or an order mod `μ`: reducing mod `μk ∣ μ` keeps
the congruences (`cbc_q`, the quotient by `μk`), and keeps the orders because a polynomial nonzero mod
the ℚ-irreducible `μ` is coprime to it, hence a unit mod `μk` (`cbc_mapP_zero_iff`); the relation is
carried through `sadd`, `smul'`, `sevalQ`, `zadd`, `zmul`, `xs`, `G`, `elemSeries` (`cbc_SR`, `cbc_ZR`).
-/

namespace Risch.GK.BC

open CompPoly Risch.GC

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)

/-- Reduction mod `μk`, as a ring hom out of `Poly K`. -/
noncomputable def cbc_q (μk : Poly K) : Poly K →+* (Polynomial K ⧸ Ideal.span {CPolynomial.toPoly μk}) :=
  (Ideal.Quotient.mk _).comp (CPolynomial.ringEquiv (R := K)).toRingHom

lemma cbc_q_apply (μk a : Poly K) :
    cbc_q μk a = Ideal.Quotient.mk (Ideal.span {CPolynomial.toPoly μk}) (CPolynomial.toPoly a) := rfl

lemma cbc_q_eq_zero (μk a : Poly K) : cbc_q μk a = 0 ↔ CPolynomial.toPoly μk ∣ CPolynomial.toPoly a := by
  rw [cbc_q_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma cbc_q_nred {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic) (a : Poly K) :
    cbc_q μk (nred μk a) = cbc_q μk a := by
  rw [cbc_q_apply, cbc_q_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, nred,
    Risch.GC.toPoly_mod_monic hm, EuclideanDomain.mod_eq_sub_mul_div]
  exact ⟨-(CPolynomial.toPoly a / CPolynomial.toPoly μk), by ring⟩

lemma cbc_q_mapP_nred {μ : Poly K₀} {μk : Poly K} (hm : (CPolynomial.toPoly μ).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) (a : Poly K₀) :
    cbc_q μk ((CM.pm φ) (nred μ a)) = cbc_q μk ((CM.pm φ) a) := by
  rw [cbc_q_apply, cbc_q_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, nred,
    CPolynomial.toPoly_mapRingHom, CPolynomial.toPoly_mapRingHom, Risch.GC.toPoly_mod_monic hm,
    EuclideanDomain.mod_eq_sub_mul_div, ← Polynomial.map_sub]
  rw [CPolynomial.toPoly_mapRingHom] at hdvd
  refine hdvd.trans ?_
  refine ⟨-((CPolynomial.toPoly a / CPolynomial.toPoly μ).map φ), ?_⟩
  rw [show CPolynomial.toPoly a - CPolynomial.toPoly μ * (CPolynomial.toPoly a / CPolynomial.toPoly μ)
      - CPolynomial.toPoly a = -(CPolynomial.toPoly μ * (CPolynomial.toPoly a / CPolynomial.toPoly μ)) by ring,
    Polynomial.map_neg, Polynomial.map_mul]
  ring

lemma cbc_nred_eq_zero {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic) {a : Poly K}
    (h : cbc_q μk a = 0) : nred μk a = 0 := by
  rw [cbc_q_eq_zero] at h
  apply CPolynomial.toPoly_injective
  rw [nred, Risch.GC.toPoly_mod_monic hm, CPolynomial.toPoly_zero, EuclideanDomain.mod_eq_zero]
  exact h

lemma cbc_nred_eq_zero_iff {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic) (a : Poly K) :
    nred μk a = 0 ↔ cbc_q μk a = 0 := by
  refine ⟨fun h => ?_, cbc_nred_eq_zero hm⟩
  rw [← cbc_q_nred hm, h, map_zero]

lemma cbc_nred_eq_one {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic)
    (hirr : Irreducible (CPolynomial.toPoly μk)) {a : Poly K}
    (h : cbc_q μk a = 1) : nred μk a = 1 := by
  rw [← map_one (cbc_q μk), cbc_q_apply, cbc_q_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  apply CPolynomial.toPoly_injective
  rw [nred, Risch.GC.toPoly_mod_monic hm, CPolynomial.toPoly_one, ← Polynomial.modByMonic_eq_mod _ hm,
    Polynomial.modByMonic_eq_of_dvd_sub hm h, CPolynomial.toPoly_one, Polynomial.modByMonic_eq_self_iff hm,
    Polynomial.degree_one]
  exact Polynomial.degree_pos_of_irreducible hirr

/-- The key fact for orders: `μk ∣ (CM.pm φ) x ↔ μ ∣ x`. -/
lemma cbc_mapP_zero_iff {μ : Poly K₀} {μk : Poly K} (hm : (CPolynomial.toPoly μ).Monic)
    (hμirr : Irreducible (CPolynomial.toPoly μ)) (hkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) (x : Poly K₀) :
    cbc_q μk ((CM.pm φ) x) = 0 ↔ nred μ x = 0 := by
  rw [cbc_q_eq_zero, cbc_nred_eq_zero_iff hm, cbc_q_eq_zero]
  rw [CPolynomial.toPoly_mapRingHom] at hdvd ⊢
  constructor
  · intro hx
    by_contra hn
    have hc := ((hμirr.coprime_iff_not_dvd).2 hn).map (Polynomial.mapRingHom φ)
    exact hkirr.not_isUnit (hc.isUnit_of_dvd' hdvd hx)
  · intro hx
    exact hdvd.trans (Polynomial.map_dvd _ hx)


lemma cbc_foldl_rel {α β γ : Type} (R : α → β → Prop) (f : α → γ → α) (f' : β → γ → β)
    (hf : ∀ a b x, R a b → R (f a x) (f' b x)) :
    ∀ (l : List γ) (a : α) (b : β), R a b → R (l.foldl f a) (l.foldl f' b)
  | [], _, _, h => h
  | x :: l, a, b, h => cbc_foldl_rel R f f' hf l _ _ (hf a b x h)

lemma cbc_lget_range_map {L : Type} [Field L] [DecidableEq L] (f : ℕ → Poly L) (T k : ℕ) :
    lget ((List.range T).map f) k = if k < T then f k else 0 := by
  unfold lget
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma cbc_lget_map (u : List (Poly K₀)) (i : ℕ) :
    lget (u.map ((CM.pm φ))) i = (CM.pm φ) (lget u i) := by
  unfold lget
  rw [show (0 : Poly K) = (CM.pm φ) 0 from (map_zero _).symm, List.getD_map]

section Rel
variable (μk : Poly K)

/-- Series correspondence: entrywise congruent mod `μk` after mapping. -/
def cbc_SR (u : List (Poly K₀)) (v : List (Poly K)) : Prop :=
  ∀ i, cbc_q μk (lget v i) = cbc_q μk ((CM.pm φ) (lget u i))

/-- `Z`-polynomial correspondence: same length, coefficientwise `cbc_SR`. -/
def cbc_ZR (U : SZ K₀) (V : SZ K) : Prop :=
  U.length = V.length ∧ ∀ i, cbc_SR φ μk (zget U i) (zget V i)

lemma cbc_SR_map (u : List (Poly K₀)) : cbc_SR φ μk u (u.map (CM.pm φ)) := fun i => by
  rw [cbc_lget_map]

lemma cbc_SR_nil : cbc_SR φ μk [] [] := fun i => by
  simp [lget]

lemma cbc_SR_sadd (T : ℕ) {u u' : List (Poly K₀)} {v v' : List (Poly K)}
    (h : cbc_SR φ μk u v) (h' : cbc_SR φ μk u' v') : cbc_SR φ μk (sadd T u u') (sadd T v v') := fun k => by
  unfold sadd
  rw [cbc_lget_range_map, cbc_lget_range_map]
  split_ifs
  · rw [map_add, map_add, map_add, h k, h' k]
  · simp

variable {μk}

lemma cbc_SR_smul' {μ : Poly K₀} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) (T : ℕ)
    {u u' : List (Poly K₀)} {v v' : List (Poly K)}
    (h : cbc_SR φ μk u v) (h' : cbc_SR φ μk u' v') :
    cbc_SR φ μk (smul' μ T u u') (smul' μk T v v') := fun k => by
  unfold smul'
  rw [cbc_lget_range_map, cbc_lget_range_map]
  split_ifs
  · rw [cbc_q_nred hkm, cbc_q_mapP_nred φ hm hdvd, map_list_sum, map_list_sum, map_list_sum,
      List.map_map, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, map_mul, h i, h' (k - i)]
  · simp

end Rel


lemma cbc_zget_range_map {L : Type} [Field L] [DecidableEq L] (f : ℕ → List (Poly L)) (n i : ℕ) :
    zget ((List.range n).map f) i = if i < n then f i else [] := by
  unfold zget
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma cbc_zget_map {L L' : Type} [Field L] [DecidableEq L] [Field L'] [DecidableEq L']
    (f : List (Poly L) → List (Poly L')) (U : SZ L) (i : ℕ) :
    zget (U.map f) i = if i < U.length then f (zget U i) else [] := by
  unfold zget
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

section Rel2
variable {μk : Poly K} {μ : Poly K₀} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ))
include hm hkm hdvd

lemma cbc_SR_sevalQ (T : ℕ) (a : Poly K₀) {xs : List (Poly K₀)} {xs' : List (Poly K)}
    (hx : cbc_SR φ μk xs xs') : cbc_SR φ μk (sevalQ μ T a xs) (sevalQ μk T ((CM.pm φ) a) xs') := by
  unfold sevalQ
  rw [natDegree_mapRingHom]
  refine cbc_foldl_rel (cbc_SR φ μk) _ _ (fun acc acc' i hacc => ?_) _ _ _ (cbc_SR_nil φ μk)
  refine cbc_SR_sadd φ μk T (cbc_SR_smul' φ hm hkm hdvd T hacc hx) ?_
  have : [pCK (((CM.pm φ) a).coeff i)] = [pCK (a.coeff i)].map ((CM.pm φ)) := by
    simp only [List.map_cons, List.map_nil, pCK, CPolynomial.mapRingHom_C, coeff_mapRingHom]
  rw [this]
  exact cbc_SR_map φ μk _

omit hm hkm hdvd in
lemma cbc_ZR_zadd (T : ℕ) {U U' : SZ K₀} {V V' : SZ K}
    (h : cbc_ZR φ μk U V) (h' : cbc_ZR φ μk U' V') : cbc_ZR φ μk (Risch.GC.zadd T U U') (Risch.GC.zadd T V V') := by
  unfold Risch.GC.zadd
  refine ⟨by simp [h.1, h'.1], fun i => ?_⟩
  rw [cbc_zget_range_map, cbc_zget_range_map, h.1, h'.1]
  split_ifs
  · exact cbc_SR_sadd φ μk T (h.2 i) (h'.2 i)
  · exact cbc_SR_nil φ μk

lemma cbc_ZR_zmul (T : ℕ) {U U' : SZ K₀} {V V' : SZ K}
    (h : cbc_ZR φ μk U V) (h' : cbc_ZR φ μk U' V') : cbc_ZR φ μk (Risch.GC.zmul μ T U U') (Risch.GC.zmul μk T V V') := by
  unfold Risch.GC.zmul
  refine ⟨by simp [h.1, h'.1], fun k => ?_⟩
  rw [cbc_zget_range_map, cbc_zget_range_map, h.1, h'.1]
  split_ifs
  · refine cbc_foldl_rel (cbc_SR φ μk) _ _ (fun acc acc' i hacc => ?_) _ _ _ (cbc_SR_nil φ μk)
    exact cbc_SR_sadd φ μk T hacc (cbc_SR_smul' φ hm hkm hdvd T (h.2 i) (h'.2 (k - i)))
  · exact cbc_SR_nil φ μk

lemma cbc_ZR_map_smul' (T : ℕ) {a : List (Poly K₀)} {a' : List (Poly K)} (ha : cbc_SR φ μk a a')
    {U : SZ K₀} {V : SZ K} (h : cbc_ZR φ μk U V) :
    cbc_ZR φ μk (U.map fun s => smul' μ T a s) (V.map fun s => smul' μk T a' s) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  rw [cbc_zget_map, cbc_zget_map, h.1]
  split_ifs
  · exact cbc_SR_smul' φ hm hkm hdvd T ha (h.2 i)
  · exact cbc_SR_nil φ μk

end Rel2


lemma cbc_ladd_map (u v : List (Poly K₀)) :
    ladd (u.map ((CM.pm φ))) (v.map (CM.pm φ)) = (ladd u v).map (CM.pm φ) := by
  unfold ladd
  simp only [List.length_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, cbc_lget_map, map_add]

lemma cbc_lscale_map (a : Poly K₀) (u : List (Poly K₀)) :
    lscale ((CM.pm φ) a) (u.map (CM.pm φ)) = (lscale a u).map (CM.pm φ) := by
  unfold lscale
  simp only [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, map_mul]

lemma cbc_denExcept_bc (B : OrderBasis K₀) (n j : ℕ) :
    denExcept (CM.mapB φ B) n j = (CM.pm φ) (denExcept B n j) := by
  unfold denExcept
  refine cbc_foldl_rel (fun a b => b = (CM.pm φ) a) _ _ (fun a b k hab => ?_) _ _ _ (map_one _).symm
  simp only [hab, CM.mapB, cbc_lget_map, map_mul]

lemma cbc_num_bc (B : OrderBasis K₀) (j : ℕ) :
    (CM.mapB φ B).num.getD j [] = (B.num.getD j []).map (CM.pm φ) := by
  simp only [CM.mapB]
  rw [show ([] : List (Poly K)) = ([] : List (Poly K₀)).map (CM.pm φ) from rfl, List.getD_map]

lemma cbc_ZR_pair (μk : Poly K) {a b : List (Poly K₀)} {a' b' : List (Poly K)}
    (ha : cbc_SR φ μk a a') (hb : cbc_SR φ μk b b') : cbc_ZR φ μk [a, b] [a', b'] := by
  refine ⟨rfl, fun i => ?_⟩
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | i + 2 => simp only [zget, List.getD_cons_succ, List.getD_nil]; exact cbc_SR_nil φ μk

lemma cbc_ZR_map (μk : Poly K) (U : SZ K₀) : cbc_ZR φ μk U (U.map (·.map (CM.pm φ))) := by
  refine ⟨by simp, fun i => ?_⟩
  rw [cbc_zget_map]
  split_ifs with h
  · exact cbc_SR_map φ μk _
  · simp only [zget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
      Option.getD_none]
    exact cbc_SR_nil φ μk

section Place
variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]

lemma cbc_xs_bcAt (S : Risch.AlgC.IrrCertSystem K W) (w : Risch.GC.K.PlaceWK K₀ W₀) (μk πj : Poly K)
    (T : ℕ) : ((PlaceWK.bcAt φ) S w μk πj).xs T = (w.xs T).map (CM.pm φ) := by
  unfold Risch.GC.K.PlaceWK.xs
  show (List.range T).map (fun k => (if k = 0 then (CM.pm φ) w.α else 0) + (if k = w.e then (CM.pm φ) w.c else 0)) = _
  rw [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, map_add]
  congr 1 <;> split_ifs <;> simp

variable {μk : Poly K} {μ : Poly K₀} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ))
include hm hkm hdvd

lemma cbc_ZR_G (S : Risch.AlgC.IrrCertSystem K W) (C : Curve K₀) (w : Risch.GC.K.PlaceWK K₀ W₀)
    (hμ : w.μ = μ) (πj : Poly K) (T : ℕ) :
    cbc_ZR φ μk (w.G C T) (((PlaceWK.bcAt φ) S w μk πj).G (CM.mapC φ C) T) := by
  subst hμ
  unfold Risch.GC.K.PlaceWK.G
  rw [cbc_xs_bcAt, show ((PlaceWK.bcAt φ) S w μk πj).μ = μk from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).ys = w.ys.map (CM.pm φ) from rfl, show (CM.mapC φ C).n = C.n from rfl,
    show (CM.mapC φ C).low = C.low.map (CM.pm φ) from rfl, List.length_map]
  refine cbc_foldl_rel (cbc_ZR φ μk) _ _ (fun acc acc' i hacc => ?_) _ _ _
    ⟨rfl, fun i => by simp only [zget, List.getD_nil]; exact cbc_SR_nil φ μk⟩
  have ha : (if i = C.n then (1 : Poly K) else (C.low.map (CM.pm φ)).getD i 0)
      = (CM.pm φ) (if i = C.n then 1 else C.low.getD i 0) := by
    split_ifs
    · simp
    · rw [show (0 : Poly K) = (CM.pm φ) 0 from (map_zero _).symm, List.getD_map]
  simp only [ha]
  refine cbc_ZR_zadd φ T hacc (cbc_ZR_map_smul' φ hm hkm hdvd T (cbc_SR_sevalQ φ hm hkm hdvd T _ (cbc_SR_map φ μk _)) ?_)
  have h1 : cbc_SR φ μk ((List.range T).map (lget w.ys)) ((List.range T).map (lget (w.ys.map (CM.pm φ)))) :=
    fun k => by
      rw [cbc_lget_range_map, cbc_lget_range_map]
      split_ifs
      · rw [cbc_lget_map]
      · simp
  have h2 : cbc_SR φ μk ((List.range T).map fun k => if k = w.ys.length then (1 : Poly K₀) else 0)
      ((List.range T).map fun k => if k = w.ys.length then (1 : Poly K) else 0) :=
    fun k => by
      rw [cbc_lget_range_map, cbc_lget_range_map]
      split_ifs <;> simp
  have h11 : cbc_ZR φ μk ([[1]] : SZ K₀) ([[1]] : SZ K) := by
    have := cbc_ZR_map φ μk ([[1]] : SZ K₀)
    simpa using this
  exact cbc_foldl_rel (cbc_ZR φ μk) _ _
    (fun p p' x hp => cbc_ZR_zmul φ hm hkm hdvd T hp (cbc_ZR_pair φ μk h1 h2)) _ _ _ h11

lemma cbc_SR_elemSeries (S : Risch.AlgC.IrrCertSystem K W) (C : Curve K₀) (B : OrderBasis K₀)
    (w : Risch.GC.K.PlaceWK K₀ W₀) (hμ : w.μ = μ) (πj : Poly K) (T : ℕ) (u : List (Poly K₀)) :
    cbc_SR φ μk (w.elemSeries C B T u).1
        (((PlaceWK.bcAt φ) S w μk πj).elemSeries (CM.mapC φ C) ((CM.mapB φ) B) T (u.map (CM.pm φ))).1 ∧
      cbc_SR φ μk (w.elemSeries C B T u).2
        (((PlaceWK.bcAt φ) S w μk πj).elemSeries (CM.mapC φ C) ((CM.mapB φ) B) T (u.map (CM.pm φ))).2 := by
  subst hμ
  unfold Risch.GC.K.PlaceWK.elemSeries
  rw [cbc_xs_bcAt, show ((PlaceWK.bcAt φ) S w μk πj).μ = μk from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).ys = w.ys.map (CM.pm φ) from rfl, show (CM.mapC φ C).n = C.n from rfl]
  dsimp only
  have hnum : (List.range C.n).foldl (fun acc j => ladd acc (lscale (lget (u.map (CM.pm φ)) j *
      denExcept (CM.mapB φ B) C.n j) (((CM.mapB φ) B).num.getD j []))) [] =
      ((List.range C.n).foldl (fun acc j => ladd acc (lscale (lget u j * denExcept B C.n j)
        (B.num.getD j []))) []).map (CM.pm φ) := by
    refine cbc_foldl_rel (fun (a : List (Poly K₀)) (b : List (Poly K)) => b = a.map (CM.pm φ)) _ _ (fun a b j hab => ?_) _ _ _ rfl
    rw [hab, cbc_lget_map, cbc_denExcept_bc, cbc_num_bc, ← map_mul, cbc_lscale_map, cbc_ladd_map]
  rw [hnum, cbc_denExcept_bc]
  have hxs := cbc_SR_map φ μk (w.xs T)
  refine ⟨?_, cbc_SR_sevalQ φ hm hkm hdvd T _ hxs⟩
  have hy : cbc_SR φ μk ((List.range T).map (lget w.ys)) ((List.range T).map (lget (w.ys.map (CM.pm φ)))) :=
    fun k => by
      rw [cbc_lget_range_map, cbc_lget_range_map]
      split_ifs
      · rw [cbc_lget_map]
      · simp
  have h1 : cbc_SR φ μk [1] [1] := by
    have := cbc_SR_map φ μk [1]
    simpa using this
  refine cbc_foldl_rel (cbc_SR φ μk) _ _ (fun acc acc' i hacc => ?_) _ _ _ (cbc_SR_nil φ μk)
  refine cbc_SR_sadd φ μk T hacc (cbc_SR_smul' φ hm hkm hdvd T ?_ ?_)
  · rw [cbc_lget_map]
    exact cbc_SR_sevalQ φ hm hkm hdvd T _ hxs
  · exact cbc_foldl_rel (cbc_SR φ μk) _ _ (fun p p' x hp => cbc_SR_smul' φ hm hkm hdvd T hp hy) _ _ _ h1

end Place

lemma cbc_sord {μk : Poly K} {μ : Poly K₀} (hm : (CPolynomial.toPoly μ).Monic)
    (hμirr : Irreducible (CPolynomial.toPoly μ)) (hkm : (CPolynomial.toPoly μk).Monic)
    (hkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ)) (T : ℕ)
    {u : List (Poly K₀)} {v : List (Poly K)} (h : cbc_SR φ μk u v) : sord μk T v = sord μ T u := by
  unfold sord
  have : (fun k => nred μk (lget v k) != 0) = (fun k => nred μ (lget u k) != 0) := by
    funext k
    have e : nred μk (lget v k) = 0 ↔ nred μ (lget u k) = 0 := by
      rw [cbc_nred_eq_zero_iff hkm, h k, cbc_mapP_zero_iff φ hm hμirr hkirr hdvd]
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, e]
  rw [this]

lemma cbc_lget_hZ {L : Type} [Field L] [DecidableEq L] (G : SZ L) (M i : ℕ) :
    lget (G.map fun s => lget s M) i = lget (zget G i) M := by
  unfold zget
  rw [show (lget (G.map fun s => lget s M) i) = (G.map fun s => lget s M).getD i (lget [] M) by
    simp [lget], List.getD_map]

lemma cbc_zget_eq {L : Type} [Field L] [DecidableEq L] (G : SZ L) {i : ℕ} (hi : i < G.length) :
    zget G i = G[i] := by
  simp [zget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

section Gpart
variable {μk : Poly K} {μ : Poly K₀} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly ((CM.pm φ) μ))
include hm hkm hdvd

lemma cbc_Gall {G : SZ K₀} {G' : SZ K} (hZ : cbc_ZR φ μk G G') (M : ℕ)
    (h : (G.all fun s => (List.range M).all fun j => nred μ (lget s j) == 0) = true) :
    (G'.all fun s => (List.range M).all fun j => nred μk (lget s j) == 0) = true := by
  rw [List.all_eq_true] at h ⊢
  intro s' hs'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs'
  have hiG : i < G.length := hZ.1 ▸ hi
  have h1 := h _ (List.getElem_mem hiG)
  rw [List.all_eq_true] at h1 ⊢
  intro j hj
  have h0 := h1 j hj
  simp only [beq_iff_eq] at h0 ⊢
  apply cbc_nred_eq_zero hkm
  have hs := hZ.2 i j
  rw [cbc_zget_eq G' hi, cbc_zget_eq G hiG] at hs
  rw [hs, ← cbc_q_mapP_nred φ hm hdvd, h0, map_zero, map_zero]

omit hm hkm hdvd in
lemma cbc_hZ_rel {G : SZ K₀} {G' : SZ K} (hZ : cbc_ZR φ μk G G') (M i : ℕ) :
    cbc_q μk (lget (G'.map fun s => lget s M) i) = cbc_q μk ((CM.pm φ) (lget (G.map fun s => lget s M) i)) := by
  rw [cbc_lget_hZ, cbc_lget_hZ]
  exact hZ.2 i M

lemma cbc_hv {G : SZ K₀} {G' : SZ K} (hZ : cbc_ZR φ μk G G') (M : ℕ) (z0 : Poly K₀)
    (h : nred μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G.map fun s => lget s M) i * z0 ^ i) 0) = 0) :
    nred μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G'.map fun s => lget s M) i * (CM.pm φ) z0 ^ i) 0) = 0 := by
  apply cbc_nred_eq_zero hkm
  have : cbc_q μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G'.map fun s => lget s M) i * (CM.pm φ) z0 ^ i) 0) =
      cbc_q μk ((CM.pm φ) ((List.range (G.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G.map fun s => lget s M) i * z0 ^ i) 0)) := by
    rw [List.length_map, List.length_map, ← hZ.1]
    refine cbc_foldl_rel (fun (a : Poly K₀) (b : Poly K) => cbc_q μk b = cbc_q μk ((CM.pm φ) a)) _ _
      (fun a b i hab => ?_) _ _ _ (by simp)
    simp only [map_add, map_mul, map_pow, hab, cbc_hZ_rel φ hZ M i]
  rw [this, ← cbc_q_mapP_nred φ hm hdvd, h, map_zero, map_zero]

lemma cbc_hd (hkirr : Irreducible (CPolynomial.toPoly μk)) {G : SZ K₀} {G' : SZ K} (hZ : cbc_ZR φ μk G G')
    (M : ℕ) (z0 dinv : Poly K₀)
    (h : nred μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun (a : Poly K₀) (i : ℕ) => a + pCK (i : K₀) * lget (G.map fun s => lget s M) i * z0 ^ (i - 1)) 0 * dinv) = 1) :
    nred μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun (a : Poly K) (i : ℕ) => a + pCK (i : K) * lget (G'.map fun s => lget s M) i * (CM.pm φ) z0 ^ (i - 1)) 0 * (CM.pm φ) dinv)
      = 1 := by
  apply cbc_nred_eq_one hkm hkirr
  have : cbc_q μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun (a : Poly K) (i : ℕ) => a + pCK (i : K) * lget (G'.map fun s => lget s M) i * (CM.pm φ) z0 ^ (i - 1)) 0) =
      cbc_q μk ((CM.pm φ) ((List.range (G.map fun s => lget s M).length).foldl
      (fun (a : Poly K₀) (i : ℕ) => a + pCK (i : K₀) * lget (G.map fun s => lget s M) i * z0 ^ (i - 1)) 0)) := by
    rw [List.length_map, List.length_map, ← hZ.1]
    refine cbc_foldl_rel (fun (a : Poly K₀) (b : Poly K) => cbc_q μk b = cbc_q μk ((CM.pm φ) a)) _ _
      (fun a b i hab => ?_) _ _ _ (by simp)
    have hc : pCK (i : K) = (CM.pm φ) (pCK (i : K₀)) := by simp [pCK]
    simp only [map_add, map_mul, map_pow, hab, cbc_hZ_rel φ hZ M i, hc]
  rw [map_mul, this, ← map_mul, ← map_mul, ← cbc_q_mapP_nred φ hm hdvd, h, map_one, map_one]

end Gpart

section Main
variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]

theorem checkPlaceK_bcAt
    (S₀ : Risch.AlgC.IrrCertSystem K₀ W₀) (S : Risch.AlgC.IrrCertSystem K W)
    (C : Risch.GC.Curve K₀) (B : Risch.GC.OrderBasis K₀) (π : (Poly K₀)) (w : Risch.GC.K.PlaceWK K₀ W₀)
    (h : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (μk πj : Risch.Poly K) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CompPoly.CPolynomial.toPoly μk))
    (hdvd : CompPoly.CPolynomial.toPoly μk ∣ CompPoly.CPolynomial.toPoly ((CM.pm φ) w.μ))
    (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (CompPoly.CPolynomial.toPoly πj))
    (hroot : Risch.GC.nred μk (Risch.GC.sevalQ μk 1 πj [(CM.pm φ) w.α]).head! = 0) :
    Risch.GC.K.checkPlaceK S (CM.mapC φ C) ((CM.mapB φ) B) πj ((PlaceWK.bcAt φ) S w μk πj) = true := by
  unfold Risch.GC.K.checkPlaceK at h ⊢
  rw [show ((PlaceWK.bcAt φ) S w μk πj).ys = w.ys.map (CM.pm φ) from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).μ = μk from rfl, show ((PlaceWK.bcAt φ) S w μk πj).M = w.M from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).e = w.e from rfl, show ((PlaceWK.bcAt φ) S w μk πj).α = (CM.pm φ) w.α from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).c = (CM.pm φ) w.c from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).cinv = (CM.pm φ) w.cinv from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).z0 = (CM.pm φ) w.z0 from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).dinv = (CM.pm φ) w.dinv from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).unif = w.unif.map (CM.pm φ) from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).resgen = w.resgen.map (CM.pm φ) from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).πIrr = S.produce πj from rfl,
    show ((PlaceWK.bcAt φ) S w μk πj).μIrr = S.produce μk from rfl, List.length_map]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h ⊢
  obtain ⟨-, hμlc, -, hμc, he, -, hc, hN, hGall, hv, hd, hu1, hu2, hr1, hr2, hr3⟩ := h
  have hm : (CPolynomial.toPoly w.μ).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hμlc]
  have hkm : (CPolynomial.toPoly μk).Monic := by
    rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, hμk]
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := S₀.sound _ _ hμc
  set T := max (w.M + 1) (w.ys.length + 1)
  have hZ := cbc_ZR_G φ hm hkm hdvd S C w rfl πj T
  have hU := cbc_SR_elemSeries φ hm hkm hdvd S C B w rfl πj T w.unif
  have hR := cbc_SR_elemSeries φ hm hkm hdvd S C B w rfl πj T w.resgen
  have hs := fun {u v} (h : cbc_SR φ μk u v) => cbc_sord φ hm hμirr hkm hμkirr hdvd T h
  refine ⟨hπj, hμk, S.complete _ hπj hπjirr, S.complete _ hμk hμkirr, he, hroot, ?_, hN,
    cbc_Gall φ hm hkm hdvd hZ w.M hGall, cbc_hv φ hm hkm hdvd hZ w.M w.z0 hv,
    cbc_hd φ hm hkm hdvd hμkirr hZ w.M w.z0 w.dinv hd, ?_, ?_, ?_, ?_, ?_⟩
  · apply cbc_nred_eq_one hkm hμkirr
    rw [← map_mul, ← cbc_q_mapP_nred φ hm hdvd, hc, map_one, map_one]
  · rw [hs hU.2]; exact hu1
  · rw [hs hU.2, hs hU.1]; exact hu2
  · rw [hs hR.2]; exact hr1
  · rw [hs hR.2, hs hR.1]; exact hr2
  · rw [hs hR.2]
    apply cbc_nred_eq_zero hkm
    have hX : (pXK : Poly K) = (CM.pm φ) pXK := by simp [pXK]
    rw [hX, map_sub, map_mul, hR.1, hR.2, ← map_mul, ← map_sub, ← map_mul, ← map_sub,
      ← cbc_q_mapP_nred φ hm hdvd, hr3, map_zero, map_zero]

end Main

end Risch.GK.BC
