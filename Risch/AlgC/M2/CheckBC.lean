import Risch.AlgC.M2.BCData
import Risch.AlgC.M2.Scale
import Risch.GK.BC.CheckBC

/-!
# ADR 0058 part A, S3: a ℚ place witness's check over `K` (for bridge B2)

`checkPlaceK_bcAt`: a checked place witness of a ℚ-curve, base-changed at a monic `K`-irreducible factor
`μk` of its `μ`, in the fibre of a `K`-factor `πj` of its `π` with `πj(α) ≡ 0 mod μk`, passes the place
check over `K`. Every conjunct is a congruence mod `μ` or an order mod `μ`: reducing mod `μk ∣ μ` keeps
the congruences (`cbc_q`, the quotient by `μk`), and keeps the orders because a polynomial nonzero mod
the ℚ-irreducible `μ` is coprime to it, hence a unit mod `μk` (`cbc_mapP_zero_iff`); the relation is
carried through `sadd`, `smul'`, `sevalQ`, `zadd`, `zmul`, `xs`, `G`, `elemSeries` (`cbc_SR`, `cbc_ZR`).
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Reduction mod `μk`, as a ring hom out of `Poly K`. -/
noncomputable def cbc_q (μk : Poly K) : Poly K →+* (Polynomial K ⧸ Ideal.span {CPolynomial.toPoly μk}) :=
  (Ideal.Quotient.mk _).comp (CPolynomial.ringEquiv (R := K)).toRingHom

lemma cbc_q_apply (μk a : Poly K) :
    cbc_q μk a = Ideal.Quotient.mk (Ideal.span {CPolynomial.toPoly μk}) (CPolynomial.toPoly a) :=
  Risch.GK.BC.cbc_q_apply μk a

lemma cbc_q_eq_zero (μk a : Poly K) : cbc_q μk a = 0 ↔ CPolynomial.toPoly μk ∣ CPolynomial.toPoly a :=
  Risch.GK.BC.cbc_q_eq_zero μk a

lemma cbc_q_nred {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic) (a : Poly K) :
    cbc_q μk (nred μk a) = cbc_q μk a :=
  Risch.GK.BC.cbc_q_nred hm a

lemma cbc_q_mapP_nred {μ : Poly ℚ} {μk : Poly K} (hm : (CPolynomial.toPoly μ).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) (a : Poly ℚ) :
    cbc_q μk (mapP (nred μ a)) = cbc_q μk (mapP a) :=
  Risch.GK.BC.cbc_q_mapP_nred (Rat.castHom K) hm hdvd a

lemma cbc_nred_eq_zero {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic) {a : Poly K}
    (h : cbc_q μk a = 0) : nred μk a = 0 :=
  Risch.GK.BC.cbc_nred_eq_zero hm h

lemma cbc_nred_eq_zero_iff {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic) (a : Poly K) :
    nred μk a = 0 ↔ cbc_q μk a = 0 :=
  Risch.GK.BC.cbc_nred_eq_zero_iff hm a

lemma cbc_nred_eq_one {μk : Poly K} (hm : (CPolynomial.toPoly μk).Monic)
    (hirr : Irreducible (CPolynomial.toPoly μk)) {a : Poly K}
    (h : cbc_q μk a = 1) : nred μk a = 1 :=
  Risch.GK.BC.cbc_nred_eq_one hm hirr h

/-- The key fact for orders: `μk ∣ mapP x ↔ μ ∣ x`. -/
lemma cbc_mapP_zero_iff {μ : Poly ℚ} {μk : Poly K} (hm : (CPolynomial.toPoly μ).Monic)
    (hμirr : Irreducible (CPolynomial.toPoly μ)) (hkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) (x : Poly ℚ) :
    cbc_q μk (mapP x) = 0 ↔ nred μ x = 0 :=
  Risch.GK.BC.cbc_mapP_zero_iff (Rat.castHom K) hm hμirr hkirr hdvd x


lemma cbc_foldl_rel {α β γ : Type} (R : α → β → Prop) (f : α → γ → α) (f' : β → γ → β)
    (hf : ∀ a b x, R a b → R (f a x) (f' b x)) :
    ∀ (l : List γ) (a : α) (b : β), R a b → R (l.foldl f a) (l.foldl f' b)
  | [], _, _, h => h
  | x :: l, a, b, h => cbc_foldl_rel R f f' hf l _ _ (hf a b x h)

lemma cbc_lget_range_map {L : Type} [Field L] [DecidableEq L] (f : ℕ → Poly L) (T k : ℕ) :
    lget ((List.range T).map f) k = if k < T then f k else 0 :=
  Risch.GK.BC.cbc_lget_range_map f T k

lemma cbc_lget_map (u : List (Poly ℚ)) (i : ℕ) :
    lget (u.map (mapP (K := K))) i = mapP (lget u i) :=
  Risch.GK.BC.cbc_lget_map (Rat.castHom K) u i

section Rel
variable (μk : Poly K)

/-- Series correspondence: entrywise congruent mod `μk` after mapping. -/
def cbc_SR (u : List (Poly ℚ)) (v : List (Poly K)) : Prop :=
  ∀ i, cbc_q μk (lget v i) = cbc_q μk (mapP (lget u i))

/-- `Z`-polynomial correspondence: same length, coefficientwise `cbc_SR`. -/
def cbc_ZR (U : SZ) (V : SZ K) : Prop :=
  U.length = V.length ∧ ∀ i, cbc_SR μk (zget U i) (zget V i)

lemma cbc_SR_map (u : List (Poly ℚ)) : cbc_SR μk u (u.map mapP) :=
  Risch.GK.BC.cbc_SR_map (Rat.castHom K) μk u

lemma cbc_SR_nil : cbc_SR μk [] [] :=
  Risch.GK.BC.cbc_SR_nil (Rat.castHom K) μk

lemma cbc_SR_sadd (T : ℕ) {u u' : List (Poly ℚ)} {v v' : List (Poly K)}
    (h : cbc_SR μk u v) (h' : cbc_SR μk u' v') : cbc_SR μk (sadd T u u') (sadd T v v') :=
  Risch.GK.BC.cbc_SR_sadd (Rat.castHom K) μk T h h'

variable {μk}

lemma cbc_SR_smul' {μ : Poly ℚ} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) (T : ℕ)
    {u u' : List (Poly ℚ)} {v v' : List (Poly K)}
    (h : cbc_SR μk u v) (h' : cbc_SR μk u' v') :
    cbc_SR μk (smul' μ T u u') (smul' μk T v v') :=
  Risch.GK.BC.cbc_SR_smul' (Rat.castHom K) hm hkm hdvd T h h'

end Rel


lemma cbc_zget_range_map {L : Type} [Field L] [DecidableEq L] (f : ℕ → List (Poly L)) (n i : ℕ) :
    zget ((List.range n).map f) i = if i < n then f i else [] :=
  Risch.GK.BC.cbc_zget_range_map f n i

lemma cbc_zget_map {L L' : Type} [Field L] [DecidableEq L] [Field L'] [DecidableEq L']
    (f : List (Poly L) → List (Poly L')) (U : SZ L) (i : ℕ) :
    zget (U.map f) i = if i < U.length then f (zget U i) else [] :=
  Risch.GK.BC.cbc_zget_map f U i

section Rel2
variable {μk : Poly K} {μ : Poly ℚ} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ))
include hm hkm hdvd

lemma cbc_SR_sevalQ (T : ℕ) (a : Poly ℚ) {xs : List (Poly ℚ)} {xs' : List (Poly K)}
    (hx : cbc_SR μk xs xs') : cbc_SR μk (sevalQ μ T a xs) (sevalQ μk T (mapP a) xs') :=
  Risch.GK.BC.cbc_SR_sevalQ (Rat.castHom K) hm hkm hdvd T a hx

omit hm hkm hdvd in
lemma cbc_ZR_zadd (T : ℕ) {U U' : SZ} {V V' : SZ K}
    (h : cbc_ZR μk U V) (h' : cbc_ZR μk U' V') : cbc_ZR μk (Risch.GC.zadd T U U') (Risch.GC.zadd T V V') :=
  Risch.GK.BC.cbc_ZR_zadd (Rat.castHom K) T h h'

lemma cbc_ZR_zmul (T : ℕ) {U U' : SZ} {V V' : SZ K}
    (h : cbc_ZR μk U V) (h' : cbc_ZR μk U' V') : cbc_ZR μk (Risch.GC.zmul μ T U U') (Risch.GC.zmul μk T V V') :=
  Risch.GK.BC.cbc_ZR_zmul (Rat.castHom K) hm hkm hdvd T h h'

lemma cbc_ZR_map_smul' (T : ℕ) {a : List (Poly ℚ)} {a' : List (Poly K)} (ha : cbc_SR μk a a')
    {U : SZ} {V : SZ K} (h : cbc_ZR μk U V) :
    cbc_ZR μk (U.map fun s => smul' μ T a s) (V.map fun s => smul' μk T a' s) :=
  Risch.GK.BC.cbc_ZR_map_smul' (Rat.castHom K) hm hkm hdvd T ha h

end Rel2


lemma cbc_ladd_map (u v : List (Poly ℚ)) :
    ladd (u.map (mapP (K := K))) (v.map mapP) = (ladd u v).map mapP :=
  Risch.GK.BC.cbc_ladd_map (Rat.castHom K) u v

lemma cbc_lscale_map (a : Poly ℚ) (u : List (Poly ℚ)) :
    lscale (mapP (K := K) a) (u.map mapP) = (lscale a u).map mapP :=
  Risch.GK.BC.cbc_lscale_map (Rat.castHom K) a u

lemma cbc_denExcept_bc (B : OrderBasis) (n j : ℕ) :
    denExcept (OrderBasis.bc (K := K) B) n j = mapP (denExcept B n j) :=
  Risch.GK.BC.cbc_denExcept_bc (Rat.castHom K) B n j

lemma cbc_num_bc (B : OrderBasis) (j : ℕ) :
    (OrderBasis.bc (K := K) B).num.getD j [] = (B.num.getD j []).map mapP :=
  Risch.GK.BC.cbc_num_bc (Rat.castHom K) B j

lemma cbc_ZR_pair (μk : Poly K) {a b : List (Poly ℚ)} {a' b' : List (Poly K)}
    (ha : cbc_SR μk a a') (hb : cbc_SR μk b b') : cbc_ZR μk [a, b] [a', b'] :=
  Risch.GK.BC.cbc_ZR_pair (Rat.castHom K) μk ha hb

lemma cbc_ZR_map (μk : Poly K) (U : SZ) : cbc_ZR μk U (U.map (·.map mapP)) :=
  Risch.GK.BC.cbc_ZR_map (Rat.castHom K) μk U

section Place
variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]

lemma cbc_xs_bcAt (S : Risch.AlgC.IrrCertSystem K W) (w : Risch.GC.K.PlaceWK ℚ W₀) (μk πj : Poly K)
    (T : ℕ) : (PlaceWK.bcAt S w μk πj).xs T = (w.xs T).map mapP :=
  Risch.GK.BC.cbc_xs_bcAt (Rat.castHom K) S w μk πj T

variable {μk : Poly K} {μ : Poly ℚ} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ))
include hm hkm hdvd

lemma cbc_ZR_G (S : Risch.AlgC.IrrCertSystem K W) (C : Curve) (w : Risch.GC.K.PlaceWK ℚ W₀)
    (hμ : w.μ = μ) (πj : Poly K) (T : ℕ) :
    cbc_ZR μk (w.G C T) ((PlaceWK.bcAt S w μk πj).G (C.baseChange K) T) :=
  Risch.GK.BC.cbc_ZR_G (Rat.castHom K) hm hkm hdvd S C w hμ πj T

lemma cbc_SR_elemSeries (S : Risch.AlgC.IrrCertSystem K W) (C : Curve) (B : OrderBasis)
    (w : Risch.GC.K.PlaceWK ℚ W₀) (hμ : w.μ = μ) (πj : Poly K) (T : ℕ) (u : List (Poly ℚ)) :
    cbc_SR μk (w.elemSeries C B T u).1
        ((PlaceWK.bcAt S w μk πj).elemSeries (C.baseChange K) (OrderBasis.bc B) T (u.map mapP)).1 ∧
      cbc_SR μk (w.elemSeries C B T u).2
        ((PlaceWK.bcAt S w μk πj).elemSeries (C.baseChange K) (OrderBasis.bc B) T (u.map mapP)).2 :=
  Risch.GK.BC.cbc_SR_elemSeries (Rat.castHom K) hm hkm hdvd S C B w hμ πj T u

end Place

lemma cbc_sord {μk : Poly K} {μ : Poly ℚ} (hm : (CPolynomial.toPoly μ).Monic)
    (hμirr : Irreducible (CPolynomial.toPoly μ)) (hkm : (CPolynomial.toPoly μk).Monic)
    (hkirr : Irreducible (CPolynomial.toPoly μk))
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ)) (T : ℕ)
    {u : List (Poly ℚ)} {v : List (Poly K)} (h : cbc_SR μk u v) : sord μk T v = sord μ T u :=
  Risch.GK.BC.cbc_sord (Rat.castHom K) hm hμirr hkm hkirr hdvd T h

lemma cbc_lget_hZ {L : Type} [Field L] [DecidableEq L] (G : SZ L) (M i : ℕ) :
    lget (G.map fun s => lget s M) i = lget (zget G i) M :=
  Risch.GK.BC.cbc_lget_hZ G M i

lemma cbc_zget_eq {L : Type} [Field L] [DecidableEq L] (G : SZ L) {i : ℕ} (hi : i < G.length) :
    zget G i = G[i] :=
  Risch.GK.BC.cbc_zget_eq G hi

section Gpart
variable {μk : Poly K} {μ : Poly ℚ} (hm : (CPolynomial.toPoly μ).Monic)
    (hkm : (CPolynomial.toPoly μk).Monic)
    (hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP μ))
include hm hkm hdvd

lemma cbc_Gall {G : SZ} {G' : SZ K} (hZ : cbc_ZR μk G G') (M : ℕ)
    (h : (G.all fun s => (List.range M).all fun j => nred μ (lget s j) == 0) = true) :
    (G'.all fun s => (List.range M).all fun j => nred μk (lget s j) == 0) = true :=
  Risch.GK.BC.cbc_Gall (Rat.castHom K) hm hkm hdvd hZ M h

omit hm hkm hdvd in
lemma cbc_hZ_rel {G : SZ} {G' : SZ K} (hZ : cbc_ZR μk G G') (M i : ℕ) :
    cbc_q μk (lget (G'.map fun s => lget s M) i) = cbc_q μk (mapP (lget (G.map fun s => lget s M) i)) :=
  Risch.GK.BC.cbc_hZ_rel (Rat.castHom K) hZ M i

lemma cbc_hv {G : SZ} {G' : SZ K} (hZ : cbc_ZR μk G G') (M : ℕ) (z0 : Poly ℚ)
    (h : nred μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G.map fun s => lget s M) i * z0 ^ i) 0) = 0) :
    nred μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun a i => a + lget (G'.map fun s => lget s M) i * mapP z0 ^ i) 0) = 0 :=
  Risch.GK.BC.cbc_hv (Rat.castHom K) hm hkm hdvd hZ M z0 h

lemma cbc_hd (hkirr : Irreducible (CPolynomial.toPoly μk)) {G : SZ} {G' : SZ K} (hZ : cbc_ZR μk G G')
    (M : ℕ) (z0 dinv : Poly ℚ)
    (h : nred μ ((List.range (G.map fun s => lget s M).length).foldl
      (fun (a : Poly ℚ) (i : ℕ) => a + pCK (i : ℚ) * lget (G.map fun s => lget s M) i * z0 ^ (i - 1)) 0 * dinv) = 1) :
    nred μk ((List.range (G'.map fun s => lget s M).length).foldl
      (fun (a : Poly K) (i : ℕ) => a + pCK (i : K) * lget (G'.map fun s => lget s M) i * mapP z0 ^ (i - 1)) 0 * mapP dinv)
      = 1 :=
  Risch.GK.BC.cbc_hd (Rat.castHom K) hm hkm hdvd hkirr hZ M z0 dinv h

end Gpart

section Main
variable {W₀ W : Type} [Inhabited W₀] [Inhabited W]

theorem checkPlaceK_bcAt
    (S₀ : Risch.AlgC.IrrCertSystem ℚ W₀) (S : Risch.AlgC.IrrCertSystem K W)
    (C : Risch.GC.Curve) (B : Risch.GC.OrderBasis) (π : Risch.GC.PQ) (w : Risch.GC.K.PlaceWK ℚ W₀)
    (h : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (μk πj : Risch.Poly K) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (CompPoly.CPolynomial.toPoly μk))
    (hdvd : CompPoly.CPolynomial.toPoly μk ∣ CompPoly.CPolynomial.toPoly (mapP w.μ))
    (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (CompPoly.CPolynomial.toPoly πj))
    (hroot : Risch.GC.nred μk (Risch.GC.sevalQ μk 1 πj [mapP w.α]).head! = 0) :
    Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc B) πj (PlaceWK.bcAt S w μk πj) = true :=
  Risch.GK.BC.checkPlaceK_bcAt (Rat.castHom K) S₀ S C B π w h μk πj hμk hμkirr hdvd hπj hπjirr hroot

end Main

end Risch.AlgC.M2
