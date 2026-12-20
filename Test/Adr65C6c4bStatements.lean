import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65c6c4b_statements.py`. Docstrings are not compared.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"


namespace Adr65Check

open Risch.GC CompPoly Risch.GC.R2

/-! C6c-4b's statements (ADR 0065 §28.25; draft v1 signed off by the lead 2026-12-18, sha256 `2e7882e2664a5e94…`,
`~/scratch/adr65/c6c/d4b/frozen-v1/Draft.lean`): L0, the series-reduction layer L1 (with L1-18 `checkPlaceK_red` as
fixed by `include hR in`, the lead 2026-12-19), the value lemma L2, the fibre algebra L3, and L4; as amended by
§28.27 (A) (the two-pair draft, `~/scratch/adr65/c6c/d2p/frozen-v1/Draft.lean`, signed off 2026-12-19:
`redGate_of_at`, `gateAt_cofinite`, the new `goodInfAt_cofinite` and `goodInf_eq`, S5 `redGate_cofinite`, S6
`primeTestC_cofinite`, `exists_primeTestC`, S7 `primeSearchC_spec`), with the draft's section variables. In a namespace
of their own (`primeSearchC_spec` is also C5's name). Not pinned: the draft's unnumbered `rfl` helpers
`elemSeries_snd` and `checkFibreK_eq`. -/
namespace C6c4b
open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord Risch.GC.C6c.Gate
local notation "tp" => CPolynomial.toPoly

section Prime
variable {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
  (hR : R.Realizes σ)

-- C6c-4b L0a (the signed draft's text, d4b frozen-v1)
theorem intP_iff (a : Poly K) : intP R a = true ↔ a ∈ PI (RedData.ofPrime R hR) := by
  exact _root_.Risch.GC.C6c.Gate.intP_iff R hR a

example : type_of% @intP_iff = type_of% @_root_.Risch.GC.C6c.Gate.intP_iff := rfl
#same_binders intP_iff _root_.Risch.GC.C6c.Gate.intP_iff

-- C6c-4b L0b
theorem redP0_eq {a : Poly K} (ha : a ∈ PI (RedData.ofPrime R hR)) :
    redP0 R a = rc (RedData.ofPrime R hR) a := by
  exact _root_.Risch.GC.C6c.Gate.redP0_eq R hR ha

example : type_of% @redP0_eq = type_of% @_root_.Risch.GC.C6c.Gate.redP0_eq := rfl
#same_binders redP0_eq _root_.Risch.GC.C6c.Gate.redP0_eq

-- C6c-4b L0d
theorem liftPZ_spec [CharZero K] (g : Poly (ZMod R.p)) (hg : g.leadingCoeff = 1) :
    liftPZ R g ∈ PI (RedData.ofPrime R hR) ∧ rc (RedData.ofPrime R hR) (liftPZ R g) = g ∧
      (liftPZ R g).natDegree = g.natDegree := by
  exact _root_.Risch.GC.C6c.Gate.liftPZ_spec R hR g hg

example : type_of% @liftPZ_spec = type_of% @_root_.Risch.GC.C6c.Gate.liftPZ_spec := rfl
#same_binders liftPZ_spec _root_.Risch.GC.C6c.Gate.liftPZ_spec

end Prime

section Layer
variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] {q : RedData K Fk}

-- C6c-4b L1-1
theorem rq_nred {μk : Poly Fk} (hk : (tp μk).Monic) (a : Poly Fk) : rq μk (nred μk a) = rq μk a := by
  exact _root_.Risch.GC.C6c.Gate.rq_nred hk a

example : type_of% @rq_nred = type_of% @_root_.Risch.GC.C6c.Gate.rq_nred := rfl
#same_binders rq_nred _root_.Risch.GC.C6c.Gate.rq_nred

-- C6c-4b L1-2
theorem nred_red {μ : Poly K} {μk : Poly Fk} (h : ModRed q μ μk) {a : Poly K} (ha : a ∈ PI q) :
    nred μ a ∈ PI q ∧ rq μk (rc q (nred μ a)) = rq μk (rc q a) := by
  exact _root_.Risch.GC.C6c.Gate.nred_red h ha

example : type_of% @nred_red = type_of% @_root_.Risch.GC.C6c.Gate.nred_red := rfl
#same_binders nred_red _root_.Risch.GC.C6c.Gate.nred_red

-- C6c-4b L1-3
theorem SRp_rcL (μk : Poly Fk) {u : List (Poly K)} (hu : IL q u) : SRp q μk u (rcL q u) := by
  exact _root_.Risch.GC.C6c.Gate.SRp_rcL μk hu

example : type_of% @SRp_rcL = type_of% @_root_.Risch.GC.C6c.Gate.SRp_rcL := rfl
#same_binders SRp_rcL _root_.Risch.GC.C6c.Gate.SRp_rcL

-- C6c-4b L1-3 (`SRp_nil`)
theorem SRp_nil (μk : Poly Fk) : SRp q μk [] [] := by
  exact _root_.Risch.GC.C6c.Gate.SRp_nil μk

example : type_of% @SRp_nil = type_of% @_root_.Risch.GC.C6c.Gate.SRp_nil := rfl
#same_binders SRp_nil _root_.Risch.GC.C6c.Gate.SRp_nil

-- C6c-4b L1-4
theorem SRp_sadd (μk : Poly Fk) (T : ℕ) {u u' : List (Poly K)} {v v' : List (Poly Fk)} (h : SRp q μk u v)
    (h' : SRp q μk u' v') : SRp q μk (sadd T u u') (sadd T v v') := by
  exact _root_.Risch.GC.C6c.Gate.SRp_sadd μk T h h'

example : type_of% @SRp_sadd = type_of% @_root_.Risch.GC.C6c.Gate.SRp_sadd := rfl
#same_binders SRp_sadd _root_.Risch.GC.C6c.Gate.SRp_sadd

-- C6c-4b L1-5
theorem SRp_smul' {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {u u' : List (Poly K)}
    {v v' : List (Poly Fk)} (h : SRp q μk u v) (h' : SRp q μk u' v') :
    SRp q μk (smul' μ T u u') (smul' μk T v v') := by
  exact _root_.Risch.GC.C6c.Gate.SRp_smul' hm T h h'

example : type_of% @SRp_smul' = type_of% @_root_.Risch.GC.C6c.Gate.SRp_smul' := rfl
#same_binders SRp_smul' _root_.Risch.GC.C6c.Gate.SRp_smul'

-- C6c-4b L1-6
theorem SRp_sevalQ {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {a : Poly K} (ha : a ∈ PI q)
    {xs : List (Poly K)} {xs' : List (Poly Fk)} (hx : SRp q μk xs xs') :
    SRp q μk (sevalQ μ T a xs) (sevalQ μk T (rc q a) xs') := by
  exact _root_.Risch.GC.C6c.Gate.SRp_sevalQ hm T ha hx

example : type_of% @SRp_sevalQ = type_of% @_root_.Risch.GC.C6c.Gate.SRp_sevalQ := rfl
#same_binders SRp_sevalQ _root_.Risch.GC.C6c.Gate.SRp_sevalQ

-- C6c-4b L1-7
theorem ZRp_zadd (μk : Poly Fk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk} (h : ZRp q μk U V) (h' : ZRp q μk U' V') :
    ZRp q μk (zadd T U U') (zadd T V V') := by
  exact _root_.Risch.GC.C6c.Gate.ZRp_zadd μk T h h'

example : type_of% @ZRp_zadd = type_of% @_root_.Risch.GC.C6c.Gate.ZRp_zadd := rfl
#same_binders ZRp_zadd _root_.Risch.GC.C6c.Gate.ZRp_zadd

-- C6c-4b L1-8
theorem ZRp_zmul {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {U U' : SZ K} {V V' : SZ Fk}
    (h : ZRp q μk U V) (h' : ZRp q μk U' V') : ZRp q μk (zmul μ T U U') (zmul μk T V V') := by
  exact _root_.Risch.GC.C6c.Gate.ZRp_zmul hm T h h'

example : type_of% @ZRp_zmul = type_of% @_root_.Risch.GC.C6c.Gate.ZRp_zmul := rfl
#same_binders ZRp_zmul _root_.Risch.GC.C6c.Gate.ZRp_zmul

-- C6c-4b L1-9
theorem sord_le_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (T : ℕ) {u : List (Poly K)}
    {v : List (Poly Fk)} (h : SRp q μk u v) : sord μ T u ≤ sord μk T v := by
  exact _root_.Risch.GC.C6c.Gate.sord_le_red hm T h

example : type_of% @sord_le_red = type_of% @_root_.Risch.GC.C6c.Gate.sord_le_red := rfl
#same_binders sord_le_red _root_.Risch.GC.C6c.Gate.sord_le_red

-- C6c-4b L1-10
theorem sord_red_eq {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hk : 0 < (tp μk).natDegree) (T : ℕ)
    {u : List (Poly K)} {v : List (Poly Fk)} (h : SRp q μk u v) (hb : BezAt q μ T u) :
    sord μk T v = sord μ T u := by
  exact _root_.Risch.GC.C6c.Gate.sord_red_eq hm hk T h hb

example : type_of% @sord_red_eq = type_of% @_root_.Risch.GC.C6c.Gate.sord_red_eq := rfl
#same_binders sord_red_eq _root_.Risch.GC.C6c.Gate.sord_red_eq

-- C6c-4b L1-11
theorem nred_zero_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) {a : Poly K} {b : Poly Fk}
    (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h0 : nred μ a = 0) : nred μk b = 0 := by
  exact _root_.Risch.GC.C6c.Gate.nred_zero_red hm ha hab h0

example : type_of% @nred_zero_red = type_of% @_root_.Risch.GC.C6c.Gate.nred_zero_red := rfl
#same_binders nred_zero_red _root_.Risch.GC.C6c.Gate.nred_zero_red

-- C6c-4b L1-12
theorem nred_one_red {μ : Poly K} {μk : Poly Fk} (hm : ModRed q μ μk) (hk : Irreducible (tp μk)) {a : Poly K}
    {b : Poly Fk} (ha : a ∈ PI q) (hab : rq μk b = rq μk (rc q a)) (h1 : nred μ a = 1) : nred μk b = 1 := by
  exact _root_.Risch.GC.C6c.Gate.nred_one_red hm hk ha hab h1

example : type_of% @nred_one_red = type_of% @_root_.Risch.GC.C6c.Gate.nred_one_red := rfl
#same_binders nred_one_red _root_.Risch.GC.C6c.Gate.nred_one_red

-- C6c-4b L1-13
theorem exists_bez {μ : Poly K} (hμ : Irreducible (tp μ)) (hm : (tp μ).Monic) {a : Poly K} (ha : nred μ a ≠ 0) :
    ∃ b : Poly K, nred μ (b * a) = 1 := by
  exact _root_.Risch.GC.C6c.Gate.exists_bez hμ hm ha

example : type_of% @exists_bez = type_of% @_root_.Risch.GC.C6c.Gate.exists_bez := rfl
#same_binders exists_bez _root_.Risch.GC.C6c.Gate.exists_bez

-- C6c-4b L1-14
theorem polyAtCoords_red (n : ℕ) {mc : MaxCert K} (hmc : IMC q mc) {g : Poly K} (hg : g ∈ PI q)
    (hdeg : (rc q g).natDegree = g.natDegree) {rg : List (Poly K)} (hrg : IL q rg) :
    IL q (Risch.AlgC.M2.polyAtCoords n mc g rg) ∧
      ∀ j, lget (Risch.AlgC.M2.polyAtCoords n (rcMC q mc) (rc q g) (rcL q rg)) j =
        rc q (lget (Risch.AlgC.M2.polyAtCoords n mc g rg) j) := by
  exact _root_.Risch.GC.C6c.Gate.polyAtCoords_red n hmc hg hdeg hrg

example : type_of% @polyAtCoords_red = type_of% @_root_.Risch.GC.C6c.Gate.polyAtCoords_red := rfl
#same_binders polyAtCoords_red _root_.Risch.GC.C6c.Gate.polyAtCoords_red

end Layer

section Place
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]
variable {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

-- C6c-4b L1-15
theorem bezR_iff (μ : Poly K) (T : ℕ) (u : List (Poly K)) : BezR R μ T u ↔ BezAt (RedData.ofPrime R hR) μ T u := by
  exact _root_.Risch.GC.C6c.Gate.bezR_iff R hR μ T u

example : type_of% @bezR_iff = type_of% @_root_.Risch.GC.C6c.Gate.bezR_iff := rfl
#same_binders bezR_iff _root_.Risch.GC.C6c.Gate.bezR_iff

-- C6c-4b L1-16
theorem ZRp_G (C : Curve K) {C0 : Curve (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0) (w : PlaceWK K W)
    (hw : intPlace R w = true) (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ) :
    ZRp (RedData.ofPrime R hR) μk (w.G C T) ((redPlaceAt R w μk πj).G C0 T) := by
  exact _root_.Risch.GC.C6c.Gate.ZRp_G R hR C hC0 w hw μk πj hm T

example : type_of% @ZRp_G = type_of% @_root_.Risch.GC.C6c.Gate.ZRp_G := rfl
#same_binders ZRp_G _root_.Risch.GC.C6c.Gate.ZRp_G

-- C6c-4b L1-17
theorem SRp_elemSeries (C : Curve K) (B : OrderBasis K) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (w : PlaceWK K W)
    (hw : intPlace R w = true) (μk πj : Poly (ZMod R.p)) (hm : ModRed (RedData.ofPrime R hR) w.μ μk) (T : ℕ)
    (u : List (Poly K)) (v : List (Poly (ZMod R.p))) (hu : IL (RedData.ofPrime R hR) u)
    (hv : ∀ j, lget v j = rc (RedData.ofPrime R hR) (lget u j)) :
    SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).1 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).1 ∧
      SRp (RedData.ofPrime R hR) μk (w.elemSeries C B T u).2 ((redPlaceAt R w μk πj).elemSeries C0 B0 T v).2 := by
  exact _root_.Risch.GC.C6c.Gate.SRp_elemSeries R hR C B hC0 hB0 w hw μk πj hm T u v hu hv

example : type_of% @SRp_elemSeries = type_of% @_root_.Risch.GC.C6c.Gate.SRp_elemSeries := rfl
#same_binders SRp_elemSeries _root_.Risch.GC.C6c.Gate.SRp_elemSeries

-- C6c-4b L1-18 (the signed draft's text with `include hR in`, the lead's fix of 2026-12-19, §28.25)
include hR in
theorem checkPlaceK_red (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K) (π : Poly K) (w : PlaceWK K W)
    (h : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (hw : intPlace R w = true)
    (μk πj : Poly (ZMod R.p)) (hμk : μk.leadingCoeff = 1) (hμkirr : Irreducible (tp μk))
    (hdvd : tp μk ∣ tp (redP0 R w.μ)) (hπj : πj.leadingCoeff = 1) (hπjirr : Irreducible (tp πj))
    (hroot : nred μk (sevalQ μk 1 πj [redP0 R w.α]).head! = 0) (hbez : PlaceBez R C B w) :
    checkPlaceK (irrZp R.p) C0 B0 πj (redPlaceAt R w μk πj) = true := by
  exact _root_.Risch.GC.C6c.Gate.checkPlaceK_red R hR S C B π w h hC0 hB0 hw μk πj hμk hμkirr hdvd hπj hπjirr hroot hbez

example : type_of% @checkPlaceK_red = type_of% @_root_.Risch.GC.C6c.Gate.checkPlaceK_red := rfl
#same_binders checkPlaceK_red _root_.Risch.GC.C6c.Gate.checkPlaceK_red

-- C6c-4b L1-19
theorem sepRow_red_diff (C : Curve K) (B : OrderBasis K) {C0 : Curve (ZMod R.p)} {B0 : OrderBasis (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0) (wi wj : PlaceWK K W)
    (hwi : intPlace R wi = true) (hwj : intPlace R wj = true) (u : List (Poly K)) (hu : ∀ x ∈ u, intP R x = true)
    (μa μb πj : Poly (ZMod R.p)) (ha : ModRed (RedData.ofPrime R hR) wi.μ μa)
    (hb : ModRed (RedData.ofPrime R hR) wj.μ μb) (hairr : Irreducible (tp μa)) (hbirr : Irreducible (tp μb))
    (hrow : sepRowK C B wi wj u = true) (hbi : PlaceBez R C B wi) (hbj : PlaceBez R C B wj)
    (hbn : BezR R wj.μ (max (wj.M + 1) (wj.ys.length + 1))
      (wj.elemSeries C B (max (wj.M + 1) (wj.ys.length + 1)) u).1) :
    sepRowK C0 B0 (redPlaceAt R wi μa πj) (redPlaceAt R wj μb πj) (u.map (redP0 R)) = true := by
  exact _root_.Risch.GC.C6c.Gate.sepRow_red_diff R hR C B hC0 hB0 wi wj hwi hwj u hu μa μb πj ha hb hairr hbirr hrow hbi hbj hbn

example : type_of% @sepRow_red_diff = type_of% @_root_.Risch.GC.C6c.Gate.sepRow_red_diff := rfl
#same_binders sepRow_red_diff _root_.Risch.GC.C6c.Gate.sepRow_red_diff

-- C6c-4b L1-20
theorem sepRow_red_same [CharZero K] (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc)
    (π : Poly K) (w : PlaceWK K W) (hw' : checkPlaceK S C B π w = true) {C0 : Curve (ZMod R.p)}
    {B0 : OrderBasis (ZMod R.p)} {mc0 : MaxCert (ZMod R.p)} (hC0 : Risch.GC.C6.redCK R C = some C0)
    (hB0 : Risch.GC.C6.redBK R B = some B0) (hmc0 : Risch.GC.C6.redMCK R mc = some mc0) (hw : intPlace R w = true)
    (μa μb πj : Poly (ZMod R.p)) (ha : ModRed (RedData.ofPrime R hR) w.μ μa)
    (hb : ModRed (RedData.ofPrime R hR) w.μ μb) (hairr : Irreducible (tp μa)) (hbirr : Irreducible (tp μb))
    (hab : μa ≠ μb) (hbez : PlaceBez R C B w) :
    sepRowK C0 B0 (redPlaceAt R w μa πj) (redPlaceAt R w μb πj)
      (Risch.AlgC.M2.polyAtCoords C.n mc0 μa (w.resgen.map (redP0 R))) = true := by
  exact _root_.Risch.GC.C6c.Gate.sepRow_red_same R hR S C hmax π w hw' hC0 hB0 hmc0 hw μa μb πj ha hb hairr hbirr hab hbez

example : type_of% @sepRow_red_same = type_of% @_root_.Risch.GC.C6c.Gate.sepRow_red_same := rfl
#same_binders sepRow_red_same _root_.Risch.GC.C6c.Gate.sepRow_red_same

end Place

section Value
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

-- C6c-4b L2-1
theorem resgen_value_conv {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B : OrderBasis K} {mc : MaxCert K} {w : PlaceWK K W} [Fact (Irreducible (tp w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : Risch.GC.K.IsExpansion C w (RingEquiv.refl _) ε)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hμm : (tp w.μ).Monic) {T : ℕ} (hT : w.ys.length ≤ T)
    (u : List (Poly K)) (g : Poly K) (h1 : sord w.μ T (w.elemSeries C B T u).2 < w.ys.length)
    (hval : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax u)) = Risch.GC.K.ev w.μ g) :
    sord w.μ T (w.elemSeries C B T u).2 ≤ sord w.μ T (w.elemSeries C B T u).1 ∧
      nred w.μ (lget (w.elemSeries C B T u).1 (sord w.μ T (w.elemSeries C B T u).2) -
        g * lget (w.elemSeries C B T u).2 (sord w.μ T (w.elemSeries C B T u).2)) = 0 := by
  exact _root_.Risch.GC.C6c.Gate.resgen_value_conv hε hmax hμm hT u g h1 hval

example : type_of% @resgen_value_conv = type_of% @_root_.Risch.GC.C6c.Gate.resgen_value_conv := rfl
#same_binders resgen_value_conv _root_.Risch.GC.C6c.Gate.resgen_value_conv

-- C6c-4b L2-2
theorem polyAt_value_series [CharZero K] (S : IrrCertSystem K W) {C : Curve K} [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {x : PlaceWK K W} (hx : checkPlaceK S C B π x = true)
    (g : Poly K) :
    sord x.μ (max (x.M + 1) (x.ys.length + 1))
        (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2 ≤
      sord x.μ (max (x.M + 1) (x.ys.length + 1))
        (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).1 ∧
    nred x.μ
      (lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).1
          (sord x.μ (max (x.M + 1) (x.ys.length + 1))
            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1)) (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2) -
        g * lget (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))
            (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2
          (sord x.μ (max (x.M + 1) (x.ys.length + 1))
            (x.elemSeries C B (max (x.M + 1) (x.ys.length + 1))
              (Risch.AlgC.M2.polyAtCoords C.n mc g x.resgen)).2)) = 0 := by
  exact _root_.Risch.GC.C6c.Gate.polyAt_value_series S hmax hx g

example : type_of% @polyAt_value_series = type_of% @_root_.Risch.GC.C6c.Gate.polyAt_value_series := rfl
#same_binders polyAt_value_series _root_.Risch.GC.C6c.Gate.polyAt_value_series

end Value

section FibreF
variable {F : Type} [Field F] [DecidableEq F]

-- C6c-4b L3-1
theorem facZp_spec (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1) (hd : 1 ≤ g.natDegree)
    (hsq : Squarefree (tp g)) : IsFac g (facZp p g) := by
  exact _root_.Risch.GC.C6c.Gate.facZp_spec p g hg hd hsq

example : type_of% @facZp_spec = type_of% @_root_.Risch.GC.C6c.Gate.facZp_spec := rfl
#same_binders facZp_spec _root_.Risch.GC.C6c.Gate.facZp_spec

-- C6c-4b L3-2
theorem sevalQ_one_head (μk g a : Poly F) (hk : (tp μk).Monic) :
    nred μk (sevalQ μk 1 g [a]).head! = 0 ↔ tp μk ∣ (tp g).comp (tp a) := by
  exact _root_.Risch.GC.C6c.Gate.sevalQ_one_head μk g a hk

example : type_of% @sevalQ_one_head = type_of% @_root_.Risch.GC.C6c.Gate.sevalQ_one_head := rfl
#same_binders sevalQ_one_head _root_.Risch.GC.C6c.Gate.sevalQ_one_head

-- C6c-4b L3-3
theorem over_unique (P α μk : Poly F) (Lp : List (Poly F)) (hLp : IsFac P Lp) (hk : Irreducible (tp μk))
    (hroot : tp μk ∣ (tp P).comp (tp α)) : ∃! πj, πj ∈ Lp ∧ tp μk ∣ (tp πj).comp (tp α) := by
  exact _root_.Risch.GC.C6c.Gate.over_unique P α μk Lp hLp hk hroot

example : type_of% @over_unique = type_of% @_root_.Risch.GC.C6c.Gate.over_unique := rfl
#same_binders over_unique _root_.Risch.GC.C6c.Gate.over_unique

-- C6c-4b L3-4
theorem deg_dvd_of_over (μk πj α : Poly F) (hk : Irreducible (tp μk)) (hj : Irreducible (tp πj))
    (hj1 : πj.leadingCoeff = 1) (h : tp μk ∣ (tp πj).comp (tp α)) : πj.natDegree ∣ μk.natDegree := by
  exact _root_.Risch.GC.C6c.Gate.deg_dvd_of_over μk πj α hk hj hj1 h

example : type_of% @deg_dvd_of_over = type_of% @_root_.Risch.GC.C6c.Gate.deg_dvd_of_over := rfl
#same_binders deg_dvd_of_over _root_.Risch.GC.C6c.Gate.deg_dvd_of_over

-- C6c-4b L3-5
theorem fibreSum (m P α : Poly F) (L Lp : List (Poly F)) (f : ℕ) (hL : IsFac m L) (hLp : IsFac P Lp)
    (hroot : tp m ∣ (tp P).comp (tp α)) (hdeg : m.natDegree = f * P.natDegree)
    (hspan : ∀ l < m.natDegree, ∃ a : Fin f → F[X], tp m ∣ X ^ l - ∑ i, (a i).comp (tp α) * X ^ (i : ℕ))
    (πj : Poly F) (hπj : πj ∈ Lp) :
    ((L.filter fun μk => nred μk (sevalQ μk 1 πj [α]).head! == 0).map (·.natDegree)).sum = f * πj.natDegree := by
  exact _root_.Risch.GC.C6c.Gate.fibreSum m P α L Lp f hL hLp hroot hdeg hspan πj hπj

example : type_of% @fibreSum = type_of% @_root_.Risch.GC.C6c.Gate.fibreSum := rfl
#same_binders fibreSum _root_.Risch.GC.C6c.Gate.fibreSum

end FibreF

section FibreK
variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

-- C6c-4b L3-6
theorem exists_span (μ π α : Poly K) (hμ : Irreducible (tp μ)) (hπ : Irreducible (tp π))
    (hroot : tp μ ∣ (tp π).comp (tp α)) :
    π.natDegree ∣ μ.natDegree ∧ ∀ l, ∃ a : Fin (μ.natDegree / π.natDegree) → Poly K,
      tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ) := by
  exact _root_.Risch.GC.C6c.Gate.exists_span μ π α hμ hπ hroot

example : type_of% @exists_span = type_of% @_root_.Risch.GC.C6c.Gate.exists_span := rfl
#same_binders exists_span _root_.Risch.GC.C6c.Gate.exists_span

-- C6c-4b L3-7
theorem span_red (μ α : Poly K) (hμ : μ ∈ PI q) (hμm : (tp μ).Monic) (hα : α ∈ PI q) {f : ℕ} (l : ℕ)
    (a : Fin f → Poly K) (ha : ∀ i, a i ∈ PI q) (h : tp μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp α) * X ^ (i : ℕ)) :
    tp (rc q μ) ∣ X ^ l - ∑ i, (tp (rc q (a i))).comp (tp (rc q α)) * X ^ (i : ℕ) := by
  exact _root_.Risch.GC.C6c.Gate.span_red q μ α hμ hμm hα l a ha h

example : type_of% @span_red = type_of% @_root_.Risch.GC.C6c.Gate.span_red := rfl
#same_binders span_red _root_.Risch.GC.C6c.Gate.span_red

-- C6c-4b L3-8
theorem squarefree_red (μ a b : Poly K) (hμ : μ ∈ PI q) (ha : a ∈ PI q) (hb : b ∈ PI q)
    (hbez : a * μ + b * CPolynomial.derivative μ = 1) : Squarefree (tp (rc q μ)) := by
  exact _root_.Risch.GC.C6c.Gate.squarefree_red q μ a b hμ ha hb hbez

example : type_of% @squarefree_red = type_of% @_root_.Risch.GC.C6c.Gate.squarefree_red := rfl
#same_binders squarefree_red _root_.Risch.GC.C6c.Gate.squarefree_red

-- C6c-4b L3-9
theorem coprime_red (μ ν a b : Poly K) (hμ : μ ∈ PI q) (hν : ν ∈ PI q) (ha : a ∈ PI q) (hb : b ∈ PI q)
    (hbez : a * μ + b * ν = 1) : IsCoprime (tp (rc q μ)) (tp (rc q ν)) := by
  exact _root_.Risch.GC.C6c.Gate.coprime_red q μ ν a b hμ hν ha hb hbez

example : type_of% @coprime_red = type_of% @_root_.Risch.GC.C6c.Gate.coprime_red := rfl
#same_binders coprime_red _root_.Risch.GC.C6c.Gate.coprime_red

-- C6c-4b L3-10
theorem exists_bez_sep [CharZero K] (μ : Poly K) (hμ : Irreducible (tp μ)) :
    ∃ a b : Poly K, a * μ + b * CPolynomial.derivative μ = 1 := by
  exact _root_.Risch.GC.C6c.Gate.exists_bez_sep μ hμ

example : type_of% @exists_bez_sep = type_of% @_root_.Risch.GC.C6c.Gate.exists_bez_sep := rfl
#same_binders exists_bez_sep _root_.Risch.GC.C6c.Gate.exists_bez_sep

-- C6c-4b L3-10 (`exists_bez_coprime`)
theorem exists_bez_coprime (μ ν : Poly K) (hμ : Irreducible (tp μ)) (hν : Irreducible (tp ν))
    (hμm : μ.leadingCoeff = 1) (hνm : ν.leadingCoeff = 1) (hne : μ ≠ ν) :
    ∃ a b : Poly K, a * μ + b * ν = 1 := by
  exact _root_.Risch.GC.C6c.Gate.exists_bez_coprime μ ν hμ hν hμm hνm hne

example : type_of% @exists_bez_coprime = type_of% @_root_.Risch.GC.C6c.Gate.exists_bez_coprime := rfl
#same_binders exists_bez_coprime _root_.Risch.GC.C6c.Gate.exists_bez_coprime

end FibreK

section Gate
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

-- `goodInf_eq` (new, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem goodInf_eq (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K}
    {Bs : OrderBasis K} {mcs : MaxCert K} (hIC : IC (RedData.ofPrime R hR) C)
    (hg : goodInfCK R C Bs mcs = true) :
    Risch.GC.C6.redBK R Bs = some (rcB (RedData.ofPrime R hR) Bs) ∧
      Risch.GC.C6.redMCK R mcs = some (rcMC (RedData.ofPrime R hR) mcs) ∧
      Risch.GC.checkMaxAt (rcC (RedData.ofPrime R hR) C).atInf (rcB (RedData.ofPrime R hR) Bs)
        (rcMC (RedData.ofPrime R hR) mcs) = true := by
  exact _root_.Risch.GC.C6c.Gate.goodInf_eq R hR hIC hg

example : type_of% @goodInf_eq = type_of% @_root_.Risch.GC.C6c.Gate.goodInf_eq := rfl
#same_binders goodInf_eq _root_.Risch.GC.C6c.Gate.goodInf_eq

-- C6c-4b L4-1 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem redGate_of_at (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0) (hone : mc.one.length ≤ C.n)
    (hat : GateAt R C B mc Bi mci Bs mcs δ s) :
    redGateC R C B mc Bi mci Bs mcs δ s m = true := by
  exact _root_.Risch.GC.C6c.Gate.redGate_of_at R hR S C hA s hs m hm hdeg hone hat

example : type_of% @redGate_of_at = type_of% @_root_.Risch.GC.C6c.Gate.redGate_of_at := rfl
#same_binders redGate_of_at _root_.Risch.GC.C6c.Gate.redGate_of_at

-- C6c-4b L4-2 (the signed draft's text, d4b frozen-v1)
theorem cofinite_intP (Dsys : DegOnePrimeSystem K) (k : ℕ) (L : List (Poly K)) :
    ∃ b₀, ∀ b, b₀ ≤ b → ∀ a ∈ L,
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       intP (Dsys.find b k) a) = true := by
  exact _root_.Risch.GC.C6c.Gate.cofinite_intP Dsys k L

example : type_of% @cofinite_intP = type_of% @_root_.Risch.GC.C6c.Gate.cofinite_intP := rfl
#same_binders cofinite_intP _root_.Risch.GC.C6c.Gate.cofinite_intP

-- `goodInfAt_cofinite` (new, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem goodInfAt_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) {C : Curve K} {Bs : OrderBasis K}
    {mcs : MaxCert K} (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       goodInfCK (Dsys.find b k) C Bs mcs) = true := by
  exact _root_.Risch.GC.C6c.Gate.goodInfAt_cofinite Dsys k hBs

example : type_of% @goodInfAt_cofinite = type_of% @_root_.Risch.GC.C6c.Gate.goodInfAt_cofinite := rfl
#same_binders goodInfAt_cofinite _root_.Risch.GC.C6c.Gate.goodInfAt_cofinite

-- C6c-4b L4-3 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem gateAt_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       GateAt (Dsys.find b k) C B mc Bi mci Bs mcs δ s) := by
  exact _root_.Risch.GC.C6c.Gate.gateAt_cofinite Dsys k S C hA s hs hBs

example : type_of% @gateAt_cofinite = type_of% @_root_.Risch.GC.C6c.Gate.gateAt_cofinite := rfl
#same_binders gateAt_cofinite _root_.Risch.GC.C6c.Gate.gateAt_cofinite

end Gate

section Total
open Risch.AlgC.M2
open Risch.GC.C6c.Srch

section GateS
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

-- C6c-4b S5 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem redGate_cofinite (Dsys : DegOnePrimeSystem K) (k : ℕ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) :
    ∃ b₀, ∀ b, b₀ ≤ b →
      (letI : Fact (Dsys.find b k).p.Prime := ⟨Dsys.prime b k⟩
       redGateC (Dsys.find b k) C B mc Bi mci Bs mcs δ s m) = true := by
  exact _root_.Risch.GC.C6c.Srch.redGate_cofinite Dsys k S C hA s hs hBs m hm hdeg hone

example : type_of% @redGate_cofinite = type_of% @_root_.Risch.GC.C6c.Srch.redGate_cofinite := rfl
#same_binders redGate_cofinite _root_.Risch.GC.C6c.Srch.redGate_cofinite

end GateS

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {K' : Type} [Field K'] [DecidableEq K'] [CharZero K']
  {W : Type} [Inhabited W]

-- C6c-4b S6 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem primeTestC_cofinite (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')
    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    ∃ b₀, ∀ b, b₀ ≤ b → primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by
  exact _root_.Risch.GC.C6c.Srch.primeTestC_cofinite D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase

example : type_of% @primeTestC_cofinite = type_of% @_root_.Risch.GC.C6c.Srch.primeTestC_cofinite := rfl
#same_binders primeTestC_cofinite _root_.Risch.GC.C6c.Srch.primeTestC_cofinite

-- `exists_primeTestC` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem exists_primeTestC (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')
    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    ∃ b, primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true := by
  exact _root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase

example : type_of% @exists_primeTestC = type_of% @_root_.Risch.GC.C6c.Srch.exists_primeTestC := rfl
#same_binders exists_primeTestC _root_.Risch.GC.C6c.Srch.exists_primeTestC

-- C6c-4b S7 (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
theorem primeSearchC_spec (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hone : mc.one.length ≤ C.n) (xA yA : K')
    (a : List K') (hbase : baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) :
    primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a
        (primeSearchC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase) = true ∧
      ∀ b < primeSearchC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase,
        primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = false := by
  exact _root_.Risch.GC.C6c.Srch.primeSearchC_spec D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase

example : type_of% @primeSearchC_spec = type_of% @_root_.Risch.GC.C6c.Srch.primeSearchC_spec := rfl
#same_binders primeSearchC_spec _root_.Risch.GC.C6c.Srch.primeSearchC_spec

end Total

end C6c4b

/-! C6c-4b's definitions, as body pins (`rfl` against verbatim copies; the body-pinning rule, §18.17): every C6c-4b
definition the pinned statements name or unfold to (L0c `liftPZ`; L1-D1–D5 `rq`, `SRp`, `ZRp`, `ModRed`, `BezAt`;
L1-D6–D8 `BezR`, `PlaceBez`, `sepRowK`; L3-D1 `IsFac`; L4-D1 `FibreAt`; L4-D2 `GateAt`, as amended; D6
`primeSearchC`, as amended). The two `Prop` structures (`ModRed`, `GateAt`) are pinned by their constructor's type,
which lists every field. Not here: definitions of other trust bases (`redP0`, `intP`, `intPlace`, `redPlaceAt`,
`facZp`, `irrZp`, `intSuppC`, `redGateC`, `goodInfCK`, `primeTestC` (C6c-3's and C6c-4's packages); `goodRedCK`,
`PI`, `rc`, `rcL`, `IL`, `IMC`, `IC`, `sord`, `nred`, `sadd`, `smul'`, `sevalQ`, `zadd`, `zmul`, `checkPlaceK`,
`SuppFacts`, `checkMults`, `degWK`, `checkMaxAt`, …), and the untrusted helpers no pinned statement names (`plOf`,
`IA`, `SqAt`, `CopAt`, `FibAt`, `suppPolys`). -/
section C6c4bBody
open CompPoly Risch Risch.GC Risch.AlgC Polynomial
open Risch.GC.C6 (RedData PI rc rcL rPoly IL rcC rcB rcMC IC IB IMC)
open Risch.GC.K (DegOnePrime DegOnePrimeSystem PlaceWK FibreWK WSuppK checkPlaceK)
open Risch.GC.C6c.Ord Risch.GC.C6c.Gate
local notation "tp" => CPolynomial.toPoly

example : @_root_.Risch.GC.C6c.Gate.liftPZ = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] [CharZero K] (g : Poly (ZMod R.p)) =>
  ((((List.range (g.natDegree + 1)).map fun i =>
    CPolynomial.C (Risch.GC.C6c.Srch.liftZ R (g.coeff i)) * CPolynomial.X ^ i).sum) : Poly K) := rfl

example : @_root_.Risch.GC.C6c.Gate.rq = fun {Fk : Type} [Field Fk] [DecidableEq Fk] (μk : Poly Fk) =>
  (((Ideal.Quotient.mk _).comp (CPolynomial.ringEquiv (R := Fk)).toRingHom) :
    Poly Fk →+* (Polynomial Fk ⧸ Ideal.span {tp μk})) := rfl

example : @_root_.Risch.GC.C6c.Gate.SRp = fun {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk]
    (q : RedData K Fk) (μk : Poly Fk) (u : List (Poly K)) (v : List (Poly Fk)) =>
  ((∀ i, lget u i ∈ PI q ∧ rq μk (lget v i) = rq μk (rc q (lget u i))) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.ZRp = fun {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk]
    (q : RedData K Fk) (μk : Poly Fk) (U : SZ K) (V : SZ Fk) =>
  ((U.length = V.length ∧ ∀ i, SRp q μk (zget U i) (zget V i)) : Prop) := rfl

-- `ModRed` (a `Prop` structure: its constructor's type, every field in order)
example : type_of% @_root_.Risch.GC.C6c.Gate.ModRed.mk = ∀ {K Fk : Type} [Field K] [DecidableEq K] [Field Fk]
    [DecidableEq Fk] {q : RedData K Fk} {μ : Poly K} {μk : Poly Fk}
    (_int : μ ∈ PI q) (_monic : (tp μ).Monic) (_kmonic : (tp μk).Monic) (_dvd : tp μk ∣ tp (rc q μ)),
    ModRed q μ μk := rfl

example : @_root_.Risch.GC.C6c.Gate.BezAt = fun {K Fk : Type} [Field K] [DecidableEq K] [Field Fk]
    (q : RedData K Fk) (μ : Poly K) (T : ℕ) (u : List (Poly K)) =>
  ((sord μ T u < T → ∃ b ∈ PI q, nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.BezR = fun {K : Type} [Field K] [DecidableEq K] (R : DegOnePrime K)
    [Fact R.p.Prime] (μ : Poly K) (T : ℕ) (u : List (Poly K)) =>
  ((sord μ T u < T → ∃ b, intP R b = true ∧ nred μ (b * lget u (sord μ T u)) = 1) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.PlaceBez = fun {K : Type} [Field K] [DecidableEq K] {W : Type}
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (w : PlaceWK K W) =>
  ((BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).2 ∧
    BezR R w.μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C B (max (w.M + 1) (w.ys.length + 1)) w.unif).1) :
    Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.sepRowK = fun {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K)
    (B : OrderBasis K) (wi wj : PlaceWK K W) (u : List (Poly K)) =>
  ((let Ti := max (wi.M + 1) (wi.ys.length + 1)
  let Tj := max (wj.M + 1) (wj.ys.length + 1)
  let (ni, di) := wi.elemSeries C B Ti u
  let (nj, dj) := wj.elemSeries C B Tj u
  let oi := sord wi.μ Ti di
  let oj := sord wj.μ Tj dj
  oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi && oj < wj.ys.length && sord wj.μ Tj nj == oj) : Bool) := rfl

example : @_root_.Risch.GC.C6c.Gate.IsFac = fun {F : Type} [Field F] [DecidableEq F] (m : Poly F)
    (L : List (Poly F)) =>
  ((L.prod = m ∧ L.Nodup ∧ ∀ g ∈ L, g.leadingCoeff = 1 ∧ Irreducible (tp g)) : Prop) := rfl

example : @_root_.Risch.GC.C6c.Gate.FibreAt = fun {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
    (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (fw : FibreWK K W) =>
  (((∀ w ∈ fw.places, Squarefree (tp (redP0 R w.μ)) ∧ PlaceBez R C B w ∧
    ∀ l < w.μ.natDegree, ∃ a : Fin (w.μ.natDegree / fw.π.natDegree) → Poly K, (∀ i, intP R (a i) = true) ∧
      tp w.μ ∣ X ^ l - ∑ i, (tp (a i)).comp (tp w.α) * X ^ (i : ℕ)) ∧
  ∀ ab ∈ (Risch.GC.K.fibrePairs fw.places.length).zip fw.sep,
    BezR R (fw.places.getD ab.1.2 default).μ
      (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1))
      ((fw.places.getD ab.1.2 default).elemSeries C B
        (max ((fw.places.getD ab.1.2 default).M + 1) ((fw.places.getD ab.1.2 default).ys.length + 1)) ab.2).1) :
    Prop) := rfl

-- `GateAt` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1; a `Prop` structure: its constructor's
-- type, every field in order)
example : type_of% @_root_.Risch.GC.C6c.Gate.GateAt.mk = ∀ {K : Type} [Field K] [DecidableEq K] {W : Type}
    [Inhabited W] {R : DegOnePrime K} [Fact R.p.Prime] {C : Curve K} {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {Bs : OrderBasis K} {mcs : MaxCert K} {δ : List ℤ} {s : WSuppK K W}
    (_p2 : R.p ≠ 2)
    (_pn : C.n % R.p ≠ 0)
    (_good : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (_goodS : goodInfCK R C Bs mcs = true)
    (_lcu : ∀ a ∈ C.low, a ≠ 0 → R.res (tp a).leadingCoeff ≠ 0)
    (_int : intSuppC R s = true)
    (_sqπ : ∀ fw ∈ s.fins, Squarefree (tp (redP0 R fw.π)))
    (_copπ : ∀ i j, i < j → j < s.fins.length →
      IsCoprime (tp (redP0 R (s.fins.getD i default).π)) (tp (redP0 R (s.fins.getD j default).π)))
    (_fins : ∀ fw ∈ s.fins, FibreAt R C B fw)
    (_inf : FibreAt R C.atInf Bs s.inf),
    GateAt R C B mc Bi mci Bs mcs δ s := rfl

-- D6 `primeSearchC` (amended, §28.27 (A): the two-pair draft's text, d2p frozen-v1)
example : @_root_.Risch.GC.C6c.Srch.primeSearchC = fun {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W]
    (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (S : IrrCertSystem K W)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
    [Fact (Irreducible (CM.mapC ι C).toPolyK)] {B Bi Bs : OrderBasis K} {mc mci mcs : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (hBs : Risch.GC.checkMaxAt C.atInf Bs mcs = true) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0) (hone : mc.one.length ≤ C.n)
    (xA yA : K') (a : List K')
    (hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true) =>
  ((Nat.find (_root_.Risch.GC.C6c.Srch.exists_primeTestC D' k ι S C hA s hs hBs m hm hdeg hone xA yA a hbase)) :
    ℕ) := rfl

end C6c4bBody

end Adr65Check
