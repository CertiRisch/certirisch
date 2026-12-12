import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Risch.GC.Defs
import Risch.NumField.Defs

/-!
# General curves: the G2 definitions (ADR 0025, stage G2a)

ADR 0025 (accepted 2026-11-13; `notes/decisions/0025-orders-places.md`), Appendix A, verbatim: the
definitions G2-E6 (place witnesses `PlaceW`, the truncated-series helpers, `checkPlace`), G2-E7
(fibre witnesses `FibreW`, `checkFibre`) and G2-E8 (`PlaceW.xSeries`, `IsExpansion`, `OC`,
`IsPlaceValuation`). The statements S6–S9 are proved in `Risch/GC/Places/`.
-/

namespace Risch.GC

open CompPoly

/-- **P1 (ADR 0033 N3; ADR 0025 Amendment 2, signed off 2026-11-15).** Irreducibility by Rabin
(`checkIrrQ`, unchanged) or, when given, by `checkIrrZ` (ADR 0033's certificate). -/
def checkIrrQZ (g : PQ) (c : IrrCert) (z : Option Risch.NumField.ZCert) : Bool :=
  checkIrrQ g c || match z with
    | some z => Risch.NumField.checkIrrZ g z
    | none => false

/-! ## G2-E6: place witnesses (truncated Puiseux expansions with a Hensel certificate) -/

abbrev SZ (K : Type := ℚ) [Zero K] := List (List (Poly K))

section GenericK
variable {K : Type} [Field K] [DecidableEq K]

/-- Elements of `ℚ(θ) = ℚ[z]/(μ)` as polynomials in `z`, reduced mod `μ`. Truncated series in
`t` are lists of such elements; polynomials in `Z` over series are lists of series. -/
def nred (μ a : (Poly K)) : (Poly K) := a % μ
def smul' (μ : (Poly K)) (T : ℕ) (u v : List (Poly K)) : List (Poly K) :=
  (List.range T).map fun k => nred μ (((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum)
def sadd (T : ℕ) (u v : List (Poly K)) : List (Poly K) := (List.range T).map fun k => lget u k + lget v k
/-- `a(x(t))` for `a ∈ ℚ[x]` (Horner), `x(t)` a truncated series. -/
def sevalQ (μ : (Poly K)) (T : ℕ) (a : (Poly K)) (xs : List (Poly K)) : List (Poly K) :=
  (List.range (a.natDegree + 1)).reverse.foldl (fun acc i =>
    sadd T (smul' μ T acc xs) [pCK (a.coeff i)]) []

/-! ### Compiled forms (ADR 0062 §2.29.23 (c), (d); compiled code only)

`lget` is `List.getD`, linear in the index, so `smul'` cost `O(T³)` and `sadd` `O(T²)`. The forms below read through
arrays, and `smul'F` skips the products with a zero factor (`x(t) = α + c·tᵉ` is a length-`T` list of mostly zeros). -/

lemma array_getD_toArray' {α : Type*} (l : List α) (j : ℕ) (d : α) : l.toArray.getD j d = l.getD j d := by
  simp only [Array.getD, List.getD_eq_getElem?_getD, List.size_toArray]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h, Option.getD_some]; rfl
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]

/-- `smul'` through arrays, skipping zero products. -/
def smul'F (μ : (Poly K)) (T : ℕ) (u v : List (Poly K)) : List (Poly K) :=
  let U := u.toArray
  let V := v.toArray
  (List.range T).map fun k => nred μ (((List.range (k + 1)).map fun i =>
    let a := U.getD i 0
    let b := V.getD (k - i) 0
    if a = 0 ∨ b = 0 then 0 else a * b).sum)

/-- **`smul' = smul'F`** (compiled code only). -/
@[csimp] theorem smul'_eq_F : @smul' = @smul'F := by
  funext K _ _ μ T u v
  simp only [smul', smul'F, array_getD_toArray', lget]
  refine List.map_congr_left fun k _ => ?_
  congr 2
  refine List.map_congr_left fun i _ => ?_
  split_ifs with h
  · rcases h with h | h <;> rw [h] <;> simp
  · rfl

/-- `sadd` through arrays. -/
def saddF (T : ℕ) (u v : List (Poly K)) : List (Poly K) :=
  let U := u.toArray
  let V := v.toArray
  (List.range T).map fun k => U.getD k 0 + V.getD k 0

/-- **`sadd = saddF`** (compiled code only). -/
@[csimp] theorem sadd_eq_F : @sadd = @saddF := by
  funext K _ _ T u v
  simp only [sadd, saddF, array_getD_toArray', lget]

/-- Polynomials in `Z` with truncated-series coefficients. -/

def zget (u : (SZ K)) (i : ℕ) : List (Poly K) := u.getD i []
def zadd (T : ℕ) (u v : (SZ K)) : (SZ K) := (List.range (max u.length v.length)).map fun i => sadd T (zget u i) (zget v i)
def zmul (μ : (Poly K)) (T : ℕ) (u v : (SZ K)) : (SZ K) :=
  (List.range (u.length + v.length - 1)).map fun k =>
    (List.range (k + 1)).foldl (fun acc i => sadd T acc (smul' μ T (zget u i) (zget v (k - i)))) []

end GenericK

/-- **G2-E6.** A place witness over a fibre `π(x) = 0` of the curve with order basis `B`:
* `πIrr`: a certificate that the fibre polynomial `π` is irreducible (v2, review H-1: the place check
  certifies `π` itself, so S7 holds for every passing input);
* `μ` (monic, certified irreducible by `μIrr`): the residue field `ℚ(θ) = ℚ[z]/(μ)`;
* `α ∈ ℚ(θ)` with `π(α) = 0`; `x = α + c·tᵉ`, `c` invertible (`cinv`);
* `y = Σ_{i<N} ysᵢ tⁱ + t^N Z`: all `t^j`-coefficients (`j < M`) of `f(x(t), y)` vanish as
  polynomials in `Z`, and the `t^M`-coefficient `h(Z)` has the simple root `z0` (`h′(z0)·dinv = 1`);
* `unif`, `resgen`: coordinates (over `ℚ[x]`, in the basis `B`) of a uniformizer (order 1) and of
  an element with value `θ` at `t = 0`. -/
structure PlaceW where
  πIrr : IrrCert
  μ : PQ
  μIrr : IrrCert
  α : PQ
  e : ℕ
  c : PQ
  cinv : PQ
  ys : List PQ
  M : ℕ
  z0 : PQ
  dinv : PQ
  unif : List PQ
  resgen : List PQ
  πZ : Option Risch.NumField.ZCert := none
  μZ : Option Risch.NumField.ZCert := none
deriving Inhabited

/-- `x(t) = α + c tᵉ`, truncated at `T`. -/
def PlaceW.xs (w : PlaceW) (T : ℕ) : List PQ :=
  (List.range T).map fun k => (if k = 0 then w.α else 0) + (if k = w.e then w.c else 0)

/-- `G(t, Z) = f(x(t), Σ ysᵢ tⁱ + t^N Z)`, `t`-truncated at `T`. -/
def PlaceW.G (C : Curve) (w : PlaceW) (T : ℕ) : SZ :=
  let N := w.ys.length
  let yz : SZ := [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = N then 1 else 0]
  let xs := w.xs T
  (List.range (C.n + 1)).foldl (fun acc i =>
    let a := if i = C.n then (1 : PQ) else C.low.getD i 0
    let ypow := (List.range i).foldl (fun p _ => zmul w.μ T p yz) [[1]]
    zadd T acc (ypow.map fun s => smul' w.μ T (sevalQ w.μ T a xs) s)) []

/-- The expansion of an element with coordinates `u` (over `ℚ[x]`, basis `B`): numerator and
denominator series, `t`-truncated at `T` (the numerator uses the truncated `y`). -/
def PlaceW.elemSeries (C : Curve) (B : OrderBasis) (w : PlaceW) (T : ℕ) (u : List PQ) :
    List PQ × List PQ :=
  let n := C.n
  let xs := w.xs T
  let yser := (List.range T).map (lget w.ys)
  let ypow (i : ℕ) := (List.range i).foldl (fun p _ => smul' w.μ T p yser) [1]
  let numPoly : List PQ := (List.range n).foldl (fun acc j =>
    ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []
  let numS := (List.range n).foldl (fun acc i =>
    sadd T acc (smul' w.μ T (sevalQ w.μ T (lget numPoly i) xs) (ypow i))) []
  (numS, sevalQ w.μ T (denExcept B n n) xs)

section GenericK3
variable {K : Type} [Field K] [DecidableEq K]

/-- The `t`-order of a truncated series (`T` if all coefficients vanish mod `μ`). -/
def sord (μ : (Poly K)) (T : ℕ) (s : List (Poly K)) : ℕ :=
  ((List.range T).find? fun k => nred μ (lget s k) != 0).getD T

end GenericK3

/-- **G2-E6.** The place check. -/
def checkPlace (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW) : Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  checkIrrQZ π w.πIrr w.πZ && checkIrrQZ w.μ w.μIrr w.μZ && 1 ≤ w.e &&
  nred w.μ (sevalQ w.μ 1 π [w.α]).head! == 0 &&
  nred w.μ (w.c * w.cinv) == 1 &&
  N ≤ w.M &&
  (let G := w.G C T
   G.all (fun s => (List.range w.M).all fun j => nred w.μ (lget s j) == 0) &&
   (let hZ : List PQ := G.map fun s => lget s w.M
    let hv := (List.range hZ.length).foldl (fun (a : PQ) (i : ℕ) => a + lget hZ i * w.z0 ^ i) 0
    let hd := (List.range hZ.length).foldl (fun (a : PQ) (i : ℕ) => a + pC (i : ℚ) * lget hZ i * w.z0 ^ (i - 1)) 0
    nred w.μ hv == 0 && nred w.μ (hd * w.dinv) == 1)) &&
  -- uniformizer: ord = 1 (relative to the denominator), within the truncation
  (let (nu, de) := w.elemSeries C B T w.unif
   let o := sord w.μ T de
   o + 1 < N && sord w.μ T nu == o + 1) &&
  -- residue generator: value θ = z at t = 0
  (let (nu, de) := w.elemSeries C B T w.resgen
   let o := sord w.μ T de
   o < N && sord w.μ T nu ≥ o && nred w.μ (lget nu o - pX * lget de o) == 0)

/-! ## G2-E7: fibre witnesses -/

/-- **G2-E7.** All places over the irreducible `π(x)`: the place witnesses (each certifies `π`
irreducible, v2), and for each pair `i < j` the coordinates of an element in `Pᵢ` that is a unit
at `Pⱼ`. -/
structure FibreW where
  π : PQ
  places : List PlaceW
  sep : List (List PQ)
deriving Inhabited

/-- **G2-E7.** The fibre check: every place checks (including `π`'s irreducibility), `deg π ∣ deg μᵢ`,
`Σ eᵢ·(deg μᵢ / deg π) = n`, and the separating elements (one per pair `i < j`, in
lexicographic order): order `≥ 1` at `Pᵢ`, order `0` at `Pⱼ`. -/
def checkFibre (C : Curve) (B : OrderBasis) (fw : FibreW) : Bool :=
  let r := fw.places.length
  let dπ := fw.π.natDegree
  let pairs := (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)
  fw.places.all (fun w => checkPlace C B fw.π w && w.μ.natDegree % dπ == 0) &&
  (fw.places.map fun w => w.e * (w.μ.natDegree / dπ)).sum == C.n &&
  pairs.length == fw.sep.length &&
  (pairs.zip fw.sep).all fun ((i, j), u) =>
    let wi := fw.places.getD i default
    let wj := fw.places.getD j default
    let Ti := max (wi.M + 1) (wi.ys.length + 1)
    let Tj := max (wj.M + 1) (wj.ys.length + 1)
    let (ni, di) := wi.elemSeries C B Ti u
    let (nj, dj) := wj.elemSeries C B Tj u
    let oi := sord wi.μ Ti di
    let oj := sord wj.μ Tj dj
    oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi &&
    oj < wj.ys.length && sord wj.μ Tj nj == oj


section Places

open Polynomial

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- The Laurent series `α + c·tᵉ` over `ℚ(θ)`. -/
noncomputable def PlaceW.xSeries (w : PlaceW) : LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)) :=
  HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.α)) +
    PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.c)) * PowerSeries.X ^ w.e)

/-- The witnessed expansion: `x ↦ α + c tᵉ`, `y`'s first `N` coefficients are `ys`, and its
coefficient at `t^N` is the Hensel root `z0` (sign-off review L-2: this pins `ε` uniquely). -/
def IsExpansion {R : Type} [CommRing R] (w : PlaceW) (ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R)
    (ε : FF C →+* LaurentSeries R) : Prop :=
  ε (xF C) = HahnSeries.map w.xSeries ι.toRingHom ∧
    (∀ i < w.ys.length, (ε (yF C)).coeff (i : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly (lget w.ys i)))) ∧
    (ε (yF C)).coeff (w.ys.length : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly w.z0))

/-- The integral closure of `ℚ[x]` in the function field, as a ring. -/
noncomputable abbrev OC := integralClosure (Polynomial ℚ) (FF C)

/-- **G2-E8 (v2, review M-4).** `P` is the place of the expansion `ε`, with its valuation: for every
`k`, `z ∈ Pᵏ` iff `ε z = 0` or `ord_t ε(z) ≥ k`. (For `k = 1`: the zero locus.) -/
def IsPlaceValuation {R : Type} [CommRing R] (ε : FF C →+* LaurentSeries R) (P : Ideal (OC C)) :
    Prop :=
  ∀ (z : OC C) (k : ℕ), z ∈ P ^ k ↔ (ε z.1 = 0 ∨ (k : ℤ) ≤ (ε z.1).order)

end Places

end Risch.GC
