import Risch.GC.Div.Data
import Risch.GC.Places.NumPolyL
import Risch.GC.Places.Defs
import Risch.AlgC.Interfaces

/-!
# K0-2a: the witness-carrying checkers over a computable field `K` (ADR 0057, Appendix A.3–A.4)

ADR 0057 (signed off 2026-11-24, v3, K0-2a's scope), Appendix A, the definitions that carry
irreducibility witnesses: place, fibre and support witnesses over `K` with the witness type `W`
(`PlaceWK`, `FibreWK`, `WSuppK`, `SRepK`), and ADR 0025/0029's checkers over them
(`checkPlaceK` … `checkRedK`), which take an `IrrCertSystem K W` only (review M-2 (d)). ℚ's
`PlaceW`, `checkPlace` … `checkRed` stay as they are; `Risch.K0.Compat` converts and proves them
equal at `K = ℚ`, `S = irrQZ`. The bodies are `main`'s text under ADR 0057's fixed rewriting
(`~/scratch/adr57/gen/gen.py`): `PQ → Poly K`, `Mat → Mat K`, `pX/pC → pXK/pCK`, `List ℚ → List K`,
the witness structures with `K` and `W`, `checkIrrQZ … → S.check …`.
-/

namespace Risch.GC.K

open CompPoly
open Risch.AlgC (IrrCertSystem)

/-- **K0-E6 (G2-E6, generic).** A place witness over `K`: G2-E6's fields, with the two
irreducibility witnesses of type `W` (checked by an `IrrCertSystem K W`). ℚ's `PlaceW` keeps its
four fields `πIrr, πZ, μIrr, μZ` and converts (A.8). -/
structure PlaceWK (K : Type) [Zero K] (W : Type) where
  πIrr : W
  μ : Poly K
  μIrr : W
  α : Poly K
  e : ℕ
  c : Poly K
  cinv : Poly K
  ys : List (Poly K)
  M : ℕ
  z0 : Poly K
  dinv : Poly K
  unif : List (Poly K)
  resgen : List (Poly K)
deriving Inhabited

/-- **K0-E7 (G2-E7, generic).** -/
structure FibreWK (K : Type) [Zero K] (W : Type) where
  π : Poly K
  places : List (PlaceWK K W)
  sep : List (List (Poly K))
deriving Inhabited

/-- **K0-D9 (G3-D9, generic).** `Mults` has no field in it and is main's. -/
structure WSuppK (K : Type) [Zero K] (W : Type) where
  fins : List (FibreWK K W)
  inf : FibreWK K W
deriving Inhabited

/-- **K0-C0 (C0-D1, generic).** -/
structure SRepK (K : Type) [Zero K] (W : Type) where
  fin : List (Option (List (PlaceWK K W)))
  inf : Option (List (PlaceWK K W))
deriving Inhabited

section GenericK
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- `x(t) = α + c tᵉ`, truncated at `T`. -/
def PlaceWK.xs (w : (PlaceWK K W)) (T : ℕ) : List (Poly K) :=
  (List.range T).map fun k => (if k = 0 then w.α else 0) + (if k = w.e then w.c else 0)

/-- `G(t, Z) = f(x(t), Σ ysᵢ tⁱ + t^N Z)`, `t`-truncated at `T`. -/
def PlaceWK.G (C : (Curve K)) (w : (PlaceWK K W)) (T : ℕ) : (SZ K) :=
  let N := w.ys.length
  let yz : (SZ K) := [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = N then 1 else 0]
  let xs := w.xs T
  (List.range (C.n + 1)).foldl (fun acc i =>
    let a := if i = C.n then (1 : (Poly K)) else C.low.getD i 0
    let ypow := (List.range i).foldl (fun p _ => zmul w.μ T p yz) [[1]]
    zadd T acc (ypow.map fun s => smul' w.μ T (sevalQ w.μ T a xs) s)) []

/-- The expansion of an element with coordinates `u` (over `K[x]`, basis `B`): numerator and
denominator series, `t`-truncated at `T` (the numerator uses the truncated `y`). -/
def PlaceWK.elemSeries (C : (Curve K)) (B : (OrderBasis K)) (w : (PlaceWK K W)) (T : ℕ) (u : List (Poly K)) :
    List (Poly K) × List (Poly K) :=
  let n := C.n
  let xs := w.xs T
  let yser := (List.range T).map (lget w.ys)
  let ypow (i : ℕ) := (List.range i).foldl (fun p _ => smul' w.μ T p yser) [1]
  let numPoly : List (Poly K) := (List.range n).foldl (fun acc j =>
    ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []
  let numS := (List.range n).foldl (fun acc i =>
    sadd T acc (smul' w.μ T (sevalQ w.μ T (lget numPoly i) xs) (ypow i))) []
  (numS, sevalQ w.μ T (denExcept B n n) xs)

/-- **G2-E6 (generic; ADR 0057 amendment A, signed off 2026-11-24).** The place check over `K`. The
first conjunct (amendment A) requires `π` and `μ` monic: `IrrCertSystem` (ADR 0052 B-D1) promises
only irreducibility, and the place proofs need monicity, which ℚ's `checkIrrQZ` gives itself. -/
def checkPlaceK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (π : (Poly K)) (w : (PlaceWK K W)) : Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  π.leadingCoeff == 1 && w.μ.leadingCoeff == 1 &&
  S.check π w.πIrr && S.check w.μ w.μIrr && 1 ≤ w.e &&
  nred w.μ (sevalQ w.μ 1 π [w.α]).head! == 0 &&
  nred w.μ (w.c * w.cinv) == 1 &&
  N ≤ w.M &&
  (let G := w.G C T
   G.all (fun s => (List.range w.M).all fun j => nred w.μ (lget s j) == 0) &&
   (let hZ : List (Poly K) := G.map fun s => lget s w.M
    let hv := (List.range hZ.length).foldl (fun (a : (Poly K)) (i : ℕ) => a + lget hZ i * w.z0 ^ i) 0
    let hd := (List.range hZ.length).foldl (fun (a : (Poly K)) (i : ℕ) => a + pCK (i : K) * lget hZ i * w.z0 ^ (i - 1)) 0
    nred w.μ hv == 0 && nred w.μ (hd * w.dinv) == 1)) &&
  -- uniformizer: ord = 1 (relative to the denominator), within the truncation
  (let (nu, de) := w.elemSeries C B T w.unif
   let o := sord w.μ T de
   o + 1 < N && sord w.μ T nu == o + 1) &&
  -- residue generator: value θ = z at t = 0
  (let (nu, de) := w.elemSeries C B T w.resgen
   let o := sord w.μ T de
   o < N && sord w.μ T nu ≥ o && nred w.μ (lget nu o - pXK * lget de o) == 0)

/-- **G2-E7.** The fibre check: every place checks (including `π`'s irreducibility), `deg π ∣ deg μᵢ`,
`Σ eᵢ·(deg μᵢ / deg π) = n`, and the separating elements (one per pair `i < j`, in
lexicographic order): order `≥ 1` at `Pᵢ`, order `0` at `Pⱼ`. -/
def checkFibreK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (fw : (FibreWK K W)) : Bool :=
  let r := fw.places.length
  let dπ := fw.π.natDegree
  let pairs := (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)
  fw.places.all (fun w => checkPlaceK S C B fw.π w && w.μ.natDegree % dπ == 0) &&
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

/-- A witnessed support is well formed: the maximal order (S4) and the local order of `C.atInf` at
`t` (S9 v3, no `p = t` condition), every fibre checks (S8), the fibre polynomials are distinct, and
the fibre at infinity is over `t` (S9). -/
def checkSuppK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) : Bool :=
  let ps := s.fins.map (·.π)
  checkMax C B mc && checkMaxAt C.atInf Bi mci &&
  s.fins.all (checkFibreK S C B) && checkFibreK S C.atInf Bi s.inf && s.inf.π == pXK &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j

/-- Multiplicities match the support's shape. -/
def checkMults (s : (WSuppK K W)) (m : Mults) : Bool :=
  m.fin.length == s.fins.length &&
  (s.fins.zip m.fin).all (fun fm => fm.2.length == fm.1.places.length) &&
  m.inf.length == s.inf.places.length

section Bands
variable (C : Curve K) (B : OrderBasis K)

/-- At a finite place `w` (multiplicity `m`) of a fibre: the numerator series of the element with
coordinates `u`, and the band start `lo = o - m`, where `o` is the order of the denominator
`(Π den) · δ` at `w`. Returns `(lo, numerator, ok)`, `ok` = exact orders and enough precision. -/
def finBand (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) : ℤ × List (Poly K) × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let oD := sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T))
  let oδ := sord w.μ T (sevalQ w.μ T δ (w.xs T))
  let lo : ℤ := (oD + oδ : ℕ) - m
  (lo, (w.elemSeries C B T u).1, oD < T && oδ < T && lo + w.e ≤ N)

/-- K2 at a finite place: the numerator vanishes below the band (`ord vⱼ ≥ -m`). -/
def memFin (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) : Bool :=
  let (lo, num, ok) := finBand C B δ w m u
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

/-- The band entries (`θ`-coordinates of the `e` coefficients from `lo`) at a finite place. -/
def bandFin (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) : List K :=
  let (lo, num, _) := finBand C B δ w m u
  (List.range w.e).flatMap fun r => resCoords w.μ (iget num (lo + r))

/-- `Ψ_π` by columns `(j, i)`, `i < deg π`: the bands of `xⁱ vⱼ` over the fibre's places. -/
def psiFin (N : (Mat K)) (δ : (Poly K)) (fw : (FibreWK K W)) (ms : List ℤ) : List (List K) :=
  (List.range C.n).flatMap fun j => (List.range fw.π.natDegree).map fun i =>
    (fw.places.zip ms).flatMap fun wm => bandFin C B δ wm.1 wm.2 ((colN N C.n j).map (pXK ^ i * ·))

/-- At infinity: `φ(xᵈʲ vⱼ) = t^{-S} A'ⱼ(t, w) / Q̃(t)` with `Q = δ·Π den`, `Q̃` its reversal
(`Q̃(0) ≠ 0`), and `A'ⱼ` polynomial in `t, w` (coordinates over the power basis of `C.atInf`).
Returns `(S, [A'ⱼ])`. -/
def infCoords (N : (Mat K)) (δ : (Poly K)) (d : List ℤ) : ℤ × List (List (Poly K)) :=
  let n := C.n
  let E := C.infExp
  let Q := δ * denExcept B n n
  let cs := (List.range n).map fun j => numPolyL B n (colN N n j)
  let Ks := cs.map fun c => (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0
  let ss : List ℤ := (List.range n).map fun j => (Ks.getD j 0 : ℤ) + d.getD j 0 - Q.natDegree
  let S := ss.foldl max (ss.getD 0 0)
  (S, (List.range n).map fun j =>
    let c := cs.getD j []
    let K := Ks.getD j 0
    (List.range n).map fun i => pXK ^ (S - ss.getD j 0).toNat * recip (lget c i) (K - E * i))

/-- K2 and the band at an infinite place `w` (multiplicity `m`): `lo = e·S - m`. -/
def infBand (S : ℤ) (w : (PlaceWK K W)) (m : ℤ) (a : List (Poly K)) : ℤ × List (Poly K) × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let lo : ℤ := w.e * S - m
  (lo, (w.elemSeries C.atInf (powBK C.n) T a).1, lo + w.e ≤ N)

def memInf (S : ℤ) (w : (PlaceWK K W)) (m : ℤ) (a : List (Poly K)) : Bool :=
  let (lo, num, ok) := infBand C S w m a
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

def psiInf (S : ℤ) (As : List (List (Poly K))) (fw : (FibreWK K W)) (ms : List ℤ) : List (List K) :=
  As.map fun a => (fw.places.zip ms).flatMap fun wm =>
    let (lo, num, _) := infBand C S wm.1 wm.2 a
    (List.range wm.1.e).flatMap fun r => resCoords wm.1.μ (iget num (lo + r))

end Bands

/-- **G3-D10.** The `L(D)` check (Hess Thm 5.1 as a certificate; multiplications and comparisons):
the support and shapes; K4 `N S = h δ I`; K4g `gᵢ·e_P ≥ D(P)`; at each fibre K2 (membership) and
K5 (`L_π Ψ_π = I`); at infinity K2∞ and K6 (`L_∞ Ψ_∞ = I`). G2's `checkFibreK` already checks
`Σ e·f = n` (K1; also implied by K5 with distinct places). `g` (K4g) is a proof-route witness: it
makes `z ∈ L(D) ⇒ g z ∈ O` global; D-S4 holds without it (a local argument at each prime). -/
def checkLK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) (m : Mults) (lc : (LCert K)) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let r := s.fins.length
  let δ := piPow ps lc.dexp
  let h := piPow ps lc.hexp
  checkSuppK S C B mc Bi mci s && checkMults s m &&
  lc.N.length == n && lc.N.all (·.length == n) && lc.S.length == n && lc.S.all (·.length == n) &&
  lc.d.length == n && lc.dexp.length == r && lc.hexp.length == r && lc.gexp.length == r &&
  lc.L.length == r &&
  -- K4
  meq (mmul lc.N lc.S n n n) ((mid n).map (·.map (h * δ * ·))) n n &&
  -- K4g
  ((s.fins.zip m.fin).zip lc.gexp).all (fun fmg => (fmg.1.1.places.zip fmg.1.2).all
    fun wm => wm.2 ≤ (fmg.2 * wm.1.e : ℕ)) &&
  -- K2, K5 at each fibre
  ((s.fins.zip m.fin).zip lc.L).all (fun fmL =>
    let fw := fmL.1.1
    let ms := fmL.1.2
    (fw.places.zip ms).all (fun wm => (List.range n).all fun j => memFin C B δ wm.1 wm.2 (colN lc.N n j)) &&
    leftInv fmL.2 (psiFin C B lc.N δ fw ms)) &&
  -- K2∞, K6
  (let (S, As) := infCoords C B lc.N δ lc.d
   (s.inf.places.zip m.inf).all (fun wm => As.all fun a => memInf C S wm.1 wm.2 a) &&
   leftInv lc.Linf (psiInf C S As s.inf m.inf))

/-- The exact order of the element with coordinates `u` over denominator `δ` at a finite place:
`some (ord)` if the numerator's order is below the precision, else `none`. -/
def ordFin (C : (Curve K)) (B : (OrderBasis K)) (δ : (Poly K)) (w : (PlaceWK K W)) (u : List (Poly K)) : Option ℤ :=
  let (lo, num, ok) := finBand C B δ w 0 u
  let N := w.ys.length
  let k := sord w.μ N num
  if ok && k < N then some ((k : ℤ) - lo) else none

/-- The exact order at an infinite place (`d = 0`, one element). -/
def ordInf (C : (Curve K)) (B : (OrderBasis K)) (δ : (Poly K)) (w : (PlaceWK K W)) (u : List (Poly K)) : Option ℤ :=
  let (S, As) := infCoords C B (u.map fun c => [c]) δ [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powBK C.n) T (As.getD 0 [])).1
  let k := sord w.μ N num
  if k < N then some ((k : ℤ) - w.e * S) else none

/-- **G4-D12.** `D = E + (a)` checked place by place: `a · a⁻¹ = 1` (so `a` is a unit off the listed
fibres), and `ord_P a = D(P) - E(P)` exactly at every listed place, finite and infinite. -/
def checkPrinK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) (mD mE : Mults) (pc : (PCert K)) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSuppK S C B mc Bi mci s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

/-- The witness of the listed place `A`. -/
def WSuppK.placeAt (s : (WSuppK K W)) (A : Bool × ℕ × ℕ) : (PlaceWK K W) :=
  if A.1 then s.inf.places.getD A.2.2 default else ((s.fins.getD A.2.1 default).places).getD A.2.2 default

/-- **G4-D13.** `D` is maximally reduced along the listed rational place `A`: all multiplicities
`≥ 0`, `A`'s residue field is `K` (`deg μ = 1`), and an `L(D - A)` certificate with every `dⱼ < 0`
for `j < n`, read through `getD` (so `L(D - A) = 0`; v2, review M-2). -/
def checkRedK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) (m : Mults) (A : Bool × ℕ × ℕ) (lc : (LCert K)) : Bool :=
  m.fin.all (·.all (0 ≤ ·)) && m.inf.all (0 ≤ ·) &&
  (if A.1 then A.2.2 < s.inf.places.length
   else A.2.1 < s.fins.length && A.2.2 < ((s.fins.getD A.2.1 default).places).length) &&
  (s.placeAt A).μ.natDegree == 1 &&
  checkLK S C B mc Bi mci s (m.subA A) lc && (List.range C.n).all fun j => lc.d.getD j 0 < 0

/-- **C0-D1.** A fibre with its place witnesses replaced; `π` and `sep` kept. -/
def repFibre (fw : (FibreWK K W)) : Option (List (PlaceWK K W)) → (FibreWK K W)
  | none => fw
  | some ps => ⟨fw.π, ps, fw.sep⟩

/-- **C0-D1.** A support with the replacement applied fibre by fibre (the `i`-th finite fibre
takes `r.fin`'s `i`-th entry; missing entries are `none`). -/
def repS (s : (WSuppK K W)) (r : (SRepK K W)) : (WSuppK K W) :=
  ⟨s.fins.mapIdx fun i fw => repFibre fw (r.fin.getD i none), repFibre s.inf r.inf⟩

/-- **G5-D6 (amended, review L-3).** The old fibres the replacement touches pass `checkFibreK`
(finite ones over `B`, the one at infinity over `Bi`). -/
def checkRepOldK (S : IrrCertSystem K W) (C : (Curve K)) (B Bi : (OrderBasis K)) (s : (WSuppK K W)) (r : (SRepK K W)) : Bool :=
  ((List.range s.fins.length).all fun i =>
    (r.fin.getD i none).isNone || checkFibreK S C B (s.fins.getD i default)) &&
  (r.inf.isNone || checkFibreK S C.atInf Bi s.inf)

/-- **C4-D1.** Every place witness of `s`, finite and at infinity, has at least `N₀` coefficients
of `y`. -/
def precAtLeast (s : (WSuppK K W)) (N₀ : ℕ) : Bool :=
  s.fins.all (fun fw => fw.places.all fun w => N₀ ≤ w.ys.length) &&
  s.inf.places.all fun w => N₀ ≤ w.ys.length


/-- **G5-D1.** `C` is `yⁿ − f(x)`: `low = [−f, 0, …, 0]`. Returns `f`. -/
def superF (C : (Curve K)) : Option (Poly K) :=
  if C.Valid && (C.low.drop 1).all (· == 0) then some (-(C.low.getD 0 0)) else none

end GenericK

end Risch.GC.K
