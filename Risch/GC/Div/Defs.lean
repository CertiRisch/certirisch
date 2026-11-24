import Risch.GC.Places.Fibre

/-!
# General curves: divisors and `Pic⁰`, the definitions (ADR 0029, stage G3a)

ADR 0029 (accepted 2026-11-14; `notes/decisions/0029-divisors-pic.md`), Appendix A, verbatim: the
definitions G3-D1–D11 (`phiInf`, places, divisors, `LSpace`, `PrincipalRel`, `Place.IsRational`,
`IsReducedAlong`; the witnessed side `PlaceIs`, `WSupp`, `Mults`, `wdivFun`; the `L(D)` check
`checkL` and its band functions; `basisL`) and G4-D12–D13 (`PCert`, `checkPrin`, `checkRed`, and
`aElem`, moved here from the statements' section). The statements D-S0–D-S9 are proved in
`Risch/GC/Div/`.
-/

namespace Risch.GC

open CompPoly IsDedekindDomain

/-! ## G3a: the Mathlib side -/

section Divisors

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

instance factAtInf : Fact (Irreducible C.atInf.toPolyK) := ⟨irreducible_atInf C⟩

instance instFractionOC : IsFractionRing (OC C) (FF C) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) (FF C)

/-- **G3-D1.** S5's isomorphism `FF C ≃ FF C.atInf` (`x ↦ 1/t`, `y ↦ w/t^E`), fixed. It is unique
(`phiInf_unique`): a ring hom out of `FF C` is determined by the images of `x` and `y`. -/
noncomputable def phiInf : FF C ≃+* FF C.atInf := Classical.choose (atInf_equiv (C := C))

/-- **G3-D2.** The places of `FF C`: the height-one primes of `OC C` (finite places) and those of
`OC C.atInf` over `t = 0` (infinite places). -/
def InfPlace : Type :=
  {w : HeightOneSpectrum (OC C.atInf) //
    algebraMap (Polynomial ℚ) (OC C.atInf) Polynomial.X ∈ w.asIdeal}

abbrev Place : Type := HeightOneSpectrum (OC C) ⊕ InfPlace C

/-- **G3-D2.** The valuation of `z` at a place (Mathlib's `HeightOneSpectrum.valuation`;
`v(z) = exp (-ord z)`); at an infinite place, through `phiInf`. -/
noncomputable def Place.val : Place C → FF C → WithZero (Multiplicative ℤ)
  | .inl v, z => v.valuation (FF C) z
  | .inr w, z => w.1.valuation (FF C.atInf) (phiInf C z)

/-- **G3-D3.** Divisors: finitely supported functions on the places. -/
abbrev Divisor : Type := Place C →₀ ℤ

/-- **G3-D4.** The Riemann–Roch space `L(D) = {z : ord_p z ≥ -D(p) for every place p}` (`0 ∈ L(D)`). -/
def LSpace (D : Divisor C) : Set (FF C) := {z | ∀ p, Place.val C p z ≤ WithZero.exp (D p)}

/-- **G3-D5.** `D = E + (a)`: `a ≠ 0` and `ord_p a = D(p) - E(p)` at every place. -/
def PrincipalRel (D E : Divisor C) (a : FF C) : Prop :=
  a ≠ 0 ∧ ∀ p, Place.val C p a = WithZero.exp (E p - D p)

/-- **G3-D6.** A place of degree 1: its residue field is `ℚ`. -/
def Place.IsRational : Place C → Prop
  | .inl v => ∀ z : OC C, ∃ q : ℚ, z - algebraMap (Polynomial ℚ) (OC C) (Polynomial.C q) ∈ v.asIdeal
  | .inr w => ∀ z : OC C.atInf, ∃ q : ℚ,
      z - algebraMap (Polynomial ℚ) (OC C.atInf) (Polynomial.C q) ∈ w.1.asIdeal

/-- **G3-D7.** Hess Def. 8.1 (p.437): `D` is maximally reduced along `A`: `D ≥ 0` and `L(D - A) = 0`.
Hess asks `dim(D − rA) = 0` for all `r ≥ 1`; that is equivalent, as `A ≥ 0` gives
`L(D − rA) ⊆ L(D − A)` (v2, review L-4). -/
def IsReducedAlong (A : Place C) (D : Divisor C) : Prop :=
  0 ≤ D ∧ LSpace C (D - Finsupp.single A 1) = {0}

end Divisors

/-! ## G3a: the witnessed side -/

section Witnessed

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **G3-D8.** `P` is the place of the witness `w`: some expansion with `w`'s data (S6) has
valuation `P` (S7). By S8/S9 each checked witness has exactly one such `P`. -/
def PlaceIs (w : PlaceW) (P : Ideal (OC C)) : Prop :=
  ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
    IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P

/-- **G3-D9.** A witnessed support: fibres over distinct irreducible `π` (finite), and the fibre of
`C.atInf` over `t`. Multiplicities, one per listed place. -/
structure WSupp where
  fins : List FibreW
  inf : FibreW
deriving Inhabited

structure Mults where
  fin : List (List ℤ)
  inf : List ℤ
deriving Inhabited

open Classical in
/-- **G3-D9.** The divisor a witnessed divisor denotes: at a place, the multiplicity of the listed
witness that it is (`PlaceIs`), and `0` at places not listed. -/
noncomputable def wdivFun (s : WSupp) (m : Mults) : Place C → ℤ
  | .inl v => (((s.fins.zip m.fin).flatMap fun fm => fm.1.places.zip fm.2).map
      fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum
  | .inr w => ((s.inf.places.zip m.inf).map
      fun wk => if PlaceIs C.atInf wk.1 w.1.asIdeal then wk.2 else 0).sum

end Witnessed

/-! ## G3b: the computable side -/

/-- `π^k` products over the listed fibres. -/
def piPow {K : Type} [Field K] [DecidableEq K] (ps : List (Poly K)) (ex : List ℕ) : Poly K := ((ps.zip ex).map fun pk => pk.1 ^ pk.2).prod

/-- Column `j` of a polynomial matrix (rows `k < n`). -/
def colN {K : Type} [Field K] [DecidableEq K] (N : Mat K) (n j : ℕ) : List (Poly K) := (List.range n).map fun k => mget N k j

/-- A truncated series' coefficient at an integer index (`0` below `0`). -/
def iget {K : Type} [Field K] [DecidableEq K] (s : List (Poly K)) (k : ℤ) : Poly K := if k < 0 then 0 else lget s k.toNat

/-- The `θ`-coordinates (length `deg μ`) of a residue. -/
def resCoords {K : Type} [Field K] [DecidableEq K] (μ a : Poly K) : List K := (List.range μ.natDegree).map fun i => (nred μ a).coeff i

/-- The power basis `1, y, …, y^{n-1}` as an order basis (a computation device only). -/
def powB (n : ℕ) : OrderBasis :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : PQ) else 0,
   List.replicate n 1⟩

/-- `powB` over `K` (ADR 0057 K0-2a; `powB` stays ℚ-only, as `pX`/`pC`/`ofList` do, since no argument
fixes `K`). -/
def powBK {K : Type} [Field K] [DecidableEq K] (n : ℕ) : OrderBasis K :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : Poly K) else 0,
   List.replicate n 1⟩

theorem powBK_rat (n : ℕ) : powBK (K := ℚ) n = powB n := rfl

/-- `L·Ψ = I` for `Ψ` given by its columns (`L` by rows): the band map is injective. -/
def leftInv {K : Type} [Field K] [DecidableEq K] (L : List (List K)) (cols : List (List K)) : Bool :=
  let c := cols.length
  L.length == c &&
  (List.range c).all fun a => (List.range c).all fun b =>
    (((L.getD a []).zip (cols.getD b [])).map fun p => p.1 * p.2).sum == if a = b then 1 else 0

/-- A witnessed support is well formed: the maximal order (S4) and the local order of `C.atInf` at
`t` (S9 v3, no `p = t` condition), every fibre checks (S8), the fibre polynomials are distinct, and
the fibre at infinity is over `t` (S9). -/
def checkSupp (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) : Bool :=
  let ps := s.fins.map (·.π)
  checkMax C B mc && checkMaxAt C.atInf Bi mci &&
  s.fins.all (checkFibre C B) && checkFibre C.atInf Bi s.inf && s.inf.π == pX &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j

/-- Multiplicities match the support's shape. -/
def checkMults (s : WSupp) (m : Mults) : Bool :=
  m.fin.length == s.fins.length &&
  (s.fins.zip m.fin).all (fun fm => fm.2.length == fm.1.places.length) &&
  m.inf.length == s.inf.places.length

/-- **G3-D10.** An `L(D)` certificate (witnesses only, rule 9c): `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ` with
`δ = Π πᵢ^dexpᵢ`; integers `dⱼ`; `N S = h δ I` with `h = Π πᵢ^hexpᵢ`; `g = Π πᵢ^gexpᵢ` covering
`D`'s positive part; left inverses `L` (one per fibre) and `Linf` of the band matrices. -/
structure LCert (K : Type := ℚ) [Zero K] where
  N : Mat K
  d : List ℤ
  S : Mat K
  dexp : List ℕ
  hexp : List ℕ
  gexp : List ℕ
  L : List (List (List K))
  Linf : List (List K)
deriving Inhabited

section Bands

variable (C : Curve) (B : OrderBasis)

/-- At a finite place `w` (multiplicity `m`) of a fibre: the numerator series of the element with
coordinates `u`, and the band start `lo = o - m`, where `o` is the order of the denominator
`(Π den) · δ` at `w`. Returns `(lo, numerator, ok)`, `ok` = exact orders and enough precision. -/
def finBand (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) : ℤ × List PQ × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let oD := sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T))
  let oδ := sord w.μ T (sevalQ w.μ T δ (w.xs T))
  let lo : ℤ := (oD + oδ : ℕ) - m
  (lo, (w.elemSeries C B T u).1, oD < T && oδ < T && lo + w.e ≤ N)

/-- K2 at a finite place: the numerator vanishes below the band (`ord vⱼ ≥ -m`). -/
def memFin (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) : Bool :=
  let (lo, num, ok) := finBand C B δ w m u
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

/-- The band entries (`θ`-coordinates of the `e` coefficients from `lo`) at a finite place. -/
def bandFin (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) : List ℚ :=
  let (lo, num, _) := finBand C B δ w m u
  (List.range w.e).flatMap fun r => resCoords w.μ (iget num (lo + r))

/-- `Ψ_π` by columns `(j, i)`, `i < deg π`: the bands of `xⁱ vⱼ` over the fibre's places. -/
def psiFin (N : Mat) (δ : PQ) (fw : FibreW) (ms : List ℤ) : List (List ℚ) :=
  (List.range C.n).flatMap fun j => (List.range fw.π.natDegree).map fun i =>
    (fw.places.zip ms).flatMap fun wm => bandFin C B δ wm.1 wm.2 ((colN N C.n j).map (pX ^ i * ·))

/-- At infinity: `φ(xᵈʲ vⱼ) = t^{-S} A'ⱼ(t, w) / Q̃(t)` with `Q = δ·Π den`, `Q̃` its reversal
(`Q̃(0) ≠ 0`), and `A'ⱼ` polynomial in `t, w` (coordinates over the power basis of `C.atInf`).
Returns `(S, [A'ⱼ])`. -/
def infCoords (N : Mat) (δ : PQ) (d : List ℤ) : ℤ × List (List PQ) :=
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
    (List.range n).map fun i => pX ^ (S - ss.getD j 0).toNat * recip (lget c i) (K - E * i))

/-- K2 and the band at an infinite place `w` (multiplicity `m`): `lo = e·S - m`. -/
def infBand (S : ℤ) (w : PlaceW) (m : ℤ) (a : List PQ) : ℤ × List PQ × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let lo : ℤ := w.e * S - m
  (lo, (w.elemSeries C.atInf (powB C.n) T a).1, lo + w.e ≤ N)

def memInf (S : ℤ) (w : PlaceW) (m : ℤ) (a : List PQ) : Bool :=
  let (lo, num, ok) := infBand C S w m a
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

def psiInf (S : ℤ) (As : List (List PQ)) (fw : FibreW) (ms : List ℤ) : List (List ℚ) :=
  As.map fun a => (fw.places.zip ms).flatMap fun wm =>
    let (lo, num, _) := infBand C S wm.1 wm.2 a
    (List.range wm.1.e).flatMap fun r => resCoords wm.1.μ (iget num (lo + r))

end Bands

/-- **G3-D10.** The `L(D)` check (Hess Thm 5.1 as a certificate; multiplications and comparisons):
the support and shapes; K4 `N S = h δ I`; K4g `gᵢ·e_P ≥ D(P)`; at each fibre K2 (membership) and
K5 (`L_π Ψ_π = I`); at infinity K2∞ and K6 (`L_∞ Ψ_∞ = I`). G2's `checkFibre` already checks
`Σ e·f = n` (K1; also implied by K5 with distinct places). `g` (K4g) is a proof-route witness: it
makes `z ∈ L(D) ⇒ g z ∈ O` global; D-S4 holds without it (a local argument at each prime). -/
def checkL (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (lc : LCert) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let r := s.fins.length
  let δ := piPow ps lc.dexp
  let h := piPow ps lc.hexp
  checkSupp C B mc Bi mci s && checkMults s m &&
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

section Basis

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- The certified elements `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ`. -/
noncomputable def vElem (B : OrderBasis) (s : WSupp) (lc : LCert) (j : ℕ) : FF C :=
  vecL B C (colN lc.N C.n j) /
    algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.dexp))

/-- The index set `{(j, i) : j < n, 0 ≤ i ≤ dⱼ}`. -/
abbrev LIdx (lc : LCert) : Type := Σ j : Fin C.n, Fin (lc.d.getD j 0 + 1).toNat

/-- **G3-D11.** The certified basis `{xⁱ vⱼ : 0 ≤ i ≤ dⱼ}` (Hess Thm 5.1). -/
noncomputable def basisL (B : OrderBasis) (s : WSupp) (lc : LCert) : LIdx C lc → FF C :=
  fun ji => xF C ^ (ji.2 : ℕ) * vElem C B s lc ji.1

end Basis

/-! ## G4: principal divisors and reduced representatives (computable side) -/

/-- **G4-D12.** A principal-divisor certificate: `a = δₐ⁻¹ Σ uₖ bₖ` and its inverse
`a⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` (both denominators over the listed fibres). -/
structure PCert (K : Type := ℚ) [Zero K] where
  u : List (Poly K)
  aexp : List ℕ
  u' : List (Poly K)
  aexp' : List ℕ
deriving Inhabited

/-- Coordinates of a product (structure constants of the checked basis, G1's `MaxCert.m`). -/
def prodCoords {K : Type} [Field K] [DecidableEq K] (n : ℕ) (mc : MaxCert K) (u v : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 mc i j k).sum

/-- The exact order of the element with coordinates `u` over denominator `δ` at a finite place:
`some (ord)` if the numerator's order is below the precision, else `none`. -/
def ordFin (C : Curve) (B : OrderBasis) (δ : PQ) (w : PlaceW) (u : List PQ) : Option ℤ :=
  let (lo, num, ok) := finBand C B δ w 0 u
  let N := w.ys.length
  let k := sord w.μ N num
  if ok && k < N then some ((k : ℤ) - lo) else none

/-- The exact order at an infinite place (`d = 0`, one element). -/
def ordInf (C : Curve) (B : OrderBasis) (δ : PQ) (w : PlaceW) (u : List PQ) : Option ℤ :=
  let (S, As) := infCoords C B (u.map fun c => [c]) δ [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let k := sord w.μ N num
  if k < N then some ((k : ℤ) - w.e * S) else none

/-- **G4-D12.** `D = E + (a)` checked place by place: `a · a⁻¹ = 1` (so `a` is a unit off the listed
fibres), and `ord_P a = D(P) - E(P)` exactly at every listed place, finite and infinite. -/
def checkPrin (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (mD mE : Mults) (pc : PCert) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSupp C B mc Bi mci s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

/-- Lower the multiplicity of one listed place by 1 (`A = (isInf, fibre, place)`). -/
def Mults.subA (m : Mults) (A : Bool × ℕ × ℕ) : Mults :=
  if A.1 then { m with inf := m.inf.modify A.2.2 (· - 1) }
  else { m with fin := m.fin.modify A.2.1 (·.modify A.2.2 (· - 1)) }

/-- The witness of the listed place `A`. -/
def WSupp.placeAt (s : WSupp) (A : Bool × ℕ × ℕ) : PlaceW :=
  if A.1 then s.inf.places.getD A.2.2 default else ((s.fins.getD A.2.1 default).places).getD A.2.2 default

/-- **G4-D13.** `D` is maximally reduced along the listed rational place `A`: all multiplicities
`≥ 0`, `A`'s residue field is `ℚ` (`deg μ = 1`), and an `L(D - A)` certificate with every `dⱼ < 0`
for `j < n`, read through `getD` (so `L(D - A) = 0`; v2, review M-2). -/
def checkRed (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert) : Bool :=
  m.fin.all (·.all (0 ≤ ·)) && m.inf.all (0 ≤ ·) &&
  (if A.1 then A.2.2 < s.inf.places.length
   else A.2.1 < s.fins.length && A.2.2 < ((s.fins.getD A.2.1 default).places).length) &&
  (s.placeAt A).μ.natDegree == 1 &&
  checkL C B mc Bi mci s (m.subA A) lc && (List.range C.n).all fun j => lc.d.getD j 0 < 0


section AElem

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- The element `a = δₐ⁻¹ Σ uₖ bₖ` of a principal-divisor certificate. -/
noncomputable def aElem (B : OrderBasis) (s : WSupp) (pc : PCert) : FF C :=
  vecL B C pc.u / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))

end AElem

end Risch.GC
