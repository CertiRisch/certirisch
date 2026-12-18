import Risch.GC.C6a.ResDivSpec
import Risch.GC.C4b.Iff
import Risch.GC.C5c.Genus0
import Risch.GC.C2.ToB
import Risch.AlgC.M4.P8.RbBranchP
import Risch.AlgC.M4.P6.PrinSpecP
import Risch.GC.R2InfFacts

/-!
# ADR 0065 C6c-1+2: the genus-0 run end to end (statement draft v1, 2026-12-17, for the lead's sign-off)

Design: ADR 0065 §28 (signed off §28.6), with §5 (the scope), §20.5 (D-CG-2: at genus 0 any nonzero vector of
`L(E)`), §21.4 (the genus-0 corollary, D-CG-3 (iii)).

**Departure from D-C6c-1 (adjusted by the lead's brief):** C6c-2 also carries the **log-part assembly from principal
witnesses** (the blocks into `AlgAntider2`, the remainder, the residue-free tail), which §28.3 put in C6c-5: the
genus-0 run needs it. C6c-5 keeps the degree gate's proof (but see S9 below: genus-0 completeness needs it here),
torsion, and `φ` for `N·D` at `N > 1`.

Contents (the signed draft's definitions, §28.9, with D-C6c12-4's refusals in `integrateMC0`; the theorems are in
the sibling modules):

**C6c-1**
* D1 `SC` (§5's scope; `den ≠ 0` is part of `Valid`).
* D2 `yCoordsC`, `gC` (the integrand on `B`); S1 `gC_val`.
* D3 `antiCoordsC`, `aeltOfB`, `residueFreeC` (C4b's computable antiderivative, P5's `antiP` on `B`);
  `aeltVal0`, `gF` (values in `FF C`); S2 `residueFreeC_deriv` (sound), S3 `residueFreeC_complete` (C4b-S3).
* routing (zero residues ↦ C4b, all rational ↦ ℚ log part, else the `Kᵢ` log part) in D9 `integrateMC0`.

**C6c-2**
* D4 `condFinC`, `condInfC`, `unkC`, `boundC`, `invOfC`, D5 `prinOfC` (generic over `K`: class C's `prinOfP` on `B`'s
  coordinates); S4 `prinOfC_check`, S5 `prinOfC_sound`.
* D6 `precC` (the precision condition), `precNC` (the precision the run asks for, from `vpi`), `liftW1`, `liftWN`,
  `liftSuppC` (Newton steps on the place witnesses); S6 `prinOfC_complete`, S7 `liftSuppC_spec`, S8 `precC_liftSuppC`.
* S9 `degWK_resDiv_eq_zero` (R-C6c-2, needed by genus-0 completeness; §28 assigned it to C6c-5).
* D7 `rbFactorC0`, `rbAtC0`, `logBlocksC0`, `rbBranchC0`, `ratBranchC0` (the log part at `N = 1`).
* D8 `genusMC`, `CG5C` (known debt 51 as a hypothesis); D9 `integrateMC0` (the partial genus-0 run).
* S10 `integrateMC0_holds` (soundness of `integral`), S11 `integrateMC0_refused` (refusals: only `outOfScope`, only
  off `SC ∧ g = 0`), S12 `integral_of_genus0_MC0` (completeness at genus 0, under `CG5C`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC6c (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

/-! ## C6c-1 -/

/-- **C6c-1-D1. The scope `SC`** (ADR 0065 §5; decision 4: absolute irreducibility as a mathematical property).
`Valid` already contains `den ≠ 0`, so §5's middle conjunct is not repeated. -/
def SC (inp : AlgInput) : Prop := inp.Valid ∧ AbsIrr inp.C

/-- **C6c-1-D2a.** `y`'s coordinates on `B` (Cramer on `Nmᵀ`, as C3's `coord`):
`c_k = d_k·det(Nmᵀ, column k := e₁)/det Nmᵀ` (`y ∈ O`, so each is a polynomial under `checkMax`). -/
def yCoordsC (n : ℕ) (B : OrderBasis) : List PQ :=
  let e1 : List PQ := (List.range n).map fun l => if l = 1 then 1 else 0
  (List.range n).map fun k =>
    lget B.den k * mdet (M4.P3.colReplV (C3.nmT B n) n k e1) n / mdet (C3.nmT B n) n

/-- **C6c-1-D2b. The integrand on `B`** (class P's `gP` with C2's `toB`): `Σᵢ (yreduce num)ᵢ·yⁱ` in `B`'s
coordinates (`toB` with `θ = y`), over `den`. -/
def gC (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) : BElt :=
  ⟨C2.toB inp.C.n mc (yCoordsC inp.C.n B) (yreduce inp.C.n inp.C.low inp.num), inp.den⟩

/-- The integrand `(Σᵢ numᵢ yⁱ)/den` in `FF C`. -/
noncomputable def gF (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] : FF inp.C :=
  (∑ i ∈ Finset.range inp.num.length,
      algebraMap (Polynomial ℚ) (FF inp.C) (tp (inp.num.getD i 0)) * yF inp.C ^ i) /
    algebraMap (Polynomial ℚ) (FF inp.C) (tp inp.den)


/-- **C6c-1-D3a.** P5's `antiNsP` on `B`: `h + h.d·Σₜ [jₜ = k]·cₜ·x^{iₜ}` per coordinate `k`, over `h.d`
(`us` = C4b's unknowns `(i, j)`, `cs` = `sysC`'s solution). -/
def antiCoordsC (n : ℕ) (h : BElt) (us : List (ℕ × ℕ)) (cs : List ℚ) : BElt :=
  ⟨(List.range n).map fun k => lget h.c k + h.d * ((List.range us.length).map fun t =>
      if (us.getD t (0, 0)).2 = k then pC (cs.getD t 0) * pX ^ (us.getD t (0, 0)).1 else 0).sum, h.d⟩

/-- **C6c-1-D3b.** A `BElt` on `B` as an `AElt` on the power basis: `Σₖ eₖ Bₖ / e.d = numPolyL(e)/(e.d·Πₖ dₖ)`. -/
def aeltOfB (n : ℕ) (B : OrderBasis) (e : BElt) : AElt :=
  M1.bAElt n ⟨numPolyL B n e.c, e.d * denExcept B n n⟩

/-- **C6c-1-D3c. The residue-free branch** (P5's `residueFreeP` on `B`): Hermite (`hermC`) on `gC`, C4b's system
`sysC` on the remainder; a solution gives `h + Σ c_{ij} xⁱ Bⱼ`, an inconsistency `notElementary`. -/
def residueFreeC (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (δ : List ℤ) : AlgResult2 inp :=
  let hw := C3.hermC inp.C B (gC inp B mc)
  match C4b.sysC inp.C.n (C3.derivC inp.C B) hw.r δ with
  | (.sol cs, us) => .integral ⟨aeltOfB inp.C.n B (antiCoordsC inp.C.n hw.h us cs), []⟩
  | (.incons _, _) => .notElementary

/-- A row (a polynomial in `x` with coefficients in `ℚ[z]`) at `z = 0`. -/
noncomputable def rowAt0 (a : List PQ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range a.length, Polynomial.C ((tp (a.getD j 0)).eval 0) * Polynomial.X ^ j

/-- An `AElt` read at `z = 0`, in `FF C` (the value of an answer's `v` when the answer has no blocks). -/
noncomputable def aeltVal0 (C : Curve) [Fact (Irreducible C.toPolyK)] (e : AElt) : FF C :=
  (∑ i ∈ Finset.range e.num.length, algebraMap (Polynomial ℚ) (FF C) (rowAt0 (e.num.getD i [])) * yF C ^ i) /
    algebraMap (Polynomial ℚ) (FF C) (rowAt0 e.den)



/-! ## C6c-2: computable Riemann–Roch vectors (`prinOfC`), generic over `K` -/

section Prin

-- No `CharZero` on the definitions: D-C6c-3 reuses `prinOfC` over `𝔽_q` (C6c-3). The statements below add it.
variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **C6c-2-D4a. The conditions at a finite place** `w` (multiplicity `m`): `ord_w(u/δ) ≥ m` for `u = Σⱼ uⱼ Bⱼ`, i.e.
the numerator series vanishes below `lo = ord(Π den) + ord δ + m` (`finBand` at `−m`); the `θ`-coordinates of those
coefficients. Linear in `u`; the number of rows does not depend on `u`. -/
def condFinC (C : Curve K) (B : OrderBasis K) (δ : Poly K) (w : Risch.GC.K.PlaceWK K W) (m : ℤ)
    (u : List (Poly K)) : List K :=
  let b := Risch.GC.K.finBand C B δ w (-m) u
  (List.range b.1.toNat).flatMap fun k => resCoords w.μ (lget b.2.1 k)

/-- All finite conditions, in `condAllK`'s order (fibre, then place). -/
def condAllC (C : Curve K) (B : OrderBasis K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (δ : Poly K)
    (u : List (Poly K)) : List K :=
  (s.fins.zip m.fin).flatMap fun fd => (fd.1.places.zip fd.2).flatMap fun wd => condFinC C B δ wd.1 wd.2 u

/-- `t^M·φ(u)` on the basis at infinity `Bi`: `j ↦ t^{M−δⱼ}·uⱼ(1/t)`, since `Biⱼ = t^{δⱼ}·φ(Bⱼ)` (`deltaRelJ`, the
accepted `δ`). -/
def uStarC (n M : ℕ) (δs : List ℤ) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun j => recip (lget u j) (((M : ℤ) - δs.getD j 0).toNat)

/-- At a place `w` of `D = C.atInf`: the numerator series of `v` (on `Bi`) vanishes below `ord(Π Bi.den) + lo`. -/
def condAtInfC (D : Curve K) (Bi : OrderBasis K) (w : Risch.GC.K.PlaceWK K W) (lo : ℤ) (v : List (Poly K)) :
    List K :=
  let T := max (w.M + 1) (w.ys.length + 1)
  let ns := w.elemSeries D Bi T v
  (List.range (((sord w.μ T ns.2 : ℕ) : ℤ) + lo).toNat).flatMap fun k => resCoords w.μ (lget ns.1 k)

/-- **C6c-2-D4b. The conditions at infinity:** `ord_w(u/δ) ≥ m_w`, i.e. `ord_w(t^M φ(u)) ≥ e_w·(M − deg δ) + m_w`. -/
def condInfC (C : Curve K) (Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ)
    (u : List (Poly K)) : List K :=
  (s.inf.places.zip m.inf).flatMap fun wm =>
    condAtInfC C.atInf Bi wm.1 ((wm.1.e : ℤ) * ((M : ℤ) - dδ) + wm.2) (uStarC C.n M δs u)

/-- **C6c-2-D4c. The unknowns** `xˡ·Bⱼ`, `l ≤ M − δⱼ` (`(j, l)`, read by `monoUK n j l`). -/
def unkC (n M : ℕ) (δs : List ℤ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range (((M : ℤ) - δs.getD j 0 + 1).toNat)).map fun l => (j, l)

/-- **C6c-2-D4d. The degree bound** `M = deg δ − min(0, min m_∞)`: for `a` with `ord a ≥ m`, `t^M φ(δa)` is integral at
infinity (`e_w ≥ 1`), so `deg uⱼ ≤ M − δⱼ` on a basis normal at infinity. -/
def boundC (dδ : ℕ) (m : Mults) : ℕ := ((dδ : ℤ) - M4.P6.minInfP m).toNat

/-- **C6c-2-D4e. The inverse's coordinates** `u′` (of `δ′·a⁻¹`), solved over `K` on `mc` within `us′`. -/
def invOfC (C : Curve K) (mc : MaxCert K) (u : List (Poly K)) (δ δ' : Poly K) (us' : List (ℕ × ℕ)) :
    Option (List (Poly K)) :=
  let n := C.n
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n mc u (M2.monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') mc.one
  let D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match Risch.Linear.solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (M2.combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)

/-- **C6c-2-D5 `prinOfC`** (class C's `prinOfP`; D-C6c-3: a checked witness). A principal certificate for
`wdiv s m` on `B`'s coordinates: `a = u/δ`, `δ = Π πₖ^{Aₖ}` (`clearExpK`); unknowns `unkC`; finite conditions
`condAllC`, conditions at infinity `condInfC` on `Bi` (the accepted `Bi`, `δs`); a nonzero `kernelF` vector gives `u`;
the inverse by `invOfC`; it answers only if `checkPrinRest` (G4a's checker, unchanged) passes against the zero
divisor on `B`, `mc` (the self-check). Every input of the system is computed from the curve, the accepted bases, the
support and the multiplicities (rule 9c). -/
def prinOfC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundC δ.natDegree m
  let us := unkC n M δs
  let col : ℕ × ℕ → List K := fun c =>
    condAllC C B s m δ (M2.monoUK n c.1 c.2) ++ condInfC C Bi δs s m M δ.natDegree (M2.monoUK n c.1 c.2)
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfC C mc u δ δ' (unkC n (boundC δ'.natDegree (M1.negM m)) δs) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc then some pc else none

/-- **C6c-2-S4 `prinOfC_check`** (raw): an answer passes the self-check. -/
theorem prinOfC_check (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δs : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (pc : PCert K) (h : prinOfC C B mc Bi δs s m = some pc) :
    Risch.GC.K.checkPrinRest C B mc s m (M2.zeroOnK s) pc = true := by
  unfold prinOfC at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split_ifs at h with hc
      cases h
      exact hc

/-- **C6c-2-S5 `prinOfC_sound`.** On a support with `SuppFacts` (with `B`, `mc` the support's finite basis), an
answer is a principal certificate: `wdiv s m = div (aElem …)` (G4a's `prin_sound_of`). -/
theorem prinOfC_sound (S : IrrCertSystem K W) [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Algebra.IsSeparable (RatFunc K) (FF C)] (B : OrderBasis K) (mc : MaxCert K) (Bi Bs : OrderBasis K)
    (mcs : MaxCert K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (pc : PCert K)
    (h : prinOfC C B mc Bi δs s m = some pc) :
    ∃ D E : Risch.GC.K.Divisor C, ⇑D = Risch.GC.K.wdivFun C s m ∧ ⇑E = Risch.GC.K.wdivFun C s (M2.zeroOnK s) ∧
      Risch.GC.K.PrincipalRel C D E (Risch.GC.K.aElem C B s pc) :=
  Risch.GC.K.prin_sound_of C B mc Bs mcs s m (M2.zeroOnK s) pc hs (prinOfC_check C B mc Bi δs s m pc h)

/-- The largest degree `max_i (deg (numPolyL u)ᵢ + E·i)` over the unknown space `unkC n M δs` (a bound for
`infCoords`' `K₀`, hence for `ordInf`'s reading). -/
def kMaxC (C : Curve K) (B : OrderBasis K) (δs : List ℤ) (M : ℕ) : ℕ :=
  let n := C.n
  (List.range n).foldl (fun a i => max a ((List.range n).foldl (fun b j =>
    max b (((M : ℤ) - δs.getD j 0).toNat + (denExcept B n j).natDegree + (lget (B.num.getD j []) i).natDegree)) 0 +
      C.infExp * i)) 0

/-- **C6c-2-D6a. The precision condition** (P6's `precPP` for class C): at every listed finite place the band of
`condFinC` and `ordFin`'s reading lie within the expansion (`finBand`'s `ok` at `−m_w` and at `0`); at every place at
infinity the denominator's order is below the truncation, the band of `condInfC` lies within `#ys`, and `ordInf`'s
reading (bounded through `kMaxC`) is below `#ys`. -/
def precC (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Bool :=
  let δ := piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2)
  let M := boundC δ.natDegree m
  let Q := δ * denExcept B C.n C.n
  ((s.fins.zip m.fin).all fun fd => (fd.1.places.zip fd.2).all fun wd =>
    (Risch.GC.K.finBand C B δ wd.1 (-wd.2) []).2.2 && (Risch.GC.K.finBand C B δ wd.1 0 []).2.2) &&
  (s.inf.places.zip m.inf).all fun wm =>
    let T := max (wm.1.M + 1) (wm.1.ys.length + 1)
    let o := sord wm.1.μ T (wm.1.elemSeries C.atInf Bi T []).2
    decide (o < T) &&
    decide ((o : ℤ) + wm.1.e * ((M : ℤ) - δ.natDegree) + wm.2 ≤ wm.1.ys.length) &&
    decide ((wm.1.e : ℤ) * ((kMaxC C B δs M : ℤ) - Q.natDegree) + wm.2 < wm.1.ys.length)

/-- **C6c-2-D6b. The precision the run asks for** (P8's `precNPK` for class C), from exact polynomial data (`vpi`),
not from the truncated series, so it does not depend on the support's current precision. -/
def precNC (C : Curve K) (B Bi : OrderBasis K) (δs : List ℤ) (s : Risch.GC.K.WSuppK K W) (m : Mults) : ℕ :=
  let δ := piPow (s.fins.map (·.π)) ((s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2)
  let M := boundC δ.natDegree m
  let Q := δ * denExcept B C.n C.n
  let dA := denExcept B C.n C.n
  let dI := denExcept Bi C.n C.n
  let fin : List ℕ := (s.fins.zip m.fin).flatMap fun fd => (fd.1.places.zip fd.2).map fun wd =>
    ((((wd.1.e * (C2.vpi fd.1.π dA + C2.vpi fd.1.π δ) : ℕ) : ℤ) + max wd.2 0 + wd.1.e).toNat)
  let inf : List ℕ := (s.inf.places.zip m.inf).map fun wm =>
    max ((((wm.1.e * C2.vpi pXK dI : ℕ) : ℤ) + (wm.1.e : ℤ) * ((M : ℤ) - δ.natDegree) + wm.2 + 1).toNat)
      (((wm.1.e : ℤ) * ((kMaxC C B δs M : ℤ) - Q.natDegree) + wm.2 + 1).toNat)
  (fin ++ inf).foldl max 0

/-- **C6c-2-D6c. One Newton step on a place witness** (generic; class P's `liftYs` for any checked witness):
`y_N := z₀`, `M := M + 1`, the next `z₀ = −[t^{M+1}] G′(t, 0)·dinv` (`G′` with `ys ++ [z₀]`; `[t^{M+1}] G′` is linear in
`Z` with slope `h′(z₀)`, so `dinv` is kept). -/
def liftW1 (D : Curve K) (w : Risch.GC.K.PlaceWK K W) : Risch.GC.K.PlaceWK K W :=
  let w1 : Risch.GC.K.PlaceWK K W := { w with ys := w.ys ++ [w.z0], M := w.M + 1 }
  let G := w1.G D (w1.M + 2)
  { w1 with z0 := nred w.μ (-(lget (G.getD 0 []) w1.M) * w.dinv) }

/-- `k` Newton steps. -/
def liftWN (D : Curve K) : Risch.GC.K.PlaceWK K W → ℕ → Risch.GC.K.PlaceWK K W
  | w, 0 => w
  | w, k + 1 => liftWN D (liftW1 D w) k

/-- **C6c-2-D6d.** Every place of a support lifted by `N` steps (finite places on `C`, places at infinity on
`C.atInf`); fibres' `π`, separators and the places' `μ, α, e, c, unif, resgen` unchanged. -/
def liftSuppC (C : Curve K) (s : Risch.GC.K.WSuppK K W) (N : ℕ) : Risch.GC.K.WSuppK K W :=
  ⟨s.fins.map fun fw => { fw with places := fw.places.map fun w => liftWN C w N },
    { s.inf with places := s.inf.places.map fun w => liftWN C.atInf w N }⟩




end Prin

/-! ## C6c-2: the log part at genus 0 and the partial run -/

/-- `Kᵢ`'s modulus is irreducible, from `checkIrrZ` (as P8's `factResFieldP`). -/
lemma factResFieldC (C : Curve) (B : OrderBasis) (mc : MaxCert) (r : BElt) (i : ℕ)
    (h2 : 2 ≤ ((C6a.resFactorsC C B mc r).getD i 0).natDegree)
    (hc : checkIrrZ ((C6a.resFactorsC C B mc r).getD i 0) (zcertOf ((C6a.resFactorsC C B mc r).getD i 0)) = true) :
    Fact (Irreducible (C6a.resFieldC C B mc r i).poly) := by
  have hr : C6a.resFieldC C B mc r i = nfParams ((C6a.resFactorsC C B mc r).getD i 0) h2 := by
    unfold C6a.resFieldC; rw [dite_eq_left_of_eq_true (eq_true h2)]
  rw [hr]; exact fact_irreducible_of_checkIrrZ _ h2 _ hc

/-- `δ⁻¹ Σⱼ uⱼ Bⱼ` over `NF P` as an `AElt` (power basis): `numPolyL(u)/(δ·Π dⱼ)`. -/
def aeltOfBK {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (n : ℕ) (B : OrderBasis (NF P))
    (u : List (Poly (NF P))) (δ : Poly (NF P)) : AElt :=
  aeltOfK (numPolyL B n u) (δ * denExcept B n n)

/-- The Hermite remainder of the integrand on `B`. -/
def remC (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) : BElt := (C3.hermC inp.C B (gC inp B mc)).r

/-- **C6c-2-D7a `rbFactorC0`** (P8's `rbFactorP` at `N = 1`, D-CG-2: no prime, no order search): `resDivCK`; per
coordinate the scale `g_k` and `m_k = Δ_k/g_k`; the degree gate (`notPrin`); the support lifted to `precNC`; `prinOfC`
per coordinate over `C_K` on `B`, `mc`, the accepted `Bi`, `δ` (base-changed), read as `AElt`s. -/
def rbFactorC0 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) (i : ℕ)
    [Fact (Irreducible (C6a.resFieldC inp.C B mc (remC inp B mc) i).poly)] : RBOut :=
  let P := C6a.resFieldC inp.C B mc (remC inp B mc) i
  let CK := inp.C.baseChange (NF P)
  let BK : OrderBasis (NF P) := OrderBasis.bc B
  let mcK : MaxCert (NF P) := MaxCert.bc mc
  let BiK : OrderBasis (NF P) := OrderBasis.bc Bi
  match C6a.resDivCK inp.C B mc (remC inp B mc) i with
  | none => .noOrder
  | some (m, s, mDs) =>
    let ds : List (ℕ × Mults) := mDs.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
    if ds.any (fun gd => degWK s gd.2 != 0) then .notPrin
    else
      let s' := liftSuppC CK s ((ds.map fun gd => precNC CK BK BiK δ s gd.2).foldl max 0)
      let us := ds.map fun gd => (prinOfC CK BK mcK BiK δ s' gd.2).map fun pc =>
        aeltOfBK inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
      if us.all Option.isSome then .ok m 1 (ds.map (·.1)) (us.map (·.getD default)) else .notPrin

/-- **C6c-2-D7b `rbAtC0`** (P8's `rbAtP`): a nonlinear factor with a checked irreducibility certificate goes to
`rbFactorC0`; a linear factor gives an empty `ok` (its `ψ` is `0` when some factor is nonlinear, M2-S12c). -/
def rbAtC0 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) (i : ℕ) : RBOut :=
  let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  if hc : 2 ≤ (Rs.getD i 0).natDegree ∧ checkIrrZ (Rs.getD i 0) (zcertOf (Rs.getD i 0)) = true then
    haveI := factResFieldC inp.C B mc (remC inp B mc) i hc.1 hc.2
    rbFactorC0 inp B mc Bi δ i
  else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

/-- **C6c-2-D7c `logBlocksC0`** (P8's `logBlocksP` over `resFactorsC`): one block per nonlinear factor. -/
def logBlocksC0 (Rs : List PQ) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ)) (us : List (List AElt)) :
    List (PQ × List (PQ × AElt)) :=
  (List.range Rs.length).filterMap fun i =>
    if 2 ≤ (Rs.getD i 0).natDegree then
      some (Rs.getD i 0, logEntries (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1) (Ns.getD i 1)
        (gs.getD i []) (us.getD i []))
    else none

/-- **C6c-2-D7d `rbBranchC0`** (P8's `rbBranchP` at genus 0): `psiOf` over `resFactorsC`; any `noOrder` ↦ refused, any
`notPrin` ↦ `notElementary`; else the log blocks, and the remainder `g − Σ blocks` (`remBlocksP`, power basis, curve
generic) reduced (`bReduce`, `remIn`) and finished by `residueFreeC`. -/
def rbBranchC0 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) : AlgResult2 inp :=
  let Rs := C6a.resFactorsC inp.C B mc (remC inp B mc)
  match psiOf C4.F Rs with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range Rs.length).map (rbAtC0 inp B mc Bi δ)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksC0 Rs cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp lb))) B mc δ with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why

/-- **C6c-2-D7e `ratBranchC0`** (P7's `ratBranchP` at `N = 1`): all residues rational; C4's `resDivC` over ℚ, the scale,
the degree gate, the support lifted to `precNC`, `prinOfC` over ℚ; the block `(z, [(g/m, u/δ)])`; the remainder
finished by `residueFreeC`. -/
def ratBranchC0 (inp : AlgInput) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (δ : List ℤ) : AlgResult2 inp :=
  match C4.resDivC inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some (m, s, Δ) =>
    let g := scaleOf Δ
    let m₁ := divMults g Δ
    if degWK s m₁ != 0 then .notElementary
    else
      let s' := liftSuppC inp.C s (precNC inp.C B Bi δ s m₁)
      match prinOfC inp.C B mc Bi δ s' m₁ with
      | none => .notElementary
      | some pc =>
        let bs : List (PQ × List (PQ × AElt)) :=
          [(pX, [(pC ((g : ℚ) / (m : ℚ)), aeltOfB inp.C.n B ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]
        match residueFreeC (M1.remIn inp (bReduce (M4.P8.remBlocksP inp bs))) B mc δ with
        | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
        | .notElementary => .notElementary
        | .refused why => .refused why

/-- **C6c-2-D8a.** The genus of the accepted `δ` (`0` when the curve is not accepted). -/
def genusMC (inp : AlgInput) : ℕ :=
  match R2.absIrrDecide inp.C with
  | .accept _ _ _ _ δ => C5c.genusC δ
  | _ => 0

/-- **C6c-2-D8b. CG-5 on the curve (known debt 51) as a hypothesis**: on the accepted basis, every Hermite remainder
with zero residues (`resZeroC`) has an antiderivative in `FF C`. C6-9 is to prove it at genus 0. -/
def CG5C (C : Curve) (hC : Irreducible C.toPolyK) : Prop :=
  haveI : Fact (Irreducible C.toPolyK) := ⟨hC⟩
  ∀ B mc Bi mci δ, R2.absIrrDecide C = .accept B mc Bi mci δ → ∀ g : BElt, g.d ≠ 0 →
    C4.resZeroC C B mc (C3.hermC C B g).r = true → ∃ w : FF C, w′ = BElt.val C B (C3.hermC C B g).r

/-- **C6c-D-RT `ResThmC` (D-C6c12-6 (i)): the residue theorem for `C`, in C4's readings** (a hypothesis until stage
C6-RT proves it). For every accepted certificate and integrand, over the run's residue support (`resSuppC`), the traces
`Tr_{κ(w)/ℚ}` of the residue readings at the finite places and at the places over `∞` sum to `0`. -/
def ResThmC (C : Curve) (hC : Irreducible C.toPolyK) : Prop :=
  haveI : Fact (Irreducible C.toPolyK) := ⟨hC⟩
  ∀ B mc Bi mci δ, R2.absIrrDecide C = .accept B mc Bi mci δ → ∀ g : BElt, g.d ≠ 0 →
    ∀ s, C4.resSuppC C B mc (C3.hermC C B g).r = some s →
    ∀ qs qi, s.fins.mapM (fun fw => fw.places.mapM fun w => C4.readFinC C B (C3.hermC C B g).r (C4.ofK w)) = some qs →
      s.inf.places.mapM (fun w => C4.readInfC C B (C3.hermC C B g).r (C4.ofK w)) = some qi →
      ((s.fins.zip qs).map fun fv => ((fv.1.places.zip fv.2).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum).sum +
        ((s.inf.places.zip qi).map fun wv => M2.trK wv.1.μ (nred wv.1.μ wv.2)).sum = 0

/-- **C6c-2-D9 `integrateMC0`: the partial genus-0 run** (temporary: C6c-7's `integrateMC` replaces it). Accepted
(`absIrrDecide`), valid curve, `den ≠ 0`, genus `0`: zero residues ↦ C4b (`residueFreeC`), all residues rational ↦
`ratBranchC0`, otherwise `rbBranchC0`. Anything else (not accepted, or genus `> 0`) ↦ `refused .outOfScope`. -/
def integrateMC0 (inp : AlgInput) : AlgResult2 inp :=
  if inp.C.Valid = false then .refused .invalidCurve else
  if inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0 then
      if C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0 inp B mc Bi δ
      else rbBranchC0 inp B mc Bi δ
    else .refused .outOfScope
  | _ => .refused .outOfScope





end Risch.GC.C6c
