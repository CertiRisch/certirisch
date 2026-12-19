import Risch.GC.C6c3.Defs
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6a.Taylor
import Risch.GC.C6a.TaylorEq
import Risch.GC.C6a.Flatten
import Risch.AlgC.F2.Factor
import Risch.Linear.Solve
import Risch.G5.K.ServiceQ
import Risch.NumField.ServiceNF

/-!
# ADR 0065 C6c-4: the prime and witness search, definitions (D1–D7) and the proved S8, `primeTestC_goodAt`

Moved verbatim from the signed statement draft v1 (2026-12-18, sha256 `e75550d4939fa7ea…`; ADR 0065 §28.24, signed
off with departures 1–6). C6c-3's definitions (the draft's preamble) are `Risch.GC.C6c3.Defs`, checked identical.

* D1 `comapF`, `comapSys` (S8 `comapF_realizes`);
* D2 `epsC`, D3 `thetaC`, `etaC`, D4 `leftInvC` (untrusted producers, every output checked);
* D5 `baseCheckC`, `witTestAt`, `primeTestAt`, `primeTestC` (with `primeTestC_goodAt`);
* D7 `fibreNF`, `fibFacNF`, `embOf`, `aOfY`, `curveNF`, `baseOKNF`.

D6 `primeSearchC` (with S6, S7) is in `Risch.GC.C6c4.Total`; D7e `xASearch` (with S9, S10) in `Risch.GC.C6c4.BaseNF`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Srch

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField

local notation "tp" => CPolynomial.toPoly

/-! ## D1 restriction of a degree-one prime along `ι : K →+* K′` -/

section Comap

variable {K K' : Type} [Field K] [Field K']

/-- **C6c-4-D1a `comapF`.** `R′` read on `K` through `f` (the run passes `⇑ι`, computable). -/
def comapF (f : K → K') (R : DegOnePrime K') : DegOnePrime K :=
  ⟨R.p, fun a => R.isInt (f a), fun a => R.res (f a)⟩

instance comapF_fact (f : K → K') (R : DegOnePrime K') [h : Fact R.p.Prime] : Fact (comapF f R).p.Prime := h

/-- **C6c-4-S8 `comapF_realizes`** (proved): `R′` realized by `σ′` gives `R′ ∘ ι` realized by `σ′ ∘ ι`. -/
theorem comapF_realizes (ι : K →+* K') (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p])
    (h : R.Realizes σ) : (comapF ι R).Realizes (σ.comp ι) :=
  ⟨fun a => h.isInt_iff (ι a), fun a ha => h.res_eq (ι a) ha⟩

/-- **C6c-4-D1b `comapSys`.** A prime service of `K′` restricted to `K` is a prime service of `K` (all fields
proved): so C6c-3's S12, stated over `DegOnePrimeSystem K`, applies to the `K′`-primes the search runs over. -/
def comapSys (ι : K →+* K') (D : DegOnePrimeSystem K') : DegOnePrimeSystem K where
  find B n := comapF ι (D.find B n)
  prime := D.prime
  gt := D.gt
  cong := D.cong
  realizes B n := by
    have : Fact (D.find B n).p.Prime := ⟨D.prime B n⟩
    obtain ⟨σ, h⟩ := D.realizes B n
    exact ⟨σ.comp ι, comapF_realizes ι _ σ h⟩
  cofinite n a ha := D.cofinite n (ι a) ((map_ne_zero ι).2 ha)
  least := D.least

end Comap

/-! ## D2–D4 the witness producers (untrusted; checked by `checkTubeK`, `checkSepK`, `leftInvPK`) -/

section Wit

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (R : DegOnePrime K) [Fact R.p.Prime]

/-- An `𝔽_p` value lifted to `K` (as `0 ≤ val < p`; `R`-integral, residue `z`). -/
def liftZ (z : ZMod R.p) : K := ((z.val : ℕ) : K)

/-- The reduced trace matrix `T̄(x̄_A)`, `T = Tr(wᵢw_j)` (C5b's `trMK`). `det T̄ = D(x_A) mod p`. -/
def trRed (n : ℕ) (mc : MaxCert K) (xA : K) : Matrix (Fin n) (Fin n) (ZMod R.p) :=
  fun i j => R.res ((mget (trMK mc n) i j).eval xA)

/-- **C6c-4-D2 `epsC`. The tube**: `ε̄` with `T̄·ε̄ = ā`, i.e. `Tr(ε̄·y) = χ_A(y)` (`[]` if no solution, which
`checkTubeK` rejects). -/
def epsC (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) : List (ZMod R.p) :=
  match Risch.Linear.solve n n (trRed R n mc xA) (fun i => R.res (a.getD i 0)) with
  | .inl x => List.ofFn x
  | .inr _ => []

/-- **C6c-4-D3a `thetaC`.** The separator `θ := −ε` (constant coordinates, lifted): `θ̄ − θ̄(Ā) = 1 − ε̄`. -/
def thetaC (n : ℕ) (ε : List (ZMod R.p)) : List (Poly K) :=
  (List.range n).map fun i => CPolynomial.C (-(liftZ R (ε.getD i 0)))

/-- **C6c-4-D3b `etaC`.** `η̄ := 1 − ε̄` (`w₀ = 1`): `(1 − ε̄)·(1 − ε̄) = 1 − ε̄`. -/
def etaC {p : ℕ} (n : ℕ) (ε : List (ZMod p)) : List (ZMod p) :=
  (List.range n).map fun i => (if i = 0 then 1 else 0) - ε.getD i 0

/-- `M` reduced mod `p`, as a `g × g` matrix. -/
def redMat (g : ℕ) (M : List (List K)) : Matrix (Fin g) (Fin g) (ZMod R.p) :=
  fun i j => R.res (sgetK (M.getD i []) j)

/-- **C6c-4-D4 `leftInvC`.** Row `a` solves `x·M̄ = e_a` (`Linear.solve` on `M̄ᵀ`), lifted to `K`. -/
def leftInvC (g : ℕ) (M : List (List K)) : List (List K) :=
  (List.finRange g).map fun i =>
    match Risch.Linear.solve g g (redMat R g M).transpose (Pi.single i 1) with
    | .inl x => (List.ofFn x).map (liftZ R)
    | .inr _ => []

end Wit

/-! ## D5–D6 the search -/

section Search

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **C6c-4-D5a `baseCheckC`.** The base point's checks over `K′` (all from C5b/C6a): `a` is a character
(`checkPtAK`), `y_A` matches it (`checkYA`), `A` is generic (`genericA`: denominators, `D(x_A)`, `F_y(A)` nonzero),
and `A` is not a Weierstrass-type point (`det taylorCKc ≠ 0`, L8-C's conclusion checked directly). -/
def baseCheckC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (xA yA : K) (a : List K) : Bool :=
  checkPtAK C.n mc xA a && checkYA C B xA a yA && genericA C B mc xA yA &&
    Risch.GC.K.detK (taylorCKc C B mc xA yA δ (genusC δ)) != 0

/-- **C6c-4-D5b `witTestAt`.** The witness rows at `R′` (over `K′`): integral base point, and the produced
`ε`, `θ, η`, `Lg` pass C5b's checks. -/
def witTestAt (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K)
    (δ : List ℤ) (xA yA : K) (a : List K) : Bool :=
  let ε := epsC R C.n mc xA a
  let M := taylorCKc C B mc xA yA δ (genusC δ)
  pIntK R xA && a.all (pIntK R) && checkTubeK R C.n mc xA a ε &&
    checkSepK R C.n mc xA a ε (thetaC R C.n ε) (etaC C.n ε) &&
    leftInvPK R (leftInvC R (genusC δ) M) M (genusC δ)

variable {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] {W : Type} [Inhabited W]

/-- **C6c-4-D5c `primeTestAt` (amended, §28.27 (A)).** `goodAt`'s rows on the accepted pair (unchanged), C6c-3's
amended gate over `K` at `R′ ∘ ι` (with the support's pair), and the witness rows over `K′`. -/
def primeTestAt (ι : K →+* K') (R' : DegOnePrime K') [Fact R'.p.Prime] (C : Curve K) (B : OrderBasis K)
    (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') : Bool :=
  R'.p != 2 &&
    Risch.GC.C6.goodRedCK R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ &&
    redGateC (comapF ι R') C B mc Bi mci Bs mcs δ s m &&
    witTestAt R' (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a

/-- **C6c-4-D5d `primeTestC` (amended: the extra pair is passed through).** -/
def primeTestC (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (C : Curve K) (B : OrderBasis K)
    (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') (b : ℕ) : Bool :=
  haveI : Fact (D'.find b k).p.Prime := ⟨D'.prime b k⟩
  primeTestAt ι (D'.find b k) C B mc Bi mci Bs mcs δ s m xA yA a

/-- `primeTestC` extends C6-7a's `goodAt` (amended signature; proved). -/
theorem primeTestC_goodAt (D' : DegOnePrimeSystem K') (k : ℕ) (ι : K →+* K') (C : Curve K) (B : OrderBasis K)
    (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (Bs : OrderBasis K) (mcs : MaxCert K) (δ : List ℤ)
    (s : Risch.GC.K.WSuppK K W) (m : Mults) (xA yA : K') (a : List K') (b : ℕ)
    (h : primeTestC D' k ι C B mc Bi mci Bs mcs δ s m xA yA a b = true) :
    Risch.GC.C6.goodAt D' k (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ b
      = true := by
  simp only [primeTestC, primeTestAt, Bool.and_eq_true] at h
  simp only [Risch.GC.C6.goodAt, Bool.and_eq_true]
  exact h.1.1

end Search

/-! ## D7, S9–S10 the base point over `K′ = NF (flatField …)`, for `K = NF P` (§25.6, D-C67de-3) -/

section BaseNF

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- The fibre `F(x₀, y) = yⁿ + Σ lowᵢ(x₀)·yⁱ` over `NF P`. -/
def fibreNF (C : Curve) (x0 : ℚ) : Poly (NF P) :=
  CPolynomial.X ^ C.n +
    ((List.range C.n).map fun i => CPolynomial.C (NF.ofRat ((lget C.low i).eval x0)) * CPolynomial.X ^ i).sum

/-- **C6c-4-D7a.** The fibre's first monic irreducible factor over `NF P` (F2's `factorNF`, verified). -/
def fibFacNF (C : Curve) (x0 : ℚ) : Poly (NF P) :=
  ((Risch.AlgC.F2.factorNF (fibreNF (P := P) C x0)).headD (CPolynomial.X, 1)).1

/-- **C6c-4-D7b `embOf`.** `ι : NF P →+* NF M`, computed by `embNF β` (C6a-1), behind `checkFlat`. -/
def embOf (q : Poly (NF P)) (f : Risch.GC.C6a.Flat) (h : Risch.GC.C6a.checkFlat q f = true) :
    NF P →+* NF (Risch.GC.C6a.flatField f) where
  toFun := Risch.GC.C6a.embNF (NF.ofCPoly f.β)
  map_one' := by
    obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
    rw [← hι, map_one]
  map_mul' x y := by
    obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
    rw [← hι, ← hι, ← hι, map_mul]
  map_zero' := by
    obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
    rw [← hι, map_zero]
  map_add' x y := by
    obtain ⟨ι, hι, -⟩ := (Risch.GC.C6a.checkFlat_sound q f h).2
    rw [← hι, ← hι, ← hι, map_add]

/-- **C6c-4-D7c `aOfY`.** The basis values at `(x_A, y_A)`: `aᵢ = (Σᵣ nᵢᵣ(x_A)·y_Aʳ) / dᵢ(x_A)` (what `checkYA`
checks). -/
def aOfY {K : Type} [Field K] [DecidableEq K] (C : Curve K) (B : OrderBasis K) (xA yA : K) : List K :=
  (List.range C.n).map fun i =>
    ((List.range C.n).map fun r => (lget (B.num.getD i []) r).eval xA * yA ^ r).sum / (lget B.den i).eval xA

/-- The curve and certificate over `K = NF P`. -/
abbrev curveNF (C : Curve) : Curve (NF P) := CM.mapC (algebraMap ℚ (NF P)) C

/-- **C6c-4-D7d `baseOKNF`.** At `x₀ = x ∈ ℕ`: factor the fibre over `NF P`, flatten (`flattenNF`, checked), take
`y_A = α ∈ K′`, compute `a`, and run `baseCheckC` on the curve mapped to `K′`. -/
def baseOKNF (C : Curve) (B : OrderBasis) (mc : MaxCert) (δ : List ℤ) (x : ℕ) : Bool :=
  let q := fibFacNF (P := P) C x
  let f := Risch.GC.C6a.flattenNF q
  if h : Risch.GC.C6a.checkFlat q f = true then
    haveI := (Risch.GC.C6a.checkFlat_sound q f h).1
    let ι := embOf q f h
    let CK := CM.mapC ι (curveNF (P := P) C)
    let BK := CM.mapB ι (CM.mapB (algebraMap ℚ (NF P)) B)
    let mcK := CM.mapMC ι (CM.mapMC (algebraMap ℚ (NF P)) mc)
    let yA : NF (Risch.GC.C6a.flatField f) := NF.ofCPoly f.α
    baseCheckC CK BK mcK δ (x : NF (Risch.GC.C6a.flatField f)) yA (aOfY CK BK (x : NF _) yA)
  else false

end BaseNF

end Risch.GC.C6c.Srch
