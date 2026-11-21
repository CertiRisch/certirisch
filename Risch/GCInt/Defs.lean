import Risch.GC.Div.G4c
import Risch.DifferentialAlgebra.Elementary

/-!
# ADR 0032: residue-free integration on general curves (roadmap GI1–GI4), the definitions

ADR 0032 (accepted 2026-11-15, draft v2; `notes/decisions/0032-gc-residue-free.md`), Appendix A,
verbatim: the definitions GI-D1–GI-D5. The statements GI-S1–GI-S10 are proved in `Risch/GCInt/`. The GI1 checkers
(`checkDeriv`, `checkHerm`, `checkNil`) are the integration spike's (`spike/gc-integrate`,
`lean/HermCert.lean`), where `deriv_bE`, `deriv_val`, `herm_sound` and `mem_prime_of_checkNil` are
proved; the rest is new.

* **GI1, the Hermite certificate:** a derivative matrix `E·bᵢ′ = Σ Mᵢₖ bₖ` on G1's basis; `g = h′ + r`
  coordinatewise with `r = G/D₁`, `D₁` squarefree; the source check `g = Σ numᵢ yⁱ / den`.
* **GI2, residues:** `Gᵏ = D₁·Q` (no finite poles of `r dx`); at each place over `∞`, the residue by a
  quotient-series witness; the bad primes are listed (`checkCover`), so off the listed fibres every
  place is a Hensel place.
* **GI3, residue-free Liouville** on a general curve, with the exact constant field from ADR 0029
  D-S10–D-S12 (a rational place).
* **GI4, the decision:** `D∞ = Σ_{P∣∞} max(0, e_P − ord_P r)·P`, computed by the run; ADR 0029's
  `L(D∞)` certificate; the linear system `Σ c_{ji} (xⁱ vⱼ)′ = r` with a solution or an inconsistency
  vector.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

/-! ## GI-D1: the GI1 checkers (the spike's, verbatim) -/

/-- `∂/∂x`, coefficientwise, of a polynomial in `y` (a list of `y`-coefficients). -/
def ldx (u : List PQ) : List PQ := u.map CPolynomial.derivative

/-- `∂/∂y` of a polynomial in `y`. -/
def ldy (u : List PQ) : List PQ :=
  (List.range (u.length - 1)).map fun i => pC ((i + 1 : ℕ) : ℚ) * lget u (i + 1)

/-- `f = yⁿ + Σ lowᵢ yⁱ` as a list. -/
def fL (C : Curve) : List PQ := C.low ++ [1]

/-- `Σ_{k<n} g k` for lists. -/
def lsum (n : ℕ) (g : ℕ → List PQ) : List PQ :=
  (List.range n).foldl (fun acc k => ladd acc (g k)) []

/-- **The derivative-matrix witness**: `E · bᵢ′ = Σₖ Mᵢₖ · bₖ`. Curve-level, produced once. -/
structure DerivW where
  E : PQ
  M : Mat
deriving Inhabited

/-- **GI-D1. The derivative-matrix check.** With `bᵢ = Nᵢ(y)/dᵢ` and `y′ = −f_x/f_y`,
`f_y dᵢ² bᵢ′ = f_y (∂ₓNᵢ dᵢ − Nᵢ dᵢ′) − dᵢ ∂_yNᵢ f_x`; both sides of `E bᵢ′ = Σ Mᵢₖ bₖ` are
multiplied by `f_y dᵢ² Π_k d_k` and compared mod `f`. -/
def checkDeriv (C : Curve) (B : OrderBasis) (w : DerivW) : Bool :=
  let n := C.n
  let num (j : ℕ) : List PQ := B.num.getD j []
  let dall := denExcept B n n
  let fx := ldx (fL C)
  let fy := ldy (fL C)
  C.Valid && B.num.length == n && B.den.length == n && w.E != 0 &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  (List.range n).all fun i =>
    let N := num i
    let d := lget B.den i
    leqN n
      (yreduce n C.low (lscale (w.E * dall)
        (ladd (lmul fy (ladd (lscale d (ldx N)) (lscale (-(CPolynomial.derivative d)) N)))
          (lscale (-d) (lmul (ldy N) fx)))))
      (yreduce n C.low (lscale (d * d)
        (lmul fy (lsum n fun k => lscale (mget w.M i k * denExcept B n k) (num k)))))

/-- An element `Σⱼ cⱼ bⱼ / d`, by coordinates over a common denominator. -/
structure BElt where
  c : List PQ
  d : PQ
deriving Inhabited

/-- **The Hermite witness**: the rational part `h`, the remainder `r`, and `s·r.d + t·r.d′ = 1`. -/
structure HermW where
  h : BElt
  r : BElt
  s : PQ
  t : PQ
deriving Inhabited

/-- Coordinate `k` of `h′`, over the denominator `h.d² · E` (with `E bⱼ′ = Σ Mⱼₖ bₖ`):
`E (Hₖ′ h.d − Hₖ h.d′) + h.d Σⱼ Hⱼ Mⱼₖ`. -/
def dcoord (n : ℕ) (w : DerivW) (h : BElt) (k : ℕ) : PQ :=
  w.E * (CPolynomial.derivative (lget h.c k) * h.d - lget h.c k * CPolynomial.derivative h.d) +
    h.d * ((List.range n).map fun j => lget h.c j * mget w.M j k).sum

/-- **GI-D1. The Hermite check**: `g = h′ + r`, coordinate by coordinate (cross-multiplied), and
`r.d` squarefree by a Bézout pair. -/
def checkHerm (C : Curve) (B : OrderBasis) (w : DerivW) (g : BElt) (hw : HermW) : Bool :=
  let n := C.n
  let H := hw.h
  let R := hw.r
  checkDeriv C B w && g.d != 0 && H.d != 0 && R.d != 0 &&
  hw.s * R.d + hw.t * CPolynomial.derivative R.d == 1 &&
  (List.range n).all fun k =>
    lget g.c k * (H.d * H.d * w.E * R.d) ==
      g.d * R.d * dcoord n w H k + lget R.c k * (g.d * H.d * H.d * w.E)

/-- `uᵏ` by coordinates. -/
def cpow (c : MaxCert) (n : ℕ) (u : List PQ) (k : ℕ) : List PQ :=
  (List.range k).foldl (fun acc _ => cmul c n acc u) c.one

/-- **GI-D1. The nilpotency check:** `Gᵏ = D₁ · Q` coordinatewise (`r = G/D₁`). -/
def checkNil (C : Curve) (c : MaxCert) (R : BElt) (k : ℕ) (Q : List PQ) : Bool :=
  R.d != 0 && (List.range C.n).all fun j => lget (cpow c C.n R.c k) j == R.d * lget Q j

/-! ## GI-D2: problem data, witnesses, the remaining checks -/

/-- **GI-D2. Problem data:** the curve `f(x, y) = 0` and the integrand `g = (Σ numᵢ(x) yⁱ)/den(x)`,
given independently of every witness (rule 9c: the basis is a witness). -/
structure GInput where
  C : Curve
  num : List PQ
  den : PQ
deriving Inhabited

/-- The bad primes are listed: `A·f + Bc·f_y = Π πₖ^{exₖ}` over the listed fibres (polynomials in
`y` over `ℚ[x]`). Off the listed fibres, `f(α, Y)` is separable. -/
structure CoverW where
  ex : List ℕ
  A : List PQ
  Bc : List PQ
deriving Inhabited

/-- The linear-system witness: a solution `c` (indexed by `LIdx`, in `gIdx` order), or an
inconsistency vector `lam` (indexed by coordinate `k < n` and power `xᵐ`). -/
inductive LinW where
  | sol (c : List ℚ)
  | incons (lam : List (List ℚ))
deriving Inhabited

/-! ## ADR 0032 amendment B, AB-D1: the Eisenstein witness (signed off by the lead, 2026-11-21) -/

/-- **AB-D1 (ADR 0032 amendment B).** An Eisenstein witness for `f = Yⁿ + Σ_{i<n} aᵢ(x) Yⁱ`
(`aᵢ = C.low[i]`): `a₀ = π·U`, `aᵢ = π·qᵢ` for `1 ≤ i < n`, `s·π + t·π′ = 1` (`π` squarefree),
`u·π + v·U = 1` (`gcd(π, U) = 1`). Witnesses only (rule 9c). The default (`π = 0`) fails `checkEis`. -/
structure EisW where
  pi : PQ
  U : PQ
  qs : List PQ
  s : PQ
  t : PQ
  u : PQ
  v : PQ
deriving Inhabited

/-- **AB-D1. The Eisenstein check:** `deg π ≥ 1`, a valid curve, `a₀ = π·U`, `π | aᵢ` for
`1 ≤ i < n` (by the quotients), and the two Bézout pairs. -/
def checkEis (C : Curve) (w : EisW) : Bool :=
  decide (1 ≤ w.pi.natDegree) && C.Valid &&
  lget C.low 0 == w.pi * w.U &&
  (List.range C.n).all (fun i => decide (i = 0) || lget C.low i == w.pi * lget w.qs i) &&
  w.s * w.pi + w.t * CPolynomial.derivative w.pi == 1 &&
  w.u * w.pi + w.v * w.U == 1

/-- **GI-D2. The certificate** (witnesses only, rule 9c):
* `a, irr` (G1's irreducibility); `B, mc` (`checkMax`); `Bi, mci` (`checkMaxAt` at infinity);
* `s` (the fibres over the bad primes and the fibre at infinity, ADR 0029's `WSupp`); `A` (a listed
  place of residue degree 1, so the constant field is `ℚ`: ADR 0029 D-S11/D-S12); `cov`;
* `dw` (derivative matrix); `g` (the integrand in the basis); `hw` (Hermite); `k, Q` (nilpotency);
* `qs` (per place over `∞`, the quotient series of the residue check); `lc` (ADR 0029's `L(D∞)`
  certificate, for the `D∞` the run computes); `lin`. -/
structure GCert where
  a : ℚ
  irr : IrrCert
  B : OrderBasis
  mc : MaxCert
  Bi : OrderBasis
  mci : MaxCert
  s : WSupp
  A : Bool × ℕ × ℕ
  cov : CoverW
  dw : DerivW
  g : BElt
  hw : HermW
  k : ℕ
  Q : List PQ
  qs : List (List PQ)
  lc : LCert
  lin : LinW
  /-- **AB-D2 (ADR 0032 amendment B).** The Eisenstein witness; the default fails `checkEis`, so a
  certificate without one is checked as before the amendment. -/
  eis : EisW := default
deriving Inhabited

/-- Equality of polynomials in `y` (lists, trailing zeros ignored). -/
def leqY (u v : List PQ) : Bool := (List.range (max u.length v.length)).all fun i => lget u i == lget v i

/-- **GI-D2. The cover check.** -/
def checkCover (C : Curve) (s : WSupp) (w : CoverW) : Bool :=
  w.ex.length == s.fins.length &&
  leqY (ladd (lmul w.A (fL C)) (lmul w.Bc (ldy (fL C)))) [piPow (s.fins.map (·.π)) w.ex]

/-- **GI-D2. The curve check:** irreducible over `ℚ(x)` (G1), maximal bases at the finite primes
and at infinity, a checked support, a listed place of residue degree 1 (the exact constant field)
**or an Eisenstein witness** (ADR 0032 amendment B, AB-D2: absolute irreducibility directly), and
the bad primes listed. -/
def checkCurveG (inp : GInput) (c : GCert) : Bool :=
  checkIrr inp.C c.a c.irr && checkSupp inp.C c.B c.mc c.Bi c.mci c.s &&
  (if c.A.1 then c.A.2.2 < c.s.inf.places.length
   else c.A.2.1 < c.s.fins.length && c.A.2.2 < ((c.s.fins.getD c.A.2.1 default).places).length) &&
  ((c.s.placeAt c.A).μ.natDegree == 1 || checkEis inp.C c.eis) &&
  checkCover inp.C c.s c.cov

/-- **GI-D2. The source check:** `g = Σⱼ gⱼ bⱼ / g.d` equals `Σ numᵢ yⁱ / den` (cross-multiplied,
mod `f`). -/
def checkSrcG (inp : GInput) (c : GCert) : Bool :=
  let n := inp.C.n
  let B := c.B
  c.g.d != 0 && inp.den != 0 &&
  leqN n
    (yreduce n inp.C.low (lscale inp.den
      (lsum n fun j => lscale (lget c.g.c j * denExcept B n j) (B.num.getD j []))))
    (yreduce n inp.C.low (lscale (c.g.d * denExcept B n n) inp.num))

/-- The residue check at one place `w` over `∞`, for `r = vecL R.c / R.d`. With
`φ(r)·t^S·Q̃(t) = A(s, w)` (`infCoords`, `t = c·sᵉ`), the residue of `r dx` is a unit times the
coefficient of `s^{e + eS}` in `A/Q̃`; `q` is the quotient series, checked by multiplication below the
precision. -/
def checkResInfAt (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) (q : List PQ) : Bool :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  decide (K < 0) ||
    (decide (K < N) && (List.range (K.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q den) j - lget num j) == 0) &&
     nred w.μ (lget q K.toNat) == 0)

/-- **GI-D2. No residue at any place over `∞`.** -/
def checkResInf (C : Curve) (c : GCert) : Bool :=
  c.qs.length == c.s.inf.places.length &&
  (c.s.inf.places.zip c.qs).all fun wq => checkResInfAt C c.B c.hw.r wq.1 wq.2

/-- **GI-D2. `D∞`**, computed by the run: `max(0, e_P − ord_P r)` at each place over `∞` (`none` if
an order is not exact within the precision), and `0` at the listed finite places; `D∞ = 0` when
`r = 0` (so an exact integrand goes through the linear system with the solution `0`). -/
def dInf (C : Curve) (c : GCert) : Option Mults :=
  let os := c.s.inf.places.map fun w => (ordInf C c.B c.hw.r.d w c.hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)
  if c.hw.r.c.all (· == 0) then
    some ⟨c.s.fins.map (fun fw => fw.places.map fun _ => 0), c.s.inf.places.map fun _ => 0⟩
  else if os.all Option.isSome then
    some ⟨c.s.fins.map (fun fw => fw.places.map fun _ => 0), os.map (·.getD 0)⟩
  else none

/-- The index list of the certified basis `{xⁱ vⱼ : j < n, 0 ≤ i ≤ dⱼ}` (ADR 0029's `LIdx`). -/
def gIdx (n : ℕ) (lc : LCert) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range (lc.d.getD j 0 + 1).toNat).map fun i => (j, i)

/-- The basis element `xⁱ vⱼ` as a `BElt` (`vⱼ = vecL Nⱼ / δ`). -/
def wElt (n : ℕ) (s : WSupp) (lc : LCert) (ji : ℕ × ℕ) : BElt :=
  ⟨(colN lc.N n ji.1).map (pX ^ ji.2 * ·), piPow (s.fins.map (·.π)) lc.dexp⟩

/-- The linear system's columns (`R.d · (xⁱvⱼ)′`, coordinate `k`, over `δ²E`) and right side
(`R.c_k · δ² E`): `Σ c_{ji} (xⁱvⱼ)′ = r` iff `Σ c_{ji} col_{ji} = rhs`. -/
def linCols (n : ℕ) (c : GCert) : List (List PQ) :=
  (gIdx n c.lc).map fun ji => (List.range n).map fun k => c.hw.r.d * dcoord n c.dw (wElt n c.s c.lc ji) k

def linRhs (n : ℕ) (c : GCert) : List PQ :=
  let δ := piPow (c.s.fins.map (·.π)) c.lc.dexp
  (List.range n).map fun k => lget c.hw.r.c k * (δ * δ * c.dw.E)

/-- **GI-D2. The linear-system check.** -/
def checkLinG (n : ℕ) (c : GCert) : Bool :=
  let cols := linCols n c
  let rhs := linRhs n c
  match c.lin with
  | .sol cs =>
    cs.length == cols.length &&
    (List.range n).all fun k =>
      ((cs.zip cols).map fun cc => pC cc.1 * lget cc.2 k).sum == lget rhs k
  | .incons lam =>
    let form (u : List PQ) : ℚ :=
      ((List.range n).map fun k => ((List.range (lam.getD k []).length).map fun m =>
        (lam.getD k []).getD m 0 * (lget u k).coeff m).sum).sum
    cols.all (fun col => form col == 0) && form rhs != 0

/-! ## GI-D3: the answer type and the run -/

/-- **GI-D3.** Refusals, in the run's check order. -/
inductive GRefuse where
  | notCurve
  | sourceMismatch
  | hermiteRejected
  | residueFinite
  | residueAtInfinity
  | boundRejected
  | linRejected
deriving DecidableEq, Repr, Inhabited

/-- **GI-D3.** Answers. -/
inductive GResult (inp : GInput) where
  | integral (c : GCert)
  | notElementary (c : GCert)
  | refused (r : GRefuse)
deriving Inhabited

/-- **GI-D4. The run** (a provenance body, rule 9c): every check is on the producer's witnesses
against `inp`; `D∞` is computed. -/
def rischGC (prod : GInput → GCert) (inp : GInput) : GResult inp :=
  let c := prod inp
  let n := inp.C.n
  if !checkCurveG inp c then .refused .notCurve
  else if !checkSrcG inp c then .refused .sourceMismatch
  else if !checkHerm inp.C c.B c.dw c.g c.hw then .refused .hermiteRejected
  else if !checkNil inp.C c.mc c.hw.r c.k c.Q then .refused .residueFinite
  else if !checkResInf inp.C c then .refused .residueAtInfinity
  else match dInf inp.C c with
    | none => .refused .boundRejected
    | some mD =>
      if !checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc then .refused .boundRejected
      else if !checkLinG n c then .refused .linRejected
      else match c.lin with
        | .sol _ => .integral c
        | .incons _ => .notElementary c

/-! ## GI-D5: meaning -/

/-- **GI-D5. A realization** of the curve in `L` over the constants `Ck`: `x′ = 1`, `f(x, y) = 0`,
the constants are `Ck`, `L = Ck(x, y)`, and `[L : Ck(x)] = n` (amendment A1). -/
structure GReal (inp : GInput) (Ck L : Type u) [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] where
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤
  /-- **(ADR 0032 amendment A1, the lead 2026-11-15.)** `[L : Ck(x)] = n`. It holds for every curve
  the checks accept: their constant field is exactly `ℚ` (ADR 0029 D-S10), so `f` stays irreducible
  over `Ck(x)`. Removing it needs regular-extension theory (`Ck ⊗_ℚ FF C` a domain for every
  algebraically closed `Ck`), recorded as follow-up (a). -/
  deg : Module.finrank (IntermediateField.adjoin Ck {x}) L = inp.C.n

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `p(x)` in `L`. -/
noncomputable def GReal.vx (R : GReal inp Ck L) (p : PQ) : L := (CPolynomial.toPoly p).eval₂ (algebraMap ℚ L) R.x

/-- `Σ uᵢ(x) yⁱ` in `L`. -/
noncomputable def GReal.vy (R : GReal inp Ck L) (u : List PQ) : L :=
  ∑ i ∈ Finset.range u.length, R.vx (lget u i) * R.y ^ i

/-- The integrand's value. -/
noncomputable def GReal.gVal (R : GReal inp Ck L) : L := R.vy inp.num / R.vx inp.den

/-- The basis element `bⱼ = Nⱼ(y)/dⱼ(x)` in `L`. -/
noncomputable def GReal.bL (R : GReal inp Ck L) (B : OrderBasis) (j : ℕ) : L :=
  R.vy (B.num.getD j []) / R.vx (lget B.den j)

/-- A `BElt`'s value `Σⱼ cⱼ bⱼ / d` in `L`. -/
noncomputable def GReal.eVal (R : GReal inp Ck L) (B : OrderBasis) (e : BElt) : L :=
  (∑ j ∈ Finset.range inp.C.n, R.vx (lget e.c j) * R.bL B j) / R.vx e.d

/-- The antiderivative an `integral` answer carries: `h + Σ c_{ji} xⁱ vⱼ`. -/
noncomputable def GReal.antider (R : GReal inp Ck L) (c : GCert) : L :=
  R.eVal c.B c.hw.h +
    match c.lin with
    | .sol cs => ((cs.zip (gIdx inp.C.n c.lc)).map fun cj =>
        algebraMap ℚ L cj.1 * R.eVal c.B (wElt inp.C.n c.s c.lc cj.2)).sum
    | .incons _ => 0

/-- **GI-D5. What an answer means**, about the integrand `g` in `x`, `y`. `integral`: `g` is the
derivative of the certificate's antiderivative; `notElementary`: no elementary integral, new
constants allowed. Refusals claim nothing. -/
def GResult.Holds (R : GReal inp Ck L) : GResult inp → Prop
  | .integral c => R.gVal = (R.antider c)′
  | .notElementary _ => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

end Risch.GCInt
