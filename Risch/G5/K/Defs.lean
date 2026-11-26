import Risch.GC.Generic
import Risch.GC.K.DivDefs
import Risch.G5.Defs

/-!
# ADR 0057 amendment D (K0-3): the degree-1-prime service and G5's executable layer over `K`

Appendix D's signed-off texts (the lead, 2026-11-25), verbatim, in the namespace the appendix names
for the build (`Risch.GC.K`, the executable layer):

* D.1 the degree-1-prime service (K0-R1, K0-R2 with D-R4 `least`, D-R5 `atPrime`) and D-R7
  `RatPart`, `isRatK`; ℚ's instance `degOnePrimeQ` (K0-R3) is in `Risch.G5.K.ServiceQ`, `NF P`'s
  (K0-R8) in its own module;
* D.2 G5-D1–G5-D7 over `K`, every `p`-adic reading through a `DegOnePrime`;
* D.3 G5's meaning over `K` (`PessTorsionK`, `G5ResultK.Holds`).

The field-free parts (`supGenus`, `holoIdx`, `notDA`, `scaleM`, `xMults`, `Bounds5`, `G5Refuse`) are
`main`'s (`Risch.G5`), reused (D-3).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.K

open CompPoly Risch.GC
open Risch.AlgC (IrrCertSystem)

/-! ## D.1 The degree-1-prime service -/

/-- **K0-R1 (A.1, restated unchanged). Reduction at a degree-1 prime, computable.** -/
structure DegOnePrime (K : Type) where
  p : ℕ
  isInt : K → Bool
  res : K → ZMod p

/-- **K0-R1 (A.1, restated unchanged).** Its meaning: an embedding `σ_p : K →+* ℚ_p`. -/
structure DegOnePrime.Realizes {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) : Prop where
  isInt_iff : ∀ a, R.isInt a = true ↔ ‖σ a‖ ≤ 1
  res_eq : ∀ a (h : ‖σ a‖ ≤ 1), PadicInt.toZMod (⟨σ a, h⟩ : ℤ_[R.p]) = R.res a

/-- **K0-R2 (A.1, restated unchanged).** The service. -/
structure DegOnePrimeSystem (K : Type) [Field K] where
  find : ℕ → ℕ → DegOnePrime K
  prime : ∀ B n, (find B n).p.Prime
  gt : ∀ B n, B < (find B n).p
  cong : ∀ B n, 0 < n → (find B n).p % n = 1 % n
  realizes : ∀ B n, letI : Fact (find B n).p.Prime := ⟨prime B n⟩
    ∃ σ : K →+* ℚ_[(find B n).p], (find B n).Realizes σ
  cofinite : ∀ n (a : K), a ≠ 0 → ∃ B₀, ∀ B, B₀ ≤ B →
    (find B n).isInt a = true ∧ (find B n).res a ≠ 0
  /-- **New in amendment D (D-R4).** `find` returns the least service prime past `B`: G5's run
  tries `p = 1, 2, …` and keeps `p` only if `find (p − 1) n` is `p` (`atPrime`), so over `ℚ` it
  tries exactly the primes `≡ 1 (mod n)`, as `main`'s run does. -/
  least : ∀ B n p, B < p → p < (find B n).p → (find p n).p = (find B n).p

/-- **D-R5.** The service prime `p` itself, if `p` is one (`find (p − 1) n = p`), else `none`. -/
def DegOnePrimeSystem.atPrime {K : Type} [Field K] (D : DegOnePrimeSystem K) (p n : ℕ) :
    Option (DegOnePrime K) :=
  let R := D.find (p - 1) n
  if R.p == p then some R else none

/-- **D-R7 (new).** Rationality, computable, for GCInt5's residues over `K` (`main` clears
denominators with `.num`/`.den`, GI5-D2): `ofK a = some q` iff `a` is the rational `q`. `NF P`'s
implementation reads the power-basis coordinates (all but the first zero). -/
structure RatPart (K : Type) [Field K] where
  ofK : K → Option ℚ
  spec : ∀ a q, ofK a = some q ↔ a = (q : K)

/-- **GI5-D2's `isRat` over `K` (v2, review M-2).** A residue is rational iff it is constant mod `μ`
**and** `RatPart` reads that constant as a rational. So a residue in `K ∖ ℚ` (constant mod `μ`, not
rational) is GI5b's irrational case (`firstIrr` selects it), not a new refusal of GCInt5's run. At
`K = ℚ`, `ofK = some`, and this is `main`'s `isRat`. -/
def isRatK {K : Type} [Field K] [DecidableEq K] (Rp : RatPart K) (μ v : Poly K) : Bool :=
  (nred μ v).natDegree == 0 && (Rp.ofK ((nred μ v).coeff 0)).isSome

/-! ## D.2 G5's executable layer over `K` (G5-D1–G5-D7 under the fixed rewriting, with every
`p`-adic reading through `DegOnePrime`) -/

section Exec

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **G5-D1 (generic).** The genus formula is unchanged (`supGenus`); the scope. -/
def inScope5K (C : Curve K) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ G5.supGenus C.n f.natDegree
  | none => false

/-- **G5-D2 (generic, D-R6).** `p`-adic readings through the service (`main`'s `pInt` …
`polyZero` read `.num`/`.den`). -/
def pIntK (R : DegOnePrime K) (a : K) : Bool := R.isInt a
def pZeroK (R : DegOnePrime K) (a : K) : Bool := R.isInt a && R.res a == 0
def pUnitK (R : DegOnePrime K) (a : K) : Bool := R.isInt a && R.res a != 0
def polyIntK (R : DegOnePrime K) (a : Poly K) : Bool :=
  (List.range (a.natDegree + 1)).all fun i => pIntK R (a.coeff i)
def polyZeroK (R : DegOnePrime K) (a : Poly K) : Bool :=
  (List.range (a.natDegree + 1)).all fun i => pZeroK R (a.coeff i)

/-- **G5-D3 (generic).** -/
structure GoodWK (K : Type) [Zero K] where
  s : Poly K
  t : Poly K

instance {K : Type} [Zero K] : Inhabited (GoodWK K) := ⟨⟨0, 0⟩⟩

/-- **G5-D3 (generic).** Eligibility at the service prime `R` (prime by the service; odd and
`≡ 1 (mod n)` checked as in `main`). -/
def goodRed5K (R : DegOnePrime K) (n : ℕ) (f : Poly K) (w : GoodWK K) : Bool :=
  R.p != 2 && R.p % n == 1 &&
  polyIntK R f && polyIntK R w.s && polyIntK R w.t && pUnitK R (f.coeff f.natDegree) &&
  w.s * f + w.t * CPolynomial.derivative f == 1

/-! G5-D4 over `K`: the Taylor matrix (`holoIdx` is unchanged). -/

def sgetK (a : List K) (k : ℕ) : K := a.getD k 0
def sMulK (N : ℕ) (a b : List K) : List K :=
  (List.range N).map fun k => ((List.range (k + 1)).map fun i => sgetK a i * sgetK b (k - i)).sum

def shiftCK (f : Poly K) (a : K) (N : ℕ) : List K :=
  (List.range N).map fun k =>
    ((List.range (f.natDegree + 1)).map fun i =>
      if k ≤ i then f.coeff i * (Nat.choose i k : K) * a ^ (i - k) else 0).sum

/-- `F^α` to `N` terms, `α ∈ ℚ` read in `K` (the exponents `−j/n` are rational). -/
def powSerK (α : K) (F : List K) (N : ℕ) : List K :=
  (List.range N).foldl (fun s k =>
    if k + 1 < N then
      s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
        (α * ((i : K) + 1) - ((k : K) - i)) * sgetK F (i + 1) * sgetK s (k - i)).sum / ((k : K) + 1)]
    else s) [1]

def taylorRowK (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (ij : ℕ × ℕ) : List K :=
  let fA := f.eval xA
  let F := (shiftCK f xA N).map (· / fA)
  let xi := shiftCK (pXK ^ ij.1) xA N
  sMulK N xi ((powSerK (-(ij.2 : K) / n) F N).map (· * yA⁻¹ ^ ij.2))

def taylorMK (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) : List (List K) :=
  (G5.holoIdx n f.natDegree).map (taylorRowK n f xA yA N)

def leftInvPK (R : DegOnePrime K) (L : List (List K)) (M : List (List K)) (N : ℕ) : Bool :=
  L.length == N && L.all (fun r => r.length == M.length && r.all (pIntK R)) &&
  M.all (fun r => r.all (pIntK R)) &&
  (List.range N).all fun a => (List.range N).all fun b =>
    pZeroK R ((((L.getD a []).zip M).map fun lr => lr.1 * sgetK lr.2 b).sum - if a = b then 1 else 0)

def detK : List (List K) → K
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : K) else -1) * sgetK r j * detK (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

def nonWeier5K (n : ℕ) (f : Poly K) (xA yA : K) : Bool :=
  detK (taylorMK n f xA yA (G5.supGenus n f.natDegree)) != 0

/-! G5-D5 over `K`: the disc check. -/

def powModK (μ a : Poly K) : ℕ → Poly K
  | 0 => nred μ 1
  | k + 1 => nred μ (powModK μ a k * a)

def nilPK (R : DegOnePrime K) (μ a : Poly K) : Bool :=
  μ.coeff μ.natDegree == 1 && polyIntK R μ && polyIntK R (nred μ a) &&
  polyZeroK R (powModK μ (nred μ a) μ.natDegree)

def inDiscK (R : DegOnePrime K) (xA yA : K) (w : PlaceWK K W) : Bool :=
  w.e == 1 && nilPK R w.μ (w.α - pCK xA) && nilPK R w.μ (lget w.ys 0 - pCK yA)

def ratPtK (w : PlaceWK K W) : K × K :=
  let r := -(w.μ.coeff 0) / w.μ.coeff 1
  ((w.α).eval r, (lget w.ys 0).eval r)

/-! G5-D6 over `K`: inputs, certificates, checks. -/

/-- **G5-D6 (generic).** The torsion question over `K`. -/
structure TorInput5K (K : Type) [Zero K] (W : Type) where
  C : Curve K
  B : OrderBasis K
  mc : MaxCert K
  Bi : OrderBasis K
  mci : MaxCert K
  s : WSuppK K W
  D : Mults

/-- **G5-D6 (generic).** The non-torsion certificate. `p` is a witness, as in `main`: the check
reads the service at `p` (`atPrime`), so a `p` that is not a service prime is refused. -/
structure KCert5K (K : Type) [Zero K] (W : Type) where
  p : ℕ
  m : ℕ
  ext : List (FibreWK K W)
  A : ℕ × ℕ
  E : Mults
  pc : PCert K
  gw : GoodWK K
  L : List (List K)
  rep : SRepK K W

structure TCert5K (K : Type) [Zero K] (W : Type) where
  m : ℕ
  ext : List (FibreWK K W)
  pc : PCert K
  rep : SRepK K W

def extSK (s : WSuppK K W) (ext : List (FibreWK K W)) : WSuppK K W := ⟨s.fins ++ ext, s.inf⟩
def extDK (D : Mults) (ext : List (FibreWK K W)) : Mults :=
  ⟨D.fin ++ ext.map fun fw => fw.places.map fun _ => 0, D.inf⟩

def degEK (s : WSuppK K W) (E : Mults) : ℤ :=
  ((s.fins.zip E.fin).flatMap fun fm => (fm.1.places.zip fm.2).map fun wk =>
    wk.2 * (wk.1.μ.natDegree : ℤ)).sum

def discAllK (R : DegOnePrime K) (xA yA : K) (s : WSuppK K W) (E : Mults) : Bool :=
  E.fin.all (·.all (0 ≤ ·)) && E.inf.all (· == 0) &&
  (s.fins.zip E.fin).all fun fm => (fm.1.places.zip fm.2).all fun wk =>
    wk.2 == 0 || inDiscK R xA yA wk.1

def baseOKK (R : DegOnePrime K) (s : WSuppK K W) (A : ℕ × ℕ) : Bool :=
  A.1 < s.fins.length && A.2 < ((s.fins.getD A.1 default).places).length &&
  let w := (s.fins.getD A.1 default).places.getD A.2 default
  w.μ.natDegree == 1 && w.e == 1 && pIntK R (ratPtK w).1 && pUnitK R (ratPtK w).2

/-- **G5-D6 (generic). The non-torsion check.** `main`'s `checkK5` with `decide p.Prime` replaced
by the service at `p` (`atPrime`), and every `p`-adic reading through it. -/
def checkK5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    (c : KCert5K K W) : Bool :=
  match superF inp.C, D.atPrime c.p inp.C.n with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPtK w).1
    let yA := (ratPtK w).2
    let d := degEK s' c.E
    checkRepOldK S inp.C inp.B inp.Bi inp.s c.rep &&
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    checkMults s' c.E && discAllK R xA yA s' c.E &&
    1 ≤ d && G5.notDA c.E c.A &&
    checkPrinK S inp.C inp.B inp.mc inp.Bi inp.mci s' (G5.scaleM c.m (extDK inp.D c.ext))
      (G5.xMults c.E c.A d) c.pc &&
    leftInvPK R c.L (taylorMK inp.C.n f xA yA d.toNat) d.toNat

def checkTor5K (S : IrrCertSystem K W) (inp : TorInput5K K W) (c : TCert5K K W) : Bool :=
  let s' := extSK (repS inp.s c.rep) c.ext
  checkRepOldK S inp.C inp.B inp.Bi inp.s c.rep &&
  1 ≤ c.m &&
  checkPrinK S inp.C inp.B inp.mc inp.Bi inp.mci s' (G5.scaleM c.m (extDK inp.D c.ext))
    (G5.scaleM 0 (extDK inp.D c.ext)) c.pc

/-! G5-D7 over `K`: the run (provenance bodies, `main`'s text over the generic checks). -/

inductive G5ResultK (K : Type) [Zero K] (W : Type) where
  | nonTorsion (c : KCert5K K W)
  | torsion (c : TCert5K K W)
  | refused (r : G5.G5Refuse)

abbrev Prod5K (K : Type) [Zero K] (W : Type) := TorInput5K K W → ℕ → Option (KCert5K K W ⊕ TCert5K K W)

def stepG5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (prod : Prod5K K W)
    (inp : TorInput5K K W) (p : ℕ) : Option (G5ResultK K W) :=
  match prod inp p with
  | some (.inl c) => if c.p == p && checkK5K S D inp c then some (.nonTorsion c) else none
  | some (.inr t) => if checkTor5K S inp t then some (.torsion t) else none
  | none => none

def searchG5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (prod : Prod5K K W)
    (inp : TorInput5K K W) (b : G5.Bounds5) : Option (G5ResultK K W) :=
  ((List.range (b.maxP + 1)).filterMap (stepG5K S D prod inp)).head?

def rischG5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (prod : Prod5K K W)
    (inp : TorInput5K K W) (b : G5.Bounds5) : G5ResultK K W :=
  if !inScope5K inp.C then .refused .outOfScope
  else match searchG5K S D prod inp b with
    | some r => r
    | none => .refused (.noCertificate b)

/-- The disc and rank part of `checkK5K` (G5-S1's hypothesis), generic. -/
def discRank5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    (c : KCert5K K W) : Bool :=
  match superF inp.C, D.atPrime c.p inp.C.n with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degEK s' c.E
    checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci s' &&
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    checkMults s' c.E && discAllK R (ratPtK w).1 (ratPtK w).2 s' c.E && 1 ≤ d && G5.notDA c.E c.A &&
    leftInvPK R c.L (taylorMK inp.C.n f (ratPtK w).1 (ratPtK w).2 d.toNat) d.toNat

end Exec

/-! ## D.3 G5's meaning over `K` (G5-D8, generic) -/

section Meaning

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **GI5-D5 (generic).** G5's pessimistic answer to the torsion question on the cited `D`. -/
def PessTorsionK (C : Curve K) [Fact (Irreducible C.toPolyK)] (s : WSuppK K W) (D : Mults) : Prop :=
  ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ (E : Risch.GC.K.Divisor C) (a : FF C),
    ⇑E = (fun P => (k : ℤ) * Risch.GC.K.wdivFun C s D P) ∧ Risch.GC.K.PrincipalRel C E 0 a

/-- **G5-D8 (generic).** -/
def G5ResultK.Holds (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)] :
    G5ResultK K W → Prop
  | .nonTorsion _ => PessTorsionK inp.C inp.s inp.D
  | .torsion c => ∃ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P) ∧
        Risch.GC.K.PrincipalRel inp.C E 0 a
  | .refused _ => True

end Meaning

end Risch.GC.K
