import Risch.G5.RepDefs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# ADR 0038 (G5 on superelliptic curves): the definitions

The definitions of `notes/decisions/0038-g5-superelliptic.md` (signed off by the lead,
2026-11-17), verbatim from its Appendix A: G5-D1–G5-D8, `discRank5` (G5-S1's hypothesis), and the
proof-side helpers of P3 and P4 (`qpPoly`, `InR`, `sheetExp`, `shiftQp`, `IntPS`, `baseW`,
`piHat`). The statements are proved in the other `Risch/G5/` modules.

The torsion question on ADR 0035's cited divisor `D` (`PessTorsion`), for superelliptic curves
`yⁿ = f(x)` (`gcd(n, deg f) = 1`), decided by one prime:
- **torsion:** a principal-divisor certificate for `m·D` (ADR 0029's `checkPrin`);
- **non-torsion:** `m·D ~ X = E − d·A` (ADR 0029's `checkPrin`), where `A` is a rational non-branch
  affine place, every point of `E` lies in `A`'s residue disc mod `p` (check (i)), and the Taylor
  matrix of the holomorphic differentials `xⁱ dx/yʲ` at `A` has rank `d` mod `p` (check (ii)).

Everything a certificate carries is a witness (rule 9c).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

/-! ## G5-D1: superelliptic curves (recognized from ADR 0029's `Curve`) -/

/-- **G5-D1.** `C` is `yⁿ − f(x)`: `low = [−f, 0, …, 0]`. Returns `f`. -/
def superF (C : Curve) : Option PQ :=
  if C.Valid && (C.low.drop 1).all (· == 0) then some (-(C.low.getD 0 0)) else none

/-- **G5-D1.** The genus `(n − 1)(deg f − 1)/2` (when `gcd(n, deg f) = 1`). -/
def supGenus (n d : ℕ) : ℕ := (n - 1) * (d - 1) / 2

/-- **G5-D1** (as amended by ADR 0038 amendment H, draft). The run's scope (not the checker's):
superelliptic, `gcd(n, deg f) = 1`, genus `≥ 1`. The bound `genus ≤ 4` (the lead's exclusion of
genus `≥ 5`, 2026-11-17, "nothing was tested there") is lifted: no proof used it. -/
def inScope5 (C : Curve) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree
  | none => false

/-! ## G5-D2: `p`-adic reading of rationals (exact) -/

/-- `q ∈ ℤ_(p)`. -/
def pInt (p : ℕ) (q : ℚ) : Bool := q.den % p != 0
/-- `q ∈ p·ℤ_(p)`. -/
def pZero (p : ℕ) (q : ℚ) : Bool := pInt p q && q.num % (p : ℤ) == 0
/-- `q ∈ ℤ_(p)ˣ`. -/
def pUnit (p : ℕ) (q : ℚ) : Bool := pInt p q && q.num % (p : ℤ) != 0
/-- Every coefficient of `a` is `p`-integral. -/
def polyInt (p : ℕ) (a : PQ) : Bool := (List.range (a.natDegree + 1)).all fun i => pInt p (a.coeff i)
/-- Every coefficient of `a` lies in `p·ℤ_(p)`. -/
def polyZero (p : ℕ) (a : PQ) : Bool := (List.range (a.natDegree + 1)).all fun i => pZero p (a.coeff i)

/-! ## G5-D3: good reduction -/

/-- **G5-D3.** The Bézout witness for `f̄` squarefree: `s·f + t·f′ = 1`. -/
structure GoodW where
  s : PQ
  t : PQ
deriving Inhabited

/-- **G5-D3.** `p` is an eligible prime for `yⁿ = f`: prime, odd, `p ≡ 1 (mod n)` (so `p ∤ n`
and the `n` sheets over `A`'s `x`-disc are defined over `ℤ_p`), `f`, `s`, `t` `p`-integral,
`lc f` a `p`-unit, `s·f + t·f′ = 1` (so `f̄` is squarefree of the same degree). -/
def goodRed5 (p n : ℕ) (f : PQ) (w : GoodW) : Bool :=
  decide p.Prime && p != 2 && p % n == 1 &&
  polyInt p f && polyInt p w.s && polyInt p w.t && pUnit p (f.coeff f.natDegree) &&
  w.s * f + w.t * CPolynomial.derivative f == 1

/-! ## G5-D4: the holomorphic differentials and their Taylor matrix at `A` -/

/-- **G5-D4.** The indices `(i, j)` of the holomorphic differentials `xⁱ dx / yʲ` on `yⁿ = f`,
`gcd(n, deg f) = 1`: `1 ≤ j ≤ n − 1`, `n·i ≤ j·deg f − n − 1`. There are `g` of them. -/
def holoIdx (n d : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).flatMap fun j' =>
    let j := j' + 1
    (List.range (j * d + 1)).filterMap fun i => if n * i + n + 1 ≤ j * d then some (i, j) else none

/-- Truncated power series over `ℚ` (coefficient lists). -/
def sget (a : List ℚ) (k : ℕ) : ℚ := a.getD k 0
def sMul (K : ℕ) (a b : List ℚ) : List ℚ :=
  (List.range K).map fun k => ((List.range (k + 1)).map fun i => sget a i * sget b (k - i)).sum

/-- The first `K` coefficients of `f(a + t)`. -/
def shiftC (f : PQ) (a : ℚ) (K : ℕ) : List ℚ :=
  (List.range K).map fun k =>
    ((List.range (f.natDegree + 1)).map fun i =>
      if k ≤ i then f.coeff i * (Nat.choose i k : ℚ) * a ^ (i - k) else 0).sum

/-- `F^α` to `K` terms for `F₀ = 1`, from `F·s′ = α·F′·s`:
`(k + 1)·s_{k+1} = Σ_{i ≤ k} (α(i + 1) − (k − i))·F_{i+1}·s_{k−i}`. -/
def powSer (α : ℚ) (F : List ℚ) (K : ℕ) : List ℚ :=
  (List.range K).foldl (fun s k =>
    if k + 1 < K then
      s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
        (α * ((i : ℚ) + 1) - ((k : ℚ) - i)) * sget F (i + 1) * sget s (k - i)).sum / ((k : ℚ) + 1)]
    else s) [1]

/-- **G5-D4.** Row `(i, j)` of the Taylor matrix at `A = (x_A, y_A)`, parameter `t = x − x_A`,
columns `0 … K − 1`: the coefficients of `(x_A + t)ⁱ · y_A⁻ʲ · (f(x_A + t)/f(x_A))^{−j/n}`. -/
def taylorRow (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) (ij : ℕ × ℕ) : List ℚ :=
  let fA := f.eval xA
  let F := (shiftC f xA K).map (· / fA)
  let xi := shiftC (pX ^ ij.1) xA K
  sMul K xi ((powSer (-(ij.2 : ℚ) / n) F K).map (· * yA⁻¹ ^ ij.2))

/-- **G5-D4.** The `g × K` Taylor matrix (rows: `holoIdx`). -/
def taylorM (n : ℕ) (f : PQ) (xA yA : ℚ) (K : ℕ) : List (List ℚ) :=
  (holoIdx n f.natDegree).map (taylorRow n f xA yA K)

/-- **G5-D4.** `L·M ≡ I_K (mod p)` for the `K` columns of `M`: every entry of `L` and `M` is
`p`-integral and each entry of `L·M − I` lies in `p·ℤ_(p)` (so `M̄` has rank `K` over `F_p`). -/
def leftInvP (p : ℕ) (L : List (List ℚ)) (M : List (List ℚ)) (K : ℕ) : Bool :=
  L.length == K && L.all (fun r => r.length == M.length && r.all (pInt p)) &&
  M.all (fun r => r.all (pInt p)) &&
  (List.range K).all fun a => (List.range K).all fun b =>
    pZero p ((((L.getD a []).zip M).map fun lr => lr.1 * sget lr.2 b).sum - if a = b then 1 else 0)

/-- Laplace determinant over `ℚ` (G5-S10's hypothesis: `A` non-Weierstrass). -/
def detQ : List (List ℚ) → ℚ
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : ℚ) else -1) * sget r j * detQ (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

/-- **G5-D4.** `A` is not a Weierstrass point of `C` (over `ℚ̄`): the `g × g` Taylor matrix (the
Wronskian of the holomorphic basis at `A`, up to factorials) is nonsingular. -/
def nonWeier5 (n : ℕ) (f : PQ) (xA yA : ℚ) : Bool :=
  detQ (taylorM n f xA yA (supGenus n f.natDegree)) != 0

/-! ## G5-D5: the disc check (check (i)) -/

/-- `a^k mod μ`. -/
def powMod (μ a : PQ) : ℕ → PQ
  | 0 => nred μ 1
  | k + 1 => nred μ (powMod μ a k * a)

/-- **G5-D5.** `a ∈ ℤ_(p)[z]/(μ)` is topologically nilpotent: `μ` monic and `p`-integral, `a mod μ`
`p`-integral, and `(a mod μ)^{deg μ} ≡ 0 (mod p, μ)`. Then every conjugate of `a` in `ℚ̄_p` has
norm `< 1`. -/
def nilP (p : ℕ) (μ a : PQ) : Bool :=
  μ.coeff μ.natDegree == 1 && polyInt p μ && polyInt p (nred μ a) &&
  polyZero p (powMod μ (nred μ a) μ.natDegree)

/-- **G5-D5.** The listed finite place `w` lies in `A`'s residue disc on `A`'s sheet: unramified
(`e = 1`), and `x − x_A`, `y − y_A` are topologically nilpotent at it (`α`, `ys₀` in its residue
field `ℚ[z]/(μ)`). -/
def inDisc (p : ℕ) (xA yA : ℚ) (w : PlaceW) : Bool :=
  w.e == 1 && nilP p w.μ (w.α - pC xA) && nilP p w.μ (lget w.ys 0 - pC yA)

/-- `A`'s coordinates from its witness (a rational finite place: `deg μ = 1`, root `r`). -/
def ratPt (w : PlaceW) : ℚ × ℚ :=
  let r := -(w.μ.coeff 0) / w.μ.coeff 1
  ((w.α).eval r, (lget w.ys 0).eval r)

/-! ## G5-D6: inputs, certificates, the checks -/

/-- **G5-D6.** The torsion question: ADR 0035's curve, base certificate parts, support and cited
`D` (`logPartUnproved D`). -/
structure TorInput5 where
  C : Curve
  B : OrderBasis
  mc : MaxCert
  Bi : OrderBasis
  mci : MaxCert
  s : WSupp
  D : Mults
deriving Inhabited

/-- **G5-D6.** The non-torsion certificate (witnesses only). -/
structure KCert5 where
  p : ℕ
  m : ℕ
  ext : List FibreW
  A : ℕ × ℕ
  E : Mults
  pc : PCert
  gw : GoodW
  L : List (List ℚ)
  rep : SRep
deriving Inhabited

/-- **G5-D6.** The torsion certificate: `m·D = (a)`. -/
structure TCert5 where
  m : ℕ
  ext : List FibreW
  pc : PCert
  rep : SRep
deriving Inhabited

/-- The support extended by the certificate's fibres. -/
def extS (s : WSupp) (ext : List FibreW) : WSupp := ⟨s.fins ++ ext, s.inf⟩
/-- `D` padded with zeros on the extra fibres. -/
def extD (D : Mults) (ext : List FibreW) : Mults :=
  ⟨D.fin ++ ext.map fun fw => fw.places.map fun _ => 0, D.inf⟩
/-- `k·D`. -/
def scaleM (k : ℤ) (D : Mults) : Mults := ⟨D.fin.map (·.map (k * ·)), D.inf.map (k * ·)⟩

/-- `deg E` over the finite places: `Σ mult · deg μ`. -/
def degE (s : WSupp) (E : Mults) : ℤ :=
  ((s.fins.zip E.fin).flatMap fun fm => (fm.1.places.zip fm.2).map fun wk =>
    wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-- `X = E − d·A` (multiplicities). -/
def xMults (E : Mults) (A : ℕ × ℕ) (d : ℤ) : Mults :=
  ⟨E.fin.modify A.1 (·.modify A.2 (· - d)), E.inf⟩

/-- The listed places with positive multiplicity in `E` all pass `inDisc`; every multiplicity is
`≥ 0`; `E` is zero at infinity. -/
def discAll (p : ℕ) (xA yA : ℚ) (s : WSupp) (E : Mults) : Bool :=
  E.fin.all (·.all (0 ≤ ·)) && E.inf.all (· == 0) &&
  (s.fins.zip E.fin).all fun fm => (fm.1.places.zip fm.2).all fun wk =>
    wk.2 == 0 || inDisc p xA yA wk.1

/-- `E ≠ d·A`: some place other than `A` has positive multiplicity. -/
def notDA (E : Mults) (A : ℕ × ℕ) : Bool :=
  (List.range E.fin.length).any fun i => (List.range (E.fin.getD i []).length).any fun j =>
    (i, j) != A && 0 < (E.fin.getD i []).getD j 0

/-- **G5-D6.** The base point: a listed finite rational unramified place, `y_A` a `p`-unit
(so `A` is not a branch point, mod `p` either), `x_A` `p`-integral. -/
def baseOK (p : ℕ) (s : WSupp) (A : ℕ × ℕ) : Bool :=
  A.1 < s.fins.length && A.2 < ((s.fins.getD A.1 default).places).length &&
  let w := (s.fins.getD A.1 default).places.getD A.2 default
  w.μ.natDegree == 1 && w.e == 1 && pInt p (ratPt w).1 && pUnit p (ratPt w).2

/-- **G5-D6. The non-torsion check** (the checker; no genus conjunct: the scope is the run's).
`m ≥ 1`; superelliptic with `gcd(n, deg f) = 1`; `p` eligible (G5-D3); the base point; `E ≥ 0`,
finite, every point in `A`'s disc (check (i)); `d = deg E ≥ 1` and `E ≠ d·A`; `m·D = X + (a)`
with `X = E − d·A` (ADR 0029's `checkPrin` on the extended support); the left inverse of the
Taylor matrix's `d` columns mod `p` (check (ii)). Amendment C (2026-11-18): everything is read on
`s′ = extS (repS inp.s c.rep) c.ext`, and the first conjunct `checkRepOld` checks the old fibres the
replacement touches (with `checkPrin`'s `checkSupp s′` it gives `checkSupp inp.s`). -/
def checkK5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPt w).1
    let yA := (ratPt w).2
    let d := degE s' c.E
    checkRepOld inp.C inp.B inp.Bi inp.s c.rep &&
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p xA yA s' c.E &&
    1 ≤ d && notDA c.E c.A &&
    checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext)) (xMults c.E c.A d) c.pc &&
    leftInvP c.p c.L (taylorM inp.C.n f xA yA d.toNat) d.toNat

/-- **G5-D6. The torsion check:** `checkRepOld`, `m ≥ 1` and `m·D = 0 + (a)` on
`s′ = extS (repS inp.s c.rep) c.ext` (amendment C). -/
def checkTor5 (inp : TorInput5) (c : TCert5) : Bool :=
  let s' := extS (repS inp.s c.rep) c.ext
  checkRepOld inp.C inp.B inp.Bi inp.s c.rep &&
  1 ≤ c.m &&
  checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext))
    (scaleM 0 (extD inp.D c.ext)) c.pc

/-! ## G5-D7: the run (provenance bodies: `stepG5`, `searchG5`, `rischG5`) -/

/-- **G5-D7.** Bounds: primes are tried in increasing order up to `maxP`. -/
structure Bounds5 where
  maxP : ℕ
deriving Inhabited

/-- **G5-D7.** Refusals: out of scope (not superelliptic, `gcd(n, deg f) ≠ 1`, genus `0`; genus
`≥ 5` too before amendment H), or no certificate passed at any prime `≤ maxP`. -/
inductive G5Refuse
  | outOfScope
  | noCertificate (b : Bounds5)

inductive G5Result
  | nonTorsion (c : KCert5)
  | torsion (c : TCert5)
  | refused (r : G5Refuse)

/-- The producer (untrusted): per prime, a candidate certificate of either kind. -/
abbrev Prod5 := TorInput5 → ℕ → Option (KCert5 ⊕ TCert5)

/-- **G5-D7.** One prime: the producer's candidate, kept only if its check passes and its prime
is `p` (for a non-torsion certificate). -/
def stepG5 (prod : Prod5) (inp : TorInput5) (p : ℕ) : Option G5Result :=
  match prod inp p with
  | some (.inl c) => if c.p == p && checkK5 inp c then some (.nonTorsion c) else none
  | some (.inr t) => if checkTor5 inp t then some (.torsion t) else none
  | none => none

/-- **G5-D7.** The search: the first `p ≤ maxP` whose step answers. -/
def searchG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : Option G5Result :=
  ((List.range (b.maxP + 1)).filterMap (stepG5 prod inp)).head?

/-- **G5-D7. The run.** -/
def rischG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : G5Result :=
  if !inScope5 inp.C then .refused .outOfScope
  else match searchG5 prod inp b with
    | some r => r
    | none => .refused (.noCertificate b)

/-! ## G5-D8: the meaning -/

section Meaning

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **G5-D8.** `nonTorsion` claims `PessTorsion` (ADR 0035's GI5-D5) of the cited `D`;
`torsion c` claims `c.m·D` principal; refusals claim nothing. -/
def G5Result.Holds : G5Result → Prop
  | .nonTorsion _ => PessTorsion inp.C inp.s inp.D
  | .torsion c => ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a
  | .refused _ => True

end Meaning

section Statements

/-- The disc and rank part of `checkK5` (everything but `checkPrin`), with `checkSupp`. -/
def discRank5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degE s' c.E
    checkSupp inp.C inp.B inp.mc inp.Bi inp.mci s' &&
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p (ratPt w).1 (ratPt w).2 s' c.E && 1 ≤ d && notDA c.E c.A &&
    leftInvP c.p c.L (taylorM inp.C.n f (ratPt w).1 (ratPt w).2 d.toNat) d.toNat

end Statements

section Internal

open IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

/-- `PQ` (CompPoly) into `ℚ_[p][X]`. -/
noncomputable def qpPoly (p : ℕ) [Fact p.Prime] (a : PQ) : Polynomial ℚ_[p] :=
  (CPolynomial.toPoly a).map (algebraMap ℚ ℚ_[p])

/-- `z ∈ R = ℚ[x, y]/(yⁿ − f)` with coordinates `b`: `z = Σ_{k<n} b_k(x)·yᵏ`. -/
def InR (C : Curve) (z : FF C) (b : Fin C.n → Polynomial ℚ) : Prop :=
  z = ∑ k, algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) (b k)) *
    yF C ^ (k : ℕ)

/-- The expansion of `Σ b_k(x)·yᵏ` at `x = x_A + t` on the branch `y = Y(t)`. -/
noncomputable def sheetExp (xA : ℚ) (Y : PowerSeries ℚ_[p]) {n : ℕ} (b : Fin n → Polynomial ℚ) :
    PowerSeries ℚ_[p] :=
  ∑ k, ((((b k).map (algebraMap ℚ ℚ_[p])).comp (Polynomial.X + Polynomial.C (xA : ℚ_[p])) :
    Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) * Y ^ (k : ℕ)

/-- `f(x_A + t)` as a power series over `ℚ_p`. -/
noncomputable def shiftQp (p : ℕ) [Fact p.Prime] (a : PQ) (xA : ℚ) : PowerSeries ℚ_[p] :=
  (((qpPoly p a).comp (Polynomial.X + Polynomial.C (xA : ℚ_[p])) : Polynomial ℚ_[p]) :
    PowerSeries ℚ_[p])

/-- Every coefficient in `ℤ_p`. -/
def IntPS (F : PowerSeries ℚ_[p]) : Prop := ∀ i, ‖PowerSeries.coeff i F‖ ≤ 1

/-- `A`'s witness on the extended support (as `checkK5` reads it). -/
def baseW (inp : TorInput5) (c : KCert5) : PlaceW :=
  ((extS (repS inp.s c.rep) c.ext).fins.getD c.A.1 default).places.getD c.A.2 default

/-- `π̂ = π/lc π` as an element of `ℚ(x)`. On every fibre P3c–P3e quantify over (`fw ∈ s.fins`,
`checkSupp … s`) `π` is monic (`monic_of_checkIrrQZ`), so `piHat fw.π = toPoly fw.π`; kept so the
statements survive a non-monic encoding (brief check L-2). -/
noncomputable def piHat (π : PQ) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (π.coeff π.natDegree)⁻¹ * CPolynomial.toPoly π)

end Internal

end Risch.G5
