import Risch.Jac.Sound
import Risch.Jac.RunSpec
import Risch.Jac.Disc.Series
import Mathlib.NumberTheory.Padics.Complex

/-!
# ADR 0027's definitions K1–K13 (signed off 2026-11-14 with K0–K5), verbatim

The complete torsion test for genus 2–3 (`notes/decisions/0027-complete-torsion-test.md`,
Appendix A, draft v2): the `𝔭`-adic embedding (K1), validity and reducedness (K2), the finite part
(K3), traces (K4), the kernel criterion `kcheck` (K5), the certificate (K6), the untrusted producer
and the counting fuel (K7), the bounds (K8), the provenance bodies `stepK`, `searchK`, `rischK`
(K9), the answers (K10), their meaning (K11), the proof-side definitions (K12) and the eligible
primes (K13). The statements T1–T23 are in their stages' files.
-/

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

/-! ## K1: p-adic valuations of rationals, and the 𝔭-adic image of `ℚ(√d)` (computable) -/

/-- **K1.** `v_p(n)` for `n ≥ 1` (fuel `n`; `0` for `n = 0`). -/
def vnat (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≠ 0 ∧ 2 ≤ p ∧ n % p = 0 then 1 + vnat p fuel (n / p) else 0

/-- **K1.** `v_p(q)` for `q ≠ 0` (`0` for `q = 0`; callers test `q = 0` first). -/
def vq (p : ℕ) (q : ℚ) : ℤ :=
  (vnat p q.num.natAbs q.num.natAbs : ℤ) - (vnat p q.den q.den : ℤ)

/-- **K1.** A `𝔭`-adic embedding of `ℚ(√d)` at precision `k`: `√d ↦ sk ∈ ℤ`, with
`sk² ≡ d (mod p^k)` and `sk ≡ s (mod p)` (checked by `pembOK`). For rational data only the real
parts are read and `sk` is irrelevant. -/
structure PEmb where
  p : ℕ
  s : ℕ
  k : ℕ
  sk : ℤ
  deriving DecidableEq, Repr

/-- **K1.** The image of `z = a + b√d` at precision `k`: `a + b·sk ∈ ℚ`. -/
def embQ {d : ℚ} (e : PEmb) (z : QF d) : ℚ := z.re + z.im * e.sk

/-- **K1.** `z` is *resolved* at precision `k`: its image determines `v_𝔭(z)`. Either `z` is
rational, or `v_p(a + b·sk) < v_p(b) + k` (the error `b(√d − sk)` has valuation `≥ v_p(b) + k`). -/
def resolved {d : ℚ} (e : PEmb) (z : QF d) : Bool :=
  z.im == 0 || (embQ e z != 0 && decide (vq e.p (embQ e z) < vq e.p z.im + e.k))

/-- **K1.** `v_𝔭(z)` for `z ≠ 0` resolved (`none` otherwise). -/
def vEmb {d : ℚ} (e : PEmb) (z : QF d) : Option ℤ :=
  if z ≠ 0 ∧ resolved e z then some (vq e.p (embQ e z)) else none

/-- **K1.** `z mod 𝔭` for `𝔭`-integral `z`, when the precision suffices (`none` otherwise): the image
is `p`-integral and, unless `z` is rational, `v_p(b) + k ≥ 1`. -/
def redEmb {d : ℚ} (e : PEmb) (z : QF d) : Option (ZMod e.p) :=
  if pInt e.p (embQ e z) && (z.im == 0 || decide (1 ≤ vq e.p z.im + e.k)) then
    some (modP e.p (embQ e z))
  else none

/-- **K1.** The embedding's own check: `p` an odd prime, `k ≥ 1`; for irrational data, `d`
`p`-integral, `p ∤ d`, `sk ≡ s`, `p^k ∣ sk² − d` (then `|√d_𝔭 − sk| ≤ p^{-k}` by Hensel). -/
def pembOK (d : ℚ) (rat : Bool) (e : PEmb) : Bool :=
  decide (Nat.Prime e.p) && decide (e.p ≠ 2) && decide (1 ≤ e.k) &&
  (rat || (pInt e.p d && decide (modP e.p d ≠ 0) && decide ((e.sk : ZMod e.p) = (e.s : ZMod e.p)) &&
    (((e.sk : ℚ) ^ 2 - d) == 0 || decide ((e.k : ℤ) ≤ vq e.p ((e.sk : ℚ) ^ 2 - d)))))

/-- **K1.** The pair is rational: every coefficient has imaginary part `0` (computed). -/
def ratMP {d : ℚ} [Fact (¬ IsSquare d)] (X : MP (QF d)) : Bool :=
  (List.range (X.u.natDegree + 1)).all (fun i => (X.u.coeff i).im == 0) &&
  (List.range (X.v.natDegree + 1)).all (fun i => (X.v.coeff i).im == 0)

/-! ## K2: validity and reducedness of `X` (review H-1) -/

/-- **K2 (H-1).** `X` is a valid reduced Mumford pair on `y² = f`, `deg f` odd, of degree
`≤ g = (deg f − 1)/2`: `u` monic, `deg u ≤ g`, `v = 0` or `deg v < deg u`, `u ∣ f − v²`. -/
def validRed {K : Type} [Field K] [DecidableEq K] (f : Poly K) (X : MP K) : Bool :=
  decide (Odd f.natDegree) && (X.u.leadingCoeff == 1) &&
  decide (X.u.natDegree ≤ (f.natDegree - 1) / 2) &&
  (X.v == 0 || decide (X.v.natDegree < X.u.natDegree)) &&
  ((f - X.v * X.v) % X.u == 0)

/-! ## K3: the finite part of `u` (Newton polygon) -/

/-- **K3.** The coefficients `u₀, …, u_{deg u}`. -/
def coeffs {K : Type} [Field K] [DecidableEq K] (u : Poly K) : List K :=
  (List.range (u.natDegree + 1)).map u.coeff

/-- **K3.** A polynomial from its coefficients, lowest degree first. -/
def ofList {K : Type} [Field K] [DecidableEq K] (cs : List K) : Poly K :=
  ((List.range cs.length).map fun i => CPolynomial.C (cs.getD i 0) * CPolynomial.X ^ i).sum

/-- **K3.** `(d_fin, ū_fin)`: with `v_min = min v_𝔭(uⱼ)` and `d_fin` the largest `j` attaining it,
`ū_fin = monic(red(p^{-v_min} Σ_{j ≤ d_fin} uⱼ xʲ))` (the reduction of the roots of non-negative
valuation; `deg u − d_fin` roots lie in the disc at `∞`). `none` if a coefficient is unresolved. -/
def finPart {d : ℚ} [Fact (¬ IsSquare d)] (e : PEmb) [Fact (Nat.Prime e.p)] (u : Poly (QF d)) :
    Option (ℕ × Poly (ZMod e.p)) := do
  let cs := coeffs u
  let vs ← ((List.range cs.length).filter (fun j => cs.getD j 0 ≠ 0)).mapM fun j =>
    (vEmb e (cs.getD j 0)).map fun v => (j, v)
  let vmin := (vs.map Prod.snd).foldl min (vq e.p 1)
  let j0 := (vs.filter fun jv => jv.2 = vmin).foldl (fun acc jv => max acc jv.1) 0
  let red ← (List.range (j0 + 1)).mapM fun j =>
    redEmb e (cs.getD j 0 * (((e.p : ℚ) ^ (-vmin) : ℚ) : QF d))
  pure (j0, monicize (ofList red))

/-! ## K4: traces by Newton's identities -/

/-- **K4.** Power sums `S₀, …, S_N` of the roots of a monic `u` (`S₀ = deg u`). -/
def psums {K : Type} [Field K] [DecidableEq K] (u : Poly K) (N : ℕ) : List K :=
  let n := u.natDegree
  (List.range N).foldl (fun (S : List K) k =>
    let k := k + 1
    let s := (if k ≤ n then (k : K) * u.coeff (n - k) else 0) +
      ((List.range (min (k - 1) n)).map fun i => u.coeff (n - (i + 1)) * S.getD (k - (i + 1)) 0).sum
    S ++ [-s]) [(n : K)]

/-- **K4.** `Tr_{K[x]/u}(h) = Σₖ hₖ Sₖ(u)` (`u` monic). -/
def tr {K : Type} [Field K] [DecidableEq K] (u h : Poly K) : K :=
  let S := psums u h.natDegree
  ((List.range (h.natDegree + 1)).map fun k => h.coeff k * S.getD k 0).sum

/-! ## K5: the witnesses and the kernel criterion -/

/-- **K5.** The witnesses of the kernel criterion: the centres `(c, n)` (`c` read mod `p`, `n ≥ 1`),
`q ≡ (x − a)^{-M} (mod u)` (coefficients `(re, im)`, lowest first), and a squarefree witness
`(s, t)` for `P̄` (`s P̄ + t P̄′ = 1`; coefficients mod `p`, lowest first). -/
structure KWit where
  cen : List (ℕ × ℕ)
  q : List (ℚ × ℚ)
  sqS : List ℕ
  sqT : List ℕ
  deriving DecidableEq, Repr

/-- **K5.** The least residue that is not a centre (computed). -/
def freeRes (p : ℕ) (cen : List (ℕ × ℕ)) : ℕ :=
  ((List.range p).find? fun a => !(cen.any fun cn => cn.1 % p = a)).getD 0

/-- **K5.** `q` as a polynomial over `ℚ(√d)`. -/
def qPoly (d : ℚ) [Fact (¬ IsSquare d)] (q : List (ℚ × ℚ)) : Poly (QF d) := ofList (q.map fun ab => (⟨ab.1, ab.2⟩ : QF d))

/-- **K5 (the kernel criterion; THEOREM-K §5, H-1).** For `P` (level 0, `deg P = 2g + 1`) and a
pair `X` over `ℚ(√d)`, at the embedding `e`:
1. `X` valid and reduced for `g = (deg P − 1)/2` (`validRed`), `deg u ≥ 1`; `p > g`;
2. `P` `p`-integral, `lc(P)` a unit, `P̄` squarefree (witness);
3. `ū_fin = ∏ (x − cᵢ)^{nᵢ}` (`finPart`), centres distinct mod `p`, `nᵢ ≥ 1`;
4. Weierstrass centres (`P̄(cᵢ) = 0`) have even `nᵢ`;
5. `(x − a)^M q ≡ 1 (mod u)` (`a = freeRes`, `M = #centres + g`), and at every other centre the
   trace `Tᵢ = Tr(v · ∏_{j ≠ i}(x − cⱼ) · q)` is `𝔭`-integral with `Tᵢ ≡ 0 (mod 𝔭)`. -/
def kcheck (P : Lvl 0) {d : ℚ} [Fact (¬ IsSquare d)] (e : PEmb) [Fact (Nat.Prime e.p)]
    (X : MP (QF d)) (w : KWit) : Bool :=
  let p := e.p
  let PQ := polyQF d P
  let g := genus P
  let Pb := pbarPoly p P
  let q := qPoly d w.q
  let a := freeRes p w.cen
  let M := w.cen.length + g
  let isW := fun (c : ZMod p) => decide (CPolynomial.eval c Pb = 0)
  let wpoly := fun (i : ℕ) =>
    ((List.range w.cen.length).filter (· ≠ i)).foldl
      (fun acc j => acc * (CPolynomial.X - CPolynomial.C (((w.cen.getD j (0, 0)).1 : ℚ) : QF d))) 1
  -- 1. validity, reducedness, the prime
  validRed PQ X && decide (1 ≤ X.u.natDegree) && decide (g < p) &&
  -- 2. the curve mod p
  ((List.range (pdeg P + 1)).all fun i => pInt p (pcoeff P i)) &&
  decide (modP p (pcoeff P (pdeg P)) ≠ 0) &&
  (ofList (w.sqS.map fun n => (n : ZMod p)) * Pb +
    ofList (w.sqT.map fun n => (n : ZMod p)) * CPolynomial.derivative Pb == 1) &&
  -- 3. the centres
  (match finPart e X.u with
   | none => false
   | some (dfin, ub) =>
     (w.cen.all fun cn => decide (1 ≤ cn.2)) &&
     decide ((w.cen.map fun cn => ((cn.1 : ZMod p))).Nodup) &&
     (w.cen.foldl (fun acc cn => acc * (CPolynomial.X - CPolynomial.C (cn.1 : ZMod p)) ^ cn.2) 1
       == ub) &&
     decide (dfin = (w.cen.map Prod.snd).sum)) &&
  -- 4. Weierstrass centres: even multiplicity
  (w.cen.all fun cn => !isW (cn.1 : ZMod p) || cn.2 % 2 == 0) &&
  -- 5. the Bézout witness and the branch balance
  ((((CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M * q) % X.u) == 1) &&
  ((List.range w.cen.length).all fun i =>
    isW ((w.cen.getD i (0, 0)).1 : ZMod p) ||
      (let T := tr X.u (X.v * wpoly i * q)
       T == 0 || (match redEmb e T with | some t => t == 0 | none => false)))

/-! ## K6: the certificate -/

/-- **K6.** The certificate: ADR 0020's residue witnesses, the embedding, `m` (any `m ≥ 1` whose check
passes; not trusted), and the criterion's witnesses (rule 9c: witnesses only). -/
structure KCert where
  res : TorCert
  e : PEmb
  m : ℕ
  w : KWit

/-- **K6.** `X = red(m·D)`, computed by the run (Cantor over `ℚ(√d)`, ADR 0023 J3). -/
def XK (inp : HypInput) (c : KCert) [Fact (¬ IsSquare c.res.d)] : MP (QF c.res.d) :=
  cnsmul (genus inp.P) (polyQF c.res.d inp.P) (resDiv inp.P c.res) c.m

/-- **K6.** The scope of the run and of completeness (T19, T21): genus 2 or 3 (`deg P ∈ {5, 7}`);
not a conjunct of `checkK`. -/
def inScopeK (inp : HypInput) : Bool := decide (pdeg inp.P = 5 ∨ pdeg inp.P = 7)

/-- **K6.** The non-torsion certificate's prime part. -/
def checkKPrime (inp : HypInput) (c : KCert) [Fact (¬ IsSquare c.res.d)] : Bool :=
  if hp : Nat.Prime c.e.p then
    haveI : Fact (Nat.Prime c.e.p) := ⟨hp⟩
    pembOK c.res.d (ratRes inp c.res) c.e && decide (1 ≤ c.m) &&
      kcheck inp.P c.e (XK inp c) c.w
  else false

/-- **K6.** The non-torsion certificate: the residue part (ADR 0023's `checkRes`) and the prime part.
No genus conjunct (lead, 2026-11-14, answer 4): soundness holds in every genus; the genus `≤ 3`
restriction is T19's (completeness) and the run's (`rischK`). -/
def checkK (inp : HypInput) (c : KCert) : Bool :=
  checkRes inp c.res &&
  if h : ¬ (IsSquare c.res.d.num ∧ IsSquare (c.res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare h
    checkKPrime inp c
  else false

/-- **K6.** The torsion certificate: `m·D = 0` exactly (`m ≥ 1`). -/
def checkKTor (inp : HypInput) (c : KCert) : Bool :=
  checkRes inp c.res && decide (1 ≤ c.m) &&
  if h : ¬ (IsSquare c.res.d.num ∧ IsSquare (c.res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare h
    decide ((XK inp c).u.natDegree = 0)
  else false

/-! ## K7–K9: the producer, the bounds, the answers, the run (provenance bodies: K9) -/

/-- **K7 (untrusted).** Multiplicity of the root `c` (fuel). -/
def multAt {p : ℕ} [Fact (Nat.Prime p)] (c : ZMod p) : ℕ → Poly (ZMod p) → ℕ
  | 0, _ => 0
  | fuel + 1, P =>
    if P ≠ 0 ∧ CPolynomial.eval c P = 0 then
      1 + multAt c fuel (P / (CPolynomial.X - CPolynomial.C c))
    else 0

/-- **K7 (untrusted).** `s a + t b = 1` from `xgcd` (when the gcd is a nonzero constant). -/
def bezout1 {K : Type} [Field K] [DecidableEq K] (a b : Poly K) : Poly K × Poly K :=
  let r := CPolynomial.xgcd a b
  let c := (r.1.coeff 0)⁻¹
  (CPolynomial.C c * r.2.1, CPolynomial.C c * r.2.2)

/-- **K7 (untrusted).** `√d mod p^k` by Hensel from `s` (`k` Newton steps on integers mod `p^k`). -/
def henselSqrt (p : ℕ) (d : ℚ) (s k : ℕ) : ℤ :=
  let pk : ℤ := (p : ℤ) ^ k
  let dk : ℤ := ((modP (p ^ k) d : ZMod (p ^ k)).val : ℤ)
  (List.range k).foldl (fun x _ =>
    let num := x * x - dk
    let inv := (((2 * x : ℤ) : ZMod (p ^ k))⁻¹).val
    (x - num * (inv : ℤ)) % pk) (s : ℤ)

/-- **K7 (untrusted).** The producer: the witnesses for `X` at `e`. -/
def kprod (P : Lvl 0) {d : ℚ} [Fact (¬ IsSquare d)] (e : PEmb) [Fact (Nat.Prime e.p)]
    (X : MP (QF d)) : KWit :=
  let p := e.p
  let g := genus P
  let ub := ((finPart e X.u).map Prod.snd).getD 0
  let cen := ((List.range p).map fun (c : ℕ) => (c, multAt ((c : ℕ) : ZMod p) ub.natDegree ub)).filter
    fun cn => 1 ≤ cn.2
  let a := freeRes p cen
  let M := cen.length + g
  let q := (bezout1 ((CPolynomial.X - CPolynomial.C (((a : ℚ)) : QF d)) ^ M) X.u).1 % X.u
  let Pb := pbarPoly p P
  let st := bezout1 Pb (CPolynomial.derivative Pb)
  ⟨cen, (coeffs q).map fun z => (z.re, z.im), (coeffs st.1).map ZMod.val, (coeffs st.2).map ZMod.val⟩

/-- **K7.** The counting fuel for `m`: the number of reduced pairs over `F_p` is at most
`Σ_{i ≤ g} p^{2i} ≤ (g + 1) p^{2g}` (no Weil bound needed). -/
def ordFuelK (p g : ℕ) : ℕ := (g + 1) * p ^ (2 * g) + 1

/-- **K8.** The bounds: primes `p ≤ maxP`, precisions `k ≤ maxK`. -/
structure KBounds where
  maxP : ℕ
  maxK : ℕ
  deriving DecidableEq, Repr

/-- **K9 (provenance body).** One prime: every `s ∈ sqrtsFor p inp res`, `D̄` (`redMP`), `m` by
`ordMod` (fuel `ordFuelK`), then the torsion certificate or, for `k = 1 … maxK`, the producer's
witnesses at precision `k`; the first certificate whose check passes. -/
def stepK (bK : KBounds) (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] (p : ℕ)
    [Fact (Nat.Prime p)] : Option KCert :=
  (sqrtsFor p inp res).findSome? fun s =>
    match redMP p s (resDiv inp.P res) with
    | none => none
    | some Dbar =>
      match ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuelK p (genus inp.P)) with
      | none => none
      | some m =>
        let X := cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) m
        if X.u.natDegree = 0 then some ⟨res, ⟨p, s, 1, s⟩, m, ⟨[], [], [], []⟩⟩
        else
          (List.range bK.maxK).findSome? fun k =>
            let e : PEmb := ⟨p, s, k + 1, henselSqrt p res.d s (k + 1)⟩
            haveI : Fact (Nat.Prime e.p) := ‹Fact (Nat.Prime p)›
            let c : KCert := ⟨res, e, m, kprod inp.P e X⟩
            if checkK inp c then some c else none

/-- **K9 (provenance body).** The search: primes `p ≤ maxP` in increasing order; the first prime
whose step yields a certificate. -/
def searchK (bK : KBounds) (inp : HypInput) (res : TorCert) : Option KCert :=
  if hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare hd
    ((List.range (bK.maxP + 1)).filter Nat.Prime).findSome? fun p =>
      if hp : Nat.Prime p then
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        stepK bK inp res p
      else none
  else none

/-- **K10.** Why the step refused (it claims nothing). -/
inductive KRefuse where
  /-- `m·D = 0` exactly for the cited `m` (from the first prime whose step answered): the class's
  order divides `m` (computational meaning) -/
  | torsionK (m : ℕ)
  /-- no prime `p ≤ maxP` gave a certificate (computational meaning: T18 `rischK_src` gives
  `searchK = none`, and T17 `searchK_none_iff` characterizes it) -/
  | noPrime (b : SearchBounds) (bK : KBounds)
  /-- the residue witnesses passed, but the input is outside genus 2–3 (ADR 0023's refusal kept) -/
  | outOfScope (b : SearchBounds)
  deriving DecidableEq, Repr

/-- **K10.** The answer. -/
inductive KResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | jac (r : JacResult K inp)
  | notElementaryK (c : KCert) (h : checkK inp c = true)
  | refused (r : TorResult K inp) (why : KRefuse)

/-- **K9 (provenance body).** The run: ADR 0023's `rischJac` first (unchanged); on its
`noCertificate b` refusal, the residue witnesses again (`prodR`, the same producer), then, in genus
2–3, `searchK bK`. -/
def rischK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds)
    (inp : HypInput) : KResult K inp :=
  match rischJac prodA prodL prodK prodT prodR b inp with
  | .refused r (.noCertificate b') =>
    match prodR inp with
    | none => .refused r (.outOfScope b')
    | some res =>
      if checkRes inp res && inScopeK inp then
        match searchK bK inp res with
        | none => .refused r (.noPrime b' bK)
        | some c =>
          if checkKTor inp c then .refused r (.torsionK c.m)
          else if h : checkK inp c = true then .notElementaryK c h
          else .refused r (.noPrime b' bK)
      else .refused r (.outOfScope b')
  | j => .jac j

/-! ## K11: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **K11.** `notElementaryK`: the source names no generator and has no elementary integral, with
any constants (as ADR 0023's J12); refusals claim nothing. -/
def KResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : KResult K inp → Prop
  | .jac r => r.Holds R
  | .notElementaryK .. => inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## K12: the proof-side definitions the statements use (p-adic; noncomputable) -/

section PAdic

variable {p : ℕ} [Fact p.Prime]

/-- **K12.** Good reduction of `P` at `p` (level 0, rational): `p`-integral, `lc` a unit, `deg P`
odd, `P̄` squarefree. -/
def GoodRed (p : ℕ) [Fact p.Prime] (P : Lvl 0) : Prop :=
  (∀ i, pInt p (pcoeff P i) = true) ∧ modP p (pcoeff P (pdeg P)) ≠ 0 ∧ Odd (pdeg P) ∧
    Squarefree (CPolynomial.toPoly (pbarPoly p P))

open Classical in
/-- **K12 (the disc pattern (K1), THEOREM-K Def. 1.1)**, over `ℚ̄_p = PadicAlgCl p`, for `f, u, v`
over `ℚ̄_p`: for every centre `c` (`‖c‖ ≤ 1`) and every `y_c` with `y_c² = f(c)`, the roots `α` of
`u` near `c` (`‖α − c‖ < 1`) are even in number if `‖y_c‖ < 1` (a Weierstrass disc), and otherwise
as many have `v(α)` near `y_c` as near `−y_c` (a pair disc). Roots with `‖α‖ > 1` (the disc at
`∞`) are unconstrained. -/
def K1Pattern (f u v : Polynomial (PadicAlgCl p)) : Prop :=
  ∀ c : PadicAlgCl p, ‖c‖ ≤ 1 → ∀ yc : PadicAlgCl p, yc ^ 2 = f.eval c →
    (‖yc‖ < 1 → Even (u.roots.filter fun α => ‖α - c‖ < 1).card) ∧
    (‖yc‖ = 1 →
      (u.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖v.eval α - yc‖ < 1).card =
      (u.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖v.eval α + yc‖ < 1).card)

/-- **K12.** A polynomial over `ℚ(√d)`, mapped into `ℚ̄_p` by `σ`. -/
noncomputable def polyCl {d : ℚ} (σ : QF d →+* PadicAlgCl p) (f : Poly (QF d)) :
    Polynomial (PadicAlgCl p) :=
  (CPolynomial.toPoly f).map σ

/-- **K12.** `σ` is the embedding `e` describes: for irrational data, `|σ(√d) − sk| ≤ p^{-k}`. -/
def EmbAgrees {d : ℚ} (σ : QF d →+* PadicAlgCl p) (e : PEmb) (rat : Bool) : Prop :=
  rat = true ∨ ‖σ (QF.ω d) - ((e.sk : ℚ) : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-(e.k : ℤ))

/-- **K12.** The power sums of a polynomial over `ℤ_p` as residues: `Sₙ(W) = resP W (Xⁿ W′)`. -/
noncomputable def psumZ (W : Polynomial ℤ_[p]) (n : ℕ) : ℚ_[p] :=
  ((Risch.Jac.Padic.resP W (Polynomial.X ^ n * Polynomial.derivative W) : ℤ_[p]) : ℚ_[p])

/-- **K12.** `W* = xᵏ W(1/x)` as a power series over `ℚ_p`. -/
noncomputable def revPS (W : Polynomial ℤ_[p]) : PowerSeries ℚ_[p] :=
  Risch.Jac.Padic.ps W.reverse

end PAdic

/-! ## K13: the eligible primes (completeness, T19) -/

/-- **K13 (the eligible primes).** A prime is *eligible* for `(inp, res)` if it is odd, `p > g`,
`P` has good reduction at `p`, `p` splits in `ℚ(√d)` (or the residue data are rational), and `D` is
`𝔭`-integral for some `s ∈ sqrtsFor p inp res`. -/
def Eligible (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] (p : ℕ) : Prop :=
  ∃ hp : Nat.Prime p, p ≠ 2 ∧ genus inp.P < p ∧
    (haveI : Fact (Nat.Prime p) := ⟨hp⟩; GoodRed p inp.P) ∧
    ∃ s ∈ sqrtsFor p inp res, (haveI : Fact (Nat.Prime p) := ⟨hp⟩;
      (redMP p s (resDiv inp.P res)).isSome)

end Risch.JacK
