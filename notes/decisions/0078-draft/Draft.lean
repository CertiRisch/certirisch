import Risch.Display.Core
import CompPoly.Multivariate.Operations
/-! # DRAFT v1 (scratch, for review and sign-off): one display checker, "atoms with relations" (ADR 0078)

`d/dx` of the printed tree (`derivD`, signed) minus the integrand is written as a fraction of polynomials over `ℚ` in
**atoms**. An atom is a formula (`x`, a parameter, `√u`, `e^u`, `log u`, `sin u`, ...); its value at `t` is the formula's
value. A certificate adds **rules** `atom^L = fraction` one at a time, each checked, used from then on to keep numerators
reduced; at the end the difference must reduce to `0`. Everything is read at one point `t`: no field, no gcd, no
independence of the atoms, no anchor. -/

namespace Risch.Display.Atoms
open Risch Risch.Printed Risch.Display CPoly

/-! ## Definitions -/

/-- **A-D1.** Syntactic equality (`algRoot` and the curve variable: never equal). -/
def same : DExpr → DExpr → Bool
  | .x, .x | .pi, .pi => true
  | .param i, .param j => i == j
  | .rat p, .rat q => p == q
  | .add a b, .add c d | .mul a b, .mul c d => same a c && same b d
  | .zpow a k, .zpow b l => same a b && k == l
  | .rpow a p, .rpow b q => same a b && p == q
  | .neg a, .neg b | .inv a, .inv b | .exp a, .exp b | .log a, .log b | .abs a, .abs b | .sin a, .sin b
  | .cos a, .cos b | .tan a, .tan b | .cot a, .cot b | .sec a, .sec b | .csc a, .csc b | .sinh a, .sinh b
  | .cosh a, .cosh b | .tanh a, .tanh b | .coth a, .coth b | .sech a, .sech b | .csch a, .csch b
  | .arctan a, .arctan b | .arcsin a, .arcsin b | .arccos a, .arccos b | .floor a, .floor b => same a b
  | _, _ => false

/-- **A-D1.** The same condition. -/
def sameC : Cond → Cond → Bool
  | .ne0 a, .ne0 b | .pos a, .pos b | .cosNe0 a, .cosNe0 b | .sinNe0 a, .sinNe0 b | .absLt1 a, .absLt1 b
  | .nonInt a, .nonInt b => same a b
  | _, _ => false

/-- **A-D2.** Polynomials over `ℚ` in the atoms. -/
abbrev Pol (n : ℕ) := CMvPolynomial n ℚ

/-! Exponent lists over a list `B` of polynomials (missing entries are `0`). -/
/-- `Π Bⱼ^{eⱼ}`. -/
def pw {n : ℕ} : List (Pol n) → List ℕ → Pol n
  | b :: B, e :: E => if e = 0 then pw B E else b ^ e * pw B E
  | _, _ => 1
def addE : List ℕ → List ℕ → List ℕ
  | a :: l, b :: m => (a + b) :: addE l m
  | [], m => m
  | l, [] => l
/-- Truncated difference. -/
def subE : List ℕ → List ℕ → List ℕ
  | a :: l, b :: m => (a - b) :: subE l m
  | [], _ => []
  | l, [] => l
/-- Exact division (untrusted: `fac` checks the result): the quotient if `b ∣ p`. -/
def divE {n : ℕ} (b : Pol n) : ℕ → Pol n → Pol n → Option (Pol n)
  | 0, _, _ => none
  | k + 1, p, q => match p.monomials.getLast?, b.monomials.getLast? with
    | none, _ => some q
    | some m, some l => if l ∣ m then
        let c : Pol n := CMvPolynomial.monomial (m / l) (p.coeff m / b.coeff l)
        divE b k (p - c * b) (q + c)
      else none
    | _, none => none
/-- How often `b` divides `p`, and the cofactor (untrusted). -/
def multE {n : ℕ} (b : Pol n) : ℕ → Pol n → ℕ × Pol n
  | 0, p => (0, p)
  | k + 1, p => match divE b 100000 p 0 with
    | some q => let (e, r) := multE b k q; (e + 1, r)
    | none => (0, p)
/-- `p = c·Π Bⱼ^{fⱼ}` with `c ≠ 0`, checked by multiplying out. -/
def fac {n : ℕ} (B : List (Pol n)) (p : Pol n) : Option (ℚ × List ℕ) :=
  let (f, r) := B.foldl (fun (f, r) b => if b.monomials.length = 0 || b.totalDegree = 0 then (f ++ [0], r) else
    let (e, r') := multE b (p.totalDegree + 1) r; (f ++ [e], r')) (([] : List ℕ), p)
  let c := r.coeff (Vector.replicate n 0)
  if c != 0 && p == CMvPolynomial.C c * pw B f then some (c, f) else none

/-- **A-D2.** A fraction: a numerator over `Π Bⱼ^{eⱼ}`, `B` a fixed list of factors (a witness: any list is sound). -/
structure Fr (n : ℕ) where
  num : Pol n
  den : List ℕ

/-- **A-D2.** A rule: `Xᵢ^L` equals the fraction `v`. -/
structure Rule (n : ℕ) where
  i : Fin n
  L : ℕ
  v : Fr n

namespace Fr
variable {n : ℕ} (B : List (Pol n)) (Rs : List (Rule n))
/-- `p = Xᵢ^L·H + T` (untrusted: `red1` checks it). -/
def part (p : Pol n) (i : Fin n) (L : ℕ) : Pol n × Pol n :=
  p.monomials.foldl (fun (H, T) m =>
    if m.get i ≥ L then (H + CMvPolynomial.monomial (Vector.ofFn fun j => if j = i then m.get j - L else m.get j)
      (p.coeff m), T)
    else (H, T + CMvPolynomial.monomial m (p.coeff m))) (0, 0)
/-- One use of a rule on a numerator; `none` if it does not apply. -/
def red1 (a : Fr n) (r : Rule n) : Option (Fr n) :=
  if a.num.monomials.any fun m => r.L ≤ m.get r.i then
    let (H, T) := part a.num r.i r.L
    if a.num == CMvPolynomial.X r.i ^ r.L * H + T then
      some ⟨H * r.v.num + T * pw B r.v.den, addE a.den r.v.den⟩ else none
  else none
/-- Use the rules until none applies (or `fuel` runs out). -/
def red (Rs : List (Rule n)) : ℕ → Fr n → Fr n
  | 0, a => a
  | k + 1, a => match Rs.findSome? (red1 B a) with
    | some a' => red Rs k a'
    | none => a
/-- The reduced fraction. -/
def nf (a : Fr n) : Fr n := red B Rs 100000 a
/-- A polynomial reduced by the rules without denominators (its value is unchanged). -/
def nfP (p : Pol n) : Pol n := (red B (Rs.filter fun r => r.v.den.isEmpty) 100000 ⟨p, []⟩).num
def powP (p : Pol n) : ℕ → Pol n
  | 0 => 1
  | k + 1 => let q := powP p ((k + 1) / 2)
    if (k + 1) % 2 = 0 then nfP B Rs (q * q) else nfP B Rs (p * nfP B Rs (q * powP p (k / 2)))
/-- `Π Bⱼ^{eⱼ}`, reduced. -/
def pwN : List (Pol n) → List ℕ → Pol n
  | b :: C, e :: E => if e = 0 then pwN C E else nfP B Rs (powP B Rs b e * pwN C E)
  | _, _ => 1
def ofP (p : Pol n) : Fr n := ⟨p, []⟩
def add (a b : Fr n) : Fr n :=
  nf B Rs ⟨a.num * pwN B Rs B (subE b.den a.den) + b.num * pwN B Rs B (subE a.den b.den), addE a.den (subE b.den a.den)⟩
def mul (a b : Fr n) : Fr n := nf B Rs ⟨a.num * b.num, addE a.den b.den⟩
def neg (a : Fr n) : Fr n := ⟨-a.num, a.den⟩
def inv (a : Fr n) : Option (Fr n) := (fac B a.num).map fun (c, f) => ⟨CMvPolynomial.C c⁻¹ * pwN B Rs B a.den, f⟩
def pow (a : Fr n) (k : ℕ) : Fr n := nf B Rs ⟨powP B Rs a.num k, a.den.map (k * ·)⟩
def zpow (a : Fr n) (k : ℤ) : Option (Fr n) :=
  if 0 ≤ k then some (pow B Rs a k.toNat) else (inv B Rs a).map fun b => pow B Rs b (-k).toNat
/-- `(E + E⁻¹)/2` (`true`) or `(E − E⁻¹)/2` (`false`). -/
def hyp (plus : Bool) (E : Fr n) : Option (Fr n) := (inv B Rs E).map fun I =>
  mul B Rs (ofP (CMvPolynomial.C (1 / 2))) (add B Rs E (if plus then I else neg I))
end Fr

/-- **A-D3.** The atom equal to `e`, if any. -/
def look (A : List DExpr) (e : DExpr) : Option (Fin A.length) :=
  (List.finRange A.length).find? fun i => same (A.get i) e

/-- **A-D3.** The first atom `a^r` with `q = k·r`, `k ∈ ℤ`: then `a^q = (a^r)^k`. -/
def lookPow (A : List DExpr) (a : DExpr) (q : ℚ) : Option (Fin A.length × ℤ) :=
  (List.finRange A.length).findSome? fun i => match A.get i with
    | .rpow b r => if same b a && r != 0 && (q / r).den == 1 then some (i, (q / r).num) else none
    | _ => none

/-- The variable of atom `i`. -/
def at' (A : List DExpr) (i : Fin A.length) : Fr A.length := .ofP (CMvPolynomial.X i)
/-- **A-D4.** The encoding of `e` (`s = false`) or of `1/e` (`s = true`). An atom is its variable; `+ × − ⁻¹` and
integer powers are the fractions' (the inverse of a product is the product of the inverses: denominators stay factored);
`a^q` is an integer power of an atom `a^r`; `tan, cot, sec, csc` through `sin, cos` and the hyperbolic functions through
`E = e^a`; everything else must be an atom. Every result is reduced by the rules. -/
def enc (A : List DExpr) (B : List (Pol A.length)) (Rs : List (Rule A.length)) (s : Bool) (e : DExpr) :
    Option (Fr A.length) :=
  let fin (v : Fr A.length) : Option (Fr A.length) := if s then Fr.inv B Rs v else some v
  match look A e with
  | some i => fin (Fr.nf B Rs (at' A i))
  | none => match e with
    | .rat q => fin (.ofP (CMvPolynomial.C q))
    | .add a b => do fin (Fr.add B Rs (← enc A B Rs false a) (← enc A B Rs false b))
    | .mul a b => do pure (Fr.mul B Rs (← enc A B Rs s a) (← enc A B Rs s b))
    | .neg a => do pure (Fr.neg (← enc A B Rs s a))
    | .inv a => enc A B Rs (!s) a
    | .zpow a k => do Fr.zpow B Rs (← enc A B Rs false a) (if s then -k else k)
    | .rpow a q => do let (i, k) ← lookPow A a q; Fr.zpow B Rs (at' A i) (if s then -k else k)
    | .tan a => do fin (Fr.mul B Rs (at' A (← look A (.sin a))) (← Fr.inv B Rs (at' A (← look A (.cos a)))))
    | .cot a => do fin (Fr.mul B Rs (at' A (← look A (.cos a))) (← Fr.inv B Rs (at' A (← look A (.sin a)))))
    | .sec a => do fin (← Fr.inv B Rs (at' A (← look A (.cos a))))
    | .csc a => do fin (← Fr.inv B Rs (at' A (← look A (.sin a))))
    | .sinh a => do fin (← Fr.hyp B Rs false (at' A (← look A (.exp a))))
    | .cosh a => do fin (← Fr.hyp B Rs true (at' A (← look A (.exp a))))
    | .tanh a => do let E := at' A (← look A (.exp a))
                    fin (Fr.mul B Rs (← Fr.hyp B Rs false E) (← Fr.inv B Rs (← Fr.hyp B Rs true E)))
    | .coth a => do let E := at' A (← look A (.exp a))
                    fin (Fr.mul B Rs (← Fr.hyp B Rs true E) (← Fr.inv B Rs (← Fr.hyp B Rs false E)))
    | .sech a => do fin (← Fr.inv B Rs (← Fr.hyp B Rs true (at' A (← look A (.exp a)))))
    | .csch a => do fin (← Fr.inv B Rs (← Fr.hyp B Rs false (at' A (← look A (.exp a)))))
    | _ => none

/-- **A-D5.** A formula whose value is `log` of `e`'s, for `e` positive wherever defined: `e^b`, `a^q`. -/
def logOf : DExpr → Option DExpr
  | .exp b => some b
  | .rpow a q => some (.mul (.rat q) (.log a))
  | _ => none

/-- **A-D6.** The certificate: which rules to add, in order. Each holds wherever the formulas are defined. No polynomial
is supplied: the checker computes every fraction. Indices point into the atoms. -/
inductive Cert (n : ℕ) where
  /-- the difference now reduces to `0` -/
  | done
  /-- `r = a^(p/q)`, `a > 0`: `r^q = a^p` -/
  | root (i : Fin n) (k : Cert n)
  /-- `sin² a = 1 − cos² a` -/
  | pyth (s c : Fin n) (k : Cert n)
  /-- `|a|² = a²` -/
  | abs (i : Fin n) (k : Cert n)
  /-- `atomᵢ = Π atomⱼ^{kⱼ}`, all of them powers or exponentials, when the logarithms agree (`e^{2x} = (e^x)²`) -/
  | exps (i : Fin n) (ks : List (Fin n × ℤ)) (k : Cert n)
  /-- `atomᵢ = w`, both visibly nonnegative (`nn`), when their `m`-th powers agree (`√63 = 3√7`,
  `√(1 − (x/2 − 1)²) = (1/2)√(4x − x²)`; with `w` in `S`, `√((x + 1)²) = x + 1` where `x + 1 > 0`) -/
  | pow (i : Fin n) (w : DExpr) (m : ℕ) (k : Cert n)
  /-- `sin a` or `cos a` for `a = Σ kⱼ·bⱼ`, from `(sin bⱼ, cos bⱼ, kⱼ)` -/
  | angle (i : Fin n) (js : List (Fin n × Fin n × ℤ)) (k : Cert n)
  /-- `log|uᵢ| = Σ kⱼ·log|uⱼ|` when `uᵢ² = (Π uⱼ^{kⱼ})²` -/
  | logs (i : Fin n) (ks : List (Fin n × ℤ)) (k : Cert n)
  /-- `log(e^b) = b`, `log(a^q) = q·log a` -/
  | logExp (i : Fin n) (k : Cert n)
  /-- `atomᵢ² = w²`: one branch with `atomᵢ = w`, one with `atomᵢ = −w` -/
  | split (i : Fin n) (w : DExpr) (kp kq : Cert n)

section Check
variable (A S : List DExpr) (B : List (Pol A.length))

/-- **A-D7.** The formulas' own conditions: the display's, the integrand's, the derivative's (which follow). -/
def condsA (d f : DExpr) : List Cond := defCond d ++ defCond f ++ defCond (derivD d)

/-- **A-D7.** A condition on a rational number that holds. -/
def constC : Cond → Bool
  | .pos (.rat c) => 0 < c
  | .ne0 (.rat c) => c != 0
  | _ => false

/-- **A-D7.** Every condition of `a` is one of the formulas' own, or a true one on a rational number: `a` is defined
wherever the display and the integrand are. -/
def okE (cs : List Cond) (a : DExpr) : Bool := (defCond a).all fun c => constC c || cs.any (sameC c)

/-- **A-D7.** Visibly nonnegative: assumed positive (`S`), or built so. -/
def nn (S : List DExpr) (e : DExpr) : Bool :=
  S.any (same e) || match e with
    | .rat q => decide (0 ≤ q)
    | .add a b | .mul a b => nn S a && nn S b
    | .inv a => nn S a
    | .zpow a k => k % 2 == 0 || nn S a
    | .rpow _ _ | .exp _ | .abs _ | .cosh _ | .sech _ => true
    | _ => false

/-- `Σ kⱼ·logOf(atomⱼ)` as a formula; `none` if some atom is not a power or an exponential. -/
def logSum : List (Fin A.length × ℤ) → Option DExpr
  | [] => some (.rat 0)
  | (i, k) :: l => do pure (.add (.mul (.rat k) (← logOf (A.get i))) (← logSum l))

/-- `Π atomⱼ^{kⱼ}` as a formula; `none` if some atom is not a power or an exponential. -/
def monoE : List (Fin A.length × ℤ) → Option DExpr
  | [] => some (.rat 1)
  | (i, k) :: l => if (logOf (A.get i)).isSome then do pure (.mul (.zpow (A.get i) k) (← monoE l)) else none

/-- The angle `Σ kⱼ·bⱼ`, if the pairs are `(sin bⱼ, cos bⱼ)`. -/
def angSum : List (Fin A.length × Fin A.length × ℤ) → Option DExpr
  | [] => some (.rat 0)
  | (s, c, k) :: l => match A.get s, A.get c with
    | .sin b, .cos b' => if same b b' then do pure (.add (.mul (.rat k) b) (← angSum l)) else none
    | _, _ => none

/-- `(cos kb, sin kb)` from `(cos b, sin b)`, `k ∈ ℕ`. -/
def rot {n : ℕ} (c s : Pol n) : ℕ → Pol n × Pol n
  | 0 => (1, 0)
  | k + 1 => let (C, D) := rot c s k; (C * c - D * s, D * c + C * s)

/-- `(cos, sin)` of the angle. -/
def angPol : List (Fin A.length × Fin A.length × ℤ) → Pol A.length × Pol A.length
  | [] => (1, 0)
  | (s, c, k) :: l =>
    let (C, D) := rot (CMvPolynomial.X c) (if 0 ≤ k then CMvPolynomial.X s else -CMvPolynomial.X s) k.natAbs
    let (C', D') := angPol l
    (C * C' - D * D', D * C' + C * D')

/-- `u` for the atoms `log u`, `log|u|`. -/
def logArg : DExpr → Option DExpr
  | .log (.abs u) => some u
  | .log u => some u
  | _ => none

/-- `Π uⱼ^{kⱼ}` as a formula, and `Σ kⱼ·Xⱼ`. -/
def argProd : List (Fin A.length × ℤ) → Option DExpr
  | [] => some (.rat 1)
  | (i, k) :: l => do pure (.mul (.zpow (← logArg (A.get i)) k) (← argProd l))
def sumOf : List (Fin A.length × ℤ) → Pol A.length
  | [] => 0
  | (i, k) :: l => CMvPolynomial.C (k : ℚ) * CMvPolynomial.X i + sumOf l

/-- `e` reduces to `0`. -/
def zeroE (Rs : List (Rule A.length)) (e : DExpr) : Bool := (enc A B Rs false e).any fun v => v.num == 0
/-- `a − b` reduces to `0`. -/
def eqE (Rs : List (Rule A.length)) (a b : DExpr) : Bool := zeroE A B Rs (.add a (.neg b))

/-- **A-D8.** The rule a one-rule step adds (`cs` the conditions, `Rs` the rules so far); `none` if its check fails. -/
def stepR (cs : List Cond) (Rs : List (Rule A.length)) : Cert A.length → Option (Rule A.length)
  | .root i _ => match A.get i with
    | .rpow a r => do pure ⟨i, r.den, ← Fr.zpow B Rs (← enc A B Rs false a) r.num⟩
    | _ => none
  | .pyth s c _ => match A.get s, A.get c with
    | .sin a, .cos b => if same a b then some ⟨s, 2, .ofP (1 - CMvPolynomial.X c ^ 2)⟩ else none
    | _, _ => none
  | .abs i _ => match A.get i with
    | .abs a => do pure ⟨i, 2, Fr.pow B Rs (← enc A B Rs false a) 2⟩
    | _ => none
  | .exps i ks _ => do
    let b ← logOf (A.get i); let e ← logSum A ks; let m ← monoE A ks
    if eqE A B Rs b e then pure ⟨i, 1, ← enc A B Rs false m⟩ else none
  | .pow i w m _ => do
    if nn S (A.get i) && nn S w && okE cs w && m != 0 && eqE A B Rs (.zpow (A.get i) m) (.zpow w m) then
      pure ⟨i, 1, ← enc A B Rs false w⟩ else none
  | .angle i js _ => match A.get i with
    | .sin a => do if eqE A B Rs a (← angSum A js) then pure ⟨i, 1, .ofP (angPol A js).2⟩ else none
    | .cos a => do if eqE A B Rs a (← angSum A js) then pure ⟨i, 1, .ofP (angPol A js).1⟩ else none
    | _ => none
  | .logs i ks _ => do
    let u ← logArg (A.get i); let e ← argProd A ks
    if eqE A B Rs (.zpow u 2) (.zpow e 2) then pure ⟨i, 1, .ofP (sumOf A ks)⟩ else none
  | .logExp i _ => match A.get i with
    | .log u => do pure ⟨i, 1, ← enc A B Rs false (← logOf u)⟩
    | _ => none
  | _ => none

/-- **A-D9.** The certificate's check: `g` reduces to `0` in every branch. -/
def run (cs : List Cond) (g : DExpr) (Rs : List (Rule A.length)) (c : Cert A.length) : Bool :=
  match c with
  | .done => zeroE A B Rs g
  | .split i w kp kq => okE cs w && eqE A B Rs (.zpow (A.get i) 2) (.zpow w 2) &&
      match enc A B Rs false w with
      | some v => run cs g (⟨i, 1, v⟩ :: Rs) kp && run cs g (⟨i, 1, v.neg⟩ :: Rs) kq
      | none => false
  | c@(.root _ k) | c@(.pyth _ _ k) | c@(.abs _ k) | c@(.exps _ _ k) | c@(.pow _ _ _ k) | c@(.angle _ _ k)
  | c@(.logs _ _ k) | c@(.logExp _ k) => match stepR A S B cs Rs c with
    | some r => run cs g (r :: Rs) k
    | none => false

/-- **A-D10.** The display check. `A` the atoms, `B` the denominators' factors, `S` formulas assumed positive (usually
none), `c` the certificate: all witnesses. The two sides come from the display and the integrand. -/
def checkA (d f : DExpr) (c : Cert A.length) : Bool :=
  let cs := condsA d f
  A.all (okE cs) && run A S B cs (.add (derivD d) (.neg f)) [] c

end Check
end Risch.Display.Atoms
