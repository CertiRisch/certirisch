import Risch.Display.Curve
import Risch.Interval.Eval
import CompPoly.Multivariate.Operations
/-! # v3 as signed by the lead (2026-12-24): one display checker, "atoms with relations" (ADR 0078)

`d/dx` of the printed tree (`derivD`, signed) minus the integrand is written as a fraction of polynomials over `ℚ` in
**atoms**. An atom is a formula (`x`, a parameter, `√u`, `e^u`, `log u`, `sin u`, ...); its value at `t` is the formula's
value. A certificate adds **rules** `atom^L = fraction` one at a time, each checked, used from then on to keep numerators
reduced; at the end the difference must reduce to `0`.

One function, `checkA`, is the check; its theorem is `checkA_sound`. Formulas with the curve variable `y` are refused. -/

namespace Risch.Display.Atoms
open Risch Risch.Printed Risch.Display CPoly

/-! ## Definitions -/

/-- **A-D1.** Syntactic equality (`algRoot`, `y`: never equal). -/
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

/-- **A-D2.** Computations with a work budget: `none` if a check fails or the budget is used up. -/
abbrev M := StateT ℕ Option
def tick (c : ℕ) : M Unit := fun s => if c ≤ s then some ((), s - c) else none
def demand (b : Bool) : M Unit := if b then pure () else failure
def ofO {α : Type} (o : Option α) : M α := fun s => o.map fun a => (a, s)

/-- **A-D2.** Polynomials over `ℚ` in the atoms. -/
abbrev Pol (n : ℕ) := CMvPolynomial n ℚ
/-- The size charged for `p`: its terms, weighted by the length of their coefficients. -/
def szP {n : ℕ} (p : Pol n) : ℕ :=
  p.monomials.foldl (fun s m => s + 1 + (Nat.log2 (p.coeff m).num.natAbs + Nat.log2 (p.coeff m).den) / 64) 0
/-- A product, charged for. -/
def mulP {n : ℕ} (p q : Pol n) : M (Pol n) := do tick (1 + szP p * szP q); pure (p * q)

/-! Exponent lists over a list `B` of polynomials (missing entries are `0`). -/
/-- `Π Bⱼ^{eⱼ}`: what a denominator stands for (the check computes it by `Fr.pwM` and `Fr.pwN`, charged for). -/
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
/-- **A-D2.** A fraction: a numerator over `Π Bⱼ^{eⱼ}`, `B` a fixed list of factors (a witness). -/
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
/-- The rule applies: some term has `Xᵢ^L`. -/
def uses (a : Fr n) (r : Rule n) : Bool := a.num.monomials.any fun m => r.L ≤ m.get r.i
/-- `b^e` by repeated squaring, every product charged for before it is computed. -/
def powM (b : Pol n) : ℕ → M (Pol n)
  | 0 => pure 1
  | k + 1 => do
    let h ← powM b ((k + 1) / 2)
    let q ← mulP h h
    if (k + 1) % 2 = 0 then pure q else mulP b q
/-- `Π Bⱼ^{eⱼ}`, charged for. -/
def pwM : List (Pol n) → List ℕ → M (Pol n)
  | b :: C, e :: E => do
    let r ← pwM C E
    if e = 0 then pure r else mulP (← powM b e) r
  | _, _ => pure 1
/-- One use of a rule on a numerator. -/
def use1 (a : Fr n) (r : Rule n) : M (Fr n) := do
  let (H, T) := part a.num r.i r.L
  demand (a.num == (← mulP (← powM (CMvPolynomial.X r.i) r.L) H) + T)
  pure ⟨(← mulP H r.v.num) + (← mulP T (← pwM B r.v.den)), addE a.den r.v.den⟩
/-- Use the rules until none applies. -/
def red (Rs : List (Rule n)) : ℕ → Fr n → M (Fr n)
  | 0, _ => failure
  | k + 1, a => do
    tick (szP a.num)
    match Rs.find? (uses a) with
    | some r => do red Rs k (← use1 B a r)
    | none => pure a
/-- The reduced fraction. -/
def nf (a : Fr n) : M (Fr n) := red B Rs 10000 a
/-- A polynomial reduced by the rules without denominators (its value is unchanged). -/
def nfP (p : Pol n) : M (Pol n) := do pure (← red B (Rs.filter fun r => r.v.den.isEmpty) 10000 ⟨p, []⟩).num
def powP (p : Pol n) : ℕ → M (Pol n)
  | 0 => pure 1
  | k + 1 => do
    let h ← powP p ((k + 1) / 2)
    let q ← nfP B Rs (← mulP h h)
    if (k + 1) % 2 = 0 then pure q else nfP B Rs (← mulP p q)
/-- `Π Bⱼ^{eⱼ}`, reduced. -/
def pwN : List (Pol n) → List ℕ → M (Pol n)
  | b :: C, e :: E => do
    let r ← pwN C E
    if e = 0 then pure r else nfP B Rs (← mulP (← powP B Rs b e) r)
  | _, _ => pure 1
/-- Exact division (untrusted: `fac` checks the result): the quotient if `b ∣ p`. -/
def divE (b : Pol n) : ℕ → Pol n → Pol n → M (Option (Pol n))
  | 0, _, _ => pure none
  | k + 1, p, q => match p.monomials.getLast?, b.monomials.getLast? with
    | none, _ => pure (some q)
    | some m, some l => if l ∣ m then do
        let c : Pol n := CMvPolynomial.monomial (m / l) (p.coeff m / b.coeff l)
        tick (szP p)
        divE b k (p - (← mulP c b)) (q + c)
      else pure none
    | _, none => pure none
/-- How often `b` divides `p`, and the cofactor (untrusted). -/
def multE (b : Pol n) : ℕ → ℕ → Pol n → M (ℕ × Pol n)
  | 0, e, p => pure (e, p)
  | k + 1, e, p => do match ← divE b 100000 p 0 with
    | some q => multE b k (e + 1) q
    | none => pure (e, p)
/-- The exponents of the factors `C` in `p`, and the cofactor (untrusted). -/
def exps : List (Pol n) → Pol n → M (List ℕ × Pol n)
  | [], p => pure ([], p)
  | b :: C, p => do
    let (e, r) ← if b.totalDegree = 0 then pure (0, p) else multE b (p.totalDegree + 1) 0 p
    let (f, r) ← exps C r
    pure (e :: f, r)
/-- `p = c·Π Bⱼ^{fⱼ}` with `c ≠ 0`, checked by multiplying out. -/
def fac (p : Pol n) : M (ℚ × List ℕ) := do
  let (f, r) ← exps B p
  let c := r.coeff (Vector.replicate n 0)
  demand (c != 0 && p == CMvPolynomial.C c * (← pwN B [] B f))
  pure (c, f)
def ofP (p : Pol n) : Fr n := ⟨p, []⟩
def add (a b : Fr n) : M (Fr n) := do
  nf B Rs ⟨(← mulP a.num (← pwN B Rs B (subE b.den a.den))) + (← mulP b.num (← pwN B Rs B (subE a.den b.den))),
    addE a.den (subE b.den a.den)⟩
def mul (a b : Fr n) : M (Fr n) := do nf B Rs ⟨← mulP a.num b.num, addE a.den b.den⟩
def neg (a : Fr n) : Fr n := ⟨-a.num, a.den⟩
def inv (a : Fr n) : M (Fr n) := do
  let (c, f) ← fac B a.num
  pure ⟨CMvPolynomial.C c⁻¹ * (← pwN B Rs B a.den), f⟩
def pow (a : Fr n) (k : ℕ) : M (Fr n) := do nf B Rs ⟨← powP B Rs a.num k, a.den.map (k * ·)⟩
def zpow (a : Fr n) (k : ℤ) : M (Fr n) := do
  if 0 ≤ k then pow B Rs a k.toNat else pow B Rs (← inv B Rs a) (-k).toNat
/-- `(E + E⁻¹)/2` (`true`) or `(E − E⁻¹)/2` (`false`). -/
def hyp (plus : Bool) (E : Fr n) : M (Fr n) := do
  let I ← inv B Rs E
  mul B Rs (ofP (CMvPolynomial.C (1 / 2))) (← add B Rs E (if plus then I else neg I))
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
    M (Fr A.length) :=
  let fin (v : Fr A.length) : M (Fr A.length) := if s then Fr.inv B Rs v else pure v
  match look A e with
  | some i => do fin (← Fr.nf B Rs (at' A i))
  | none => match e with
    | .rat q => fin (.ofP (CMvPolynomial.C q))
    | .add a b => do fin (← Fr.add B Rs (← enc A B Rs false a) (← enc A B Rs false b))
    | .mul a b => do Fr.mul B Rs (← enc A B Rs s a) (← enc A B Rs s b)
    | .neg a => do pure (Fr.neg (← enc A B Rs s a))
    | .inv a => enc A B Rs (!s) a
    | .zpow a k => do Fr.zpow B Rs (← enc A B Rs false a) (if s then -k else k)
    | .rpow a q => do let (i, k) ← ofO (lookPow A a q); Fr.zpow B Rs (at' A i) (if s then -k else k)
    | .tan a => do fin (← Fr.mul B Rs (at' A (← ofO <| look A (.sin a))) (← Fr.inv B Rs (at' A (← ofO <| look A (.cos a)))))
    | .cot a => do fin (← Fr.mul B Rs (at' A (← ofO <| look A (.cos a))) (← Fr.inv B Rs (at' A (← ofO <| look A (.sin a)))))
    | .sec a => do fin (← Fr.inv B Rs (at' A (← ofO <| look A (.cos a))))
    | .csc a => do fin (← Fr.inv B Rs (at' A (← ofO <| look A (.sin a))))
    | .sinh a => do fin (← Fr.hyp B Rs false (at' A (← ofO <| look A (.exp a))))
    | .cosh a => do fin (← Fr.hyp B Rs true (at' A (← ofO <| look A (.exp a))))
    | .tanh a => do let E := at' A (← ofO <| look A (.exp a))
                    fin (← Fr.mul B Rs (← Fr.hyp B Rs false E) (← Fr.inv B Rs (← Fr.hyp B Rs true E)))
    | .coth a => do let E := at' A (← ofO <| look A (.exp a))
                    fin (← Fr.mul B Rs (← Fr.hyp B Rs true E) (← Fr.inv B Rs (← Fr.hyp B Rs false E)))
    | .sech a => do fin (← Fr.inv B Rs (← Fr.hyp B Rs true (at' A (← ofO <| look A (.exp a)))))
    | .csch a => do fin (← Fr.inv B Rs (← Fr.hyp B Rs false (at' A (← ofO <| look A (.exp a)))))
    | _ => failure

/-- **A-D5.** A formula whose value is `log` of `e`'s, for `e` positive wherever defined: `e^b`, `a^q`. -/
def logOf : DExpr → Option DExpr
  | .exp b => some b
  | .rpow a q => some (.mul (.rat q) (.log a))
  | _ => none

/-- **A-D6.** The certificate: which rules to add, in order. Indices point into the atoms. -/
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
  `√(1 − (x/2 − 1)²) = (1/2)√(4x − x²)`; `√((x + 1)²) = x + 1` if `x + 1 > 0` is a condition of the formulas) -/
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
variable (A : List DExpr) (B : List (Pol A.length))

/-- **A-D7.** What it means that a formula is defined (`DExpr.DefinedAt`), as conditions. The derivative needs two more
(`defCond`): `a ≠ 0` for `|a|`, and `a` not an integer for `⌊a⌋`. -/
def domC : DExpr → List Cond
  | .x | .param _ | .rat _ | .pi => []
  | .algRoot P k => [.rootOK P k]
  | .add a b | .mul a b => domC a ++ domC b
  | .neg a | .exp a | .sin a | .cos a | .sinh a | .cosh a | .tanh a | .sech a | .arctan a | .abs a | .floor a => domC a
  | .inv a | .coth a | .csch a => .ne0 a :: domC a
  | .zpow a k => (if k < 0 then [.ne0 a] else []) ++ domC a
  | .rpow a _ | .log a => .pos a :: domC a
  | .tan a | .sec a => .cosNe0 a :: domC a
  | .cot a | .csc a => .sinNe0 a :: domC a
  | .arcsin a | .arccos a => .absLt1 a :: domC a
  | .y => [.ne0 (.rat 0)]

/-- **A-D7.** The conditions of the display, the integrand and the derivative (these follow from the display's). -/
def condsA (d f : DExpr) : List Cond := defCond d ++ defCond f ++ defCond (derivD d)

/-- **A-D7.** The value of a formula built from rational numbers by `+ × − ⁻¹`. -/
def ratV : DExpr → Option ℚ
  | .rat q => some q
  | .add a b => do pure ((← ratV a) + (← ratV b))
  | .mul a b => do pure ((← ratV a) * (← ratV b))
  | .neg a => do pure (-(← ratV a))
  | .inv a => do pure (← ratV a)⁻¹
  | _ => none

/-- **A-D7.** Whether a condition on a rational number holds; `none` for any other. -/
def constV : Cond → Option Bool
  | .pos a => (ratV a).map fun q => decide (0 < q)
  | .ne0 a => (ratV a).map fun q => decide (q ≠ 0)
  | .absLt1 a => (ratV a).map fun q => decide (|q| < 1)
  | _ => none

/-- **A-D7.** The condition gives `a ≠ 0`: it says `b > 0` or `b ≠ 0` for `b` one of `a`, `|a|`, `a^k` (`k ≠ 0`). -/
def gives (a : DExpr) : Cond → Bool
  | .pos b | .ne0 b => same b a || match b with
    | .abs e => same e a
    | .zpow e k => k != 0 && same e a
    | _ => false
  | _ => false

/-- **A-D7.** The condition follows from those of `dom`: a true one on a rational number, one of them, or `a ≠ 0` given by
one of them. -/
def known (dom : List Cond) (c : Cond) : Bool :=
  constV c == some true || dom.any (sameC c) || match c with
    | .ne0 a => dom.any (gives a)
    | _ => false

/-- **A-D7.** Every condition of `a` is one of the formulas' own, or a true one on a rational number. -/
def okE (cs : List Cond) (a : DExpr) : Bool := (defCond a).all fun c => constV c == some true || cs.any (sameC c)

/-- **A-D7.** Visibly nonnegative: a formula the conditions make positive, or one built so. -/
def nn (cs : List Cond) (e : DExpr) : Bool :=
  cs.any (sameC (.pos e)) || match e with
    | .rat q => decide (0 ≤ q)
    | .add a b | .mul a b => nn cs a && nn cs b
    | .inv a => nn cs a
    | .zpow a k => k % 2 == 0 || nn cs a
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
def rot {n : ℕ} (c s : Pol n) : ℕ → M (Pol n × Pol n)
  | 0 => pure (1, 0)
  | k + 1 => do
    let (C, D) ← rot c s k
    pure ((← mulP C c) - (← mulP D s), (← mulP D c) + (← mulP C s))

/-- `(cos, sin)` of the angle. -/
def angPol : List (Fin A.length × Fin A.length × ℤ) → M (Pol A.length × Pol A.length)
  | [] => pure (1, 0)
  | (s, c, k) :: l => do
    tick (k.natAbs ^ 2)
    let (C, D) ← rot (CMvPolynomial.X c) (if 0 ≤ k then CMvPolynomial.X s else -CMvPolynomial.X s) k.natAbs
    let (C', D') ← angPol l
    pure ((← mulP C C') - (← mulP D D'), (← mulP D C') + (← mulP C D'))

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
def zeroE (Rs : List (Rule A.length)) (e : DExpr) : M Unit := do demand ((← enc A B Rs false e).num == 0)
/-- `a − b` reduces to `0`. -/
def eqE (Rs : List (Rule A.length)) (a b : DExpr) : M Unit := zeroE A B Rs (.add a (.neg b))

/-- **A-D8.** The rule a one-rule step adds (`cs` the conditions, `Rs` the rules so far). -/
def stepR (cs : List Cond) (Rs : List (Rule A.length)) : Cert A.length → M (Rule A.length)
  | .root i _ => match A.get i with
    | .rpow a r => do pure ⟨i, r.den, ← Fr.zpow B Rs (← enc A B Rs false a) r.num⟩
    | _ => failure
  | .pyth s c _ => match A.get s, A.get c with
    | .sin a, .cos b => do demand (same a b); pure ⟨s, 2, .ofP (1 - CMvPolynomial.X c ^ 2)⟩
    | _, _ => failure
  | .abs i _ => match A.get i with
    | .abs a => do pure ⟨i, 2, ← Fr.pow B Rs (← enc A B Rs false a) 2⟩
    | _ => failure
  | .exps i ks _ => do
    let b ← ofO (logOf (A.get i)); let e ← ofO (logSum A ks); let m ← ofO (monoE A ks)
    eqE A B Rs b e; pure ⟨i, 1, ← enc A B Rs false m⟩
  | .pow i w m _ => do
    demand (nn cs (A.get i) && nn cs w && okE cs w && m != 0)
    eqE A B Rs (.zpow (A.get i) m) (.zpow w m); pure ⟨i, 1, ← enc A B Rs false w⟩
  | .angle i js _ => match A.get i with
    | .sin a => do eqE A B Rs a (← ofO (angSum A js)); pure ⟨i, 1, .ofP (← angPol A js).2⟩
    | .cos a => do eqE A B Rs a (← ofO (angSum A js)); pure ⟨i, 1, .ofP (← angPol A js).1⟩
    | _ => failure
  | .logs i ks _ => do
    let u ← ofO (logArg (A.get i)); let e ← ofO (argProd A ks)
    eqE A B Rs (.zpow u 2) (.zpow e 2); pure ⟨i, 1, .ofP (sumOf A ks)⟩
  | .logExp i _ => match A.get i with
    | .log u => do pure ⟨i, 1, ← enc A B Rs false (← ofO (logOf u))⟩
    | _ => failure
  | _ => failure

/-- **A-D9.** The certificate's steps: `g` reduces to `0` in every branch, `Rs` being the rules so far. -/
def run (cs : List Cond) (g : DExpr) (Rs : List (Rule A.length)) (c : Cert A.length) : M Unit :=
  match c with
  | .done => zeroE A B Rs g
  | .split i w kp kq => do
    demand (okE cs w); eqE A B Rs (.zpow (A.get i) 2) (.zpow w 2)
    let v ← enc A B Rs false w
    run cs g (⟨i, 1, v⟩ :: Rs) kp; run cs g (⟨i, 1, v.neg⟩ :: Rs) kq
  | c@(.root _ k) | c@(.pyth _ _ k) | c@(.abs _ k) | c@(.exps _ _ k) | c@(.pow _ _ _ k) | c@(.angle _ _ k)
  | c@(.logs _ _ k) | c@(.logExp _ k) => do run cs g ((← stepR A B cs Rs c) :: Rs) k

end Check

/-! ## A point where the claim says something -/
open Risch.Interval Inclusion in
section
/-- `I` with its ends rounded outward to 64 binary places. -/
def rnd (I : DI) : DI := .Icc (match lo? I with | some a => dDown a.toRat 64 | none => ⊥)
  (match hi? I with | some b => dUp b.toRat 64 | none => ⊤)
/-- The interval `[a, b]`, rounded outward. -/
def ratIcc (a b : ℚ) : DI := .Icc (dDown a 64) (dUp b 64)
/-- `(re, im)` of `(iy)^m/m!`, and their sum for `m < n`. -/
def trm (y : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | m + 1 => let (a, b) := trm y m; (-(b * y) / (m + 1), a * y / (m + 1))
def trmSum (y : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | m + 1 => ((trmSum y m).1 + (trm y m).1, (trmSum y m).2 + (trm y m).2)
/-- `(cos y, sin y)` for `|y| ≤ 1`, by 24 terms of the series. -/
def csSmall (y : ℚ) : DI × DI :=
  let (c, s) := trmSum y 24
  (ratIcc (c - 1 / 10 ^ 22) (c + 1 / 10 ^ 22), ratIcc (s - 1 / 10 ^ 22) (s + 1 / 10 ^ 22))
/-- `(cos 2ᵏy, sin 2ᵏy)` by doubling. -/
def csDbl (I : DI × DI) : ℕ → DI × DI
  | 0 => I
  | k + 1 => let (c, s) := csDbl I k
    (rnd ((ratI 2 64).mul (c.mul c) |>.add (ratI (-1) 64)), rnd ((ratI 2 64).mul (s.mul c)))
/-- `(cos v, sin v)` for `v ∈ I`: at the left end, widened by the length of `I`. -/
def csI (I : DI) : DI × DI := match lo? I, hi? I with
  | some a, some b =>
    let c := a.toRat; let w := ratIcc (-(b.toRat - c)) (b.toRat - c); let k := halvings c
    if k ≤ 64 then let (u, v) := csDbl (csSmall (c / 2 ^ k)) k; (u.add w, v.add w) else (.univ _, .univ _)
  | _, _ => (.univ _, .univ _)
/-- Whether both ends of `I` are below `N` in size. -/
def small (N : ℚ) (I : DI) : Bool := match lo? I, hi? I with
  | some a, some b => decide (-N ≤ a.toRat ∧ b.toRat ≤ N)
  | _, _ => false
def expG (I : DI) : DI := if small 1000 I then rnd (expI 64 I) else .univ _
def powG (I : DI) (k : ℕ) : DI := if k ≤ 1000 && small (2 ^ 100) I then rnd (I.pow k) else .univ _
/-- `(sinh v, cosh v)` for `v ∈ I`. -/
def hypI (I : DI) : DI × DI := (rnd ((ratI (1 / 2) 64).mul ((expG I).add (expG I.neg).neg)),
  rnd ((ratI (1 / 2) 64).mul ((expG I).add (expG I.neg))))

/-- **A-D11.** An enclosure of the value at `x = x₀` with parameters `pv` (ADR 0026's intervals); everything if none is
known, or if the numbers would become too large. -/
def encl (x₀ : ℚ) (pv : List ℚ) : DExpr → DI
  | .x => ratI x₀ 64
  | .param i => match pv[i]? with | some q => ratI q 64 | none => .univ _
  | .rat q => ratI q 64
  | .pi => piI 64
  | .add a b => rnd ((encl x₀ pv a).add (encl x₀ pv b))
  | .mul a b => rnd ((encl x₀ pv a).mul (encl x₀ pv b))
  | .neg a => (encl x₀ pv a).neg
  | .inv a => invI 64 (encl x₀ pv a)
  | .zpow a k => if 0 ≤ k then powG (encl x₀ pv a) k.toNat else invI 64 (powG (encl x₀ pv a) k.natAbs)
  | .rpow a q => let I := encl x₀ pv a
    if posB I then expG (rnd ((ratI q 64).mul (logI 64 I))) else .univ _
  | .exp a => expG (encl x₀ pv a)
  | .log a => logI 64 (encl x₀ pv a)
  | .abs a => let I := encl x₀ pv a; if posB I then I else if negB I then I.neg else .univ _
  | .sin a => (csI (encl x₀ pv a)).2
  | .cos a => (csI (encl x₀ pv a)).1
  | .tan a => let (c, s) := csI (encl x₀ pv a); rnd (s.mul (invI 64 c))
  | .cot a => let (c, s) := csI (encl x₀ pv a); rnd (c.mul (invI 64 s))
  | .sec a => invI 64 (csI (encl x₀ pv a)).1
  | .csc a => invI 64 (csI (encl x₀ pv a)).2
  | .sinh a => (hypI (encl x₀ pv a)).1
  | .cosh a => (hypI (encl x₀ pv a)).2
  | .tanh a => let (s, c) := hypI (encl x₀ pv a); rnd (s.mul (invI 64 c))
  | .coth a => let (s, c) := hypI (encl x₀ pv a); invI 64 (rnd (s.mul (invI 64 c)))
  | .sech a => invI 64 (hypI (encl x₀ pv a)).2
  | .csch a => invI 64 (hypI (encl x₀ pv a)).1
  | _ => .univ _
/-- **A-D11.** The condition holds at the point, seen from the enclosures. -/
def condAt (x₀ : ℚ) (pv : List ℚ) (c : Cond) : Bool :=
  let ne (e : DExpr) := posB (encl x₀ pv e) || negB (encl x₀ pv e)
  match c with
  | .ne0 a => ne a
  | .pos a => posB (encl x₀ pv a)
  | .cosNe0 a => ne (.cos a)
  | .sinNe0 a => ne (.sin a)
  | .absLt1 a => posB (encl x₀ pv (.add (.rat 1) a)) && posB (encl x₀ pv (.add (.rat 1) (.neg a)))
  | .nonInt a => match lo? (encl x₀ pv a) with
    | some l => let n := ⌊l.toRat⌋
      posB (encl x₀ pv (.add a (.rat (-n)))) && posB (encl x₀ pv (.add (.rat (n + 1)) (.neg a)))
    | none => false
  | _ => false
end
/-- **A-D11.** Every parameter of the formula has an index below `n`. -/
def parLt (n : ℕ) : DExpr → Bool
  | .param i => decide (i < n)
  | .x | .y | .rat _ | .pi | .algRoot _ _ => true
  | .add a b | .mul a b => parLt n a && parLt n b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a | .sin a | .cos a | .tan a | .cot a
  | .sec a | .csc a | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a
  | .arccos a | .floor a => parLt n a
/-- **A-D11.** The conditions of the display and of the integrand hold at `x = x₀` with the parameters' values `pv`, one
for each parameter. -/
def pointAt (x₀ : ℚ) (pv : List ℚ) (d f : DExpr) : Bool :=
  parLt pv.length d && parLt pv.length f && (defCond d ++ defCond f).all (condAt x₀ pv)

/-! ## The check -/
/-- **A-D10.** Every real power has a fractional exponent. (`rpow x 2` would be printed like `zpow x 2`, but it is defined
only for `x > 0`: the review of v3, finding 1.) -/
def fracPow : DExpr → Bool
  | .rpow a q => q.den != 1 && fracPow a
  | .x | .y | .param _ | .rat _ | .pi | .algRoot _ _ => true
  | .add a b | .mul a b => fracPow a && fracPow b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .abs a | .sin a | .cos a | .tan a | .cot a
  | .sec a | .csc a | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a
  | .arccos a | .floor a => fracPow a

/-- **A-D10.** The work budget of one check. -/
def W : ℕ := 200000

/-- **A-D10.** The check. The problem: the display `d` and the integrand `f`. Witnesses: the atoms `A`, the denominators'
factors `B`, the certificate `c`, the point `x₀`, `pv`. It refuses a display with sums over roots, any formula with `y` or
with a real power that has an integer exponent, and any `|a|` or `⌊a⌋` that could be defined at `t` without having a derivative there (`known`: so every `⌊a⌋`). -/
def checkA (A : List DExpr) (B : List (Pol A.length)) (d : DForm) (f : DExpr) (c : Cert A.length) (x₀ : ℚ)
    (pv : List ℚ) : Bool :=
  let cs := condsA d.main f
  d.sums.isEmpty && !d.main.hasY && !f.hasY && fracPow d.main && fracPow f &&
    (defCond d.main ++ defCond f).all (known (domC d.main ++ domC f)) && pointAt x₀ pv d.main f && A.all (okE cs) &&
    (run A B cs (.add (derivD d.main) (.neg f)) [] c W).isSome

end Risch.Display.Atoms
