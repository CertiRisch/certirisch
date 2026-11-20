import Risch.Route.XY
import Risch.Trig.Defs
import Risch.Exp.Driver
import Risch.Rational.Squarefree
import Risch.Build.EndToEnd
import Risch.DifferentialAlgebra.MonomialExt
import Risch.Monomial.Hermite
import Risch.ChangeGen

/-!
# ADR 0028 (signed off 2026-11-14 as draft v3): definitions N1–N4, B1, X1–X9

Nonlinear monomials with classified specials, and the first instance G0X: integrands over
`ℚ(x)(e^{qx}, (a·e^{qx} + b)^{1/n})` (`notes/decisions/0028-nonlinear-monomials.md`). The
definitions below are Appendix A's, verbatim (only this module docstring differs); the
statements are proved in `Risch/NLM/Basic.lean` and the later stage files.

**The class G0X.** An exp/log expression `e` (ADR 0008's `Expr`) whose exponentials are
`exp(r·x)` (`r ∈ ℚ`, all multiples of one `q`), with **one radicand** `A` in radical nodes
`exp(c·log A)`, where `A = a·θ + b` is **linear in `θ = e^{qx}`** (`a, b ∈ ℚ(x)`, `a, b ≠ 0`),
`x` allowed anywhere else (that is what makes the class mixed). With `y = A^{1/n}` (`n` the
lcm of the radical exponents' denominators) and `t = y⁻¹`, `ℚ(x)(θ, y) = ℚ(x)(t)` and
`Dt = α t + β t^{n+1}`, `α = −(a′/a + q)/n`, `β = ((a′/a + q)·b − b′)/n` (a **Bernoulli
monomial**; nonlinear since `n ≥ 1`, `β ≠ 0`).
-/

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly
open scoped Differential

universe u


/-! ## Part N: the generic layer (any nonlinear monomial; Mathlib side)

The model is ADR 0004's `MonomialExt K η` (signed off, D2). `IsSpecialPoly` is ADR 0005's S23. -/

section Generic

open Polynomial

variable {K : Type u} [Field K] [Differential K]

/-- **N1.** `t` is nonlinear: `deg η ≥ 2` (Bronstein SI-I, p.88: `δ(t) ≥ 2`). -/
def IsNonlinear (η : K[X]) : Prop := 2 ≤ η.natDegree

/-- **N2. A classification of the specials.** Every monic irreducible special `p ≠ t` divides
`S`. Supplied per family by a proved lemma (B2 for Bernoulli monomials), never at run time. -/
def SpecialSupport (η S : K[X]) : Prop :=
  ∀ p : K[X], p.Monic → Irreducible p → p ≠ X → IsSpecialPoly η p → p ∣ S

/-- **N3. No cancellation at `p`.** With `Dp = λ·p`: for `p ∤ w` and `k ≥ 1`,
`p ∤ Dw − k·λ·w`, i.e. `D(w/pᵏ)` keeps a pole of order exactly `k` at `p`. Supplied per
family (B3). -/
def NoCancelAt (η p : K[X]) : Prop :=
  ∀ lam w : K[X], Differential.implicitDeriv η p = lam * p → ¬ p ∣ w → ∀ k : ℕ, 0 < k →
    ¬ p ∣ Differential.implicitDeriv η w - C (k : K) * lam * w

/-- **N4.** `f` is a Laurent polynomial in `t`: `f·tˢ` is a polynomial. -/
def IsLaurent {η : K[X]} (f : MonomialExt K η) : Prop :=
  ∃ (s : ℕ) (p : K[X]), f * MonomialExt.t ^ s = aeval (MonomialExt.t : MonomialExt K η) p

end Generic

/-! ## Part B: Bernoulli monomials `Dt = α·t + β·t^(n+1)` (`s = t^(−n)` solves `s′ = −nα·s − nβ`) -/

section Bernoulli

open Polynomial

variable {K : Type u} [Field K] [CharZero K] [Differential K]

/-- **B1.** `η = α·X + β·X^(n+1)`. -/
noncomputable def bernoulliEta (α β : K) (n : ℕ) : K[X] := C α * X + C β * X ^ (n + 1)

/-- **(F3)** for `−nα`: no nonzero `f ∈ K` with `f′ = N·(−nα)·f`, `N ≥ 1`. -/
def HExp (α : K) (n : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : K, f′ = (N : K) * (-(n : K) * α) * f → f = 0

end Bernoulli

/-! ## Part X: the instance G0X (executable) -/

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.Exp.ElemForm0`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- **X1.** `η = α·t + β·t^(n+1)` over `ℚ(x)`, executable. -/
def etaP (α β : Lvl 0) (n : ℕ) : Poly (Lvl 0) :=
  CPolynomial.C α * CPolynomial.X + CPolynomial.C β * CPolynomial.X ^ (n + 1)

/-- **X1.** The model derivation on `ℚ(x)(t)` (`Lvl 1`, reduced fractions over `ℚ(x)`) with
`t′ = η`: `Frac.derivation` (Phase 3, computable; `toRF_derivFun` identifies it with
`MonomialExt`'s). **Not an instance.** -/
def Dη (α β : Lvl 0) (n : ℕ) : Derivation ℤ (Lvl 1) (Lvl 1) :=
  Frac.derivation (etaP α β n)

/-- **X2.** The problem computed from `e` (problem data only, rule 9c). -/
structure G0XProblem where
  /-- `θ = e^{q x}`. -/
  q : ℚ
  /-- The radicand `A`, as written in `e`. -/
  rad : Expr
  /-- `y = A^{1/n}`. -/
  n : ℕ
  /-- `A = a·θ + b`. -/
  a : Lvl 0
  b : Lvl 0
  /-- `e = F(t)`, `t = y⁻¹`, as an element of `ℚ(x)(t)` (`Lvl 1`, `t` = `Lvl.t 0`). -/
  F : Lvl 1

/-- **X2.** The exponents `r` of the linear exponentials `exp(r·x)` of `e` (ADR 0014's F1
`linExp?`), in subterm order. -/
def thetaRs (e : Expr) : List ℚ := e.subterms.filterMap linExp?

/-- **X2.** The radical nodes `exp(c·log A)` of `e` with `c ∉ ℤ` (ADR 0014's F1 `radNode?`). -/
def radNodes (e : Expr) : List (ℚ × Expr) :=
  e.subterms.filterMap fun s => match radNode? s with
    | some (c, a) => if c.den = 1 then none else some (c, a)
    | none => none

/-- **X3.** A term `c(θ)·A^γ`: `γ ∈ ℚ`, `c ∈ ℚ(x)(θ)` (`Lvl 1`, `θ` read as `Lvl.t 0`). -/
abbrev Term := ℚ × Lvl 1

/-- Add a term (merging equal `γ`; zero coefficients dropped). -/
def addTerm (s : List Term) (t : Term) : List Term :=
  if t.2 = 0 then s else
  match s.find? (·.1 = t.1) with
  | some u =>
    let c := u.2 + t.2
    let s' := s.filter (·.1 ≠ t.1)
    if c = 0 then s' else s' ++ [(t.1, c)]
  | none => s ++ [t]

def addSum (s t : List Term) : List Term := t.foldl addTerm s

def mulSum (s t : List Term) : List Term :=
  s.foldl (fun acc u => t.foldl (fun acc v => addTerm acc (u.1 + v.1, u.2 * v.2)) acc) []

def powSum (s : List Term) : ℕ → List Term
  | 0 => [(0, 1)]
  | k + 1 => mulSum (powSum s k) s

/-- **X3.** The normal form `Σ c_γ(θ)·A^γ` of `e`, reading `exp(r·x)` as `θ^{r/q}` and the
radical nodes `exp(c·log A)` (the one radicand `rad`) as `A^c`. `none` on: another `exp` or
any `log` (outside radical nodes), an exponent not a multiple of `q`, the inverse or a
negative power of a sum of several `γ`-terms. `x` is allowed everywhere else. -/
def nf (q : ℚ) (rad : Expr) : Expr → Option (List Term)
  | .x => some [(0, Lvl.x 1)]
  | .rat r => some (addTerm [] (0, (r : Lvl 1)))
  | .add a b => do pure (addSum (← nf q rad a) (← nf q rad b))
  | .mul a b => do pure (mulSum (← nf q rad a) (← nf q rad b))
  | .neg a => do pure ((← nf q rad a).map fun t => (t.1, -t.2))
  | .inv a => do
      match ← nf q rad a with
      | [(g, c)] => pure [(-g, c⁻¹)]
      | _ => none
  | .zpow a k => do
      let s ← nf q rad a
      if 0 ≤ k then pure (powSum s k.toNat)
      else match s with
        | [(g, c)] => pure [(g * k, c ^ k)]
        | _ => none
  | e@(.exp _) =>
      match linExp? e with
      | some r =>
        let m := r / q
        if m.den = 1 then some [(0, (Lvl.t 0 : Lvl 1) ^ m.num)] else none
      | none =>
        match radNode? e with
        | some (c, A) => if A = rad then some [(c, 1)] else none
        | none => none
  | .log _ => none

/-- **X4.** `a·θ + b` from a polynomial of degree exactly 1 in `θ`. -/
def linTheta (c : Lvl 1) : Option (Lvl 0 × Lvl 0) :=
  if c.1.den = 1 ∧ c.1.num.natDegree = 1 then some (c.1.num.coeff 1, c.1.num.coeff 0) else none

/-- **X4.** The multiplicities of the non-constant squarefree factors (Yun, validated). -/
def sqfMults (p : Poly ℚ) : Option (List ℕ) := do
  let l ← Poly.squarefreeFactor p
  pure ((l.zipIdx).filterMap fun (f, i) => if 0 < f.natDegree then some (i + 1) else none)

/-- **X4. The "b is not a power" guard.** `n = 2` or `n` odd, and for every prime `d ∣ n`, some
non-constant squarefree factor of `b`'s numerator or denominator has multiplicity not divisible
by `d`. Then `b` is not a `d`-th power in `C(x)` for any algebraically closed `C ⊇ ℚ`
(squarefree stays squarefree over `C`), so `1 − b·tⁿ` is irreducible over `C(x)` (Mathlib's
`X_pow_sub_C_irreducible_of_prime` for `n = 2`, `X_pow_sub_C_irreducible_iff_forall_prime_of_odd`
for odd `n`; even `n ≥ 4`, Capelli's `−4c⁴` case, has no Mathlib lemma and is refused). `false`
if Yun's check fails. -/
def notPowerGuard (b : Lvl 0) (n : ℕ) : Bool :=
  (n == 2 || n % 2 == 1) &&
  match sqfMults b.1.num, sqfMults b.1.den with
  | some m₁, some m₂ => (n.primeFactorsList.dedup).all fun d => (m₁ ++ m₂).any (· % d ≠ 0)
  | _, _ => false

/-- **X5.** `θ ↦ (t^{−n} − b)/a` on `c(θ) ∈ ℚ(x)(θ)`, giving an element of `ℚ(x)(t)`. -/
def substTheta (a b : Lvl 0) (n : ℕ) (c : Lvl 1) : Lvl 1 :=
  let θt : Lvl 1 := ((Lvl.t 0 : Lvl 1) ^ (-(n : ℤ)) - Lvl.up b) / Lvl.up a
  CPolynomial.eval₂ Lvl.up θt c.1.num / CPolynomial.eval₂ Lvl.up θt c.1.den

/-- **X5.** `F` is a Laurent polynomial in `t`: its (monic) denominator is `t^s`. -/
def IsLaurentB (F : Lvl 1) : Bool :=
  F.1.den == CPolynomial.monomial F.1.den.natDegree (1 : Lvl 0)

/-- **X5. The front end** (all data computed from `e`, rule 9c). `q` is ADR 0022's
`chooseQ` on `thetaRs e`; the radicand is the first radical node's, and every radical node
must share it; `n` is the lcm of the radical exponents' denominators. Refuses (`none`):
no `θ`, no radical, two radicands, a radicand not of the form `a·θ + b` with `a, b ≠ 0`, `b` a
power (`notPowerGuard`), `n < 2`, and an `F` with a denominator other than a power of `t`
(normal places of `ℚ(x)(t)` and poles at `θ = 0`: stages X5b/X5c, not this ADR's first
input type). -/
def toG0X (e : Expr) : Option G0XProblem := do
  let q ← Trig.chooseQ (thetaRs e)
  let (_, A) ← (radNodes e).head?
  if !(radNodes e).all (·.2 = A) then none
  let n := ((radNodes e).map (·.1.den)).foldl Nat.lcm 1
  if n < 2 then none
  let cA ← match nf q A A with
    | some [(0, c)] => some c
    | _ => none
  let (a, b) ← linTheta cA
  if a = 0 ∨ b = 0 then none
  if !notPowerGuard b n then none
  let s ← nf q A e
  let mut F : Lvl 1 := 0
  for (g, c) in s do
    let m := g * n
    if m.den ≠ 1 then none
    F := F + substTheta a b n c * (Lvl.t 0 : Lvl 1) ^ (-m.num)
  if !IsLaurentB F then none
  pure ⟨q, A, n, a, b, F⟩

/-- **X6.** `α = −(a′/a + q)/n` and `β = ((a′/a + q)·b − b′)/n`. -/
def alphaOf (P : G0XProblem) : Lvl 0 := -(Tower.base.D P.a / P.a + (P.q : Lvl 0)) / (P.n : Lvl 0)
def betaOf (P : G0XProblem) : Lvl 0 :=
  ((Tower.base.D P.a / P.a + (P.q : Lvl 0)) * P.b - Tower.base.D P.b) / (P.n : Lvl 0)

/-- **X7.** The chain's answer on `F = Σ F_m t^m`. -/
inductive ChainOut where
  /-- `F = Dη v + c₀·(Dη t)/t + w`, checked by the chain itself (exact equality in `Lvl 1`). -/
  | integral (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
  /-- The equation `E_deg` (of the computed problem; `deg ≡ cls mod n`) has no solution. -/
  | notElementary (cls : ℕ) (deg : ℤ)
  | failed (msg : String)

/-- **X7.** Why the chain stops early: `E_deg` has no solution, or an internal failure. -/
inductive ChainErr where
  | noSol (cls : ℕ) (deg : ℤ)
  | failed (msg : String)

/-- The `t`-order of the denominator `t^s` of a Laurent `F`. -/
def tPow (F : Lvl 1) : ℕ := F.1.den.natDegree

/-- `F_m`, the coefficient of `t^m` of a Laurent `F`. -/
def coeffAt (F : Lvl 1) (m : ℤ) : Lvl 0 :=
  let s : ℤ := tPow F
  if m + s < 0 then 0 else F.1.num.coeff (m + s).toNat

/-- The value at `m` of a finite assignment (`0` if absent; the first entry wins). -/
def look (v : List (ℤ × Lvl 0)) (m : ℤ) : Lvl 0 := ((v.find? (·.1 = m)).map (·.2)).getD 0

/-- The degrees `m ∈ [lo, hi]` with `m ≡ j (mod n)`, descending. -/
def classDesc (lo hi : ℤ) (n j : ℕ) : List ℤ :=
  ((List.range (hi - lo + 1).toNat).map fun i => hi - (i : ℤ)).filter fun m => m % (n : ℤ) = j

/-- **X7, top-down step.** For `m` in `ms` (descending), solve `E_m` for `v_{m−n}` by division:
`v_{m−n} := (F_m − v_m′ − mα·v_m)/((m − n)β)`, prepending to `acc`. -/
def topDown (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : List ℤ → List (ℤ × Lvl 0) → List (ℤ × Lvl 0)
  | [], acc => acc
  | m :: ms, acc =>
    let vm := look acc m
    let rest := coeffAt F m - Tower.base.D vm - ((m : ℚ) : Lvl 0) * α * vm
    topDown α β n F ms ((m - n, rest / ((((m - n : ℤ) : ℚ) : Lvl 0) * β)) :: acc)

/-- **X7, one class `j ≠ 0`.** Top-down over `[lo, hi]`; then every computed `v_k` with
`k < lo` must vanish (no `v` below `F`'s support). If one does not, `E_{k+n}` (the equation
that produced it, `k + n ≡ j`) has no solution. -/
def classNZ (α β : Lvl 0) (n : ℕ) (F : Lvl 1) (lo hi : ℤ) (j : ℕ) :
    Except ChainErr (List (ℤ × Lvl 0)) :=
  let vj := topDown α β n F (classDesc lo hi n j) []
  match vj.find? (fun p => p.1 < lo ∧ p.2 ≠ 0) with
  | some p => .error (.noSol j (p.1 + n))
  | none => .ok (vj.filter (fun p => lo ≤ p.1))

/-- **X7, all classes `j = 1, …, n − 1`.** -/
def classesNZ (α β : Lvl 0) (n : ℕ) (F : Lvl 1) (lo hi : ℤ) :
    List ℕ → Except ChainErr (List (ℤ × Lvl 0))
  | [] => .ok []
  | j :: js => do
    let vj ← classNZ α β n F lo hi j
    let rest ← classesNZ α β n F lo hi js
    pure (vj ++ rest)

/-- **X7, class 0 below degree 0.** For `m` in `ms` (ascending), `v_m` from v1's
`rdeBase (mα) (F_m − (m − n)β·v_{m−n})` over `ℚ(x)`. -/
def bottomUp (α β : Lvl 0) (n : ℕ) (F : Lvl 1) :
    List ℤ → List (ℤ × Lvl 0) → Except ChainErr (List (ℤ × Lvl 0))
  | [], acc => .ok acc
  | m :: ms, acc =>
    let rhs := coeffAt F m - (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n)
    match rdeBase (((m : ℚ) : Lvl 0) * α) rhs with
    | .sol y => bottomUp α β n F ms ((m, y) :: acc)
    | .no => .error (.noSol 0 m)
    | _ => .error (.failed "rdeBase: undecided or err")

/-- **X7, the certificate** `(v, c₀, w)` before the check (ADR §2.4). Class `j ≠ 0`:
`classesNZ`. Class 0: `bottomUp` for `m < 0`, `topDown` for `m ≥ 2n`, then
`c₀ := (F_n − v_n′ − nα v_n)/β ∈ ℚ` (else `E_n` has no solution), `v₀ := 0`,
`w := F₀ + nβ·v_{−n} − c₀α`. -/
def chainCore (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : Except ChainErr (Lvl 1 × ℚ × Lvl 0) := do
  if β = 0 ∨ n = 0 then throw (.failed "β = 0 or n = 0")
  let N : ℤ := n
  let lo : ℤ := -(tPow F : ℤ)
  let hi : ℤ := (F.1.num.natDegree : ℤ) - tPow F
  let v₁ ← classesNZ α β n F lo hi ((List.range n).drop 1)
  let vneg ← bottomUp α β n F (classDesc lo (-1) n 0).reverse []
  let v₀ := topDown α β n F (classDesc (2 * N) hi n 0) vneg
  let vn := look v₀ N
  let c := (coeffAt F N - Tower.base.D vn - (N : Lvl 0) * α * vn) / β
  let some c₀ := Risch.Build.ratOf c | throw (.noSol 0 N)
  let w := coeffAt F 0 + (N : Lvl 0) * β * look v₀ (-N) - (c₀ : Lvl 0) * α
  let vT : Lvl 1 := (v₁ ++ v₀).foldl (fun acc p => acc + Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1) 0
  pure (vT, c₀, w)

/-- **X7. The chain**: `chainCore`, then the exact identity check
`F = Dη v + c₀·Dη t / t + w` in `Lvl 1`; `integral` only if it holds. -/
def chain (α β : Lvl 0) (n : ℕ) (F : Lvl 1) : ChainOut :=
  match chainCore α β n F with
  | .ok (v, c₀, w) =>
    if Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F then
      .integral v c₀ w
    else .failed "identity check"
  | .error (.noSol j m) => .notElementary j m
  | .error (.failed msg) => .failed msg

/-- **X8. The run**: the front end, then the chain on the computed problem (rule 9c). -/
inductive G0XResult (e : Expr) where
  | integral (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
  | notElementary (P : G0XProblem) (h : toG0X e = some P) (cls : ℕ) (deg : ℤ)
  | refused (msg : String)

/-- **X8.** -/
def runG0X (e : Expr) : G0XResult e :=
  match h : toG0X e with
  | none => .refused "not in G0X (toG0X)"
  | some P =>
    match chain (alphaOf P) (betaOf P) P.n P.F with
    | .integral v c₀ w => .integral P h v c₀ w
    | .notElementary j m => .notElementary P h j m
    | .failed msg => .refused msg

/-- The verdict, for tests. -/
def G0XResult.verdict {e : Expr} : G0XResult e → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused m => "refused: " ++ m

/-! ### X9: the meaning, and the statements for sign-off -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **D-G1** (ADR 0011 amendment B). The complete certificate of a G0X `integral` answer: the
chain's `v` and `c₀`, and the rational remainder `w` **with its antiderivative certificate**
(`baseInt w`, v1's `risch` on `ℚ(x)`), so the antiderivative is `v + c₀·log t + ∫w`. -/
structure G0XFull where
  v : Lvl 1
  c₀ : ℚ
  w : Lvl 0
  base : TowerIntegralCert Tower.base w

/-- **D-G1** (amendment B). The value through `ρ` of a complete certificate's antiderivative,
differentiated: `(ρ v)′ + c₀·(ρ t)′/(ρ t) + (∫w)′`, the last read by `certVal C` along
`ρ ∘ up`. -/
noncomputable def G0XFull.val (C : Type u) [Field C] [CharZero C] [Algebra C L]
    (ρ : Lvl 1 →+* L) (f : G0XFull) : L :=
  (ρ f.v)′ + (f.c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) +
    Risch.G0.certVal C (ρ.comp Lvl.up) f.base

/-- **D-G1** (amendment B). A G0X answer's complete certificate (`integral` only). -/
def G0XResult.fullCert {e : Expr} : G0XResult e → Option G0XFull
  | .integral _ _ v c₀ w => some ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩
  | _ => none

/-- **X9. The meaning of an answer** in `S` at `X` (ADR 0028, v2; **amended by ADR 0011
amendment B, D-G2: the rational remainder `w` is integrated by `baseInt`, no longer left as an
integrand; signature change: the constants `C` with `[CharZero C]`, required by `certVal`**).
* `integral`: an elementary integral in `L` (constants contained, as v1's `integral`), **and**
  the complete certificate's identity in `L` through a realization `ρ` of the model `ℚ(x)(t)`
  that sends `x ↦ X`, respects `Dη`, sends `t` to an inverse `n`-th root of the radicand's
  value, **and reads the problem as `e` (`e = ρ F`, the source equation; v2, review H-1)**.
  Without the source equation the root condition pins `ρ(t)` only up to an `n`-th root of
  unity, and for `n = 2` the meaning held for the certificate read on the other branch (the
  review's F1). With it the meaning reads the certificate exactly (X-S9) and in every
  realization (X-S10), the `∃ R ∧ ∀ R` pattern of ADRs 0014/0017.
* `notElementary`: no elementary integral over `L`, even with new constants.
* `refused`: nothing. -/
def G0XResult.Holds {e : Expr} (C : Type u) [Field C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : G0XResult e → Prop
  | .integral P _ v c₀ w =>
      HasElementaryIntegral L (e.eval S X) ∧
      ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
        (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
        (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
        e.eval S X = ρ P.F ∧
        e.eval S X = G0XFull.val C ρ ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩
  | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
  | .refused _ => True

/-- X9's body as signed off before amendment B (ADR 0028 v2): the rational remainder `w` left
as an integrand (`ρ (up w)`). Kept for the equivalence S-G3 (`G0XResult.holds_iff_holdsPre`) and
the proofs. -/
def G0XResult.HoldsPre {e : Expr} (S : ExpLog L) (X : L) : G0XResult e → Prop
  | .integral P _ v c₀ w =>
      HasElementaryIntegral L (e.eval S X) ∧
      ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧
        (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
        (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
        e.eval S X = ρ P.F ∧
        e.eval S X = (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w)
  | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
  | .refused _ => True

end Meaning

section Statements

open Polynomial

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

end Statements

end G0X

end Risch.NLM
