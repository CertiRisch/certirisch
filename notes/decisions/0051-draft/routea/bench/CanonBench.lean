import Risch.S2b.CanonRun
import Risch.Roots.FQ.Roots

/-!
# ADR 0051 route A, benchmark (b): compiled timings of `canon` (scratch; not part of the repository's
build). Run: `lake exe canonbench [SEED]` in the scratch package (see README.md beside this file).

* Generated pairs `g·a / g·b`, `g`, `a`, `b` random in 1–3 variables, total degree up to 12,
  coefficients up to 10⁶, `g` growing (large gcds): `canonFast`, `okCanon` on its answer, the whole
  `canon`; fast-path failures (`none` or rejected; any failure would mean the fallback search).
* `runE` on test (a)'s inputs and `rootFinderFQ` on ADR 0059's inputs, with `repT` and `repCanon`.
-/

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots CompPoly
open Risch.FF.SP

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x
def repC : FQRep := fun x => repCanon x

/-! ## Random polynomials -/

def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A random monomial `a·Π x_i^{e_i}` in `nv` variables of total degree ≤ `D`, `|a| ≤ C`. -/
def randMono (nv D C : ℕ) (s : ℕ) : SP × ℕ := Id.run do
  let mut s := lcg s
  let a : ℤ := (s / 7 % (2 * C + 1) : ℕ) - (C : ℤ)
  let a := if a = 0 then 1 else a
  let mut m : SP := c a
  let mut left := D
  for i in [0:nv] do
    s := lcg s
    let e := s / 11 % (left + 1)
    left := left - e
    for _ in [0:e] do m := mul m (p i [(1, c 1)])
  return (m, s)

/-- A random polynomial with `t` monomials. -/
def randPoly (nv D C t : ℕ) (s : ℕ) : SP × ℕ := Id.run do
  let mut s := s
  let mut r : SP := c 0
  for _ in [0:t] do
    let (m, s') := randMono nv D C s
    s := s'
    r := add r m
  return (r, s)

def pairOf {k : ℕ} (n d : SP) : Option (FQpair k) := do
  let n ← FQpair.accept (k := k) n
  let d ← FQpair.accept (k := k) d
  FQpair.mkPair n d

partial def size : SP → ℕ
  | c _ => 1
  | p _ ts => ts.foldl (fun s t => s + 1 + size t.2) 0

def timeNs {α : Type} (f : Unit → α) : IO (α × ℕ) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

/-! ## (b1) `canon` on generated pairs -/

def benchCanon (k : ℕ) (Dg Dab C t reps : ℕ) (seed : ℕ) : IO Unit := do
  let mut s := seed
  let mut fails := 0
  let mut tf := 0
  let mut tok := 0
  let mut tc := 0
  let mut sz := 0
  let mut done := 0
  for _ in [0:reps] do
    let (g, s1) := randPoly (k + 1) Dg C t s
    let (a, s2) := randPoly (k + 1) Dab C t s1
    let (b, s3) := randPoly (k + 1) Dab C t s2
    s := s3
    let n := mul g a
    let d := mul g b
    if d.isZero || g.isZero then continue
    match pairOf (k := k) n d with
    | none => continue
    | some x =>
      done := done + 1
      sz := sz + size n + size d
      let (r, dt) ← timeNs fun _ => canonFast x
      tf := tf + dt
      let mut passed := false
      match r with
      | none => fails := fails + 1
      | some (n', d', cert) =>
        let (ok, dt2) ← timeNs fun _ => okCanon x n' d' cert
        tok := tok + dt2
        if ok then passed := true else fails := fails + 1
      -- the whole `canon` only when the fast path passed (else the fallback would not finish)
      if passed then
        let (y, dt3) ← timeNs fun _ => canon x
        tc := tc + dt3
        if y.d.val.isZero then IO.println "impossible"
  let avg := fun (t : ℕ) => if done = 0 then 0 else t / done / 1000
  IO.println s!"k={k} deg(g)≤{Dg} deg(a,b)≤{Dab} |coeff|≤{C} terms={t}: {done} pairs, mean size {if done = 0 then 0 else sz / done}; canonFast {avg tf} µs, okCanon {avg tok} µs, canon {avg tc} µs; fast-path failures {fails}"

/-! ## (b2) `runE` and the root finder, `repT` against `repCanon` -/

abbrev E := ExprK (FQ 0)
def q (r : ℚ) : E := .cst (r : FQ 0)
def X : E := .x
def e0 : E := .exp (q 1)
def kindOf {rep : FQRep} {e₀ : E} : ResultE (k := 0) rep e₀ → String
  | .ranGen .. => "gen" | .viaP .. => "viaP" | .refused _ => "refused" | _ => "other"
def runR (rep : FQRep) (e : E) : String := kindOf (runE (towerBuilderFQ 0) rep true e)
def c0 : E := .cst (FQ.fvar 0 0)
def ex2 : E := .exp (.mul X X)
def prodT (k : ℚ) : E := (([-4, -3, -2, -1, 0, 1, 2, 3, 4, 7] : List ℚ).foldl
  (fun acc t => .mul acc (.add c0 (q (-t)))) (q 1)).add (q k)
def runInputs : List (String × E) :=
  [("log2*e^x", .mul (.log (q 2)) (.exp X)), ("e^(x log2)", .exp (.mul X (.log (q 2)))),
   ("e^(x log2)*e^(x log3)", .mul (.exp (.mul X (.log (q 2)))) (.exp (.mul X (.log (q 3))))),
   ("e^(x log(1+e))", .exp (.mul X (.log (.add (q 1) e0)))),
   ("gE", .mul (.mul (.log (q 2)) (.log (prodT 1))) ex2),
   ("gF", .mul (.mul (.mul (.log (q 2)) (.log (prodT 2))) (.log (.mul (q 2) (prodT 2)))) ex2)]

abbrev F0 := FQ 0
def d0 : F0 := FQ.fvar 0 0
def Z0 : Poly F0 := CPolynomial.X
def C0 (a : F0) : Poly F0 := CPolynomial.C a
def rootInputs : List (String × Poly F0) :=
  [("two roots", (Z0 - C0 d0) * (Z0 - C0 (1 / (d0 + 1)))),
   ("distractor", (Z0 * Z0 - C0 (d0 + 2)) * (Z0 - C0 (d0 * d0))),
   ("three roots", (Z0 - C0 (d0 + 1)) * (Z0 + C0 (3 * d0)) * (Z0 + 2)),
   ("reparametrized", (Z0 - C0 (1 / d0)) * (Z0 - C0 (1 / (1 / d0 + 1))))]

def best (reps : ℕ) (f : Unit → String) : IO (String × ℕ) := do
  let mut b := 0
  let mut out := ""
  for i in [0:reps] do
    let (r, dt) ← timeNs f
    if i == 0 || dt < b then b := dt
    out := r
  return (out, b / 1000)

def main (args : List String) : IO Unit := do
  let seed := (args.head? >>= String.toNat?).getD 1
  IO.println s!"seed {seed}"
  for k in [0, 1, 2] do
    for (Dg, Dab) in [(1, 1), (2, 2), (4, 3), (6, 4), (8, 4)] do
      benchCanon k Dg Dab 1000000 4 20 (seed + 1000 * k + Dg)
  for (l, e) in runInputs do
    let (a, ta) ← best 5 fun _ => runR repT e
    let (b, tb) ← best 5 fun _ => runR repC e
    IO.println s!"runE {l}: repT {a} {ta} µs, repCanon {b} {tb} µs"
  for (l, g) in rootInputs do
    let (a, ta) ← best 20 fun _ => toString ((rootFinderFQ repT).roots g).length
    let (b, tb) ← best 20 fun _ => toString ((rootFinderFQ repC).roots g).length
    IO.println s!"roots {l}: repT {a} {ta} µs, repCanon {b} {tb} µs"
