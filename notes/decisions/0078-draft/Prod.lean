import Draft
import Tool.TrigProved
/-! Untrusted producer (scratch): atoms and relations for a printed answer. -/
namespace Risch.Display.Atoms.Prod
open Risch Risch.Printed Risch.Display Risch.Display.Atoms CPoly Risch.Tool
/-- run an untrusted computation with its own budget -/
def ev? {α : Type} (m : M α) : Option α := (m 200000).map (·.1)
def multE {n : ℕ} (b : Pol n) (k : ℕ) (p : Pol n) : ℕ × Pol n := (ev? (Fr.multE b k 0 p)).getD (0, p)
def enc? (A : List DExpr) (B : List (Pol A.length)) (Rs : List (Rule A.length)) (s : Bool) (e : DExpr) := ev? (enc A B Rs s e)
def subs : DExpr → List DExpr
  | e@(.add a b) | e@(.mul a b) => e :: (subs a ++ subs b)
  | e@(.neg a) | e@(.inv a) | e@(.zpow a _) | e@(.rpow a _) | e@(.exp a) | e@(.log a) | e@(.abs a) | e@(.sin a)
  | e@(.cos a) | e@(.tan a) | e@(.cot a) | e@(.sec a) | e@(.csc a) | e@(.sinh a) | e@(.cosh a) | e@(.tanh a)
  | e@(.coth a) | e@(.sech a) | e@(.csch a) | e@(.arctan a) | e@(.arcsin a) | e@(.arccos a) | e@(.floor a) => e :: subs a
  | e => [e]
def nub (l : List DExpr) : List DExpr := l.foldl (fun acc e => if acc.any (same e) then acc else acc ++ [e]) []
/-- what the encoding of `e` needs as atoms (not looking inside atoms) -/
partial def need : DExpr → List DExpr
  | .add a b | .mul a b => need a ++ need b
  | .neg a | .inv a | .zpow a _ => need a
  | .rat _ => []
  | .rpow a q => .rpow a q :: need a
  | .tan a | .cot a | .sec a | .csc a | .sin a | .cos a => [.sin a, .cos a]
  | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a => [.exp a]
  | .abs a => .abs a :: need a
  | e => [e]
/-- rational powers of one base share the root `a^(1/L)` -/
def roots (l : List DExpr) : List DExpr :=
  let bs := nub (l.filterMap fun | .rpow a _ => some a | _ => none)
  let L (a : DExpr) := (l.filterMap fun | .rpow b q => if same a b then some q.den else none | _ => none).foldl Nat.lcm 1
  l.filter (fun | .rpow _ _ => false | _ => true) ++ bs.map fun a => .rpow a (1 / (L a : ℚ))
/-! ### factors -/
def lc {n} (p : Pol n) : ℚ := match p.monomials.getLast? with | some m => p.coeff m | none => 0
def isC {n} (p : Pol n) : Bool := p.totalDegree == 0
/-- add the factors of `p` to `B` (trial division both ways) -/
partial def addF {n} (B : List (Pol n)) (p : Pol n) : List (Pol n) := Id.run do
  if isC p then return B
  let mut r := p
  for b in B do
    r := (multE b (r.totalDegree + 1) r).2
  if isC r then return B
  -- single atoms first
  for i in List.finRange n do
    let (e, r') := multE (CMvPolynomial.X i) (r.totalDegree + 1) r
    if e > 0 then return addF (B ++ [CMvPolynomial.X i]) r'
  r := CMvPolynomial.C (lc r)⁻¹ * r
  for (b, j) in B.zipIdx do
    let (e, b') := multE r (b.totalDegree + 1) b
    if e > 0 && !isC b' then return addF (B.eraseIdx j ++ [r]) b'
  return B ++ [r]
/-- the formulas `enc s e` inverts -/
def inverted (s : Bool) : DExpr → List DExpr
  | .mul a b => inverted s a ++ inverted s b
  | .add a b => (if s then [.add a b] else []) ++ inverted false a ++ inverted false b
  | .neg a => inverted s a
  | .inv a => inverted (!s) a
  | .zpow a k => (if (if s then -k else k) < 0 then [a] else []) ++ inverted false a
  | .rpow a q => (if s || q < 0 then [.rpow a q] else []) ++ [a] ++ inverted false a
  | .tan a => [.cos a] ++ if s then [.sin a] else []
  | .cot a => [.sin a] ++ if s then [.cos a] else []
  | .sec a => [.cos a]
  | .csc a => [.sin a]
  | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a => [.exp a, .add (.zpow (.exp a) 2) (.rat 1), .add (.zpow (.exp a) 2) (.rat (-1))]
  | .abs a => (if s then [.abs a] else []) ++ inverted false a
  | .sin a => if s then [.sin a] else [] ++ inverted false a
  | .cos a => if s then [.cos a] else [] ++ inverted false a
  | .log a => (if s then [.log a] else []) ++ inverted false a
  | .exp a => [.exp a] ++ inverted false a
  | e => if s then [e] else []
def gcdQ (a b : ℚ) : ℚ := let d := a.den * b.den; (Int.gcd (a.num * b.den) (b.num * a.den) : ℚ) / d
def primes (n : ℕ) : List ℕ := (List.range (n + 1)).filter fun p => p > 1 && n % p == 0 && (List.range p).all fun d => d < 2 || p % d != 0
def vp (p n : ℕ) : ℕ := (List.range 64).findSome? (fun k => if n % p ^ (k + 1) != 0 then some k else none) |>.getD 0
/-- the ratio of two formulas, if rational and nonzero (tested by encoding) -/
def ratio {n : ℕ} (a b : DExpr) (enc' : DExpr → Option (Pol n × Pol n)) : Option ℚ := do
  let (p, q) ← enc' a; let (r, s) ← enc' b
  let u := p * s; let v := r * q
  if lc v == 0 || lc u == 0 then none else
  let c := lc u / lc v; if u == CMvPolynomial.C c * v then some c else none
/-- arguments grouped by rational ratio: `(base, [(argument, k)])` with `argument = k·base` -/
def groups (args : List DExpr) (ratio : DExpr → DExpr → Option ℚ) : List (DExpr × List (DExpr × ℤ)) := Id.run do
  let mut gs : List (List (DExpr × ℚ)) := []
  for a in args do
    let mut done := false
    let mut out := []
    for g in gs do
      match done, g.head? with
      | false, some (b, _) => match ratio a b with
        | some q => out := out ++ [g ++ [(a, q)]]; done := true
        | none => out := out ++ [g]
      | _, _ => out := out ++ [g]
    gs := if done then out else out ++ [[(a, 1)]]
  return gs.filterMap fun g => match g with
    | [] => none
    | (b, _) :: _ =>
      let q := g.foldl (fun acc x => gcdQ acc x.2) 0
      let base := (g.find? fun x => x.2 == q).map (·.1) |>.getD (.mul (.rat q) b)
      some (base, g.map fun (a, r) => (a, (r / q).num))
def sz (e : DExpr) : ℕ := (subs e).length
/-- a polynomial as a formula in the atoms -/
def toE (A : List DExpr) (p : Pol A.length) : DExpr :=
  p.monomials.foldl (fun acc m => .add acc ((List.finRange A.length).foldl (fun acc i =>
    if m.get i = 0 then acc else .mul acc (.zpow (A.get i) (m.get i))) (.rat (p.coeff m)))) (.rat 0)
def dv (x : ℤ) (L : ℕ) : ℤ := x / L
abbrev Out := (A : List DExpr) × List (Pol A.length) × Cert A.length
section
variable (A : List DExpr) (cs : List Cond) (L : ℕ) (sg eg : List (DExpr × List (DExpr × ℤ))) (ps : List ℕ)
  (us : List DExpr)
/-- `enc a` as `Π B^e · Π p^f` -/
def vec (B : List (Pol A.length)) (Rs : List (Rule A.length)) (a : DExpr) : Option (Bool × List ℤ × List ℤ) := do
  let v ← enc? A B Rs false a
  let (c, f) ← ev? (Fr.fac B v.num)
  some (0 < c, (List.range B.length).map fun j => (f.getD j 0 : ℤ) - v.den.getD j 0,
    ps.map fun p => (vp p c.num.natAbs : ℤ) - vp p c.den)
def sgn (pos : Bool) (k : ℤ) : ℤ := if pos || k % 2 == 0 then 0 else 1
def sub1 (a b : List ℤ) (k : ℤ) := a.zipWith (fun x y => x - k * y) b
/-- go through the atoms in order of size; `fs` collects factors met -/
partial def go (B : List (Pol A.length)) (goal : DExpr) (Rs : List (Rule A.length)) :
    List DExpr → Except String (Cert A.length) × List (Rule A.length)
  | [] => (if (ev? (zeroE A B Rs goal)).isSome then .ok .done else
      .error (match enc? A B Rs false goal with | none => "enc" | some v => s!"remainder {v.num.monomials.length}"), Rs)
  | a :: rest =>
    let next (mk : Cert A.length → Cert A.length) : Except String (Cert A.length) × List (Rule A.length) :=
      match ev? <| stepR A B cs Rs (mk .done) with
      | some r => let (c, R) := go B goal (r :: Rs) rest; (c.map mk, R)
      | none => go B goal Rs rest
    match look A a with
    | none => go B goal Rs rest
    | some i => match a with
      | .rpow u r => Id.run do
        if r.den == 1 then return next (.root i)
        -- the root's own rule first, then a relation to earlier ones
        let some r0 := ev? <| stepR A B cs Rs (.root i .done) | return go B goal Rs rest
        let Rs0 := Rs
        let Rs := r0 :: Rs
        let nextR (mk : Cert A.length → Cert A.length) : Except String (Cert A.length) × List (Rule A.length) :=
          match ev? <| stepR A B cs Rs (mk .done) with
          | some r => let (c, R) := go B goal (r :: Rs) rest; (c.map fun c => .root i (mk c), R)
          | none => let (c, R) := go B goal Rs rest; (c.map (.root i), R)
        let some (pos, v, w) := vec A ps B Rs0 u | return next (.root i)
        let v := sgn pos r.num :: v.map (· * r.num); let w := w.map (· * r.num)
        -- earlier roots with the same denominator
        let prev := Rs0.filterMap fun q => match A.get q.i with
          | .rpow u' r' => if q.L == r.den && r'.den == r.den then (vec A ps B Rs0 u').map fun x => (q.i, (sgn x.1 r'.num :: x.2.1.map (· * r'.num)), x.2.2.map (· * r'.num)) else none
          | _ => none
        let prev := prev.reverse
        let ok (v w : List ℤ) := v.headD 0 % 2 == 0 && (v.drop 1).all (· % r.den == 0) && w.all (· % r.den == 0)
        -- exponents in 0..L-1 of up to 4 earlier roots, primes last
        let mut found : Option (List (Fin A.length × ℤ) × List ℤ × List ℤ) := if ok v w then some ([], v, w) else none
        let ch := prev.foldl (fun (acc : List (List (Fin A.length × ℤ) × List ℤ × List ℤ)) q =>
          if acc.length > 600 then acc else
          acc.flatMap fun (ks, v, w) => (List.range r.den).map fun k => (if k = 0 then ks else ks ++ [(q.1, (k : ℤ))], sub1 v q.2.1 k, sub1 w q.2.2 k)) [([], v, w)]
        if found.isNone then found := ch.find? fun (_, v, w) => ok v w
        match found with
        | none => return next (.root i)
        | some (ks, v, w) =>
          let v := v.drop 1
          let c : ℚ := (ps.zip w).foldl (fun acc (p, e) => acc * (p : ℚ) ^ (dv e r.den)) 1
          if v.all (· == 0) then return nextR (.pow i (ks.foldl (fun e (j, k) => .mul e (.zpow (A.get j) k)) (.rat c)) r.den)
          if r.den != 2 then return next (.root i)
          -- `± c·Π B^(v/2)·Π roots`
          let mut e : DExpr := .rat c
          for (j, k) in ks do e := .mul e (.zpow (A.get j) k)
          for (b, x) in B.zip v do
            let x := dv x 2
            if x > 0 then e := .mul e (.zpow (toE A b) x)
            if x < 0 then
              let u := us.find? fun u => match enc? A B Rs false u with
                | some y => y.den.all (· == 0) && b * CMvPolynomial.C (lc y.num / lc b) == y.num | none => false
              match u.bind (fun u => (enc? A B Rs false u).map fun y => (u, lc y.num / lc b)) with
              | some (u, q) => e := .mul (.mul e (.rat (q ^ (-x)))) (.zpow u x)
              | none => return next (.root i)
          if (ev? (stepR A B cs Rs (.pow i e 2 .done))).isSome then return nextR (.pow i e 2)
          match enc? A B Rs false e with
          | none => return next (.root i)
          | some y =>
            let mk := fun a b => Cert.root i (.split i e a b)
            let (c1, R) := go B goal (⟨i, 1, y⟩ :: Rs) rest
            let (c2, _) := go B goal (⟨i, 1, y.neg⟩ :: Rs) rest
            return (do pure (mk (← c1) (← c2)), R)
      | .abs _ => next (.abs i)
      | .sin b | .cos b => match sg.find? fun g => same g.1 b with
        | some _ => match a, look A (.sin b), look A (.cos b) with
          | .sin _, some s, some c => next (.pyth s c)
          | _, _, _ => go B goal Rs rest
        | none => match sg.findSome? fun g => (g.2.find? fun x => same x.1 b).map fun x => (g.1, x.2) with
          | some (b0, k) => match look A (.sin b0), look A (.cos b0) with
            | some s, some c => next (.angle i [(s, c, k)])
            | _, _ => go B goal Rs rest
          | none => go B goal Rs rest
      | .exp b =>
        let viaLog : Option (Fin A.length × ℤ) := match b with
          | .mul (.rat q) (.log u) => lookPow A u q
          | .log u => (lookPow A u 1)
          | _ => none
        match viaLog with
        | some x => next (.exps i [x])
        | none => match eg.findSome? fun g => (g.2.find? fun x => same x.1 b && !same x.1 g.1).map fun x => (g.1, x.2) with
          | some (b0, k) => match look A (.exp b0) with
            | some j => next (.exps i [(j, k)])
            | none => go B goal Rs rest
          | none =>
            let js := (List.finRange A.length).filter fun j => j != i && (logOf (A.get j)).isSome && (Rs.any (fun r => r.i == j) || j.val < i.val)
            match js.findSome? fun j => [1, -1, 2, -2, 3, -3].findSome? fun k =>
                (ev? (stepR A B cs Rs (.exps i [(j, k)] .done))).map fun _ => (j, k) with
            | some x => next (.exps i [x])
            | none => go B goal Rs rest
      | .log u => match logOf u with
        | some _ => next (.logExp i)
        | none =>
          let js := (List.finRange A.length).filter fun j => j.val < i.val && (logArg (A.get j)).isSome && !(Rs.any fun r => r.i == j)
          match js.findSome? fun j => [1, -1, 2, -2, 3].findSome? fun k =>
              (ev? (stepR A B cs Rs (.logs i [(j, k)] .done))).map fun _ => (j, k) with
          | some x => next (.logs i [x])
          | none => go B goal Rs rest
      | _ => go B goal Rs rest
end
def fixB (A : List DExpr) (B : List (Pol A.length)) (Rs : List (Rule A.length)) (es : List DExpr) : List (Pol A.length) :=
  es.foldl (fun B a => match enc? A B Rs false a with | some v => addF B v.num | none => B) B
/-- a point where both are defined: parameters 1.. or fractions, then x -/
def point (d f : DExpr) : Option (ℚ × List ℚ) :=
  let xs : List ℚ := [1, 1/2, 2, 1/3, -1, -1/2, 3, -2, 1/10, -1/10, 5, 10, -3, -10, 3/2, 100, -100, 1/100, 0, 3/4, 5/6, 9/10, -3/4]
  let pvs : List (List ℚ) := [List.replicate 24 1, (List.range 24).map fun i => (i : ℚ) + 2, (List.range 24).map fun i => 1 / ((i : ℚ) + 2),
    (List.range 24).map fun i => 24 - (i : ℚ), (List.range 24).map fun i => if i % 2 = 0 then -(i : ℚ) - 2 else i + 2,
    (List.range 24).map fun i => if i % 2 = 0 then (i : ℚ) + 2 else -(i : ℚ) - 2]
  let hasP := (subs d ++ subs f).any fun | .param _ => true | _ => false
  (if hasP then pvs else [[]]).findSome? fun pv => (xs.find? fun x => pointAt x pv d f).map fun x => (x, pv)
def order (l : List DExpr) : List DExpr := (l.toArray.qsort fun a b => sz a < sz b).toList
def produce (d f : DExpr) : Except String Out := do
  let g : DExpr := .add (derivD d) (.neg f)
  let cs := condsA d f
  let deep (l : List DExpr) := l.flatMap fun | .sin a | .exp a | .rpow a _ | .log a | .abs a => need a | _ => []
  let n0 := need g; let n1 := deep n0; let n2 := deep n1; let n3 := deep n2
  let A1 := order (nub (roots (n0 ++ n1 ++ n2 ++ n3 ++ deep n3)))
  let invs (A : List DExpr) := order (nub (A.flatMap (inverted false ·) ++ inverted false g))
  let pos (A : List DExpr) : List (Pol A.length) := (List.finRange A.length).filterMap fun i => if (logOf (A.get i)).isSome then some (CMvPolynomial.X i) else none
  let B1 := let i := invs A1; fixB A1 (fixB A1 (pos A1) [] i) [] i
  let en (e : DExpr) := (enc? A1 B1 [] false e).map fun v => (v.num, pw B1 v.den)
  let sg := groups (A1.filterMap fun | .sin a => some a | _ => none) fun a b => ratio a b en
  let eg := groups (A1.filterMap fun | .exp a => some a | _ => none) fun a b => ratio a b en
  -- primes under roots
  let rs := A1.filterMap fun | .rpow a r => some (a, r) | _ => none
  let L := (rs.map fun (_, r) => r.den).foldl Nat.lcm 1
  let ps0 := (rs.flatMap fun (a, _) => match enc? A1 B1 [] false a with
    | some v => let c := (B1.foldl (fun r b => (multE b (r.totalDegree + 1) r).2) v.num); let q := lc c; if q.num.natAbs * q.den > 200000 then [] else primes (q.num.natAbs * q.den) | none => [])
  let ps := ps0.eraseDups
  let consts := rs.filterMap fun | (.rat c, r) => some (c, r) | _ => none
  let extra := (consts.filter fun (c, _) => !(c.den == 1 && primes c.num.natAbs == [c.num.natAbs])).flatMap fun (c, r) =>
    (primes (c.num.natAbs * c.den)).map fun p => DExpr.rpow (.rat p) (1 / (r.den : ℚ))
  let _ := L
  -- base angles and exponentials first, prime roots before other roots
  let A := nub (extra ++ (consts.filter fun (c, _) => c.den == 1 && primes c.num.natAbs == [c.num.natAbs]).map (fun (c, r) => .rpow (.rat c) r)
    ++ order (nub (A1 ++ eg.map (fun (b, _) => .exp b) ++ sg.flatMap (fun (b, _) => [.sin b, .cos b]))))
  let i := invs A
  let mut B := fixB A (pos A) [] i
  let mut res : Except String (Cert A.length) := .error "none"
  for _ in [0, 1, 2, 3, 4, 5] do
    let (c, R) := go A cs sg eg ps i B g [] A
    res := c
    if let .ok c := c then return ⟨A, B, c⟩
    let B' := fixB A B R i
    if B'.length == B.length && (B'.zip B).all fun (x, y) => x == y then break
    B := B'
  match res with
  | .ok c => pure ⟨A, B, c⟩
  | .error e => throw e
end Risch.Display.Atoms.Prod
open Risch Risch.Printed Risch.Display Risch.Display.Atoms Risch.Tool Risch.Tool.TrigProved
/-- the tool's reader with one-letter parameters (scratch) -/
partial def rdS (names : List String) : Src → Option DExpr
  | .ident s => if s == "x" then some .x else if s == "pi" || s == "π" then some .pi else if s == "e" then some (.exp (.rat 1))
    else (names.findIdx? (· == s)).map .param
  | .paren a => rdS names a
  | .add a b => do pure (.add (← rdS names a) (← rdS names b))
  | .sub a b => do pure (.add (← rdS names a) (.neg (← rdS names b)))
  | .mul a b => do pure (.mul (← rdS names a) (← rdS names b))
  | .div a b => do pure (.mul (← rdS names a) (.inv (← rdS names b)))
  | .neg a => do pure (.neg (← rdS names a))
  | .pow a b => match a, expLit? b with
    | .ident "e", _ => do pure (.exp (← rdS names b))
    | _, some c => do let a ← rdS names a; pure (if c.den = 1 then .zpow a c.num else .rpow a c)
    | _, none => none
  | .app "cbrt" a => do pure (.rpow (← rdS names a) (1 / 3))
  | .app "∜" a => do pure (.rpow (← rdS names a) (1 / 4))
  | .app f a => do
    let a ← rdS names a
    match ToDExpr.ofSrc "x" (.app f (.ident "x")) with
    | some (.rpow _ q) => pure (.rpow a q)
    | some (.sin _) => pure (.sin a) | some (.cos _) => pure (.cos a) | some (.tan _) => pure (.tan a)
    | some (.cot _) => pure (.cot a) | some (.sec _) => pure (.sec a) | some (.csc _) => pure (.csc a)
    | some (.sinh _) => pure (.sinh a) | some (.cosh _) => pure (.cosh a) | some (.tanh _) => pure (.tanh a)
    | some (.coth _) => pure (.coth a) | some (.sech _) => pure (.sech a) | some (.csch _) => pure (.csch a)
    | some (.exp _) => pure (.exp a) | some (.log _) => pure (.log a) | some (.abs _) => pure (.abs a)
    | some (.arctan _) => pure (.arctan a) | some (.arcsin _) => pure (.arcsin a) | some (.arccos _) => pure (.arccos a)
    | some (.floor _) => pure (.floor a) | some (.inv _) => pure (.inv a) | _ => none
  | e => ToDExpr.ofSrc "x" e
def rdD (u : String) : Option DExpr :=
  ((Risch.Tool.parse u).toOption.bind (rdS ["a","b","c","d","e","f","g","h","k","m","n","p","q","r","s","u","v","w","t","A","B","C","D"])).map fold
def terms : DExpr → List DExpr
  | .add a b => terms a ++ terms b
  | .neg a => (terms a).map .neg
  | e => [e]
/-- the check with the point the producer finds -/
def chk (A : List DExpr) (B : List (Pol A.length)) (d f : DExpr) (c : Cert A.length) (p : Option (ℚ × List ℚ)) : Bool :=
  match p with | some (x, pv) => checkA A B ⟨d, []⟩ f c x pv | none => false
/-- altered answers: each of the first 4 terms with its sign changed (if its derivative is not `0`), `d + x/1000`, `d·(1001/1000)` -/
def forged (d : DExpr) : List (String × DExpr) :=
  let ts := terms d
  ((List.range (min 4 ts.length)).filterMap fun i =>
    match ts[i]? with
    | some e => if (Prod.subs e).any (fun | .x => true | _ => false) && !(Prod.subs e).any (fun | .floor _ => true | _ => false) then
        some (s!"flip{i}", (ts.zipIdx.foldl (fun acc (e, j) => .add acc (if j = i then .neg e else e)) (.rat 0))) else none
    | none => none) ++ [("+x/1000", .add d (.mul (.rat (1 / 1000)) .x)), ("·1001/1000", .mul (.rat (1001 / 1000)) d)]
def one (s t : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r ← match rdD s, rdD t with
  | some f, some d => match Prod.produce d f with
    | .error e => pure s!"no: {e}"
    | .ok ⟨A, B, c⟩ => do
      let t1 ← IO.monoMsNow
      let p := Prod.point d f
      let t2 ← IO.monoMsNow
      let ok := chk A B d f c p
      let t3 ← IO.monoMsNow
      let left := (run A B (condsA d f) (.add (derivD d) (.neg f)) [] c W).map (·.2)
      let kn := (defCond d ++ defCond f).all (known (domC d ++ domC f))
      pure s!"{ok} {A.length} atoms produce {t1 - t0} check {t3 - t2} used {W - left.getD 0} point {p.isSome} {t2 - t1} steps {left.isSome} known {kn}"
  | _, _ => pure "not read"
  IO.println s!"{s}\t{r}\t{(← IO.monoMsNow) - t0}"
  (← IO.getStdout).flush
/-- every alteration: the honest certificate replayed, and the producer run afresh -/
def forge (s t : String) : IO Unit := do
  let r ← match rdD s, rdD t with
  | some f, some d => match Prod.produce d f with
    | .error _ => pure "skip"
    | .ok ⟨A, B, c⟩ =>
      if !chk A B d f c (Prod.point d f) then pure "skip" else
      let bad := (forged d).filterMap fun (n, d') =>
        let p := Prod.point d' f
        if chk A B d' f c p then some (n ++ " honest cert") else
        match Prod.produce d' f with
        | .ok ⟨A, B, c⟩ => if chk A B d' f c p then some n else none
        | .error _ => none
      pure (if bad.isEmpty then s!"refused {(forged d).length}" else s!"ACCEPTED {bad}")
  | _, _ => pure "skip"
  IO.println s!"{s}\t{r}\t0"
