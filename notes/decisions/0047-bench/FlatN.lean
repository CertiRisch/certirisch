import Scripts.FlatSpike.FlatQ

/-!
# ADR 0047 benchmark (scratch): `FQN k`, the `FQXH` design over nested univariate `CPolynomial`

`NP 0 = ℤ`, `NP (j+1) = CPolynomial (NP j)`, defined by recursion on a bundle of the carrier and
its instances (chained `abbrev`s fail instance search at depth 4). Ring operations are CompPoly's
(proved upstream); the gcd is the spike's `RP.gcd` through conversions, untrusted, every division
checked by multiplying back in `NP`. Equality by cross-multiplication. Laws `sorry` (benchmark).
-/

namespace FlatSpike
open CompPoly Risch.S2

structure Lev where
  T : Type
  cr : CommRing T
  be : BEq T
  lb : @LawfulBEq T be
  nt : Nontrivial T
  de : DecidableEq T

def lev : ℕ → Lev
  | 0 => ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  | j + 1 =>
    let L := lev j
    letI := L.cr; letI := L.be; letI := L.lb; letI := L.nt; letI := L.de
    ⟨CPolynomial L.T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

def NP (j : ℕ) : Type := (lev j).T
instance (j : ℕ) : CommRing (NP j) := (lev j).cr
instance (j : ℕ) : BEq (NP j) := (lev j).be
instance (j : ℕ) : LawfulBEq (NP j) := (lev j).lb
instance (j : ℕ) : Nontrivial (NP j) := (lev j).nt
instance (j : ℕ) : DecidableEq (NP j) := (lev j).de

/-- `NP (j+1)` is `CPolynomial (NP j)`, definitionally. -/
def up (j : ℕ) (a : NP j) : NP (j + 1) :=
  letI := (lev j).cr; letI := (lev j).be; letI := (lev j).lb
  (CPolynomial.C (R := (lev j).T) a : CPolynomial (lev j).T)

def lift : (j m : ℕ) → NP j → NP (j + m)
  | _, 0, a => a
  | j, m + 1, a => up (j + m) (lift j m a)

def xAt (j : ℕ) : NP (j + 1) :=
  letI := (lev j).cr; letI := (lev j).be; letI := (lev j).lb; letI := (lev j).nt
  (CPolynomial.X (R := (lev j).T) : CPolynomial (lev j).T)

def coeffAt (j : ℕ) (p : NP (j + 1)) (e : ℕ) : NP j :=
  letI := (lev j).cr
  CPolynomial.coeff (R := (lev j).T) p e

def natDegAt (j : ℕ) (p : NP (j + 1)) : ℕ :=
  letI := (lev j).cr
  CPolynomial.natDegree (R := (lev j).T) p

def ofArr (j : ℕ) (cs : Array (NP j)) : NP (j + 1) :=
  letI := (lev j).cr; letI := (lev j).be; letI := (lev j).lb
  (CPolynomial.ofArray (R := (lev j).T) cs : CPolynomial (lev j).T)

partial def toRP : (j : ℕ) → NP j → RP
  | 0, a => RP.c a
  | j + 1, p =>
    let n := natDegAt j p
    RP.mkP j ((List.range (n + 1)).reverse.filterMap fun e =>
      let c := toRP j (coeffAt j p e)
      if c.isZero then none else some (e, c))

partial def ofRP : (j : ℕ) → RP → NP j
  | 0, RP.c a => a
  | 0, _ => 0
  | j + 1, x =>
    match x with
    | RP.p v ts =>
      if v == j then
        let dmax := ts.foldl (fun m t => max m t.1) 0
        ofArr j (Array.ofFn fun (i : Fin (dmax + 1)) =>
          match ts.find? (·.1 == i.val) with
          | some (_, a) => ofRP j a
          | none => 0)
      else up j (ofRP j x)
    | RP.c _ => up j (ofRP j x)

structure FQN (k : Nat) where
  n : NP (k + 1)
  d : NP (k + 1)

instance (k : Nat) : Inhabited (FQN k) := ⟨⟨0, 1⟩⟩

namespace FQN
variable {k : Nat}

def isZ (a : NP (k + 1)) : Bool := a == 0

/-- `a / g`, accepted only if `g · q = a` (multiplying back). -/
def dvc (a g : NP (k + 1)) : Option (NP (k + 1)) :=
  if g == 1 then some a else
  let ra := tick 6 fun _ => toRP (k + 1) a
  let rg := tick 6 fun _ => toRP (k + 1) g
  match RP.divExact ra rg with
  | some q => let q := tick 6 fun _ => ofRP (k + 1) q; if g * q == a then some q else none
  | none => none

def gcdN (a b : NP (k + 1)) : NP (k + 1) :=
  let ra := tick 6 fun _ => toRP (k + 1) a
  let rb := tick 6 fun _ => toRP (k + 1) b
  let g := RP.gcd ra rb
  tick 6 fun _ => ofRP (k + 1) g

def zero : FQN k := ⟨0, 1⟩
def one : FQN k := ⟨1, 1⟩

def simp (n d : NP (k + 1)) : FQN k :=
  if isZ n then zero
  else
    let g := tick 5 fun _ => gcdN n d
    if g == 1 then ⟨n, d⟩ else
    match dvc n g, dvc d g with
    | some n', some d' => if isZ d' then ⟨n, d⟩ else ⟨n', d'⟩
    | _, _ => ⟨n, d⟩

def ofRat (q : ℚ) : FQN k := ⟨(q.num : NP (k + 1)), (q.den : NP (k + 1))⟩
def var (i : Nat) (h : i ≤ k) : FQN k :=
  ⟨(by have : i + 1 + (k - i) = k + 1 := by omega
       exact this ▸ lift (i + 1) (k - i) (xAt i)), 1⟩

def mulP (x y : FQN k) : FQN k :=
  if isZ x.n || isZ y.n then zero else simp (x.n * y.n) (x.d * y.d)

def add (x y : FQN k) : FQN k := tick 0 fun _ =>
  if isZ x.n then y else if isZ y.n then x
  else if x.d == y.d then simp (x.n + y.n) x.d
  else
    let plain := simp (x.n * y.d + y.n * x.d) (x.d * y.d)
    let g := tick 5 fun _ => gcdN x.d y.d
    if g == 1 then
      let n := x.n * y.d + y.n * x.d
      if isZ n then zero else ⟨n, x.d * y.d⟩
    else
      match dvc x.d g, dvc y.d g with
      | some xd, some yd =>
        let n := x.n * yd + y.n * xd
        if isZ n then zero else
        let g2 := tick 5 fun _ => gcdN n g
        match dvc n g2, dvc x.d g2 with
        | some n', some xd' => if isZ xd' then plain else ⟨n', xd' * yd⟩
        | _, _ => ⟨n, x.d * yd⟩
      | _, _ => plain

def mul (x y : FQN k) : FQN k := tick 1 fun _ =>
  if isZ x.n || isZ y.n then zero
  else
    let g1 := tick 5 fun _ => gcdN x.n y.d
    let g2 := tick 5 fun _ => gcdN y.n x.d
    match dvc x.n g1, dvc y.d g1, dvc y.n g2, dvc x.d g2 with
    | some a, some b, some c, some d =>
      if isZ b || isZ d then mulP x y else ⟨a * c, d * b⟩
    | _, _, _, _ => mulP x y

def neg (x : FQN k) : FQN k := tick 4 fun _ => ⟨-x.n, x.d⟩
def inv (x : FQN k) : FQN k := tick 2 fun _ => if isZ x.n then zero else ⟨x.d, x.n⟩
def beq (x y : FQN k) : Bool := tick 3 fun _ =>
  if isZ x.n then isZ y.n else if isZ y.n then false else x.n * y.d == y.n * x.d
def npow (m : Nat) (x : FQN k) : FQN k := tick 8 fun _ => if m == 0 then one else ⟨x.n ^ m, x.d ^ m⟩
def zpow (m : Int) (x : FQN k) : FQN k :=
  if m ≥ 0 then npow m.toNat x else inv (npow m.natAbs x)

def toFQ (x : FQN k) : FQ k := ⟨toRP (k + 1) x.n, toRP (k + 1) x.d⟩

end FQN

instance (k : Nat) : Field (FQN k) :=
  mkField FQN.zero FQN.one FQN.add FQN.mul FQN.neg FQN.inv FQN.npow FQN.zpow FQN.ofRat
instance (k : Nat) : DecidableEq (FQN k) := fun x y =>
  if FQN.beq x y then isTrue sorry else isFalse sorry
instance (k : Nat) : CharZero (FQN k) := sorry
instance (k : Nat) : Risch.Run.ToRat (FQN k) where
  toRat? x := match toRP (k + 1) x.n, toRP (k + 1) x.d with
    | RP.c a, RP.c b => if b == 0 then none else some ((a : ℚ) / b)
    | _, _ => none
instance (k : Nat) : ConstSpan (FQN k) where
  width F := (fqFrameData (F.map FQN.toFQ)).2.size
  frame F a :=
    let a := a.toFQ
    let arr : Array ℚ := tick 7 fun _ =>
      let (D, ms) := fqFrameData (F.map FQN.toFQ)
      match RP.divExact (RP.mul a.n D) a.d with
      | none => Array.replicate ms.size 0
      | some nd =>
        let mm := RP.monos nd
        ms.map fun m => match mm.find? (·.1 == m) with
          | some (_, z) => (z : ℚ)
          | none => 0
    fun i => arr.getD i.val 0
  frame_lin := sorry
  frame_inj := sorry

end FlatSpike
