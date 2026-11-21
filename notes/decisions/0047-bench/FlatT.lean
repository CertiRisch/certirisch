import Scripts.FlatSpike.FlatQ

/-!
# ADR 0047 (b) benchmark (scratch): total versions of `RP`'s trusted operations

`add`, `neg`, `scale`, `mul` and equality as total definitions (structural or well-founded
recursion; no `partial`, no `implemented_by`), on the spike's `RP`. The gcd and exact division stay
the spike's `partial` code: untrusted, every result checked by multiplying back (with these total
operations). `FQT k` is `FQXH`'s design over them.
-/

namespace FlatSpike
open Risch.S2

namespace RT
open RP

mutual
def neg : RP → RP
  | .c a => .c (-a)
  | .p v ts => .p v (negT ts)
def negT : List (Nat × RP) → List (Nat × RP)
  | [] => []
  | (e, a) :: ts => (e, neg a) :: negT ts
end

mutual
def scale (k : Int) : RP → RP
  | .c a => .c (k * a)
  | .p v ts => if k == 0 then .c 0 else .p v (scaleT k ts)
def scaleT (k : Int) : List (Nat × RP) → List (Nat × RP)
  | [] => []
  | (e, a) :: ts => (e, scale k a) :: scaleT k ts
end

mutual
def beq : RP → RP → Bool
  | .c a, .c b => a == b
  | .p v ts, .p w us => v == w && beqT ts us
  | _, _ => false
def beqT : List (Nat × RP) → List (Nat × RP) → Bool
  | [], [] => true
  | (d, a) :: ts, (e, b) :: us => d == e && beq a b && beqT ts us
  | _, _ => false
end

mutual
/-- `x + y`, by the top variables. -/
def add : RP → RP → RP
  | .c a, .c b => .c (a + b)
  | .p v ts, .c b => mkP v (add0 ts (.c b))
  | .c a, .p w us => mkP w (add0 us (.c a))
  | .p v ts, .p w us =>
    if v == w then mkP v (addT ts us)
    else if w < v then mkP v (add0 ts (.p w us))
    else mkP w (add0 us (.p v ts))
termination_by x y => sizeOf x + sizeOf y
/-- Add `y` (lower variables) into the exponent-0 coefficient of a sorted term list. -/
def add0 : List (Nat × RP) → RP → List (Nat × RP)
  | [], y => if y.isZero then [] else [(0, y)]
  | [(0, a)], y => let s := add a y; if s.isZero then [] else [(0, s)]
  | (d, a) :: ts, y =>
    if d == 0 then (let s := add a y; if s.isZero then add0 ts y else (0, s) :: add0 ts y)
    else (d, a) :: add0 ts y
termination_by ts y => sizeOf ts + sizeOf y
/-- Merge two sorted term lists of the same variable. -/
def addT : List (Nat × RP) → List (Nat × RP) → List (Nat × RP)
  | [], us => us
  | ts, [] => ts
  | (d, a) :: ts, (e, b) :: us =>
    if d > e then (d, a) :: addT ts ((e, b) :: us)
    else if d < e then (e, b) :: addT ((d, a) :: ts) us
    else (let s := add a b; if s.isZero then addT ts us else (d, s) :: addT ts us)
termination_by ts us => sizeOf ts + sizeOf us
end

mutual
def mul : RP → RP → RP
  | .c a, y => scale a y
  | x, .c b => scale b x
  | .p v ts, .p w us =>
    if w < v then mkP v (mulL ts (.p w us))
    else if v < w then mkP w (mulL us (.p v ts))
    else mkP v (mulTT ts us)
termination_by x y => sizeOf x + sizeOf y
/-- Each coefficient of `ts` times `y` (lower variables). -/
def mulL : List (Nat × RP) → RP → List (Nat × RP)
  | [], _ => []
  | (d, a) :: ts, y => let m := mul a y; if m.isZero then mulL ts y else (d, m) :: mulL ts y
termination_by ts y => sizeOf ts + sizeOf y
/-- The product of two term lists of the same variable. -/
def mulTT : List (Nat × RP) → List (Nat × RP) → List (Nat × RP)
  | [], _ => []
  | (d, a) :: ts, us => addT (mulTerm d a us) (mulTT ts us)
termination_by ts us => sizeOf ts + sizeOf us
/-- `X^d·a` times each term of `us`. -/
def mulTerm (d : Nat) (a : RP) : List (Nat × RP) → List (Nat × RP)
  | [] => []
  | (e, b) :: us => let m := mul a b; if m.isZero then mulTerm d a us else (d + e, m) :: mulTerm d a us
termination_by us => sizeOf a + sizeOf us
end

end RT

structure FQT (k : Nat) where
  n : RP
  d : RP

instance (k : Nat) : Inhabited (FQT k) := ⟨⟨RP.c 0, RP.c 1⟩⟩

namespace FQT
variable {k : Nat}

def beqP (a b : RP) : Bool := RT.beq a b

def dvc (a g : RP) : Option RP :=
  if beqP g RP.one then some a else
  match RP.divExact a g with
  | some q => if beqP (RT.mul g q) a then some q else none
  | none => none

def zero : FQT k := ⟨RP.c 0, RP.one⟩
def one : FQT k := ⟨RP.one, RP.one⟩

def simp (n d : RP) : FQT k :=
  if n.isZero then zero
  else
    let g := tick 5 fun _ => RP.gcd n d
    if beqP g RP.one then ⟨n, d⟩ else
    match dvc n g, dvc d g with
    | some n', some d' => if d'.isZero then ⟨n, d⟩ else ⟨n', d'⟩
    | _, _ => ⟨n, d⟩

def ofRat (q : ℚ) : FQT k := ⟨RP.c q.num, RP.c q.den⟩
def var (i : Nat) : FQT k := ⟨RP.p i [(1, RP.one)], RP.one⟩

def mulP (x y : FQT k) : FQT k :=
  if x.n.isZero || y.n.isZero then zero else simp (RT.mul x.n y.n) (RT.mul x.d y.d)

def add (x y : FQT k) : FQT k := tick 0 fun _ =>
  if x.n.isZero then y else if y.n.isZero then x
  else if beqP x.d y.d then simp (RT.add x.n y.n) x.d
  else
    let plain := simp (RT.add (RT.mul x.n y.d) (RT.mul y.n x.d)) (RT.mul x.d y.d)
    let g := tick 5 fun _ => RP.gcd x.d y.d
    if beqP g RP.one then
      let n := RT.add (RT.mul x.n y.d) (RT.mul y.n x.d)
      if n.isZero then zero else ⟨n, RT.mul x.d y.d⟩
    else
      match dvc x.d g, dvc y.d g with
      | some xd, some yd =>
        let n := RT.add (RT.mul x.n yd) (RT.mul y.n xd)
        if n.isZero then zero else
        let g2 := tick 5 fun _ => RP.gcd n g
        match dvc n g2, dvc x.d g2 with
        | some n', some xd' => if xd'.isZero then plain else ⟨n', RT.mul xd' yd⟩
        | _, _ => ⟨n, RT.mul x.d yd⟩
      | _, _ => plain

def mul (x y : FQT k) : FQT k := tick 1 fun _ =>
  if x.n.isZero || y.n.isZero then zero
  else
    let g1 := tick 5 fun _ => RP.gcd x.n y.d
    let g2 := tick 5 fun _ => RP.gcd y.n x.d
    match dvc x.n g1, dvc y.d g1, dvc y.n g2, dvc x.d g2 with
    | some a, some b, some c, some d =>
      if b.isZero || d.isZero then mulP x y else ⟨RT.mul a c, RT.mul d b⟩
    | _, _, _, _ => mulP x y

def neg (x : FQT k) : FQT k := tick 4 fun _ => ⟨RT.neg x.n, x.d⟩
def inv (x : FQT k) : FQT k := tick 2 fun _ => if x.n.isZero then zero else ⟨x.d, x.n⟩
def beq (x y : FQT k) : Bool := tick 3 fun _ =>
  if x.n.isZero then y.n.isZero else if y.n.isZero then false
  else beqP (RT.mul x.n y.d) (RT.mul y.n x.d)
def npow (m : Nat) (x : FQT k) : FQT k := tick 8 fun _ =>
  let rec pw (a : RP) : Nat → RP
    | 0 => RP.one
    | m + 1 => RT.mul a (pw a m)
  if m == 0 then one else ⟨pw x.n m, pw x.d m⟩
def zpow (m : Int) (x : FQT k) : FQT k := if m ≥ 0 then npow m.toNat x else inv (npow m.natAbs x)
def toFQ (x : FQT k) : FQ k := ⟨x.n, x.d⟩

end FQT

instance (k : Nat) : Field (FQT k) :=
  mkField FQT.zero FQT.one FQT.add FQT.mul FQT.neg FQT.inv FQT.npow FQT.zpow FQT.ofRat
instance (k : Nat) : DecidableEq (FQT k) := fun x y =>
  if FQT.beq x y then isTrue sorry else isFalse sorry
instance (k : Nat) : CharZero (FQT k) := sorry
instance (k : Nat) : Risch.Run.ToRat (FQT k) where
  toRat? x := match x.n, x.d with
    | RP.c a, RP.c b => if b == 0 then none else some ((a : ℚ) / b)
    | _, _ => none
instance (k : Nat) : ConstSpan (FQT k) where
  width F := (fqFrameData (F.map FQT.toFQ)).2.size
  frame F a :=
    let a := a.toFQ
    let arr : Array ℚ :=
      let (D, ms) := fqFrameData (F.map FQT.toFQ)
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
