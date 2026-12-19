import Risch.Loc.Excl
import Risch.FF.Canon

/-!
# Localization route: printing the exclusion `D` (untrusted)

The claim proved is "for every parameter value `a` with `d(a) ≠ 0` for each `d ∈ D`". This file only
prints it. The **factoring pass** (untrusted) writes each `d ∈ D` as `c · Π fⱼ^{eⱼ}` (`c` rational,
`fⱼ` primitive integer polynomials: the parameters themselves, then trial division by factors already
found, then the primitive leftover); it is **re-checked by multiplying back** in `FQ k`
(`checkFactored`). If the check fails the printer falls back to `D` unfactored. Since every `fⱼ` used
is nonzero exactly where the product is, "`fⱼ ≠ 0` for all `j`" is then the same condition as
"`d ≠ 0` for all `d ∈ D`".

**Wording (lead, 2026-12-18):** the zeros of `D` are presented as *not covered by this proof*, never
as failures or exceptions (`a/(x² + 1)` has `a ∈ D`, and its answer `a·arctan x` does hold at `a = 0`).
-/

set_option autoImplicit false

namespace Risch.Loc.Print
open Risch Risch.FF Risch.S2 Risch.Loc

variable {k : ℕ}

/-- The integer content of an `SP` (`gcd` of its coefficients). -/
partial def spContent : SP → ℕ
  | .c z => z.natAbs
  | .p _ ts => ts.foldl (fun g t => Nat.gcd g (spContent t.2)) 0

/-- The constant of a constant `SP`. -/
def spConst? : SP → Option ℤ
  | .c z => some z
  | _ => none

/-- The number of monomials (a size for ordering). -/
partial def spSize : SP → ℕ
  | .c _ => 1
  | .p _ ts => (ts.map fun t => spSize t.2).sum

/-- `x / f` when it is a polynomial with an integer denominator (exact trial division in `FQ k`). -/
def divPoly? (x f : FQ k) : Option (FQ k) :=
  if decide (f = 0) then none else
  let q := x / f
  if (spConst? (repCanon q).d.val).isSome then some q else none

/-- Divide out `f` as often as it goes (at most `fuel` times). -/
def divOut (x f : FQ k) : ℕ → FQ k × ℕ
  | 0 => (x, 0)
  | fuel + 1 =>
    match divPoly? x f with
    | some q => let (y, e) := divOut q f fuel; (y, e + 1)
    | none => (x, 0)

/-- A factorization of one `d`: a rational content and exponents of the factor list. -/
structure Fact (k : ℕ) where
  content : ℚ
  exps : List ℕ

/-- One `d`, against the factor list `F`: divide out each factor, then the leftover is a rational
constant or a new primitive factor (appended). -/
def factorOne (F : Array (PolyK k)) (d : PolyK k) : Array (PolyK k) × Fact k := Id.run do
  let mut x := polyFQ d
  let mut es : Array ℕ := #[]
  for f in F do
    let (y, e) := divOut x (polyFQ f) 64
    x := y
    es := es.push e
  let r := repCanon x
  match spConst? r.n.val, spConst? r.d.val with
  | some n, some dd => return (F, ⟨(n : ℚ) / dd, es.toList⟩)
  | _, some dd =>
    let g := spContent r.n.val
    let p := (repCanon (polyFQ r.n / (g : FQ k))).n
    return (F.push p, ⟨(g : ℚ) / dd, (es.push 1).toList⟩)
  | _, _ => return (F, ⟨1, es.toList⟩)  -- not reached for a polynomial `d`; the check refuses it

/-- The product `c · Π F[j]^{eⱼ}` in `FQ k`. -/
def factProd (F : Array (PolyK k)) (fa : Fact k) : FQ k :=
  (fa.content : FQ k) * ((fa.exps.zipIdx).map fun (e, j) => polyFQ (F.getD j FQpair.pone) ^ e).prod

/-- **The re-check** (multiplying back): each `d` equals its factorization, and no factor is zero. -/
def checkFactored (D : List (PolyK k)) (F : Array (PolyK k)) (fs : List (Fact k)) : Bool :=
  D.length == fs.length && F.all (fun f => !f.val.isZero) &&
    (D.zip fs).all fun (d, fa) => decide (fa.content ≠ 0) && decide (polyFQ d = factProd F fa)

/-- **The re-check's meaning**: each `d ∈ D` is a nonzero rational times its factors, and no factor is
zero; so "every factor used is nonzero" is the same condition as "every `d ∈ D` is nonzero". -/
theorem checkFactored_sound {D : List (PolyK k)} {F : Array (PolyK k)} {fs : List (Fact k)}
    (h : checkFactored D F fs = true) :
    D.length = fs.length ∧ (∀ f ∈ F, f.val.isZero = false) ∧
      ∀ p ∈ D.zip fs, p.2.content ≠ 0 ∧ polyFQ p.1 = factProd F p.2 := by
  simp only [checkFactored, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hl, hF⟩, hz⟩ := h
  refine ⟨hl, fun f hf => ?_, fun p hp => hz p hp⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hf
  exact hF i hi

/-- **The factoring pass** (untrusted): parameters first, then `D` by size, twice (so factors found
later divide earlier entries too). -/
def factorD (D : List (PolyK k)) : Array (PolyK k) × List (Fact k) := Id.run do
  let mut F : Array (PolyK k) := (List.finRange (k + 1)).toArray.map fun i => (repCanon (FQ.fvar k i)).n
  for d in D.mergeSort (fun a b => spSize a.val ≤ spSize b.val) do
    F := (factorOne F d).1
  let fs := D.map fun d => (factorOne F d).2
  return (F, fs)

/-! ## Text -/

/-- Parameter names (`c0 ↦ a`, … by default). -/
abbrev Names := ℕ → String

def defaultNames : Names := fun v => if h : v < 3 then #["a", "b", "c"][v] else s!"c{v}"

/-- The monomials of an `SP`: coefficient and `(variable, exponent)` list. -/
partial def spMonos : SP → List (ℤ × List (ℕ × ℕ))
  | .c z => if z = 0 then [] else [(z, [])]
  | .p v ts => ts.flatMap fun (e, a) =>
      (spMonos a).map fun (c, m) => (c, if e = 0 then m else m ++ [(v, e)])

/-- A monomial's variables sorted by index. -/
def sortVars (m : List (ℕ × ℕ)) : List (ℕ × ℕ) := m.mergeSort fun a b => a.1 ≤ b.1

/-- Monomial order for printing: lower parameters first, constants last. -/
def monoLe (a b : List (ℕ × ℕ)) : Bool :=
  match a, b with
  | [], _ => b.isEmpty
  | _, [] => true
  | (v, e) :: a', (w, f) :: b' => v < w || (v == w && (e > f || (e == f && monoLe a' b')))

def monoText (ns : Names) (c : ℕ) (m : List (ℕ × ℕ)) : String :=
  let vs := m.map fun (v, e) => if e = 1 then ns v else s!"{ns v}^{e}"
  if vs.isEmpty then toString c else if c = 1 then "*".intercalate vs else s!"{c}*" ++ "*".intercalate vs

/-- An `SP` as text (`4*a*c - b^2`). -/
def spText (ns : Names) (p : SP) : String :=
  let ms := ((spMonos p).map fun (c, m) => (c, sortVars m)).mergeSort fun a b => monoLe a.2 b.2
  match ms with
  | [] => "0"
  | (c, m) :: rest =>
    (if c < 0 then "-" else "") ++ monoText ns c.natAbs m ++
      String.join (rest.map fun (c, m) => (if c < 0 then " - " else " + ") ++ monoText ns c.natAbs m)

/-- `f = 0` for a factor, solved when `f` is linear in one parameter: `a = −β/α`. -/
def zeroText (ns : Names) (f : SP) : String :=
  match f with
  | .p v ts =>
    let lin := ts.all fun (e, a) => e ≤ 1 && (spConst? a).isSome
    match lin, ts.find? (·.1 == 1) with
    | true, some (_, .c α) =>
      let β : ℤ := match ts.find? (·.1 == 0) with | some (_, .c b) => b | _ => 0
      let r : Rat := Rat.divInt (-β) α
      s!"{ns v} = {r}"
    | _, _ => s!"{spText ns f} = 0"
  | _ => s!"{spText ns f} = 0"

/-- `f ≠ 0` likewise. -/
def nonzeroText (ns : Names) (f : SP) : String :=
  (zeroText ns f).replace " = " " ≠ "

/-- The factors used (exponent `> 0` in some `d`), when the factorization re-checks; else `D` itself. -/
def conditionFactors (D : List (PolyK k)) : List SP :=
  let (F, fs) := factorD D
  if checkFactored D F fs then
    (List.range F.size).filterMap fun j =>
      if fs.any (fun fa => fa.exps.getD j 0 > 0) then some (F.getD j FQpair.pone).val else none
  else D.map (·.val)

/-- **The sentence.** "Proved for all parameter values with `f ≠ 0`; values with `f = 0` are not
covered by this proof." -/
def claimText (ns : Names) (D : List (PolyK k)) : String :=
  match conditionFactors D with
  | [] => "Proved for all parameter values."
  | fs =>
    s!"Proved for all parameter values with {" and ".intercalate (fs.map (nonzeroText ns))}; " ++
      s!"values with {" or ".intercalate (fs.map (zeroText ns))} are not covered by this proof."

end Risch.Loc.Print
