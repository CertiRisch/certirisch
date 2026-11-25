/-! # ADR 0055 (draft v5): tests (Appendix B) -/

namespace Risch.TB.Tests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

/-- **(v3, H4)** The compiled representative, outside `Risch/` (the tests' own; the statements hold
for every representative). -/
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
/-- The checker-level tests use eight symbols (`cfFQ 0 8`); the builder-level guards use the
interface `buildFQ` (one symbol per exp/log subterm, decision 1). -/
abbrev K1 := FQ (0 + 8)
def cf : BCfg K0 K1 := cfFQ repT 0 8
def ι : K0 → K1 := cf.ι
def σ : List K1 := cf.σ
abbrev E := ExprK K0
def X : E := .x
/-- The parameter `n` (`c₀`). -/
def pn : E := .cst (FQ.fvar 0 0)
def q (r : ℚ) : E := .cst (r : K0)
/-- `a^b` as the front end encodes it, `exp(b·log a)`. -/
def pw (a b : E) : E := .exp (.mul b (.log a))

def refuseS : RefuseC → String
  | .undefined => "undefined" | .rootOverLog => "rootOverLog"
  | .outOfScope m => s!"outOfScope {m}" | .internal m => s!"internal {m}"

/-- The interface's outcome (`buildFQ`), re-checked: `abs` (a descent), `gen` (none), with the
tower height and the ledger's length. -/
def report (e : E) : String :=
  match buildFQ repT 0 e with
  | .error w => refuseS w
  | .ok c =>
    match repOfC (cfFQ repT 0 (nEL e)).ι (nEL e) (cfFQ repT 0 (nEL e)).σ (e.mapC (cfFQ repT 0 (nEL e)).ι) c with
    | .error m => s!"rejected: {m}"
    | .ok o => s!"{if o.descent.isSome then "abs" else "gen"} n={o.n} L={o.ledger.length}"

/-- The ledger-freedom check on the interface's certificate. -/
def freeOf (e : E) : Option Bool :=
  match buildFQ repT 0 e with
  | .ok c => some (ledgerFreeB (cfFQ repT 0 (nEL e)) c.ledger)
  | .error _ => none

/-- Whether the interface's certificate has a witness generator. -/
def hasWOf (e : E) : Option Bool :=
  match buildFQ repT 0 e with
  | .ok c => some c.hasW
  | .error _ => none

/-- The checker on a given certificate (eight symbols): `ok`, or the reason. -/
def chk (e : E) (c : RepCertC K0 K1) : String :=
  match repOfC ι 8 σ (e.mapC ι) c with
  | .error m => m
  | .ok o => s!"ok {o.descent.isSome}"

def certOf (e : E) : Option (RepCertC K0 K1) := (buildC cf e).toOption

/-! ## P1 (v5, review of v4 H-2): `Ed`'s charges (a separate test file: about 15–20 minutes
interpreted) -/

-- `Ed = e^{2x} + e^{x²} + exp(½·log x + x + ½·x²)` (`sfIn`, outside the class). v4 charged exp
-- position 13 twice (`[(2, 8), (0, 13), (0, 13)]`, the second report's H-2). v5 rescales every bad
-- exp generator at once, so the list is duplicate-free.
def Ed : E := .add (.add (.exp (.mul (q 2) X)) (.exp (.mul X X)))
  (.exp (.add (.add (.mul (q (1/2)) (.log X)) X) (.mul (q (1/2)) (.mul X X))))
def chargedOfEd : List (ℕ × ℕ) :=
  let c := cfFQ repT 0 (nEL Ed)
  (loopA c (Ed.mapC c.ι).subterms Ed.subterms (fuelOf Ed) {} false BSt.init).2.1.charged
#guard (fun l => l == [(2, 8), (0, 13)] && decide l.Nodup) chargedOfEd

end Risch.TB.Tests
