import Risch.Exp.ExpStep
import Risch.Exp.ElemForm0
import Risch.Exp.LogLevel
import Risch.Exp.OracleCore
import Risch.Run.Risch

/-!
# P11a item 5: the RDE driver `rdeX` and the run `runU` (ADR 0005 P11.14–P11.15)

**Bodies first** (lead, P11.15): the exp branches of `rdeX` and `runU` are written here, so the
provenance equations P2 and P3 hold **by definition**:
* every question an `undecided` cites is `askAt T' b α site bound` with `α` **computed by a
  stage** (`alphaSDX` at the special denominator, `−lc b/lc a` at the bound, the cancellation
  `b`) and the stage's own bound, or a question of a recursive call one level down, `lift`ed;
* `runU`'s exp step runs `expLogStage`, then `rdeX T' (i·η₀) aᵢ` for each Laurent exponent `i ≠ 0`
  and `runU T' a₀`; a definite `no` among them wins; otherwise `undecided` with the concatenation
  of their lifted lists.

**`rdeX`** (Ch. 6, p.181), by the top step:
* base `ℚ(x)` (`D = d/dx`): weak normalization, normal denominator (no special part), the bound
  `boundBaseX` (p.199), SPDE, then NoCancel1 (`b ≠ 0`) or polynomial integration (`b = 0`);
* exp level `K(θ)`, `Dθ = η₀θ`: weak normalization, normal denominator, `specialDenomExpX` and
  `boundExpX` (questions answered by `elemOracle`), SPDE, then NoCancel1 (`deg b ≥ 1`),
  `cancelExpStageX` (`b ∈ K*`) or `cancelExpZeroX` (`b = 0`), with the level-below RDE and
  derivative oracles from the recursion;
* log level `K(t)`, `Dt = Du/u` (below every exp step; P9's off-path stages, ADR P11a status 3):
  weak normalization, normal denominator, `boundPrimX` (p.198; oracles `intLimOf` and P9b
  `logDerivO`), SPDE, then NoCancel1, `cancelPrimStageX` (p.212) or `intPolyPrim` (`b = 0`).

A computed solution is **checked by substitution** before `rdeX` returns it. `elemOracle`
(`expLogDerivX`) decides at `j = 0` (`elemForm0`); at `j ≥ 1` it runs Lemma 7.3.1's heuristic
(p.251–253, `candG`) and answers `undecided` only at p.253's "failed" exit at an exp top.
-/

namespace Risch.Exp

open Risch Risch.Run Risch.Rde CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## Output types -/

/-- The RDE driver's answer over any field `K` with questions `Q`. -/
inductive RdeOutG (K Q : Type) where
  | sol (y : K)
  | no
  | undecided (qs : List Q)
  | err

/-- The RDE driver's answer on `Lvl n`: `RdeOutG` at today's level and questions (ADR 0051 S2b-E, signed off 2026-12-01). -/
abbrev RdeOutX {n : ℕ} (T : Tower n) := RdeOutG (Lvl n) (PLDQ T)

/-- The run's answer on P11a towers (`RunResG` plus `undecided`). -/
inductive RunResU {n : ℕ} (T : Tower n) where
  | int (v : Lvl n) (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
  | no
  | undecided (qs : List (PLDQ T))
  | internalError
  | notYetImplemented

/-! ## The polynomial core: SPDE, then a terminal stage -/

section Core

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

/-- NoCancel1 (p.208) for `Dt = tp`. -/
def noCancel1T (tp : Poly K) (b c : Poly K) (n : ℤ) : Option (Poly K) :=
  if c = 0 then some 0
  else if h : n < 0 ∨ (c.natDegree : ℤ) - b.natDegree < 0 ∨ (c.natDegree : ℤ) - b.natDegree > n then
    none
  else
    let m : ℤ := (c.natDegree : ℤ) - b.natDegree
    let p := CPolynomial.C (c.leadingCoeff / b.leadingCoeff) * CPolynomial.X ^ m.toNat
    (noCancel1T tp b (c - Poly.polyDM tp p - b * p) (m - 1)).map (· + p)
termination_by (n + 1).toNat
decreasing_by
  push Not at h
  omega

/-- **SPDE (p.203)** with a terminal stage for `a = 1` (the witness is produced and **checked**;
`g ∤ c` is SPDE's "no"). -/
def spdeLoop (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q) :
    ℕ → Poly K → Poly K → Poly K → ℤ → SolOutU (Poly K) Q
  | 0, _, _, _, _ => .reject
  | fuel + 1, a, b, c, n =>
    if n < 0 then (if c = 0 then .sol 0 else .no) else
    let e := spdeWit a b c
    if !e.g.check a b then .reject else
    if c ≠ e.g.g * e.qc then .no else
    if !e.check a b c then .reject else
    if e.g.qa.natDegree = 0 then
      let u := (e.g.qa.coeff 0)⁻¹
      term (CPolynomial.C u * e.g.qb) (CPolynomial.C u * e.qc) n
    else
      match spdeLoop tp term fuel e.g.qa (e.g.qb + Poly.polyDM tp e.g.qa)
          (e.z - Poly.polyDM tp e.r) (n - e.g.qa.natDegree) with
      | .sol h => .sol (e.g.qa * h + e.r)
      | o => o

/-- Questions found before the terminal stage, joined with its result. -/
def finishWith (pending : List Q) : SolOutU (Poly K) Q → SolOutU (Poly K) Q
  | .no => if pending = [] then .no else .undecided pending
  | .undecided qs => .undecided (pending ++ qs)
  | o => o

end Core

/-! ## Oracles and the drivers -/

/-- An RDE answer one level down, as an `Ans3` (an `err` becomes `some 0`, which the calling stage
rejects by substitution unless `0` is in fact a solution). -/
def rdeAns {n : ℕ} {T : Tower n} (s : Step n) : RdeOutX T → Ans3 (Lvl n) (PLDQ (T.snoc s))
  | .sol y => .some y
  | .no => .none
  | .undecided qs => .undecided (qs.map (PLDQ.lift s))
  | .err => .some 0

/-- `Lvl (n+1)` and `Frac (Lvl n)` are the same type with instances that do not unify syntactically;
these identities move values across. -/
def ofLK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (a : LvlK K₀ (n + 1)) :
    Frac (LvlK K₀ n) := a
def toLK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} (a : Frac (LvlK K₀ n)) :
    LvlK K₀ (n + 1) := a
def ofL0K {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (a : LvlK K₀ 0) : Frac K₀ := a
def toL0K {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (a : Frac K₀) : LvlK K₀ 0 := a
def ofL {n : ℕ} (a : Lvl (n + 1)) : Frac (Lvl n) := a
def toL {n : ℕ} (a : Frac (Lvl n)) : Lvl (n + 1) := a
def ofL0 (a : Lvl 0) : Frac ℚ := a
def toL0 (a : Frac ℚ) : Lvl 0 := a

/-- Is the answer `undecided`. -/
def ExpLogDerivAns.isUndec {k : Type*} : ExpLogDerivAns k → Bool
  | .undecided => true
  | _ => false

/-- An in-field derivative answer one level down, lifted. -/
def derivAns {n : ℕ} {T : Tower n} (s : Step n) : Ans3 (Lvl n) (PLDQ T) → Ans3 (Lvl n) (PLDQ (T.snoc s))
  | .some v => .some v
  | .none => .none
  | .undecided qs => .undecided (qs.map (PLDQ.lift s))

/-- RdeBoundDegreeBase (p.199), executable (P8's `boundBase`). -/
def boundBaseX (a b c : Poly ℚ) : ℤ :=
  let N : ℤ := max 0 ((c.natDegree : ℤ) - (if b = 0 then (a.natDegree : ℤ) - 1
    else max (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1)))
  if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 ∧ (-b.leadingCoeff / a.leadingCoeff).den = 1 then
    max N (max (-b.leadingCoeff / a.leadingCoeff).num ((c.natDegree : ℤ) - b.natDegree))
  else N

/-- `stripG` at a log or exp level over `LvlK K₀ n` (ADR 0051 S2b-E). -/
def stripLK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [∀ n, ToRat (LvlK K₀ n)]
    [∀ n, FastResultant (LvlK K₀ n)] {n : ℕ}
    (T' : TowerK K₀ n) (tp : Poly (LvlK K₀ n)) (α : LvlK K₀ (n + 1)) :
    Option (Option (Frac (LvlK K₀ n) × Poly (LvlK K₀ n))) :=
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  stripG tp (ofLK α)

/-- `stripG` at `K₀(x)` (zero derivation on `K₀`, `Dx = 1`). -/
def strip0K {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
    (α : LvlK K₀ 0) :
    Option (Option (Frac K₀ × Poly K₀)) :=
  letI : Differential K₀ := ⟨0⟩
  stripG (CompPoly.CPolynomial.C 1) (ofL0K α)

/-- `stripG` at a log or exp level over `Lvl n`. -/
def stripL {n : ℕ} (T' : Tower n) (tp : Poly (Lvl n)) (α : Lvl (n + 1)) :
    Option (Option (Frac (Lvl n) × Poly (Lvl n))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  stripG tp (ofL α)

/-- `stripG` at `ℚ(x)` (`ℚ` has the zero derivation, `Dx = 1`). -/
def strip0 (α : Lvl 0) : Option (Option (Frac ℚ × Poly ℚ)) :=
  letI : Differential ℚ := ⟨0⟩
  stripG (CompPoly.CPolynomial.C 1) (ofL0 α)

/-- `α` read in the level below, if it is there. -/
def inBelow {n : ℕ} (α : Lvl (n + 1)) : Option (Lvl n) :=
  match asPoly (ofL α) with
  | some p => if p.natDegree = 0 then some (p.coeff 0) else none
  | none => none

/-- **P9b on a log tower** (`IsLogDerivElt α`; an unverified producer, every `yes` checked):
`stripG` at each level; at `ℚ(x)` the remainder must vanish (`Dz/z` has no polynomial part), at a
log level it must lie in `K` and go to the level below. Not needed (`none`) at an exp step. -/
def logDerivOK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
    [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)] : {n : ℕ} → TowerK K₀ n → LvlK K₀ n → Option (LogDerivAns (LvlK K₀ n))
  | 0, .base => fun α =>
    match strip0K α with
    | some (some (z₁, r)) =>
      if r ≠ 0 then some .no else
      let z := toL0K z₁
      if z ≠ 0 ∧ α = TowerK.base.D z / z then some (.yes z) else none
    | some none => some .no
    | none => none
  | _, .snoc T' (.log u hu) => fun α =>
    match stripLK T' (CompPoly.CPolynomial.C (T'.D u / u)) α with
    | some (some (z₁, r)) =>
      if r.natDegree ≠ 0 then some .no else
      match logDerivOK T' (r.coeff 0) with
      | some (.yes z₀) =>
        let z : LvlK K₀ (_ + 1) := toLK (Frac.C z₀ * z₁)
        if z ≠ 0 ∧ α = (T'.snoc (.log u hu)).D z / z then some (.yes z) else none
      | some .no => some .no
      | none => none
    | some none => some .no
    | none => none
  | _, .snoc _ (.exp _) => fun _ => none

/-- **P9b on a log tower** (`IsLogDerivElt α`; an unverified producer, every `yes` checked):
`stripG` at each level; at `ℚ(x)` the remainder must vanish (`Dz/z` has no polynomial part), at a
log level it must lie in `K` and go to the level below. Not needed (`none`) at an exp step. -/
def logDerivO : {n : ℕ} → Tower n → Lvl n → Option (LogDerivAns (Lvl n))
  | 0, .base => fun α =>
    match strip0 α with
    | some (some (z₁, r)) =>
      if r ≠ 0 then some .no else
      let z := toL0 z₁
      if z ≠ 0 ∧ α = Tower.base.D z / z then some (.yes z) else none
    | some none => some .no
    | none => none
  | _, .snoc T' (.log u hu) => fun α =>
    match stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α with
    | some (some (z₁, r)) =>
      if r.natDegree ≠ 0 then some .no else
      match logDerivO T' (r.coeff 0) with
      | some (.yes z₀) =>
        let z : Lvl (_ + 1) := toL (Frac.C z₀ * z₁)
        if z ≠ 0 ∧ α = (T'.snoc (.log u hu)).D z / z then some (.yes z) else none
      | some .no => some .no
      | none => none
    | some none => some .no
    | none => none
  | _, .snoc _ (.exp _) => fun _ => none

/-- **P9b, the signed-off interface** (`logDerivX`, P11 design): `logDerivO`'s answer, with an
internal failure (`none`) read as `no`. That this is correct (no `none` on a logarithmic
derivative) is part of `logDerivX_correct`. -/
def logDerivX {n : ℕ} (T : Tower n) (α : Lvl n) : LogDerivAns (Lvl n) :=
  (logDerivO T α).getD .no

/-- **The element-form oracle** `α = m·η + Dz/z` (S31) at an exp step over `Lvl n`, by recursion
on the tower: Lemma 7.3.1's candidate `M` (`candG`; exact polynomial parts at `ℚ(x)`), then
`IsLogDerivElt (α − M·η)`. At a log top that is `logDerivO`. At an exp top it is `stripL` and the
element form of the remainder one level down. p.253's "failed": at a log top with `η ∈ k`,
`stripL α`, then the element form of the remainder one level down (p.252's descent, extended,
`notes/paper-notes.md`); otherwise `undecided`. `α = 0` is decided. -/
def expLogDerivCore : {n : ℕ} → Tower n → Lvl n → Lvl n → ExpLogDerivAns (Lvl n)
  | 0, .base => fun η α =>
    if α = 0 then .yes 0 1 else
    letI : Differential ℚ := ⟨0⟩
    match candG true false (CompPoly.CPolynomial.C 1) (ofL0 η) (ofL0 α) with
    | some (some M) =>
      match logDerivO Tower.base (α - (M : Lvl 0) * η) with
      | some (.yes z) => .yes M z
      | some .no => .no
      | none => .undecided
    | some none => .no
    | none => .undecided
  | _, .snoc T' (.log u hu) => fun η α =>
    if α = 0 then .yes 0 1 else
    letI : Differential (Lvl _) := ⟨T'.D⟩
    let tp : Poly (Lvl _) := CompPoly.CPolynomial.C (T'.D u / u)
    match candG false false tp (ofL η) (ofL α) with
    | some (some M) =>
      match logDerivO (T'.snoc (.log u hu)) (α - (M : Lvl _) * η) with
      | some (.yes z) => .yes M z
      | some .no => .no
      | none => .undecided
    | some none => .no
    | none =>
      match inBelow η, stripL T' tp α with
      | some η', some (some (z₁, r)) =>
        if r.natDegree ≠ 0 then .no else
        match expLogDerivCore T' η' (r.coeff 0) with
        | .yes m c =>
          let z : Lvl (_ + 1) := toL (Frac.C c * z₁)
          if z ≠ 0 ∧ α = (m : Lvl _) * η + (T'.snoc (.log u hu)).D z / z then .yes m z
          else .undecided
        | .no => .no
        | .undecided => .undecided
      | some _, some none => .no
      | _, _ => .undecided
  | _, .snoc T' (.exp b0) => fun η α =>
    if α = 0 then .yes 0 1 else
    letI : Differential (Lvl _) := ⟨T'.D⟩
    let η₀ := T'.D b0
    let tp : Poly (Lvl _) := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
    match candG false true tp (ofL η) (ofL α) with
    | some (some M) =>
      let β := α - (M : Lvl _) * η
      match stripL T' tp β with
      | some (some (z₁, r)) =>
        if r.natDegree ≠ 0 then .no else
        match expLogDerivCore T' η₀ (r.coeff 0) with
        | .yes q c =>
          let z : Lvl (_ + 1) := toL (Frac.C c * Frac.X ^ q * z₁)
          if z ≠ 0 ∧ β = (T'.snoc (.exp b0)).D z / z then .yes M z else .undecided
        | .no => .no
        | .undecided => .undecided
      | some none => .no
      | none => .undecided
    | some none => .no
    | none => .undecided

/-- **Cheap checked candidates** (P11a review M-1, review 3 I-2): `α = m·η` with `m = α/η` an
integer (`z = 1`); `α = Dz/z` by P9b (`m = 0`, on log towers); `α` in the level below with P9b's
`z` there (`belowLogDeriv`). Every candidate is checked
(`z ≠ 0 ∧ α = m·η + Dz/z`) before it is returned, so only `yes` answers are added. -/
def belowLogDeriv : {n : ℕ} → Tower n → Lvl n → Option (Lvl n)
  | 0, .base => fun _ => none
  | _, .snoc T' _ => fun α =>
    match inBelow α with
    | some α' => match logDerivO T' α' with
      | some (.yes z) => some (Lvl.up z)
      | _ => none
    | none => none

def cheapYes {n : ℕ} (T : Tower n) (η α : Lvl n) : ExpLogDerivAns (Lvl n) :=
  let cands : List (ℤ × Lvl n) :=
    (if η = 0 then [] else match intOfG (α / η) with | some m => [((m : ℤ), (1 : Lvl n))] | none => []) ++
    (match logDerivO T α with | some (.yes z) => [((0 : ℤ), z)] | _ => []) ++
    (match belowLogDeriv T α with | some z => [((0 : ℤ), z)] | none => [])
  match cands.find? (fun p => decide (p.2 ≠ 0 ∧ α = (p.1 : Lvl n) * η + T.D p.2 / p.2)) with
  | some (m, z) => .yes m z
  | none => .undecided

/-- **The element-form oracle** (S31): Lemma 7.3.1's heuristic (`expLogDerivCore`), and where it
leaves the question undecided, the cheap checked candidates (`cheapYes`). -/
def expLogDerivX {n : ℕ} (T : Tower n) (η α : Lvl n) : ExpLogDerivAns (Lvl n) :=
  match expLogDerivCore T η α with
  | .undecided => cheapYes T η α
  | a => a

/-- The element-form oracle at an exp step over `T'`. -/
def elemOracle {n : ℕ} (T' : Tower n) (η α : Lvl n) : ExpLogDerivAns (Lvl n) := expLogDerivX T' η α

/-- An element-form oracle at every level over `K₀` (ADR 0051 S2b-E). -/
abbrev ElemOracleFamK (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] :=
  ∀ {j : ℕ}, TowerK K₀ j → LvlK K₀ j → LvlK K₀ j → ExpLogDerivAns (LvlK K₀ j)

/-- **An element-form oracle at every level** (P11-iff, signed off): an answer to
`α = m·η + Dz/z` (S31). The run takes it as a parameter (`runUWith`); `risch` uses `expFam`. -/
abbrev ElemOracleFam := ElemOracleFamK ℚ

/-- The executable oracle family (Lemma 7.3.1's heuristic, `expLogDerivX`). -/
def expFam : ElemOracleFam := fun T => expLogDerivX T

/-- **The RDE over `ℚ(x)`** (`D = d/dx`). -/
def rdeBase (f g : Lvl 0) : RdeOutX Tower.base :=
  letI : Differential ℚ := ⟨0⟩
  let tp : Poly ℚ := CPolynomial.C 1
  let split := splitWit tp
  let w := weakNormWitG tp split (ofL0 f)
  let q₀ := w.1
  let fb : Frac ℚ := ofL0 f - ofP (Poly.polyDM tp q₀) / ofP q₀
  let gb : Frac ℚ := ofP q₀ * ofL0 g
  if !w.2.check tp fb then .err else
  let nd := ndWitG tp split fb gb
  if !nd.check tp fb gb then .err else
  if CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 then .no else
  let a := nd.sd.dn * nd.h
  match asPoly (ofP a * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)), asPoly (ofP (nd.sd.dn * nd.h ^ 2) * gb) with
  | some b, some c =>
    let term (b c : Poly ℚ) (n : ℤ) : SolOutU (Poly ℚ) (PLDQ Tower.base) :=
      if b = 0 then
        (if c = 0 then .sol 0 else
          let q := polyIntQ c; if (q.natDegree : ℤ) ≤ n then .sol q else .no)
      else match noCancel1T tp b c n with | some q => .sol q | none => .no
    match spdeLoop tp term ((boundBaseX a b c).toNat + 2) a b c (boundBaseX a b c) with
    | .sol q =>
      let y : Lvl 0 := toL0 ((ofP q / ofP nd.h) / ofP q₀)
      if Tower.base.D y + f * y = g then .sol y else .err
    | .no => .no
    | .undecided qs => .undecided qs
    | .reject => .err
  | _, _ => .err

section Exp

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **The RDE at an exp level** `Lvl n(θ)`, `Dθ = D(b0)·θ`, given the level-below RDE and
derivative oracles. Every cited question is `askAt T' b0 α site bound` with a stage-computed `α`
(P3), or a lifted question of a recursive call. -/
def rdeExp (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (f g : Lvl (n + 1)) : RdeOutX (T'.snoc (.exp b0)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let tp : Poly (Lvl n) := CPolynomial.C η₀ * CPolynomial.X
  let w := weakNormWit η₀ (ofL f)
  let q₀ := w.1
  let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
  let gb : Frac (Lvl n) := ofP q₀ * ofL g
  if !w.2.check tp fb then .err else
  let nd := ndWitExp η₀ fb gb
  if !nd.check tp fb gb then .err else
  if CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 then .no else
  let a := nd.sd.dn * nd.h
  let b : Frac (Lvl n) := ofP a * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)
  let c : Frac (Lvl n) := ofP (nd.sd.dn * nd.h ^ 2) * gb
  -- the special denominator (p.190): the question `α₁ = −b(0)/a(0)` when `ν_θ(b) = 0`
  let ask₁ := decide (b ≠ 0 ∧ ordTX b = 0)
  let α₁ := alphaSDX a b
  let ans₁ : ExpLogDerivAns (Lvl n) := if ask₁ then elem η₀ α₁ else .no
  match specialDenomExpX η₀ a b c ans₁ with
  | none => .err
  | some (a', b', c', nsd) =>
    let pend₁ : List (PLDQ (T'.snoc (.exp b0))) :=
      if ask₁ && ans₁.isUndec then [askAt T' b0 α₁ .specialDenom nsd] else []
    match asPoly b', asPoly c' with
    | some bP, some cP =>
      -- the degree bound (p.200): the question `α₂ = −lc b/lc a` when `deg a = deg b`
      let ask₂ := decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree)
      let α₂ := -bP.leadingCoeff / a'.leadingCoeff
      let ans₂ : ExpLogDerivAns (Lvl n) := if ask₂ then elem η₀ α₂ else .no
      match boundExpX η₀ a' bP cP ans₂ with
      | none => .err
      | some B =>
        let pend₂ : List (PLDQ (T'.snoc (.exp b0))) :=
          if ask₂ && ans₂.isUndec then [askAt T' b0 α₂ .degreeBound B (some (a', bP, cP))] else []
        let rde' (β γ : Lvl n) := rdeAns (.exp b0) (rdeBelow β γ)
        let deriv' (γ : Lvl n) := derivAns (.exp b0) (derivBelow γ)
        let term (b c : Poly (Lvl n)) (m : ℤ) : SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.exp b0))) :=
          if b = 0 then cancelExpZeroX η₀ rde' deriv' c m
          else if b.natDegree = 0 then
            let β := b.coeff 0
            let ansb := elem η₀ β
            let intAns := match ansb with
              | .yes m' z => intExpX η₀ β m' z rde' deriv' c m
              | _ => .none
            cancelExpStageX (fun β => askAt T' b0 β .cancel m) η₀ β ansb intAns rde' c m
          else match noCancel1X η₀ b c m with | some q => .sol q | none => .no
        match finishWith (pend₁ ++ pend₂) (spdeLoop tp term (B.toNat + 2) a' bP cP B) with
        | .sol q =>
          let r : Frac (Lvl n) := ofP q / ofP (CPolynomial.X ^ (-nsd).toNat)
          let y : Lvl (n + 1) := toL ((r / ofP nd.h) / ofP q₀)
          if (T'.snoc (.exp b0)).D y + f * y = g then .sol y else .err
        | .no => .no
        | .undecided qs => .undecided qs
        | .reject => .err
    | _, _ => .err

/-- **In-field derivatives at an exp level**: `γ = Dv` iff the exp step leaves no log part and each
Laurent coefficient is reached (`rdeBelow` for `i ≠ 0`, `derivBelow` for `i = 0`). -/
def derivExp (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (γ : Lvl (n + 1)) : Ans3 (Lvl (n + 1)) (PLDQ (T'.snoc (.exp b0))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  match expLogStage η₀ (fun R => [R]) (ofL γ) with
  | .ok v₀ [] [] s a =>
    let coef : List (Ans3 (Frac (Lvl n)) (PLDQ (T'.snoc (.exp b0)))) :=
      (s.sort (· ≤ ·)).map fun (i : ℤ) =>
        Ans3.map (fun v => Frac.C v * Frac.X ^ i)
          (rdeAns (.exp b0) (rdeBelow (((i : ℤ) : Lvl n) * η₀) (a i)))
    let all := Ans3.all (coef ++ [Ans3.map (fun v => (Frac.C v : Frac (Lvl n)))
      (derivAns (.exp b0) (derivBelow (a 0)))])
    Ans3.map (fun vs => toL (v₀ + vs.sum)) all
  | .ok _ _ _ _ _ => .none
  | .no => .none
  | .err => .some 0

end Exp

section Log

variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)

/-- `Dq = c` in `K[t]`, `Dt = η₀` (primitive), `deg q ≤ m`: IntegratePrimitivePolynomial (P10's
`ippLoop`, limited integration one level down), then the constant term `a₀ = Dv + e·η₀` by one more
limited integration, `q = acc + v + e·t`. `some none` is a "no", `none` an internal error. -/
def intPolyPrim (η₀ : Lvl n) (c : Poly (Lvl n)) (m : ℤ) : Option (Option (Poly (Lvl n))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match ippLoop η₀ (fun lc => limitedIntegrateX T' lc η₀) (c.natDegree + 2) c 0 with
  | .done a₀ acc =>
    match asPoly acc, limitedIntegrateX T' a₀ η₀ with
    | some accP, .sol v e =>
      let q := accP + CompPoly.CPolynomial.C v + CompPoly.CPolynomial.C e * CompPoly.CPolynomial.X
      some (if q = 0 ∨ (q.natDegree : ℤ) ≤ m then some q else none)
    | _, .no => some none
    | _, _ => none
  | .no => some none
  | .err => none

/-- **The RDE at a log level** `Lvl n(t)`, `Dt = Du/u` (P9's off-path stages, p.198, p.212). -/
def rdeLog (rdeBelow : Lvl n → Lvl n → RdeOutX T') (f g : Lvl (n + 1)) : RdeOutX (T'.snoc (.log u hu)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D u / u
  let tp : Poly (Lvl n) := CompPoly.CPolynomial.C η₀
  let split := splitWit tp
  let w := weakNormWitG tp split (ofL f)
  let q₀ := w.1
  let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
  let gb : Frac (Lvl n) := ofP q₀ * ofL g
  if !w.2.check tp fb then .err else
  let nd := ndWitG tp split fb gb
  if !nd.check tp fb gb then .err else
  if CompPoly.CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 then .no else
  let a := nd.sd.dn * nd.h
  match asPoly (ofP a * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)),
      asPoly (ofP (nd.sd.dn * nd.h ^ 2) * gb) with
  | some b, some c =>
    -- the bound's questions (p.198), computed from `(a, b)`
    let r₁ := -b.leadingCoeff / a.leadingCoeff
    let o1 : Option (IntLimAns (Lvl n)) :=
      if b ≠ 0 ∧ (b.natDegree : ℤ) = a.natDegree - 1 then intLimOf T' r₁ η₀ else some .no
    let oL : Option (LogDerivAns (Lvl n)) :=
      if b ≠ 0 ∧ b.natDegree = a.natDegree then some (logDerivX T' r₁) else some .no
    match o1, oL with
    | some ans1, some ansL =>
      let o2 : Option (IntLimAns (Lvl n)) := match ansL with
        | .yes z =>
          let lcq := (a * Poly.polyDM tp (CompPoly.CPolynomial.C z) + b * CompPoly.CPolynomial.C z).leadingCoeff
          if b ≠ 0 ∧ b.natDegree = a.natDegree then intLimOf T' (-lcq / (z * a.leadingCoeff)) η₀
          else some .no
        | .no => some .no
      match o2 with
      | some ans2 =>
        let B := boundPrimX a b c.natDegree ans1 ansL ans2
        let term (b c : Poly (Lvl n)) (m : ℤ) : SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.log u hu))) :=
          if b = 0 then
            match intPolyPrim T' η₀ c m with
            | some (some q) => .sol q
            | some none => .no
            | none => .reject
          else if b.natDegree = 0 then
            let β := b.coeff 0
            match some (logDerivX T' β) with
            | none => .reject
            | some ansb =>
              let intAns : Option (Option (Poly (Lvl n))) := match ansb with
                | .yes z => intPolyPrim T' η₀ (CompPoly.CPolynomial.C z * c) m
                | .no => some none
              match intAns with
              | none => .reject
              | some ia =>
                let rde (γ : Lvl n) : Option (Lvl n) := match rdeBelow β γ with
                  | .sol s => some s
                  | .no => none
                  | _ => some 0
                match cancelPrimStageX η₀ β ansb ia rde c m with
                | .sol q => .sol q
                | .no => .no
                | .reject => .reject
          else match noCancel1T tp b c m with | some q => .sol q | none => .no
        match spdeLoop tp term (B.toNat + 2) a b c B with
        | .sol q =>
          let y : Lvl (n + 1) := toL ((ofP q / ofP nd.h) / ofP q₀)
          if (T'.snoc (.log u hu)).D y + f * y = g then .sol y else .err
        | .no => .no
        | .undecided qs => .undecided qs
        | .reject => .err
      | none => .err
    | _, _ => .err
  | _, _ => .err

/-- **In-field derivatives at a log level** (`γ = Dv`, `v ∈ Lvl (n+1)`): the RDE `Dy = γ`
(`rdeLog` with `f = 0`; its `b = 0` branch is IntegratePrimitivePolynomial with the final limited
integration). The log-tower run's integral cannot be used: it writes `∫ 1/x` over `ℚ(x)(log x)` as
a new `log x` (a log part) although `D t = 1/x` (`Test/RunULog.lean`). -/
def derivLog (rdeBelow : Lvl n → Lvl n → RdeOutX T') (γ : Lvl (n + 1)) :
    Ans3 (Lvl (n + 1)) (PLDQ (T'.snoc (.log u hu))) :=
  match rdeLog T' u hu rdeBelow 0 γ with
  | .sol v => .some v
  | .no => .none
  | .undecided qs => .undecided qs
  | .err => .some 0

end Log

/-- The RDE driver and the derivative oracle, by recursion on the tower, with the element-form
oracle `orc` as a parameter (P11-iff's refactor; `rdeD = rdeDWith expFam`). -/
def rdeDWith (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) →
    (Lvl n → Lvl n → RdeOutX T) × (Lvl n → Ans3 (Lvl n) (PLDQ T))
  | 0, .base =>
    (rdeBase, fun γ => match baseRun γ with
      | .int v [] [] => .some v
      | .int _ _ _ => .none
      | _ => .some 0)
  | _, .snoc T' (.exp b0) =>
    (rdeExp T' b0 (orc T') (rdeDWith orc T').1 (rdeDWith orc T').2,
      derivExp T' b0 (rdeDWith orc T').1 (rdeDWith orc T').2)
  | _, .snoc T' (.log u hu) =>
    (rdeLog T' u hu (rdeDWith orc T').1, derivLog T' u hu (rdeDWith orc T').1)

/-- The RDE driver with the oracle `orc`. -/
def rdeXWith (orc : ElemOracleFam) {n : ℕ} (T : Tower n) : Lvl n → Lvl n → RdeOutX T :=
  (rdeDWith orc T).1

/-- The in-field derivative oracle with the element-form oracle `orc`. -/
def derivXWith (orc : ElemOracleFam) {n : ℕ} (T : Tower n) : Lvl n → Ans3 (Lvl n) (PLDQ T) :=
  (rdeDWith orc T).2

/-- The RDE driver and the derivative oracle of `risch` (`expFam`). -/
def rdeD {n : ℕ} (T : Tower n) : (Lvl n → Lvl n → RdeOutX T) × (Lvl n → Ans3 (Lvl n) (PLDQ T)) :=
  rdeDWith expFam T

/-- **The RDE driver** `Dy + f·y = g` on `Lvl n`. -/
def rdeX {n : ℕ} (T : Tower n) : Lvl n → Lvl n → RdeOutX T := rdeXWith expFam T

/-- The in-field derivative oracle on `Lvl n`. -/
def derivX {n : ℕ} (T : Tower n) : Lvl n → Ans3 (Lvl n) (PLDQ T) := derivXWith expFam T

/-! ## The run -/

/-- A log-tower run's answer. -/
def ofRunResG {n : ℕ} {T : Tower n} : RunResG (Lvl n) → RunResU T
  | .int v logs roots => .int v logs roots
  | .no => .no
  | .internalError => .internalError
  | .notYetImplemented => .notYetImplemented

set_option maxHeartbeats 4000000 in
/-- **The exp step of the run** (P2 by definition): `expLogStage`, then `rdeX T'` on every
Laurent coefficient `i ≠ 0` and `down` on `a₀`. A definite `no` wins; otherwise the lifted
questions are concatenated. -/
def stepExpUWith (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n) (down : Lvl n → RunResU T') (f : Lvl (n + 1)) :
    RunResU (T'.snoc (.exp b0)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  match expLogStage η₀ (fun R => [R]) (ofL f) with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots s a =>
    let rs : List (ℤ × RdeOutX T') :=
      (s.sort (· ≤ ·)).map fun (i : ℤ) => (i, rdeXWith orc T' (((i : ℤ) : Lvl n) * η₀) (a i))
    let anyErr := rs.any fun r => match r.2 with | .err => true | _ => false
    let anyNo := rs.any fun r => match r.2 with | .no => true | _ => false
    let qs : List (PLDQ (T'.snoc (.exp b0))) := rs.flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []
    if anyErr then .internalError else
    match down (a 0) with
    | .internalError => .internalError
    | .notYetImplemented => .notYetImplemented
    | .no => .no
    | .undecided qd => if anyNo then .no else .undecided (qs ++ qd.map (PLDQ.lift (.exp b0)))
    | .int v' logs' roots' =>
      if anyNo then .no else
      if qs ≠ [] then .undecided qs else
      let vs : List (Frac (Lvl n)) := rs.map fun r => match r.2 with
        | .sol y => Frac.C y * Frac.X ^ r.1 | _ => 0
      .int (toL (v₀ + vs.sum + Frac.C v')) (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
        (roots ++ roots'.map (RootSumG.map Frac.C))

/-- The run's recursion (on prefixes of a P11a tower every log step is over a log tower), with
the element-form oracle `orc`. -/
def runUcoreWith (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n → RunResU T
  | 0, .base, f => ofRunResG (runX .base f)
  | _, .snoc T' (.log u hu), f =>
    if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f) else .notYetImplemented
  | _, .snoc T' (.exp b0), f => stepExpUWith orc T' b0 (runUcoreWith orc T') f

/-- The exp step of `risch`'s run (`expFam`). -/
def stepExpU {n : ℕ} (T' : Tower n) (b0 : Lvl n) (down : Lvl n → RunResU T') (f : Lvl (n + 1)) :
    RunResU (T'.snoc (.exp b0)) := stepExpUWith expFam T' b0 down f

/-- The recursion of `risch`'s run (`expFam`). -/
def runUcore {n : ℕ} (T : Tower n) (f : Lvl n) : RunResU T := runUcoreWith expFam T f

/-- Is the tower in P11a's class (decided). -/
def _root_.Risch.Tower.isLogBelowExpB : {n : ℕ} → Tower n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => T.isLogB
  | _, .snoc T (.exp _) => T.isLogBelowExpB

/-- **The run on P11a towers with the element-form oracle `orc`** (P11-iff, signed off);
`notYetImplemented` on log-above-exp towers (U2). -/
def runUWith (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) : RunResU T :=
  if T.isLogBelowExpB then runUcoreWith orc T f else .notYetImplemented

/-- **The run on P11a towers** (`risch`'s: the oracle `expFam`). -/
def runU {n : ℕ} (T : Tower n) (f : Lvl n) : RunResU T := runUWith expFam T f

/-- `unknown`'s reasons on P11a towers (the S17 change, signed off: a nonempty list of questions). -/
inductive UnknownU {n : ℕ} (T : Tower n) where
  | parametricLogDeriv (qs : List (PLDQ T)) (hne : qs ≠ [])
  | internalError
  | notYetImplemented

/-- **`risch` on P11a towers**: `runU`, the certificate checked; `undecided qs` gives
`unknown (parametricLogDeriv qs)`. -/
def rischU {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f ⊕ UnknownU T :=
  match runU T f with
  | .int v logs roots =>
    if h : checkTowerIntegral T f (certOf v logs roots) = true then .inl (.integral (certOf v logs roots) h)
    else .inr .internalError
  | .no => .inl .notElementary
  | .undecided qs => if h : qs ≠ [] then .inr (.parametricLogDeriv qs h) else .inr .internalError
  | .internalError => .inr .internalError
  | .notYetImplemented => .inr .notYetImplemented

/-- **The Risch algorithm** (P11's signed-off body change, P11.13): the run `runU` (log towers
as P10's `runX`, exp steps over log prefixes; `notYetImplemented` on log-above-exp towers, U2),
the assembled S14′ certificate checked by the real `checkTowerIntegral`; `undecided qs` becomes
`unknown (parametricLogDeriv qs hne)`. Its meaning is `rischP11a_sound`. -/
def _root_.Risch.rischP11a {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match runU T f with
  | .int v logs roots =>
    if h : checkTowerIntegral T f (certOf v logs roots) = true then
      .integral (certOf v logs roots) h
    else .unknown .internalError
  | .no => .notElementary
  | .undecided qs => if h : qs ≠ [] then .unknown (.parametricLogDeriv qs h) else .unknown .internalError
  | .internalError => .unknown .internalError
  | .notYetImplemented => .unknown .notYetImplemented

/-! ## P1: `rischU` matches `runU` (review 3 H-2) -/

theorem rischU_undecided_iff {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ []) :
    rischU T f = .inr (.parametricLogDeriv qs hne) ↔ runU T f = .undecided qs := by
  unfold rischU
  cases h : runU T f with
  | int v logs roots => simp only; split_ifs <;> simp
  | no => simp
  | undecided qs' =>
    simp only; split_ifs with h'
    · simp
    · constructor
      · intro h2; cases h2
      · intro heq; cases heq; exact (hne (by simpa using h')).elim
  | internalError => simp
  | notYetImplemented => simp

theorem rischU_no_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischU T f = .inl .notElementary ↔ runU T f = .no := by
  unfold rischU
  cases h : runU T f with
  | int v logs roots => simp only; split_ifs <;> simp
  | no => simp
  | undecided qs' => simp only; split_ifs <;> simp
  | internalError => simp
  | notYetImplemented => simp

theorem rischU_int_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ c h, rischU T f = .inl (.integral c h)) →
      ∃ v logs roots, runU T f = .int v logs roots := by
  unfold rischU
  rintro ⟨c, h, he⟩
  cases hr : runU T f with
  | int v logs roots => exact ⟨v, logs, roots, rfl⟩
  | no => rw [hr] at he; simp at he
  | undecided qs' => rw [hr] at he; simp only at he; split_ifs at he
  | internalError => rw [hr] at he; simp at he
  | notYetImplemented => rw [hr] at he; simp at he

/-! ## P2 and P3 hold by definition (lead, P11.15) -/

/-- **P3**: at an exp level, `rdeX` is `rdeExp` with the level below's `rdeX` and `derivX`. -/
theorem rdeX_exp {n : ℕ} (T' : Tower n) (b0 : Lvl n) :
    rdeX (T'.snoc (.exp b0)) = rdeExp T' b0 (elemOracle T') (rdeX T') (derivX T') := rfl

theorem derivX_exp {n : ℕ} (T' : Tower n) (b0 : Lvl n) :
    derivX (T'.snoc (.exp b0)) = derivExp T' b0 (rdeX T') (derivX T') := rfl

/-- **P2**: at an exp step, the run is `stepExpU` with the run below. -/
theorem runUcore_exp {n : ℕ} (T' : Tower n) (b0 : Lvl n) (f : Lvl (n + 1)) :
    runUcore (T'.snoc (.exp b0)) f = stepExpU T' b0 (runUcore T') f := rfl

/-- **P3, any oracle**: at an exp level the oracle consulted is `orc` at the level below. -/
theorem rdeXWith_exp (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n) :
    rdeXWith orc (T'.snoc (.exp b0)) =
      rdeExp T' b0 (orc T') (rdeXWith orc T') (derivXWith orc T') := rfl

theorem derivXWith_exp (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n) :
    derivXWith orc (T'.snoc (.exp b0)) = derivExp T' b0 (rdeXWith orc T') (derivXWith orc T') := rfl

/-- **P2, any oracle.** -/
theorem runUcoreWith_exp (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f : Lvl (n + 1)) :
    runUcoreWith orc (T'.snoc (.exp b0)) f = stepExpUWith orc T' b0 (runUcoreWith orc T') f := rfl

/-- **The refactor changes nothing** (P11-iff, signed off): `risch`'s run is the oracle-parameterized
run with `expLogDerivX`. -/
theorem runUWith_expLogDerivX {n : ℕ} (T : Tower n) (f : Lvl n) :
    runUWith (fun T => expLogDerivX T) T f = runU T f := rfl

theorem rdeXWith_expLogDerivX {n : ℕ} (T : Tower n) (f g : Lvl n) :
    rdeXWith (fun T => expLogDerivX T) T f g = rdeX T f g := rfl

end Risch.Exp
