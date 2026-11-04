import Risch.Exp.ExpStep
import Risch.Exp.ElemForm0
import Risch.Exp.LogLevel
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
(p.251–253, `lemma731`) and answers `undecided` only at p.253's "failed" exit at an exp top.
-/

namespace Risch.Exp

open Risch Risch.Run Risch.Rde CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## Output types -/

/-- The RDE driver's answer on `Lvl n`. -/
inductive RdeOutX {n : ℕ} (T : Tower n) where
  | sol (y : Lvl n)
  | no
  | undecided (qs : List (PLDQ T))
  | err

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

/-- A fraction that is a polynomial, as one. -/
def asPoly {K : Type} [Field K] [DecidableEq K] (f : Frac K) : Option (Poly K) :=
  if f.1.den = 1 then some f.1.num else none

/-- **The log part of a logarithmic derivative** at a log level `K(t)`, `Dt = η₀ = Du/u` (an
unverified producer; its callers check every `yes`):
`α = Dz/z` needs no non-simple part (Hermite's `g = 0`), a polynomial part `p ∈ K` (every `Dpᵢ/pᵢ`
with `pᵢ` monic is proper), and integer residues (then the monic `res_t(d, a − z·Dd)` is in `ℚ[z]`).
Then `z₁ = ∏ gcd(d, a − n·Dd)ⁿ`, and `α − Dz₁/z₁ ∈ K` goes to the level below (`below`). The roots
are found by the fast finder only when it finds all of them, else by the complete `rationalRoots`.
`some none` is a "no", `some (some (z₁, r))` leaves `α − Dz₁/z₁ = r ∈ K`, and `none` is a failed
internal check. -/
def stripLog {n : ℕ} (T' : Tower n) (u : Lvl n) (α : Lvl (n + 1)) :
    Option (Option (Frac (Lvl n) × Lvl n)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let tp : Poly (Lvl n) := CompPoly.CPolynomial.C (T'.D u / u)
  let ghr := RatFn.hermiteReduceM tp (ofL α).1
  let qad := residueInputsX ghr.2.1
  let p := qad.1 + CompPoly.CPolynomial.divR ghr.2.2.num ghr.2.2.den
  let a := qad.2.1
  let d := qad.2.2
  if (Frac.mk ghr.1 : Frac (Lvl n)) ≠ 0 ∨ p.natDegree ≠ 0 then some none else
  let z₁ : Option (Frac (Lvl n)) :=
    if d.natDegree = 0 then some 1 else
    let R := rtResultantF a (Poly.polyDM tp d) d
    match readMonic R with
    | none => none
    | some Rm =>
      let Rq := sqfreeQ Rm
      let fast := Poly.fastRationalRoots Rq
      let rts := if fast.length = Rq.natDegree then fast else Poly.rationalRoots Rq
      if rts.length ≠ Rq.natDegree ∨ rts.any (fun m => m.den ≠ 1) then none else
      some (rts.foldl (fun acc (m : ℚ) => acc * ofP (CompPoly.CPolynomial.gcdU d
        (a - CompPoly.CPolynomial.C (m : Lvl n) * Poly.polyDM tp d)) ^ m.num) 1)
  -- `z₁ = none`: an unread coefficient of the monic `R` or a non-integer residue, both a "no"
  match z₁ with
  | some z₁ =>
    letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation tp⟩
    match asPoly (ofL α - z₁′ / z₁) with
    | some r => if r.natDegree ≠ 0 then none else some (some (z₁, r.coeff 0))
    | none => none
  | none => some none

/-- **P9b at a log level** (see `stripLog`), with `below` the question one level down. -/
def logDerivLog {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (below : Lvl n → Option (LogDerivAns (Lvl n))) (α : Lvl (n + 1)) :
    Option (LogDerivAns (Lvl (n + 1))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match stripLog T' u α with
  | some (some (z₁, r)) =>
    match below r with
    | some (.yes z₀) =>
      let z : Lvl (n + 1) := toL (Frac.C z₀ * z₁)
      if z ≠ 0 ∧ α = (T'.snoc (.log u hu)).D z / z then some (.yes z) else none
    | some .no => some .no
    | none => none
  | some none => some .no
  | none => none

/-- **P9b on a log tower** (the level below a log level is a log tower): `logDeriv0` at `ℚ(x)`,
`logDerivLog` at each log step; not needed (`none`) at an exp step. -/
def logDerivO : {n : ℕ} → Tower n → Lvl n → Option (LogDerivAns (Lvl n))
  | 0, .base => logDeriv0
  | _, .snoc T' (.log u hu) => logDerivLog T' u hu (logDerivO T')
  | _, .snoc _ (.exp _) => fun _ => none

/-- **P9b, the signed-off interface** (`logDerivX`, P11 design): `logDerivO`'s answer, with an
internal failure (`none`) read as `no`. That `none` does not occur on regular log towers is part of
`logDerivX_correct` (P11a item (3)). -/
def logDerivX {n : ℕ} (T : Tower n) (α : Lvl n) : LogDerivAns (Lvl n) :=
  (logDerivO T α).getD .no

/-- A constant of `Lvl n` read as an integer, if it is one. -/
def intOf {n : ℕ} (s : Lvl n) : Option ℤ :=
  match ToRat.toRat? s with
  | some r => if r.den = 1 then some r.num else none
  | none => none

/-- **Lemma 7.3.1's candidate** (p.251–253) for `α = m·η + Dv/v`, `m ∈ ℤ`, `v ∈ k(t)*` (the element
form, `n = 1`), at a top generator `t` with `Dt = tp` (`special`: `t` is an exp, so the special
polynomials are the powers of `t`). `B = max(0, δ(t) − 1) = 0` for both kinds.
* `some (some M)`: the only possible `m` is `M` (by the lemma, every solution has it);
* `some none`: no solution (the candidate is not an integer, or the lemma's system has none);
* `none`: p.253's "failed" (`deg(l_s·l_n⁻) = 0`). -/
def lemma731 {n : ℕ} (T' : Tower n) (special : Bool) (η α : Lvl (n + 1)) : Option (Option ℤ) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let u := ofL α
  let w := ofL η
  let d := u.1.den
  let e := w.1.den
  let p := CompPoly.CPolynomial.divR u.1.num d
  let q := CompPoly.CPolynomial.divR w.1.num e
  let C := max p.natDegree q.natDegree
  if 0 < q.natDegree then
    -- `deg(p − m·q) ≤ 0` (7.39): `m` is fixed by the coefficients of degree `1 … C`
    let s := p.coeff q.natDegree / q.leadingCoeff
    if (List.range C).all (fun i => p.coeff (i + 1) = s * q.coeff (i + 1)) then some (intOf s)
    else some none
  else if 0 < p.natDegree then some none
  else
    let l := Run.lcmX d e
    let k := if special then ordX l else 0
    let ls : Poly (Lvl n) := CompPoly.CPolynomial.X ^ k
    let ln := CompPoly.CPolynomial.divR l ls
    let z := ls * CompPoly.CPolynomial.gcdU ln (CompPoly.CPolynomial.derivative ln)
    if z.natDegree = 0 then none else
    match asPoly (ofP l * u), asPoly (ofP l * w) with
    | some lu, some lw =>
      -- `l·u ≡ m·l·w (mod l_s·l_n⁻)`; the remainder `r₂` is nonzero (p.252)
      let r1 := CompPoly.CPolynomial.modU lu z
      let r2 := CompPoly.CPolynomial.modU lw z
      match (List.range z.natDegree).find? (fun i => r2.coeff i ≠ 0) with
      | none => none
      | some i =>
        let s := r1.coeff i / r2.coeff i
        if r1 = CompPoly.CPolynomial.C s * r2 then some (intOf s) else some none
    | _, _ => none

/-- `α` read in the level below, if it is there. -/
def inBelow {n : ℕ} (α : Lvl (n + 1)) : Option (Lvl n) :=
  match asPoly (ofL α) with
  | some p => if p.natDegree = 0 then some (p.coeff 0) else none
  | none => none

/-- **P9b at an exp level** `K(θ)`, `Dθ = η₀·θ`, `η₀ = Db₀` (a `yes` is checked):
`Dz/z = q·η₀ + Dc/c + Σ eᵢ·Dpᵢ/pᵢ` (`z = c·θ^q·∏ pᵢ^eᵢ`, `pᵢ` normal). So the denominator must be
squarefree and prime to `θ`, the polynomial part of degree `0` (`Dp/p = deg p·η₀ + proper`), the
residues integers; then `z₁ = ∏ gcd(d, a − n·Dd)ⁿ`, and `β − Dz₁/z₁ ∈ K` is the element-form
question one level down (`below η₀`). -/
def logDerivExp {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (β : Lvl (n + 1)) :
    Option (LogDerivAns (Lvl (n + 1))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let tp : Poly (Lvl n) := CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X
  let u := ofL β
  let d := u.1.den
  let p := CompPoly.CPolynomial.divR u.1.num d
  let a := CompPoly.CPolynomial.modU u.1.num d
  if 0 < ordX d ∨ 0 < (CompPoly.CPolynomial.gcdU d (CompPoly.CPolynomial.derivative d)).natDegree ∨
      0 < p.natDegree then some .no else
  let Dd := Poly.polyDM tp d
  let z₁ : Option (Frac (Lvl n)) :=
    if d.natDegree = 0 then some 1 else
    match readMonic (rtResultantF a Dd d) with
    | none => none
    | some Rm =>
      let Rq := sqfreeQ Rm
      let fast := Poly.fastRationalRoots Rq
      let rts := if fast.length = Rq.natDegree then fast else Poly.rationalRoots Rq
      if rts.length ≠ Rq.natDegree ∨ rts.any (fun m => m.den ≠ 1) then none else
      some (rts.foldl (fun acc (m : ℚ) => acc * ofP (CompPoly.CPolynomial.gcdU d
        (a - CompPoly.CPolynomial.C (m : Lvl n) * Dd)) ^ m.num) 1)
  match z₁ with
  | none => some .no
  | some z₁ =>
    letI : Differential (Frac (Lvl n)) := ⟨Frac.derivation tp⟩
    match inBelow (toL (u - z₁′ / z₁)) with
    | none => none
    | some r =>
      match below η₀ r with
      | .yes m c =>
        let z : Lvl (n + 1) := toL (Frac.C c * Frac.X ^ m * z₁)
        if z ≠ 0 ∧ β = (T'.snoc (.exp b0)).D z / z then some (.yes z) else none
      | .no => some .no
      | .undecided => none

/-- **The element-form oracle** `α = m·η + Dz/z` (S31) at an exp step over `Lvl n`, by recursion on
the tower: `elemForm0` at `ℚ(x)`; above, Lemma 7.3.1's candidate `M` and then `IsLogDerivElt
(α − M·η)` (P9b at a log or exp level). p.253's "failed" is `undecided`, except the p.252 descent
at a log top when `η, α` lie one level down. `α = 0` is decided (`yes 0 1`). -/
def expLogDerivX : {n : ℕ} → Tower n → Lvl n → Lvl n → ExpLogDerivAns (Lvl n)
  | 0, .base => fun η α => if α = 0 then .yes 0 1 else elemForm0 η α
  | _, .snoc T' (.log u hu) => fun η α =>
    if α = 0 then .yes 0 1 else
    match lemma731 T' false η α with
    | some (some M) =>
      match logDerivLog T' u hu (logDerivO T') (α - (M : Lvl _) * η) with
      | some (.yes z) => .yes M z
      | some .no => .no
      | none => .undecided
    | some none => .no
    | none =>
      -- p.252, extended: with `Dt ∈ k` and `η ∈ k`, `z = c·∏ pᵢ^eᵢ`, so `α` minus its log part
      -- (`stripLog`) is `m·η + Dc/c` in `k`: the question one level down
      match inBelow η, stripLog T' u α with
      | some η', some (some (z₁, r)) =>
        match expLogDerivX T' η' r with
        | .yes m c =>
          letI : Differential (Lvl _) := ⟨T'.D⟩
          let z : Lvl (_ + 1) := toL (Frac.C c * z₁)
          if z ≠ 0 ∧ α = (m : Lvl _) * η + (T'.snoc (.log u hu)).D z / z then .yes m z
          else .undecided
        | .no => .no
        | .undecided => .undecided
      | some _, some none => .no
      | _, _ => .undecided
  | _, .snoc T' (.exp b0) => fun η α =>
    if α = 0 then .yes 0 1 else
    match lemma731 T' true η α with
    | some (some M) =>
      match logDerivExp T' b0 (expLogDerivX T') (α - (M : Lvl _) * η) with
      | some (.yes z) => .yes M z
      | some .no => .no
      | none => .undecided
    | some none => .no
    | none => .undecided

/-- The element-form oracle at an exp step over `T'` (P11a (2): Lemma 7.3.1 above level 0). -/
def elemOracle {n : ℕ} (T' : Tower n) (η α : Lvl n) : ExpLogDerivAns (Lvl n) := expLogDerivX T' η α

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
    match spdeLoop tp term (a.natDegree + 2) a b c (boundBaseX a b c) with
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
def rdeExp (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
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
  let ans₁ : ExpLogDerivAns (Lvl n) := if ask₁ then elemOracle T' η₀ α₁ else .no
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
      let ans₂ : ExpLogDerivAns (Lvl n) := if ask₂ then elemOracle T' η₀ α₂ else .no
      match boundExpX η₀ a' bP cP ans₂ with
      | none => .err
      | some B =>
        let pend₂ : List (PLDQ (T'.snoc (.exp b0))) :=
          if ask₂ && ans₂.isUndec then [askAt T' b0 α₂ .degreeBound B] else []
        let rde' (β γ : Lvl n) := rdeAns (.exp b0) (rdeBelow β γ)
        let deriv' (γ : Lvl n) := derivAns (.exp b0) (derivBelow γ)
        let term (b c : Poly (Lvl n)) (m : ℤ) : SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.exp b0))) :=
          if b = 0 then cancelExpZeroX η₀ rde' deriv' c m
          else if b.natDegree = 0 then
            let β := b.coeff 0
            let ansb := elemOracle T' η₀ β
            let intAns := match ansb with
              | .yes m' z => intExpX η₀ β m' z rde' deriv' c m
              | _ => .none
            cancelExpStageX (fun β => askAt T' b0 β .cancel m) η₀ β ansb intAns rde' c m
          else match noCancel1X η₀ b c m with | some q => .sol q | none => .no
        match finishWith (pend₁ ++ pend₂) (spdeLoop tp term (a'.natDegree + 2) a' bP cP B) with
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
      if b ≠ 0 ∧ b.natDegree = a.natDegree then logDerivO T' r₁ else some .no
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
            match logDerivO T' β with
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
        match spdeLoop tp term (a.natDegree + 2) a b c B with
        | .sol q =>
          let y : Lvl (n + 1) := toL ((ofP q / ofP nd.h) / ofP q₀)
          if (T'.snoc (.log u hu)).D y + f * y = g then .sol y else .err
        | .no => .no
        | .undecided qs => .undecided qs
        | .reject => .err
      | none => .err
    | _, _ => .err
  | _, _ => .err

/-- **In-field derivatives at a log level over a log tower**: the log-tower run's integral, with no
log part. -/
def derivLog (γ : Lvl (n + 1)) : Ans3 (Lvl (n + 1)) (PLDQ (T'.snoc (.log u hu))) :=
  if T'.isLogB then
    match runX (T'.snoc (.log u hu)) γ with
    | .int v [] [] => .some v
    | .int _ _ _ => .none -- as `derivExp`: a nonempty log part is not in the field
    | .no => .none
    | _ => .some 0
  else .some 0

end Log

/-- The RDE driver and the derivative oracle, by recursion on the tower. -/
def rdeD : {n : ℕ} → (T : Tower n) →
    (Lvl n → Lvl n → RdeOutX T) × (Lvl n → Ans3 (Lvl n) (PLDQ T))
  | 0, .base =>
    (rdeBase, fun γ => match baseRun γ with
      | .int v [] [] => .some v
      | .int _ _ _ => .none
      | _ => .some 0)
  | _, .snoc T' (.exp b0) =>
    (rdeExp T' b0 (rdeD T').1 (rdeD T').2, derivExp T' b0 (rdeD T').1 (rdeD T').2)
  | _, .snoc T' (.log u hu) =>
    (rdeLog T' u hu (rdeD T').1, derivLog T' u hu)

/-- **The RDE driver** `Dy + f·y = g` on `Lvl n`. -/
def rdeX {n : ℕ} (T : Tower n) : Lvl n → Lvl n → RdeOutX T := (rdeD T).1

/-- The in-field derivative oracle on `Lvl n`. -/
def derivX {n : ℕ} (T : Tower n) : Lvl n → Ans3 (Lvl n) (PLDQ T) := (rdeD T).2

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
def stepExpU {n : ℕ} (T' : Tower n) (b0 : Lvl n) (down : Lvl n → RunResU T') (f : Lvl (n + 1)) :
    RunResU (T'.snoc (.exp b0)) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  match expLogStage η₀ (fun R => [R]) (ofL f) with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots s a =>
    let rs : List (ℤ × RdeOutX T') :=
      (s.sort (· ≤ ·)).map fun (i : ℤ) => (i, rdeX T' (((i : ℤ) : Lvl n) * η₀) (a i))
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

/-- The run's recursion (on prefixes of a P11a tower every log step is over a log tower). -/
def runUcore : {n : ℕ} → (T : Tower n) → Lvl n → RunResU T
  | 0, .base, f => ofRunResG (runX .base f)
  | _, .snoc T' (.log u hu), f =>
    if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f) else .notYetImplemented
  | _, .snoc T' (.exp b0), f => stepExpU T' b0 (runUcore T') f

/-- Is the tower in P11a's class (decided). -/
def _root_.Risch.Tower.isLogBelowExpB : {n : ℕ} → Tower n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => T.isLogB
  | _, .snoc T (.exp _) => T.isLogBelowExpB

/-- **The run on P11a towers**; `notYetImplemented` on log-above-exp towers (U2). -/
def runU {n : ℕ} (T : Tower n) (f : Lvl n) : RunResU T :=
  if T.isLogBelowExpB then runUcore T f else .notYetImplemented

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
    rdeX (T'.snoc (.exp b0)) = rdeExp T' b0 (rdeX T') (derivX T') := rfl

theorem derivX_exp {n : ℕ} (T' : Tower n) (b0 : Lvl n) :
    derivX (T'.snoc (.exp b0)) = derivExp T' b0 (rdeX T') (derivX T') := rfl

/-- **P2**: at an exp step, the run is `stepExpU` with the run below. -/
theorem runUcore_exp {n : ℕ} (T' : Tower n) (b0 : Lvl n) (f : Lvl (n + 1)) :
    runUcore (T'.snoc (.exp b0)) f = stepExpU T' b0 (runUcore T') f := rfl

end Risch.Exp
