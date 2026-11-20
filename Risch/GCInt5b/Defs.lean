import Risch.GCInt5.Defs
import Risch.Run.RootSum

/-!
# GI5b (ADR 0043): definitions D1–D4

Signed off by the lead as ADR 0043 draft v2 (2026-11-20); the text is Appendix A's, verbatim (the
statements are in later files). GI5b is a **wrapper** around ADR 0035's `rischGC5` (the lead's Q4)
that acts only on GI5a's `residuesIrrational` refusal.

* **GI5b-D1, the certificate language.** A root term `(R, s, t, e, u, u⁻¹)` stands for
  `(1/e)·Σ_{α : R(α)=0} α·log u(α)` (implicit root sums, Q1; coefficients `z/e` only, Q6), with
  `R ∈ ℚ[z]` squarefree by the Bézout pair `s·R + t·R′ = 1` (Q5), and `u ∈ FF C ⊗ ℚ[z]/(R)` given by
  basis coordinates over `ℚ[x][z]` (`ZX`). The run checks `u·u⁻¹ = δδ'` modulo `R` (`checkRoot`),
  computes the trace `Tr_{ℚ[z]/R}(z·u′/u)/e` over `ℚ` (`ldTrace`), and the remainder `remGB` stays
  over `ℚ`, so ADR 0032's run decides it. The remainder's residues are read by a second residue
  witness (`remZero`, Q2(c)).
* **GI5b-D2:** `GCert5b`, `GRefuse5b`, `GResult5b`, `IsIntegral`, `IsNotElementary`.
* **GI5b-D3, the run `rischGC5b`** (a provenance body).
* **GI5b-D4, the meaning:** `rootsZ`, `GReal.vz`, `GReal.uValZ`, `GReal.eValZ`, `GReal.rootPart`,
  `GResult5b.Holds`, `GResult5b.logPartVal`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

/-! ## GI5b-D1: arithmetic over `ℚ[x][z]/(R)` -/

/-- Polynomials in `z` with coefficients in `ℚ[x]` (index `i` is the coefficient of `zⁱ`). -/
abbrev ZX := List PQ

/-- The coefficient of `zⁱ` (`0` beyond the list). -/
def rzGet (a : ZX) (i : ℕ) : PQ := a.getD i 0

def rzAdd (a b : ZX) : ZX := (List.range (max a.length b.length)).map fun i => rzGet a i + rzGet b i

def rzMul (a b : ZX) : ZX :=
  (List.range (a.length + b.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => rzGet a i * rzGet b (k - i)).sum

/-- One reduction step: remove the `zᵏ` term (`k ≥ deg R`) with `R`'s monic multiple. -/
def rzStep (R : PQ) (a : ZX) (k : ℕ) : ZX :=
  let d := R.natDegree
  let c := rzGet a k
  (List.range (max a.length (k + 1))).map fun i =>
    if k - d ≤ i ∧ i ≤ k then rzGet a i - pC (R.coeff (i - (k - d)) / R.leadingCoeff) * c
    else rzGet a i

/-- **GI5b-D1.** Reduction modulo `R ∈ ℚ[z]`, to the canonical form of exactly `deg R`
coefficients (so trailing zeros and unreduced encodings compare equal). `[]` when `deg R = 0`. -/
def rzRed (R : PQ) (a : ZX) : ZX :=
  let d := R.natDegree
  if d = 0 then [] else
  let a' := ((List.range a.length).reverse.filter (d ≤ ·)).foldl (rzStep R) a
  (List.range d).map (rzGet a')

/-- Basis coordinates over `ℚ[x][z]` (one `ZX` per basis element). -/
def rzL (u : List ZX) (k : ℕ) : ZX := u.getD k []

/-- **GI5b-D1.** Coordinates of a product (structure constants of the checked basis, as ADR 0029's
`prodCoords`), reduced modulo `R`. -/
def prodZ (n : ℕ) (mc : MaxCert) (R : PQ) (u v : List ZX) : List ZX :=
  (List.range n).map fun k => rzRed R ((((List.range n).flatMap fun i => (List.range n).map fun j =>
    (rzMul (rzL u i) (rzL v j)).map (· * m3 mc i j k))).foldl rzAdd [])

/-- **GI5b-D1. A root term** `(1/e)·Σ_{α : R(α)=0} α·log u(α)`: `R` with its Bézout pair
`s·R + t·R′ = 1` (squarefree), `e ≠ 0`, and `u = δₐ⁻¹ Σ uₖ bₖ`, `u⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` over
`ℚ[x][z]/(R)` (denominators over the listed fibres). Witnesses only (rule 9c). -/
structure RootTerm where
  R : PQ
  s : PQ
  t : PQ
  e : ℚ
  u : List ZX
  aexp : List ℕ
  u' : List ZX
  aexp' : List ℕ
deriving Inhabited

/-- **GI5b-D1. The root term's check (in the run):** `deg R ≥ 1`, `e ≠ 0`, the Bézout pair, the
shapes, and the product `u·u⁻¹ = δδ'` coordinatewise modulo `R` (as GI5a's `checkInv`). -/
def checkRoot (C : Curve) (c : GCert) (rt : RootTerm) : Bool :=
  let n := C.n
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps rt.aexp
  let δ' := piPow ps rt.aexp'
  checkSupp C c.B c.mc c.Bi c.mci c.s &&
  decide (1 ≤ rt.R.natDegree) && rt.e != 0 &&
  rt.s * rt.R + rt.t * CPolynomial.derivative rt.R == 1 &&
  rt.u.length == n && rt.u'.length == n && rt.aexp.length == ps.length &&
  rt.aexp'.length == ps.length &&
  (List.range n).all fun k =>
    rzL (prodZ n c.mc rt.R rt.u rt.u') k == rzRed rt.R [lget c.mc.one k * (δ * δ')]

/-- **GI5b-D1.** `u′/u` over `ℚ[x][z]/(R)`: `u′` by the derivative matrix, one `z`-power at a time
(`z` is a constant), times `u⁻¹` (`prodZ`); coordinates over `δ²·E·δ'`. -/
def ldZ (n : ℕ) (c : GCert) (rt : RootTerm) : List ZX × PQ :=
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps rt.aexp
  let δ' := piPow ps rt.aexp'
  let m := (rt.u.map List.length).foldl max 0
  let du : List ZX := (List.range n).map fun k => (List.range m).map fun i =>
    dcoord n c.dw ⟨(List.range n).map (fun j => rzGet (rzL rt.u j) i), δ⟩ k
  (prodZ n c.mc rt.R du rt.u', δ * δ * c.dw.E * δ')

/-- **GI5b-D1.** `Tr_{ℚ[z]/(R)}(z·a)` coefficientwise in `x`: reduce `z·a` modulo `R` and pair its
coefficients with the power sums `p₀ … p_{d−1}` of `R` (`Risch.Run.powerSumsC`). -/
def trZ (R : PQ) (a : ZX) : PQ :=
  let b := rzRed R (0 :: a)
  let p := Risch.Run.powerSumsC R
  ((List.range R.natDegree).map fun i => pC (p.getD i 0) * rzGet b i).sum

/-- **GI5b-D1.** The root term's contribution `(1/e)·Tr(z·u′/u)` in G1's basis, over `ℚ`. -/
def ldTrace (n : ℕ) (c : GCert) (rt : RootTerm) : BElt :=
  let nd := ldZ n c rt
  ⟨(List.range n).map fun k => pC (1 / rt.e) * trZ rt.R (rzL nd.1 k), nd.2⟩

/-- **GI5b-D1. The remainder** `g₁ = g − Σ a·u′/u − Σ (1/e)·Tr(z·u′/u)`, computed by the run (rule
9c), over `ℚ`. -/
def remGB (n : ℕ) (c : GCert) (ts : List LogTerm) (rts : List RootTerm) : BElt :=
  rts.foldl (fun g rt => bsub n g (ldTrace n c rt) 1) (remG n c ts)

/-- **GI5b-D1. The remainder's residues vanish** (Q2(c)): the remainder's Hermite check passes and
the second residue witness reads `0` (mod `μ`) at every listed place. -/
def remZero (C : Curve) (c₁ : GCert) (rw : ResW) : Bool :=
  checkHerm C c₁.B c₁.dw c₁.g c₁.hw &&
  match readRes C c₁ rw with
  | none => false
  | some v => c₁.s.idx.all fun A => nred (c₁.s.placeAt A).μ (v.at A) == 0

/-! ## GI5b-D2: the certificate and the answers -/

/-- **GI5b-D2. The certificate** (witnesses only): GI5a's certificate (its run goes first), the root
terms, the remainder's witnesses for ADR 0032's run, and the remainder's residue witness. -/
structure GCert5b where
  c5 : GCert5
  rts : List RootTerm
  rem : RemW
  rw2 : ResW
deriving Inhabited

/-- **GI5b-D2. Refusals.** `logPartUnproved A v`: the log part is not certified complete; `A` is
GI5a's first irrational place and `v` the residues the run reads (computed; no minimal polynomial,
Q8). `remainder r`: the remainder's residues read `0` (the log part is complete) and ADR 0032's run
refuses the remainder with `r`. -/
inductive GRefuse5b where
  | logPartUnproved (A : Bool × ℕ × ℕ) (v : RVals PQ)
  | remainder (r : GRefuse)
deriving Inhabited

/-- **GI5b-D2. Answers.** `gi5a r`: GI5a's result, passed through. `integral c ts rts`: the
antiderivative `antider c + Σ a·log u + Σ (1/e)·Σ_α α·log u(α)`. -/
inductive GResult5b (inp : GInput) where
  | gi5a (r : GResult5 inp)
  | integral (c : GCert) (ts : List (ℚ × PCert)) (rts : List RootTerm)
  | notElementary (c : GCert) (ts : List (ℚ × PCert)) (rts : List RootTerm)
  | refused (r : GRefuse5b)
deriving Inhabited

/-- An `integral` answer (GI5a's or GI5b's). -/
def GResult5b.IsIntegral {inp : GInput} : GResult5b inp → Prop
  | .gi5a (.integral _ _) => True
  | .integral _ _ _ => True
  | _ => False

/-- A `notElementary` answer (GI5a's or GI5b's). -/
def GResult5b.IsNotElementary {inp : GInput} : GResult5b inp → Prop
  | .gi5a (.notElementary _ _) => True
  | .notElementary _ _ _ => True
  | _ => False

/-! ## GI5b-D3: the run -/

/-- **GI5b-D3. The run** (a provenance body, rule 9c). GI5a's run on `c5`; every result other than
`residuesIrrational` is passed through. On `residuesIrrational A`: re-read the residues (computed),
check every GI5a log term's inverse and every root term, compute the remainder `g₁` over `ℚ`, and
run ADR 0032's run on it. Its `integral`/`notElementary` are the answers. On its refusal `r'`:
`remainder r'` if the remainder's residues read `0` (`remZero`), else `logPartUnproved A v`. -/
def rischGC5b (prod : GInput → GCert5b) (inp : GInput) : GResult5b inp :=
  let cb := prod inp
  let c := cb.c5.base
  let n := inp.C.n
  match rischGC5 (fun _ => cb.c5) inp with
  | .refused (.residuesIrrational A) =>
    match readRes inp.C c cb.c5.rw with
    | none => .gi5a (.refused (.residuesIrrational A))
    | some v =>
      let unproved : GResult5b inp := .refused (.logPartUnproved A v)
      if !(cb.c5.logs.all fun t => checkInv inp.C c t.pc) ||
          !(cb.rts.all fun rt => checkRoot inp.C c rt) then unproved
      else
        let g₁ := remGB n c cb.c5.logs cb.rts
        let c₁ := c.withRem g₁ cb.rem
        match rischGC (fun _ => c₁) (toInput inp.C c.B g₁) with
        | .integral c' => .integral c' (cb.c5.logs.map LogTerm.out) cb.rts
        | .notElementary c' => .notElementary c' (cb.c5.logs.map LogTerm.out) cb.rts
        | .refused r' => if remZero inp.C c₁ cb.rw2 then .refused (.remainder r') else unproved
  | r => .gi5a r

/-! ## GI5b-D4: meaning -/

open Classical in
/-- **GI5b-D4.** The distinct roots of `R` in `Ck`. -/
noncomputable def rootsZ (Ck : Type u) [Field Ck] [CharZero Ck] (R : PQ) : Finset Ck :=
  ((CPolynomial.toPoly R).map (algebraMap ℚ Ck)).roots.toFinset

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **GI5b-D4.** `Σ aᵢ(x)·αⁱ` in `L`, for `a ∈ ℚ[x][z]` at `z = α`. -/
noncomputable def GReal.vz (R : GReal inp Ck L) (a : ZX) (α : Ck) : L :=
  ∑ i ∈ Finset.range a.length, R.vx (rzGet a i) * algebraMap Ck L α ^ i

/-- **GI5b-D4.** An element with coordinates over `ℚ[x][z]` and denominator `d`, at `z = α`. -/
noncomputable def GReal.eValZ (R : GReal inp Ck L) (B : OrderBasis) (e : List ZX × PQ) (α : Ck) :
    L :=
  (∑ k ∈ Finset.range inp.C.n, R.vz (rzL e.1 k) α * R.bL B k) / R.vx e.2

/-- **GI5b-D4.** `u(α)` in `L`. -/
noncomputable def GReal.uValZ (R : GReal inp Ck L) (B : OrderBasis) (s : WSupp) (rt : RootTerm)
    (α : Ck) : L :=
  R.eValZ B (rt.u, piPow (s.fins.map (·.π)) rt.aexp) α

/-- **GI5b-D4. A root term's value** `(1/e)·Σ_{α ∈ roots R} α·u(α)′/u(α)` in `L`. -/
noncomputable def GReal.rootPart (R : GReal inp Ck L) (c : GCert) (rt : RootTerm) : L :=
  (algebraMap ℚ L rt.e)⁻¹ * ∑ α ∈ rootsZ Ck rt.R,
    algebraMap Ck L α * Differential.logDeriv (R.uValZ c.B c.s rt α)

/-- **GI5b-D4. What an answer means.** `gi5a r`: GI5a's meaning. `integral c ts rts`: every `u ≠ 0`,
every `u(α) ≠ 0` at every root, and `g = (antider c)′ + Σ a·u′/u + Σ rootPart` (F3).
`notElementary`: no elementary integral, new constants allowed. Refusals claim nothing. -/
def GResult5b.Holds (R : GReal inp Ck L) : GResult5b inp → Prop
  | .gi5a r => r.Holds R
  | .integral c ts rts =>
      (∀ t ∈ ts, R.uVal c.B c.s t.2 ≠ 0) ∧
      (∀ rt ∈ rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B c.s rt α ≠ 0) ∧
      R.gVal = (R.antider c)′ + R.logPart c ts + (rts.map (R.rootPart c)).sum
  | .notElementary _ _ _ => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-- **GI5b-D4. The log part of an answer** (for S9): GI5a's `Σ a·u′/u` for its `integral`, GI5b's
`Σ a·u′/u + Σ rootPart` for its own; `0` for every other result. -/
noncomputable def GResult5b.logPartVal (R : GReal inp Ck L) : GResult5b inp → L
  | .gi5a (.integral c ts) => R.logPart c ts
  | .integral c ts rts => R.logPart c ts + (rts.map (R.rootPart c)).sum
  | _ => 0

end Risch.GCInt
