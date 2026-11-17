import Risch.Spec.Tower.Steps

/-!
# The integrator's transcendental core (S1), M3: the drivers' trees

The decision trees of the remaining P11b bodies the drivers `drvs` run at a level
(`Risch/P11b/Exec.lean`): weak normalization `viaWeak` with `paramPrimX` (a log level) and
`paramExpX0`/`paramExpX` (an exp level, with `sdStage`/`bdStage`), and `logDeriv3`'s steps. Each
tree is the body's computation verbatim, asking where the body calls its callbacks, in its order;
its refinement lemma (ADR 0034 D7) says that for EVERY strategy σ whose primitives answer as the
callbacks, the tree evaluates to the body.

The `pld` leaf (`orc T' η α`) is asked as `LQ.pld η α` one level down: a passed-through leaf reads
as `undecided` (`pldRet`), as the bodies treat an oracle's `undecided`.

ADR 0036 (signed off by the lead 2026-11-16), M3; amendment B (§13).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

universe u

variable {Q R : Type}

/-! ## Weak normalization (`viaWeak`) and `paramPrimX` -/

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  {P : Problems} {σ : Strategy P}

/-- **`viaWeak`'s tree**: its computation verbatim, with the inner solver a tree. -/
def viaWeakProg (tp : Poly K) (q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Prog P (Option (ParamRdeAns (Frac K) m × List Q)))
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) : Prog P (Option (ParamRdeAns (Frac K) m × List Q)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  let qf : Frac K := Run.ofP q
  if qf = 0 then .ret none else
  if q = 1 then solve f g else
  (solve (f - (qf)′ / qf) (fun i => qf * g i)).bind fun o => .ret <|
  match o with
  | none => none
  | some (a, qs) =>
    let ans : ParamRdeAns (Frac K) m := ⟨a.r, fun j => a.f j / qf, a.s, a.A, fun l => a.W l / qf⟩
    if ansCheckX f g ans then some (ans, qs) else none

omit [CharZero K] [ToRat K] in
/-- **Refinement of `viaWeak`**, for every strategy whose inner tree evaluates to the solver. -/
theorem viaWeakProg_eval (tp q : Poly K)
    (solveP : Frac K → {m : ℕ} → (Fin m → Frac K) → Prog P (Option (ParamRdeAns (Frac K) m × List Q)))
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hs : ∀ (f : Frac K) {m : ℕ} (g : Fin m → Frac K), (solveP f g).eval σ = solve f g)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) :
    (viaWeakProg tp q solveP f g).eval σ = viaWeak tp q solve f g := by
  simp only [viaWeakProg, viaWeak, eval_ite, Prog.eval_bind, eval_ret, hs]
  split_ifs <;> try rfl
  split <;> rename_i heq <;> simp only [heq]

variable (askB : AskB K P Q) (askLi : AskLi K P Q) (askLd : AskLd K P Q)
  {below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)}
  {li : K → K → Option (LIAnswer K × List Q)} {ld : K → Option (LogDerivAns K × List Q)}

/-- **`paramPrimX`'s tree**: weak normalization, then `paramPrimX0`'s tree. -/
def paramPrimXProg [FastResultant K] (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) :
    Prog P (Option (ParamRdeAns (Frac K) m × List Q)) :=
  let tp : Poly K := CPolynomial.C η₀
  let q := (weakNormWitG tp (splitWit tp) f).1
  viaWeakProg tp q (fun f' _ g' => paramPrimX0Prog askB askLi askLd η₀ f' g') f g

/-- **Refinement of `paramPrimX`**, for every strategy whose primitives answer as `li`, `ld` and
`below`. -/
theorem paramPrimXProg_eval [FastResultant K] (hb : AsksBelow askB σ below)
    (hl : AsksLi askLi σ li) (hd : AsksLd askLd σ ld) (η₀ : K) {m : ℕ} (f : Frac K)
    (g : Fin m → Frac K) :
    (paramPrimXProg askB askLi askLd η₀ f g).eval σ = paramPrimX η₀ li ld below f g :=
  viaWeakProg_eval _ _ _ _ (fun f' _ g' => paramPrimX0Prog_eval askB askLi askLd hb hl hd η₀ f' g')
    f g

end Generic

/-! ## An exp level: `sdStage`, `bdStage`, `paramExpX0`, `paramExpX`

These bodies call the leaf oracle only as `orc T'`. Their `E` forms take that function (`elem`)
as the callback; each body is its `E` form at `orc T'` by `rfl`. -/

section Exp

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n) {P : Problems} {σ : Strategy P}

/-- The `pld` leaf one level down as a tree primitive. -/
abbrev AskPld (n : ℕ) (P : Problems) : Type 1 :=
  ∀ {R : Type}, Lvl n → Lvl n → (ExpLogDerivAns (Lvl n) → Prog P R) → Prog P R

/-- `askPld` continues with `elem`'s answer under σ. -/
def AsksPld (askPld : AskPld n P) (σ : Strategy P) (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) :
    Prop :=
  ∀ {R : Type} (η α : Lvl n) (k : ExpLogDerivAns (Lvl n) → Prog P R),
    (askPld η α k).eval σ = (k (elem η α)).eval σ

/-- `sdStage` with the oracle at `T'` as a callback. -/
def sdStageE (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) {m : ℕ} (F : ExpND n m) :
    Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match F.alphaSD with
  | some α =>
    match elem (T'.D b0) α with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (min F.n0 s, []) else none
    | .no => some (F.n0, [])
    | .undecided => some (F.n0, [askAt T' b0 α .pSpecialDenom F.n0])
  | none => some (F.n0, [])

theorem sdStage_eq (orc : ElemOracleFam) {m : ℕ} (F : ExpND n m) :
    sdStage orc T' b0 F = sdStageE T' b0 (orc T') F := rfl

/-- `bdStage` with the oracle at `T'` as a callback. -/
def bdStageE (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) {m : ℕ} (E : ExpBD n m) :
    Option (ℤ × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match E.alphaDB with
  | some α =>
    match elem (T'.D b0) α with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (max E.nD0 s, []) else none
    | .no => some (E.nD0, [])
    | .undecided => some (E.nD0, [askAt T' b0 α .pDegreeBound E.nD0])
  | none => some (E.nD0, [])

theorem bdStage_eq (orc : ElemOracleFam) {m : ℕ} (E : ExpBD n m) :
    bdStage orc T' b0 E = bdStageE T' b0 (orc T') E := rfl

/-- `paramExpX0` with the oracle at `T'` as a callback. -/
def paramExpX0E (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  match expND T' b0 f g with
  | none => none
  | some F =>
  match sdStageE T' b0 elem F with
  | none => none
  | some (nS, qs₁) =>
  let E := expBD T' b0 F nS
  match bdStageE T' b0 elem E with
  | none => none
  | some (nD, qs₂) =>
  letI : Differential (Lvl n) := ⟨T'.D⟩
  (coreG .exp (T'.D b0) below (ofL f) (fun i => ofL (g i)) ⟨E.A, E.B, E.Gs, E.H, nD.toNat⟩).map
    fun r => (r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.lift (.exp b0)))

theorem paramExpX0_eq (orc : ElemOracleFam) (below : BelowP T') {m : ℕ} (f : Lvl (n + 1))
    (g : Fin m → Lvl (n + 1)) :
    paramExpX0 orc T' b0 below f g = paramExpX0E T' b0 (orc T') below f g := rfl

/-- `paramExpX` with the oracle at `T'` as a callback. -/
def paramExpXE (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (below : BelowP T')
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let q := (weakNormWit η₀ (ofL f)).1
  viaWeak (CPolynomial.C η₀ * CPolynomial.X) q
    (fun f' _ g' => paramExpX0E T' b0 elem below (toL f') (fun i => toL (g' i))) (ofL f)
    (fun i => ofL (g i))

theorem paramExpX_eq (orc : ElemOracleFam) (below : BelowP T') {m : ℕ} (f : Lvl (n + 1))
    (g : Fin m → Lvl (n + 1)) :
    paramExpX orc T' b0 below f g = paramExpXE T' b0 (orc T') below f g := rfl

variable (askPld : AskPld n P) {elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)}

/-- **`sdStage`'s tree**: the p.221 question `pld (Db₀) α` where `sdStage` asks the oracle. -/
def sdStageProg {m : ℕ} (F : ExpND n m) : Prog P (Option (ℤ × List (PLDQ (T'.snoc (.exp b0))))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match F.alphaSD with
  | some α => askPld (T'.D b0) α fun a => .ret <|
    match a with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (min F.n0 s, []) else none
    | .no => some (F.n0, [])
    | .undecided => some (F.n0, [askAt T' b0 α .pSpecialDenom F.n0])
  | none => .ret (some (F.n0, []))

theorem sdStageProg_eval (hp : AsksPld askPld σ elem) {m : ℕ} (F : ExpND n m) :
    (sdStageProg T' b0 askPld F).eval σ = sdStageE T' b0 elem F := by
  unfold sdStageProg sdStageE
  split
  · rw [hp]; rfl
  · rfl

/-- **`bdStage`'s tree**: the p.229 question `pld (Db₀) α` where `bdStage` asks the oracle. -/
def bdStageProg {m : ℕ} (E : ExpBD n m) : Prog P (Option (ℤ × List (PLDQ (T'.snoc (.exp b0))))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  match E.alphaDB with
  | some α => askPld (T'.D b0) α fun a => .ret <|
    match a with
    | .yes s z => if yesOkX (T'.D b0) α (.yes s z) then some (max E.nD0 s, []) else none
    | .no => some (E.nD0, [])
    | .undecided => some (E.nD0, [askAt T' b0 α .pDegreeBound E.nD0])
  | none => .ret (some (E.nD0, []))

theorem bdStageProg_eval (hp : AsksPld askPld σ elem) {m : ℕ} (E : ExpBD n m) :
    (bdStageProg T' b0 askPld E).eval σ = bdStageE T' b0 elem E := by
  unfold bdStageProg bdStageE
  split
  · rw [hp]; rfl
  · rfl

variable (askB : AskB (Lvl n) P (PLDQ T')) {below : BelowP T'}

/-- **`paramExpX0`'s tree**: `expND`, `sdStage`'s tree, `expBD`, `bdStage`'s tree, then `coreG`'s
tree, in `paramExpX0`'s order. -/
def paramExpX0Prog {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Prog P (Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0))))) :=
  match expND T' b0 f g with
  | none => .ret none
  | some F =>
  (sdStageProg T' b0 askPld F).bind fun o1 =>
  match o1 with
  | none => .ret none
  | some (nS, qs₁) =>
  let E := expBD T' b0 F nS
  (bdStageProg T' b0 askPld E).bind fun o2 =>
  match o2 with
  | none => .ret none
  | some (nD, qs₂) =>
  letI : Differential (Lvl n) := ⟨T'.D⟩
  (coreGProg askB .exp (T'.D b0) (ofL f) (fun i => ofL (g i)) ⟨E.A, E.B, E.Gs, E.H, nD.toNat⟩).bind
    fun r => .ret (r.map fun r => (r.1, qs₁ ++ qs₂ ++ r.2.map (PLDQ.lift (.exp b0))))

/-- **Refinement of `paramExpX0`**, for every strategy whose primitives answer as the oracle at
`T'` and `below`. -/
theorem paramExpX0Prog_eval (hp : AsksPld askPld σ elem)
    (hb : letI : Differential (Lvl n) := ⟨T'.D⟩; AsksBelow askB σ below)
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    (paramExpX0Prog T' b0 askPld askB f g).eval σ = paramExpX0E T' b0 elem below f g := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold paramExpX0Prog paramExpX0E
  split
  · rfl
  · simp only [Prog.eval_bind, sdStageProg_eval T' b0 askPld hp]
    split
    · rfl
    · simp only [Prog.eval_bind, bdStageProg_eval T' b0 askPld hp]
      split
      · rfl
      · simp only [Prog.eval_bind, coreGProg_eval askB hb, eval_ret]

/-- **`paramExpX`'s tree**: weak normalization, then `paramExpX0`'s tree. -/
def paramExpXProg {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Prog P (Option (ParamRdeAns (Frac (Lvl n)) m × List (PLDQ (T'.snoc (.exp b0))))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let q := (weakNormWit η₀ (ofL f)).1
  viaWeakProg (CPolynomial.C η₀ * CPolynomial.X) q
    (fun f' _ g' => paramExpX0Prog T' b0 askPld askB (toL f') (fun i => toL (g' i))) (ofL f)
    (fun i => ofL (g i))

theorem paramExpXProg_eval (hp : AsksPld askPld σ elem)
    (hb : letI : Differential (Lvl n) := ⟨T'.D⟩; AsksBelow askB σ below)
    {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    (paramExpXProg T' b0 askPld askB f g).eval σ = paramExpXE T' b0 elem below f g := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  exact viaWeakProg_eval _ _ _ _
    (fun f' _ g' => paramExpX0Prog_eval T' b0 askPld askB hp hb (toL f') (fun i => toL (g' i))) _ _

end Exp

/-! ## `logDeriv3`'s steps

`logDeriv3` recurses on the tower; a level's tree asks the level below. Its two steps take the
recursive call (a log step: `ld` one level down) or the oracle at `T'` (an exp step: `pld`) as a
callback; `logDeriv3` at `T'.snoc s` is its step at the callback `logDeriv3 orc T'` (resp. `orc T'`),
by `rfl`. -/

section LogDeriv

variable {n : ℕ} (T' : Tower n) {P : Problems} {σ : Strategy P}

/-- `logDeriv3`'s log step, with the level below's `ld` as a callback. -/
def ldLogStep (u : Lvl n) (hu : u ≠ 0) (ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T')))
    (α : Lvl (n + 1)) : Option (LogDerivAns (Lvl (n + 1)) × List (PLDQ (T'.snoc (.log u hu)))) :=
  match stripL T' (CPolynomial.C (T'.D u / u)) α with
  | some (some (z₁, r)) =>
    if r.natDegree ≠ 0 then some (.no, []) else
    match ld (r.coeff 0) with
    | some (.yes z₀, _) =>
      let z : Lvl (n + 1) := toL (Frac.C z₀ * z₁)
      if z ≠ 0 ∧ α = (T'.snoc (.log u hu)).D z / z then some (.yes z, []) else none
    | some (.no, qs) => some (.no, qs.map (PLDQ.lift (.log u hu)))
    | none => none
  | some none => some (.no, [])
  | none => none

theorem logDeriv3_log (orc : ElemOracleFam) (u : Lvl n) (hu : u ≠ 0) (α : Lvl (n + 1)) :
    logDeriv3 orc (T'.snoc (.log u hu)) α = ldLogStep T' u hu (logDeriv3 orc T') α := rfl

/-- `logDeriv3`'s exp step, with the oracle at `T'` as a callback. -/
def ldExpStep (b0 : Lvl n) (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (α : Lvl (n + 1)) :
    Option (LogDerivAns (Lvl (n + 1)) × List (PLDQ (T'.snoc (.exp b0)))) :=
  match stripL T' (CPolynomial.C (T'.D b0) * CPolynomial.X) α with
  | some (some (z₁, r)) =>
    if r.natDegree ≠ 0 then some (.no, []) else
    let α₀ := r.coeff 0
    match elem (T'.D b0) α₀ with
    | .yes s w =>
      let z : Lvl (n + 1) := toL (Frac.C w * Frac.X ^ s * z₁)
      if z ≠ 0 ∧ α = (T'.snoc (.exp b0)).D z / z then some (.yes z, []) else none
    | .no => some (.no, [])
    | .undecided => some (.no, [askAt T' b0 α₀ .logDeriv 0])
  | some none => some (.no, [])
  | none => none

theorem logDeriv3_exp (orc : ElemOracleFam) (b0 : Lvl n) (α : Lvl (n + 1)) :
    logDeriv3 orc (T'.snoc (.exp b0)) α = ldExpStep T' b0 (orc T') α := rfl

/-- **`logDeriv3`'s log-step tree**: `ld (r₀)` one level down where the step recurses. -/
def ldLogProg (u : Lvl n) (hu : u ≠ 0) (askLd : AskLd (Lvl n) P (PLDQ T')) (α : Lvl (n + 1)) :
    Prog P (Option (LogDerivAns (Lvl (n + 1)) × List (PLDQ (T'.snoc (.log u hu))))) :=
  match stripL T' (CPolynomial.C (T'.D u / u)) α with
  | some (some (z₁, r)) =>
    if r.natDegree ≠ 0 then .ret (some (.no, [])) else
    askLd (r.coeff 0) fun o => .ret <|
    match o with
    | some (.yes z₀, _) =>
      let z : Lvl (n + 1) := toL (Frac.C z₀ * z₁)
      if z ≠ 0 ∧ α = (T'.snoc (.log u hu)).D z / z then some (.yes z, []) else none
    | some (.no, qs) => some (.no, qs.map (PLDQ.lift (.log u hu)))
    | none => none
  | some none => .ret (some (.no, []))
  | none => .ret none

theorem ldLogProg_eval (u : Lvl n) (hu : u ≠ 0) (askLd : AskLd (Lvl n) P (PLDQ T'))
    {ld : Lvl n → Option (LogDerivAns (Lvl n) × List (PLDQ T'))} (hd : AsksLd askLd σ ld)
    (α : Lvl (n + 1)) : (ldLogProg T' u hu askLd α).eval σ = ldLogStep T' u hu ld α := by
  unfold ldLogProg ldLogStep
  split
  · split_ifs
    · rfl
    · rw [hd]
      rcases ld _ with _ | ⟨_ | _, _⟩ <;> rfl
  · rfl
  · rfl

/-- **`logDeriv3`'s exp-step tree**: the `.logDeriv` question `pld (Db₀) α₀` where the step asks the
oracle. -/
def ldExpProg (b0 : Lvl n) (askPld : AskPld n P) (α : Lvl (n + 1)) :
    Prog P (Option (LogDerivAns (Lvl (n + 1)) × List (PLDQ (T'.snoc (.exp b0))))) :=
  match stripL T' (CPolynomial.C (T'.D b0) * CPolynomial.X) α with
  | some (some (z₁, r)) =>
    if r.natDegree ≠ 0 then .ret (some (.no, [])) else
    let α₀ := r.coeff 0
    askPld (T'.D b0) α₀ fun a => .ret <|
    match a with
    | .yes s w =>
      let z : Lvl (n + 1) := toL (Frac.C w * Frac.X ^ s * z₁)
      if z ≠ 0 ∧ α = (T'.snoc (.exp b0)).D z / z then some (.yes z, []) else none
    | .no => some (.no, [])
    | .undecided => some (.no, [askAt T' b0 α₀ .logDeriv 0])
  | some none => .ret (some (.no, []))
  | none => .ret none

theorem ldExpProg_eval (b0 : Lvl n) (askPld : AskPld n P)
    {elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)} (hp : AsksPld askPld σ elem)
    (α : Lvl (n + 1)) : (ldExpProg T' b0 askPld α).eval σ = ldExpStep T' b0 elem α := by
  unfold ldExpProg ldExpStep
  split
  · split_ifs
    · rfl
    · rw [hp]
      split <;> rename_i heq <;> simp only [heq, eval_ret]
  · rfl
  · rfl

end LogDeriv

/-! ## At a tower level: the `pld` leaf, and the refinements -/

section Tower

variable {n : ℕ} (T' : Tower n)

/-- The answer to a `pld` leaf as the bodies' oracle returns it: the strategy's answer, `undecided`
when passed through. -/
def pldRet : Option (ExpLogDerivAns (Lvl n)) → ExpLogDerivAns (Lvl n)
  | some a => a
  | none => .undecided

/-- The oracle at `T'` built from a strategy. -/
def pldOf (σ : Strategy (levelClass.{u} T')) : Lvl n → Lvl n → ExpLogDerivAns (Lvl n) :=
  fun η α => pldRet (σ (LQ.pld η α))

/-- Ask `pld η α`. -/
def askPldT (η α : Lvl n) (k : ExpLogDerivAns (Lvl n) → Prog (levelClass.{u} T') R) :
    Prog (levelClass.{u} T') R :=
  .ask (LQ.pld η α) fun o => k (pldRet o)

theorem askPldT_asksPld (σ : Strategy (levelClass.{u} T')) :
    AsksPld (fun {_} => askPldT.{u} T') σ (pldOf T' σ) := fun _ _ _ => rfl

/-- **`paramPrimX`'s refinement at a tower level** (ADR 0034 D7): under EVERY strategy σ of the
level below, its tree (asking `li`, `ld` and `prde`) evaluates to `paramPrimX` with the callbacks
built from σ. -/
theorem paramPrimXProg_refines (η₀ : Lvl n) {m : ℕ} (f : Frac (Lvl n)) (g : Fin m → Frac (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    Refines (paramPrimXProg (Q := Q) (fun {_} => askPrde T') (fun {_} => askLiT T')
        (fun {_} => askLdT T') η₀ f g)
      (fun σ => paramPrimX η₀ (liOf T' σ) (ldOf T' σ) (belowOf T' σ) f g) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  fun σ _ _ => paramPrimXProg_eval (fun {_} => askPrde T') (fun {_} => askLiT T')
    (fun {_} => askLdT T') (li := liOf T' σ) (ld := ldOf T' σ) (askPrde_asksBelow T' σ)
    (fun _ _ _ => rfl) (fun _ _ => rfl) η₀ f g

/-- **`paramExpX`'s refinement at a tower level**: under EVERY strategy σ, its tree (asking `pld`
and `prde`) evaluates to `paramExpX` with the oracle at `T'` and `below` built from σ. -/
theorem paramExpXProg_refines (b0 : Lvl n) {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Refines (paramExpXProg T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g)
      (fun σ => paramExpXE T' b0 (pldOf T' σ) (belowOf T' σ) f g) :=
  fun σ _ _ => paramExpXProg_eval T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T')
    (askPldT_asksPld T' σ) (letI : Differential (Lvl n) := ⟨T'.D⟩; askPrde_asksBelow T' σ) f g

theorem paramExpX0Prog_refines (b0 : Lvl n) {m : ℕ} (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) :
    Refines (paramExpX0Prog T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T') f g)
      (fun σ => paramExpX0E T' b0 (pldOf T' σ) (belowOf T' σ) f g) :=
  fun σ _ _ => paramExpX0Prog_eval T' b0 (fun {_} => askPldT T') (fun {_} => askPrde T')
    (askPldT_asksPld T' σ) (letI : Differential (Lvl n) := ⟨T'.D⟩; askPrde_asksBelow T' σ) f g

/-- **`logDeriv3`'s log step, refined**: under EVERY strategy σ, the tree asking `ld` evaluates to
the step with `ld` built from σ. -/
theorem ldLogProg_refines (u : Lvl n) (hu : u ≠ 0) (α : Lvl (n + 1)) :
    Refines (ldLogProg T' u hu (fun {_} => askLdT T') α)
      (fun σ => ldLogStep T' u hu (ldOf T' σ) α) :=
  fun _ _ _ => ldLogProg_eval T' u hu (fun {_} => askLdT T') (fun _ _ => rfl) α

/-- **`logDeriv3`'s exp step, refined**: under EVERY strategy σ, the tree asking `pld` evaluates to
the step with the oracle at `T'` built from σ. -/
theorem ldExpProg_refines (b0 : Lvl n) (α : Lvl (n + 1)) :
    Refines (ldExpProg T' b0 (fun {_} => askPldT T') α)
      (fun σ => ldExpStep T' b0 (pldOf T' σ) α) :=
  fun σ _ _ => ldExpProg_eval T' b0 (fun {_} => askPldT T') (askPldT_asksPld T' σ) α

end Tower

end Risch.S1
