import Risch.Spec.Tower.Drivers
import Risch.Spec.Tower.Interface

/-!
# The integrator's transcendental core (S1), M3: P11a's exp-level RDE trees (amendment C)

The decision trees of P11a's callback-taking bodies at an exp level (`Risch/Exp/{Cancel,Driver}.lean`):
the cancellation stages `cancelExpLoopX`, `cancelExpStageX`, `intExpX`, `cancelExpZeroX`, SPDE's
loop `spdeLoop` with a tree for its terminal stage, the RDE `rdeExp`, the in-field derivative
`derivExp`, and the run's exp step `stepExpUWith` (`stepExpR`'s tree asking `rdeE`). Each tree is the
body's computation verbatim, asking where the body calls its callbacks (`elem`, `rdeBelow`,
`derivBelow`), in its order; its refinement lemma (ADR 0034 D7) says that for EVERY strategy σ whose
primitives answer as the callbacks, the tree evaluates to the body.

At a tower level the callbacks are amendment C's questions one level down: `rdeE β γ` for
`rdeBelow`, `dv γ` for `derivBelow`, and the `pld` leaf for `elem`. A passed-through `rdeE`/`dv`
question reads as `undecided []` (`rdeERet`, `dvRet`): it claims nothing (`Pess := False`), and the
composed run cites it. At P11a's log levels, at level 0 and off P11a's class the implementations ask
nothing (`rdeELeaf`, `dvLeaf`).

ADR 0036 (signed off by the lead 2026-11-16), M3; amendment C (§14, signed off 2026-11-17).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

universe u

/-! ## A list of trees, run in order -/

section Seq

variable {P : Problems} {σ : Strategy P}

/-- Run the trees in order and collect their values (the bodies' `List.map` of a callback). -/
def seqProg {A : Type} : List (Prog P A) → Prog P (List A)
  | [] => .ret []
  | p :: ps => p.bind fun a => (seqProg ps).bind fun as => .ret (a :: as)

theorem seqProg_eval {A : Type} : ∀ ps : List (Prog P A), (seqProg ps).eval σ = ps.map (·.eval σ)
  | [] => rfl
  | p :: ps => by rw [seqProg, Prog.eval_bind, Prog.eval_bind, seqProg_eval ps]; rfl

end Seq

/-! ## The cancellation stages and SPDE's loop, generic in the field -/

section Generic

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {P : Problems} {σ : Strategy P}
  {Q : Type}

/-- **`cancelExpLoopX`'s tree.** -/
def cancelExpLoopXProg (η₀ b : K) (rdeP : K → K → Prog P (Ans3 K Q)) :
    ℕ → Poly K → ℤ → Poly K → Prog P (SolOutU (Poly K) Q)
  | 0, _, _, _ => .ret .reject
  | fuel + 1, c, n, acc =>
    if c = 0 then .ret (.sol acc) else
    if n < (c.natDegree : ℤ) then .ret .no else
    (rdeP (b + (c.natDegree : K) * η₀) c.leadingCoeff).bind fun
    | .some s =>
      if s′ + (b + (c.natDegree : K) * η₀) * s = c.leadingCoeff then
        cancelExpLoopXProg η₀ b rdeP fuel
          (c - CPolynomial.C b * (CPolynomial.C s * CPolynomial.X ^ c.natDegree) -
            dMonoX η₀ s c.natDegree)
          ((c.natDegree : ℤ) - 1) (acc + CPolynomial.C s * CPolynomial.X ^ c.natDegree)
      else .ret .reject
    | .none => .ret .no
    | .undecided qs => .ret (.undecided qs)

theorem cancelExpLoopXProg_eval (η₀ b : K) {rdeP : K → K → Prog P (Ans3 K Q)}
    {rde : K → K → Ans3 K Q} (hr : ∀ β γ, (rdeP β γ).eval σ = rde β γ) :
    ∀ fuel c n acc, (cancelExpLoopXProg η₀ b rdeP fuel c n acc).eval σ =
      cancelExpLoopX η₀ b rde fuel c n acc
  | 0, _, _, _ => rfl
  | fuel + 1, c, n, acc => by
    simp only [cancelExpLoopXProg, cancelExpLoopX, eval_ite, Prog.eval_bind, hr]
    split_ifs <;> try rfl
    cases rde (b + (c.natDegree : K) * η₀) c.leadingCoeff <;>
      simp only [eval_ite, cancelExpLoopXProg_eval η₀ b hr] <;> rfl

/-- **`cancelExpStageX`'s tree**; the `yes` branch's `intAns` is a tree, run where the stage reads
it. -/
def cancelExpStageXProg (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    (intP : Prog P (Ans3 (Poly K) Q)) (rdeP : K → K → Prog P (Ans3 K Q)) (c : Poly K) (n : ℤ) :
    Prog P (SolOutU (Poly K) Q) :=
  match ansb with
  | .yes m z =>
    if yesOkX η₀ b (.yes m z) = false then .ret .reject else
    intP.bind fun
    | .some q =>
      .ret (if (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ dPolyX η₀ q + CPolynomial.C b * q = c then .sol q
        else .reject)
    | .none => .ret .no
    | .undecided qs => .ret (.undecided qs)
  | .no => cancelExpLoopXProg η₀ b rdeP (c.natDegree + 2) c n 0
  | .undecided =>
    (cancelExpLoopXProg η₀ b rdeP (c.natDegree + 2) c n 0).bind fun o => .ret <|
    match o with
    | .no => .undecided [ask b]
    | .undecided qs => .undecided (ask b :: qs)
    | o => o

theorem cancelExpStageXProg_eval (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    {intP : Prog P (Ans3 (Poly K) Q)} {intAns : Ans3 (Poly K) Q} (hi : intP.eval σ = intAns)
    {rdeP : K → K → Prog P (Ans3 K Q)} {rde : K → K → Ans3 K Q}
    (hr : ∀ β γ, (rdeP β γ).eval σ = rde β γ) (c : Poly K) (n : ℤ) :
    (cancelExpStageXProg ask η₀ b ansb intP rdeP c n).eval σ =
      cancelExpStageX ask η₀ b ansb intAns rde c n := by
  cases ansb with
  | yes m z =>
    simp only [cancelExpStageXProg, cancelExpStageX, eval_ite, Prog.eval_bind, hi]
    split_ifs <;> try rfl
    cases intAns <;> rfl
  | no => exact cancelExpLoopXProg_eval η₀ b hr _ _ _ _
  | undecided =>
    simp only [cancelExpStageXProg, cancelExpStageX, Prog.eval_bind,
      cancelExpLoopXProg_eval η₀ b hr]
    rfl

set_option linter.unusedVariables false in
/-- **`intExpX`'s tree**: the coefficients' callbacks in order, then the body's combination. -/
def intExpXProg (η₀ b : K) (m : ℤ) (z : K) (rdeP : K → K → Prog P (Ans3 K Q))
    (derivP : K → Prog P (Ans3 K Q)) (c : Poly K) (n : ℤ) : Prog P (Ans3 (Poly K) Q) :=
  let coef (i : ℕ) : Prog P (Ans3 K Q) :=
    if c.coeff i = 0 then .ret (.some 0) else
    if (i : ℤ) + m = 0 then derivP (z * c.coeff i)
    else rdeP ((((i : ℤ) + m : ℤ) : K) * η₀) (z * c.coeff i)
  (seqProg ((List.range (c.natDegree + 1)).map coef)).bind fun l => .ret <|
  match Ans3.all l with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1),
      CPolynomial.C (vs.getD i 0 / z) * CPolynomial.X ^ i
    if q = 0 ∨ (q.natDegree : ℤ) ≤ n then .some q else .none
  | .none => .none
  | .undecided qs => .undecided qs

omit [Differential K] in
theorem intExpXProg_eval (η₀ b : K) (m : ℤ) (z : K) {rdeP : K → K → Prog P (Ans3 K Q)}
    {rde : K → K → Ans3 K Q} (hr : ∀ β γ, (rdeP β γ).eval σ = rde β γ)
    {derivP : K → Prog P (Ans3 K Q)} {deriv : K → Ans3 K Q} (hd : ∀ γ, (derivP γ).eval σ = deriv γ)
    (c : Poly K) (n : ℤ) :
    (intExpXProg η₀ b m z rdeP derivP c n).eval σ = intExpX η₀ b m z rde deriv c n := by
  simp only [intExpXProg, intExpX, Prog.eval_bind, seqProg_eval, List.map_map, eval_ret]
  congr 3
  funext i
  simp only [Function.comp, eval_ite, hr, hd, eval_ret]

/-- **`cancelExpZeroX`'s tree.** -/
def cancelExpZeroXProg (η₀ : K) (rdeP : K → K → Prog P (Ans3 K Q))
    (derivP : K → Prog P (Ans3 K Q)) (c : Poly K) (n : ℤ) : Prog P (SolOutU (Poly K) Q) :=
  if c = 0 then .ret (.sol 0) else
  if n < (c.natDegree : ℤ) then .ret .no else
  let coef (i : ℕ) : Prog P (Ans3 K Q) :=
    if c.coeff i = 0 then .ret (.some 0) else
    if i = 0 then derivP (c.coeff 0) else rdeP ((i : K) * η₀) (c.coeff i)
  (seqProg ((List.range (c.natDegree + 1)).map coef)).bind fun l => .ret <|
  match Ans3.all l with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1),
      CPolynomial.C (vs.getD i 0) * CPolynomial.X ^ i
    if dPolyX η₀ q = c then .sol q else .reject
  | .none => .no
  | .undecided qs => .undecided qs

theorem cancelExpZeroXProg_eval (η₀ : K) {rdeP : K → K → Prog P (Ans3 K Q)}
    {rde : K → K → Ans3 K Q} (hr : ∀ β γ, (rdeP β γ).eval σ = rde β γ)
    {derivP : K → Prog P (Ans3 K Q)} {deriv : K → Ans3 K Q} (hd : ∀ γ, (derivP γ).eval σ = deriv γ)
    (c : Poly K) (n : ℤ) :
    (cancelExpZeroXProg η₀ rdeP derivP c n).eval σ = cancelExpZeroX η₀ rde deriv c n := by
  simp only [cancelExpZeroXProg, cancelExpZeroX, eval_ite, Prog.eval_bind, seqProg_eval,
    List.map_map, eval_ret]
  split_ifs <;> try rfl
  congr 3
  funext i
  simp only [Function.comp, eval_ite, hr, hd, eval_ret]

/-- **SPDE's loop with a tree for its terminal stage.** -/
def spdeLoopProg (tp : Poly K) (termP : Poly K → Poly K → ℤ → Prog P (SolOutU (Poly K) Q)) :
    ℕ → Poly K → Poly K → Poly K → ℤ → Prog P (SolOutU (Poly K) Q)
  | 0, _, _, _, _ => .ret .reject
  | fuel + 1, a, b, c, n =>
    if n < 0 then .ret (if c = 0 then .sol 0 else .no) else
    let e := spdeWit a b c
    if !e.g.check a b then .ret .reject else
    if c ≠ e.g.g * e.qc then .ret .no else
    if !e.check a b c then .ret .reject else
    if e.g.qa.natDegree = 0 then
      let u := (e.g.qa.coeff 0)⁻¹
      termP (CPolynomial.C u * e.g.qb) (CPolynomial.C u * e.qc) n
    else
      (spdeLoopProg tp termP fuel e.g.qa (e.g.qb + Poly.polyDM tp e.g.qa)
          (e.z - Poly.polyDM tp e.r) (n - e.g.qa.natDegree)).bind fun o => .ret <|
      match o with
      | .sol h => .sol (e.g.qa * h + e.r)
      | o => o

theorem spdeLoopProg_eval (tp : Poly K)
    {termP : Poly K → Poly K → ℤ → Prog P (SolOutU (Poly K) Q)}
    {term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q} (ht : ∀ b c n, (termP b c n).eval σ = term b c n) :
    ∀ fuel a b c n, (spdeLoopProg tp termP fuel a b c n).eval σ = spdeLoop tp term fuel a b c n
  | 0, _, _, _, _ => rfl
  | fuel + 1, a, b, c, n => by
    simp only [spdeLoopProg, spdeLoop, eval_ite, Prog.eval_bind, ht, eval_ret,
      spdeLoopProg_eval tp ht fuel]
    split_ifs <;> rfl

end Generic

/-! ## The RDE and the derivative at an exp level -/

section Exp

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n) {P : Problems} {σ : Strategy P}

/-- **`rdeExp`'s tree**: the body verbatim, asking the `pld` leaf (`pldP`), `rdeE` (`rdeP`) and `dv`
(`dvP`) one level down where it calls `elem`, `rdeBelow` and `derivBelow`. -/
def rdeExpProg (pldP : Lvl n → Lvl n → Prog P (ExpLogDerivAns (Lvl n)))
    (rdeP : Lvl n → Lvl n → Prog P (RdeOutX T')) (dvP : Lvl n → Prog P (Ans3 (Lvl n) (PLDQ T')))
    (f g : Lvl (n + 1)) : Prog P (RdeOutX (T'.snoc (.exp b0))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  let tp : Poly (Lvl n) := CPolynomial.C η₀ * CPolynomial.X
  let w := weakNormWit η₀ (ofL f)
  let q₀ := w.1
  let fb : Frac (Lvl n) := ofL f - ofP (Poly.polyDM tp q₀) / ofP q₀
  let gb : Frac (Lvl n) := ofP q₀ * ofL g
  if !w.2.check tp fb then .ret .err else
  let nd := ndWitExp η₀ fb gb
  if !nd.check tp fb gb then .ret .err else
  if CPolynomial.modU (nd.sd.dn * nd.h ^ 2) nd.se.dn ≠ 0 then .ret .no else
  let a := nd.sd.dn * nd.h
  let b : Frac (Lvl n) := ofP a * fb - ofP (nd.sd.dn * Poly.polyDM tp nd.h)
  let c : Frac (Lvl n) := ofP (nd.sd.dn * nd.h ^ 2) * gb
  let ask₁ := decide (b ≠ 0 ∧ ordTX b = 0)
  let α₁ := alphaSDX a b
  (if ask₁ then pldP η₀ α₁ else .ret .no).bind fun ans₁ =>
  match specialDenomExpX η₀ a b c ans₁ with
  | none => .ret .err
  | some (a', b', c', nsd) =>
    let pend₁ : List (PLDQ (T'.snoc (.exp b0))) :=
      if ask₁ && ans₁.isUndec then [askAt T' b0 α₁ .specialDenom nsd] else []
    match asPoly b', asPoly c' with
    | some bP, some cP =>
      let ask₂ := decide (bP ≠ 0 ∧ a'.natDegree = bP.natDegree)
      let α₂ := -bP.leadingCoeff / a'.leadingCoeff
      (if ask₂ then pldP η₀ α₂ else .ret .no).bind fun ans₂ =>
      match boundExpX η₀ a' bP cP ans₂ with
      | none => .ret .err
      | some B =>
        let pend₂ : List (PLDQ (T'.snoc (.exp b0))) :=
          if ask₂ && ans₂.isUndec then [askAt T' b0 α₂ .degreeBound B (some (a', bP, cP))] else []
        let rde' (β γ : Lvl n) := (rdeP β γ).bind fun o => .ret (rdeAns (.exp b0) o)
        let deriv' (γ : Lvl n) := (dvP γ).bind fun o => .ret (derivAns (.exp b0) o)
        let term (b c : Poly (Lvl n)) (m : ℤ) : Prog P (SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.exp b0)))) :=
          if b = 0 then cancelExpZeroXProg η₀ rde' deriv' c m
          else if b.natDegree = 0 then
            let β := b.coeff 0
            (pldP η₀ β).bind fun ansb =>
            let intP := match ansb with
              | .yes m' z => intExpXProg η₀ β m' z rde' deriv' c m
              | _ => .ret .none
            cancelExpStageXProg (fun β => askAt T' b0 β .cancel m) η₀ β ansb intP rde' c m
          else .ret (match noCancel1X η₀ b c m with | some q => .sol q | none => .no)
        (spdeLoopProg tp term (B.toNat + 2) a' bP cP B).bind fun o => .ret <|
        match finishWith (pend₁ ++ pend₂) o with
        | .sol q =>
          let r : Frac (Lvl n) := ofP q / ofP (CPolynomial.X ^ (-nsd).toNat)
          let y : Lvl (n + 1) := toL ((r / ofP nd.h) / ofP q₀)
          if (T'.snoc (.exp b0)).D y + f * y = g then .sol y else .err
        | .no => .no
        | .undecided qs => .undecided qs
        | .reject => .err
    | _, _ => .ret .err

/-- **Refinement of `rdeExp`**, for every strategy whose primitives answer as `elem`, `rdeBelow`
and `derivBelow`. -/
theorem rdeExpProg_eval {pldP : Lvl n → Lvl n → Prog P (ExpLogDerivAns (Lvl n))}
    {elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)} (he : ∀ η α, (pldP η α).eval σ = elem η α)
    {rdeP : Lvl n → Lvl n → Prog P (RdeOutX T')} {rdeBelow : Lvl n → Lvl n → RdeOutX T'}
    (hr : ∀ β γ, (rdeP β γ).eval σ = rdeBelow β γ)
    {dvP : Lvl n → Prog P (Ans3 (Lvl n) (PLDQ T'))} {derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')}
    (hd : ∀ γ, (dvP γ).eval σ = derivBelow γ) (f g : Lvl (n + 1)) :
    (rdeExpProg T' b0 pldP rdeP dvP f g).eval σ = rdeExp T' b0 elem rdeBelow derivBelow f g := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hr' : ∀ β γ, ((rdeP β γ).bind fun o => .ret (rdeAns (.exp b0) o) :
      Prog P (Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0))))).eval σ = rdeAns (.exp b0) (rdeBelow β γ) :=
    fun β γ => by rw [Prog.eval_bind, hr]; rfl
  have hd' : ∀ γ, ((dvP γ).bind fun o => .ret (derivAns (.exp b0) o) :
      Prog P (Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0))))).eval σ = derivAns (.exp b0) (derivBelow γ) :=
    fun γ => by rw [Prog.eval_bind, hd]; rfl
  have hif : ∀ (c : Bool) (η α : Lvl n), ((if c = true then pldP η α else .ret .no :
      Prog P (ExpLogDerivAns (Lvl n)))).eval σ = if c = true then elem η α else .no := by
    intro c η α; split <;> simp [he, eval_ret]
  simp only [rdeExpProg, rdeExp, eval_ite, Prog.eval_bind, hif]
  split_ifs <;> try rfl
  all_goals
    split <;> rename_i heq <;> simp only [heq] <;> try rfl
    split
    · rename_i h1 h2
      simp only [h1, h2, Prog.eval_bind, hif]
      split <;> rename_i heq <;> simp only [heq] <;> try rfl
      simp only [Prog.eval_bind, eval_ret]
      rw [spdeLoopProg_eval (σ := σ) _ ?_]
      · rfl
      intro b c m
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte]
        exact cancelExpZeroXProg_eval _ hr' hd' c m
      by_cases hb' : CPolynomial.natDegree b = 0
      · simp only [hb, hb', ↓reduceIte]
        rw [Prog.eval_bind, he]
        generalize elem (T'.D b0) (CPolynomial.coeff b 0) = ansb
        cases ansb <;> exact cancelExpStageXProg_eval _ _ _ _
          (by first | exact intExpXProg_eval _ _ _ _ hr' hd' c m | rfl) hr' c m
      · simp only [hb, hb', ↓reduceIte]; rfl
    · rename_i hne
      symm
      split
      · rename_i h1 h2; exact absurd h2 (hne _ _ h1)
      · rfl

/-- **`derivExp`'s tree**: the exp stage (no question), then `rdeE` at each Laurent exponent `i ≠ 0`
in sorted order and `dv` at the constant coefficient. -/
def derivExpProg (rdeP : Lvl n → Lvl n → Prog P (RdeOutX T'))
    (dvP : Lvl n → Prog P (Ans3 (Lvl n) (PLDQ T'))) (γ : Lvl (n + 1)) :
    Prog P (Ans3 (Lvl (n + 1)) (PLDQ (T'.snoc (.exp b0)))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  match expLogStage η₀ (fun R => [R]) (ofL γ) with
  | .ok v₀ [] [] s a =>
    (seqProg ((s.sort (· ≤ ·)).map fun (i : ℤ) =>
      (rdeP (((i : ℤ) : Lvl n) * η₀) (a i)).bind fun o => .ret <|
        Ans3.map (fun v => Frac.C v * Frac.X ^ i) (rdeAns (.exp b0) o))).bind fun coef =>
    (dvP (a 0)).bind fun d => .ret <|
    Ans3.map (fun vs => toL (v₀ + vs.sum))
      (Ans3.all (coef ++ [Ans3.map (fun v => (Frac.C v : Frac (Lvl n))) (derivAns (.exp b0) d)]))
  | .ok _ _ _ _ _ => .ret .none
  | .no => .ret .none
  | .err => .ret (.some 0)

/-- **Refinement of `derivExp`**, for every strategy whose primitives answer as `rdeBelow` and
`derivBelow`. -/
theorem derivExpProg_eval {rdeP : Lvl n → Lvl n → Prog P (RdeOutX T')}
    {rdeBelow : Lvl n → Lvl n → RdeOutX T'} (hr : ∀ β γ, (rdeP β γ).eval σ = rdeBelow β γ)
    {dvP : Lvl n → Prog P (Ans3 (Lvl n) (PLDQ T'))} {derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')}
    (hd : ∀ γ, (dvP γ).eval σ = derivBelow γ) (γ : Lvl (n + 1)) :
    (derivExpProg T' b0 rdeP dvP γ).eval σ = derivExp T' b0 rdeBelow derivBelow γ := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  simp only [derivExpProg, derivExp]
  generalize expLogStage (T'.D b0) (fun R => [R]) (ofL γ) = r
  rcases r with ⟨v₀, logs, roots, s, a⟩ | _ | _
  · cases logs <;> cases roots <;> try rfl
    simp only [Prog.eval_bind, seqProg_eval, List.map_map, hd, eval_ret]
    congr 4
    funext i
    simp only [Function.comp, Prog.eval_bind, hr, eval_ret]
  all_goals rfl

end Exp

/-! ## At a tower level: amendment C's questions as the callbacks -/

section Tower

variable {n : ℕ} (T' : Tower n)

/-- An `rdeE` answer as `rdeBelow` returns it; a passed-through question claims nothing. -/
def rdeERet : Option (Option (SolNo (Lvl n))) → RdeOutX T'
  | some (some (.sol y)) => .sol y
  | some (some .no) => .no
  | _ => .undecided []

/-- A `dv` answer as `derivBelow` returns it; a passed-through question claims nothing. -/
def dvRet : Option (Option (SolNo (Lvl n))) → Ans3 (Lvl n) (PLDQ T')
  | some (some (.sol v)) => .some v
  | some (some .no) => .none
  | _ => .undecided []

/-- The callbacks built from a strategy. -/
def rdeEOf (σ : Strategy (levelClass.{u} T')) : Lvl n → Lvl n → RdeOutX T' :=
  fun β γ => rdeERet T' (σ (LQ.rdeE β γ))
def dvOf (σ : Strategy (levelClass.{u} T')) : Lvl n → Ans3 (Lvl n) (PLDQ T') :=
  fun γ => dvRet T' (σ (LQ.dv γ))

/-- The primitives: ask `rdeE β γ`, `dv γ`, `pld η α`. -/
def rdeET (β γ : Lvl n) : Prog (levelClass.{u} T') (RdeOutX T') :=
  .ask (LQ.rdeE β γ) fun o => .ret (rdeERet T' o)
def dvT (γ : Lvl n) : Prog (levelClass.{u} T') (Ans3 (Lvl n) (PLDQ T')) :=
  .ask (LQ.dv γ) fun o => .ret (dvRet T' o)
def pldT (η α : Lvl n) : Prog (levelClass.{u} T') (ExpLogDerivAns (Lvl n)) :=
  .ask (LQ.pld η α) fun o => .ret (pldRet o)

/-- **`rdeExp`'s refinement at a tower level** (ADR 0034 D7): under EVERY strategy σ of the level
below, its tree (asking `pld`, `rdeE`, `dv`) evaluates to `rdeExp` with the callbacks built from σ. -/
theorem rdeExpProg_refines (b0 : Lvl n) (f g : Lvl (n + 1)) :
    Refines (rdeExpProg T' b0 (pldT.{u} T') (rdeET.{u} T') (dvT.{u} T') f g)
      (fun σ => rdeExp T' b0 (pldOf T' σ) (rdeEOf T' σ) (dvOf T' σ) f g) :=
  fun σ _ _ => rdeExpProg_eval (σ := σ) T' b0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) f g

/-- **`derivExp`'s refinement at a tower level.** -/
theorem derivExpProg_refines (b0 : Lvl n) (γ : Lvl (n + 1)) :
    Refines (derivExpProg T' b0 (rdeET.{u} T') (dvT.{u} T') γ)
      (fun σ => derivExp T' b0 (rdeEOf T' σ) (dvOf T' σ) γ) :=
  fun σ _ _ => derivExpProg_eval (σ := σ) T' b0 (fun _ _ => rfl) (fun _ => rfl) γ

/-- The run's exp step asks `rdeE (i·Db₀) g'` (`stepExpUWith` calls `rdeXWith orc T'` there). -/
def askRdeET (b0 : Lvl n) {R : Type} (i : ℤ) (g' : Lvl n)
    (k : RdeOutX T' → Prog (levelClass.{u} T') R) : Prog (levelClass.{u} T') R :=
  .ask (LQ.rdeE ((i : Lvl n) * T'.D b0) g') fun o => k (rdeERet T' o)

/-- `stepExpUWith` is `stepExpR` with the coefficient RDE `rdeXWith orc T'`. -/
theorem stepExpUWith_eq (orc : ElemOracleFam) (b0 : Lvl n) (down : Lvl n → RunResU T')
    (f : Lvl (n + 1)) : stepExpUWith orc T' b0 down f = stepExpR T' b0 (rdeXWith orc T') down f :=
  rfl

/-- **The run's exp step `stepExpUWith`, refined** (its tree is `stepExpRProg`, asking `rdeE` and
`int`): under EVERY strategy σ, it evaluates to `stepExpR` with `rdeE`'s and `int`'s callbacks
built from σ, i.e. `stepExpUWith` with σ's RDE answers in place of `rdeXWith orc T'`. -/
theorem stepExpUProg_refines (b0 : Lvl n) (f : Lvl (n + 1)) :
    Refines (stepExpRProg T' b0 (fun {_} => askRdeET.{u} T' b0) (fun {_} => askIntT T') f)
      (fun σ => stepExpR T' b0 (rdeEOf T' σ) (downOf T' σ) f) :=
  fun σ _ _ => stepExpRProg_eval (σ := σ) T' b0 (fun {_} => askRdeET T' b0)
    (fun {_} => askIntT T') (rde := rdeEOf T' σ) (down := downOf T' σ) (fun _ _ _ => rfl)
    (fun _ _ => rfl) f

end Tower

/-! ## The question-free implementations (P11a's log levels, level 0, off P11a's class) -/

section Leaf

variable {n : ℕ} (T : Tower n)

/-- `rdeE` answered by the library, with no question (`.open_` where it has no answer). -/
def rdeELeaf (β γ : Lvl n) : IOut (Option (SolNo (Lvl n))) :=
  match rdeELib T β γ with | some a => .ans (some a) | none => .open_
/-- `dv` answered by the library, with no question. -/
def dvLeaf (γ : Lvl n) : IOut (Option (SolNo (Lvl n))) :=
  match dvLib T γ with | some a => .ans (some a) | none => .open_

/-- **The library's answers are checked** (on a regular tower): its `sol` solves (`rdeXWith_sol`,
`DerivSpec`), its `no` is the library's. -/
theorem rdeELeaf_checked (β γ : Lvl n) (a : Option (SolNo (Lvl n)))
    (h : rdeELeaf T β γ = .ans a) : LChk T (.rdeE β γ) a = true := by
  unfold rdeELeaf at h
  split at h <;> cases h
  rename_i a' ha
  cases a' with
  | no => simp [LChk, ha]
  | sol y =>
    unfold rdeELib at ha
    split_ifs at ha
    split at ha <;> cases ha
    simpa [LChk] using rdeXWith_sol combFam T β γ y ‹_›

theorem dvLeaf_checked (hreg : IsRegularTower T) (γ : Lvl n) (a : Option (SolNo (Lvl n)))
    (h : dvLeaf T γ = .ans a) : LChk T (.dv γ) a = true := by
  unfold dvLeaf at h
  split at h <;> cases h
  rename_i a' ha
  cases a' with
  | no => simp [LChk, ha]
  | sol v =>
    unfold dvLib at ha
    split_ifs at ha with hT
    have hs := (rdeDWith_spec combFam combFam_oc T ((isLogBelowExpB_iff T).mp hT) hreg).2.1 γ
    change Ans3.Spec _ _ _ (derivXWith combFam T γ) at hs
    split at ha <;> cases ha
    rename_i hd
    rw [hd] at hs
    simpa [LChk, Ans3.Spec] using hs

/-- **C-4: the leaves answer** at a regular log tower (every `β`) and at level 0; `dv` on every
regular P11a tower. -/
theorem rdeELeaf_ne_open (hT : T.IsLogTower) (hreg : IsRegularTower T) (β γ : Lvl n) :
    rdeELeaf T β γ ≠ .open_ := by
  unfold rdeELeaf
  split
  · exact fun h => by cases h
  · exact absurd ‹_› (rdeELib_ne_none_logTower T hT hreg β γ)

theorem dvLeaf_ne_open (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (γ : Lvl n) :
    dvLeaf T γ ≠ .open_ := by
  unfold dvLeaf
  split
  · exact fun h => by cases h
  · exact absurd ‹_› (dvLib_ne_none T hT hreg γ)

/-- Off P11a's class both leaves are `.open_` (what `refines` asks: `libKind` is `none` there). -/
theorem leaf_off (h : T.isLogBelowExpB = false) (β γ : Lvl n) :
    rdeELeaf T β γ = .open_ ∧ dvLeaf T γ = .open_ := by
  simp [rdeELeaf, dvLeaf, rdeELib, dvLib, h]

end Leaf

end Risch.S1
