import Risch.Spec.Tower.Core

/-!
# The integrator's transcendental core (S1), M2: the remaining provenance bodies' trees

The trees of `liFromParam`, `rdeFromParam`, `ippLoop3`, `stepLogW` and `stepExpR`
(`Risch/P11b/Exec.lean`, signed off 2026-11-05), with refinement for EVERY strategy whose question
primitives answer as the bodies' callbacks (ADR 0034 D7), and their instances at a tower level.

- `liFromParam` and `rdeFromParam` post-process the same level's parametric driver: their trees
  bind a tree for it (`paramT`), and refine the body applied to what that tree evaluates to.
- `ippLoop3` asks `li` (generic over the field, as `coreG`'s trees).
- `stepLogW` asks `li` (through `ippLoop3`) and `int` one level down; `stepExpR` asks `rde`, presented
  by ℚ-log data `rde (i·b₀) [] (a i)` (E3, v3), then `int`.

ADR 0036 (signed off by the lead 2026-11-16), M2.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

universe u

variable {Q R : Type} {P : Problems} {σ : Strategy P}

/-! ## `liFromParam` and `rdeFromParam`: post-processing a parametric answer -/

section Wrappers

variable {n : ℕ}

/-- **`liFromParam`'s tree**: the parametric driver's tree, then `liFromParam`. -/
def liFromParamProg (ansT : Prog P (Option (ParamRdeAns (Lvl n) 2 × List Q))) :
    Prog P (Option (LIAnswer (Lvl n) × List Q)) :=
  ansT.bind fun a => .ret (liFromParam a)

/-- **Refinement of `liFromParam`**: for every strategy, the tree evaluates to `liFromParam` of what
the driver's tree evaluates to. -/
theorem liFromParamProg_eval (ansT : Prog P (Option (ParamRdeAns (Lvl n) 2 × List Q))) :
    (liFromParamProg ansT).eval σ = liFromParam (ansT.eval σ) := by
  rw [liFromParamProg, Prog.eval_bind]; rfl

/-- `rdeFromParam` after its driver call: the constant solve (`c₀ = 1`; H-3). -/
def rdeTail {T : Tower n} (a : Option (ParamRdeAns (Lvl n) 1 × List (PLDQ T))) : RdeOutX T :=
  match a with
  | none => .err
  | some (ans, qs) =>
    match Risch.Linear.solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s ans.r
        (Risch.Linear.Arr.ofMatrix fun l j => ans.A l (Fin.natAdd 1 j))
        (Array.ofFn fun l => -ans.A l 0) with
    | .inl dv =>
      let d := Risch.Linear.Arr.toVec ans.r dv
      .sol (∑ j, d j * ans.f j)
    | .inr _ => if qs = [] then .no else .undecided qs

theorem rdeFromParam_eq_tail {T : Tower n} (param : BelowP T) (f g : Lvl n) :
    rdeFromParam param f g = rdeTail (param f 1 ![g]) := by
  unfold rdeFromParam rdeFromParamK rdeTail
  rcases param f 1 ![g] with _ | ⟨ans, qs⟩
  · rfl
  · simp only
    split <;> rename_i heq <;> simp only [heq]

/-- **`rdeFromParam`'s tree**: the parametric driver's tree at `f`, `![g]`, then `rdeFromParam`'s
constant solve. -/
def rdeFromParamProg {T : Tower n}
    (paramT : Lvl n → (M : ℕ) → (Fin M → Lvl n) → Prog P (Option (ParamRdeAns (Lvl n) M × List (PLDQ T))))
    (f g : Lvl n) : Prog P (RdeOutX T) :=
  (paramT f 1 ![g]).bind fun a => .ret (rdeTail a)

/-- **Refinement of `rdeFromParam`**: if the driver's tree evaluates to `param` (for every
input), the tree evaluates to `rdeFromParam param`. -/
theorem rdeFromParamProg_eval {T : Tower n}
    (paramT : Lvl n → (M : ℕ) → (Fin M → Lvl n) → Prog P (Option (ParamRdeAns (Lvl n) M × List (PLDQ T))))
    (param : BelowP T) (hp : ∀ f M g, (paramT f M g).eval σ = param f M g) (f g : Lvl n) :
    (rdeFromParamProg paramT f g).eval σ = rdeFromParam param f g := by
  rw [rdeFromParamProg, Prog.eval_bind, hp, rdeFromParam_eq_tail]; rfl

end Wrappers

/-! ## `ippLoop3`: the 3-valued IPP, asking `li` -/

section Ipp

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
variable (askLi : AskLi K P Q) {li : K → K → Option (LIAnswer K × List Q)}

/-- **`ippLoop3`'s tree** (decision 7): `li` asked at each leading coefficient, against `η₀`. -/
def ippLoop3Prog (η₀ : K) : ℕ → Poly K → Frac K → Prog P (Ipp3 K Q)
  | 0, _, _ => .ret .err
  | fuel + 1, p, acc =>
    if p.natDegree = 0 then .ret (.done (p.coeff 0) acc) else
    askLi p.leadingCoeff η₀ fun
      | some (.sol b c, _) =>
        if ippCheckX η₀ p b c then
          ippLoop3Prog η₀ fuel (ippNextX η₀ p b c) (acc + Frac.mk (RatFn.ofPoly (ippQ0 p b c)))
        else .ret .err
      | some (.no, []) => .ret .no
      | some (.no, qs) => .ret (.undecided qs)
      | some (.fail, _) => .ret .err
      | none => .ret .err

/-- **Refinement of `ippLoop3`**, for every strategy whose `askLi` answers as `li`. -/
theorem ippLoop3Prog_eval (hl : AsksLi askLi σ li) (η₀ : K) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K),
      (ippLoop3Prog askLi η₀ fuel p acc).eval σ = ippLoop3 η₀ (fun lc => li lc η₀) fuel p acc
  | 0, _, _ => rfl
  | fuel + 1, p, acc => by
    simp only [ippLoop3Prog, ippLoop3, eval_ite]
    split
    · rfl
    · rw [hl]
      rcases li p.leadingCoeff η₀ with _ | ⟨_ | _ | _, _ | _⟩ <;> simp only [eval_ite, eval_ret]
      all_goals (try split) <;> (try rfl)
      all_goals exact ippLoop3Prog_eval hl η₀ fuel _ _

end Ipp

/-! ## The steps: `stepLogW` and `stepExpR` -/

section Steps

variable {n : ℕ} (T' : Tower n)

/-- The `int` question one level down as a tree primitive. -/
abbrev AskInt (T' : Tower n) (P : Problems) : Type 1 :=
  ∀ {R : Type}, Lvl n → (RunResU T' → Prog P R) → Prog P R

/-- `askInt` continues with `down`'s answer under σ. -/
def AsksInt (askInt : AskInt T' P) (σ : Strategy P) (down : Lvl n → RunResU T') : Prop :=
  ∀ {R : Type} (a : Lvl n) (k : RunResU T' → Prog P R), (askInt a k).eval σ = (k (down a)).eval σ

/-- **`stepLogW`'s tree**: P10's stages (no question), `ippLoop3`'s tree asking `li` against
`η₀ = Du/u`, then `int` one level down on the degree-0 remainder. -/
def stepLogWProg (u : Lvl n) (hu : u ≠ 0) (askLi : AskLi (Lvl n) P (PLDQ T'))
    (askInt : AskInt T' P) (f : Lvl (n + 1)) : Prog P (RunResU (T'.snoc (.log u hu))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D u / u
  let lift := fun (qs : List (PLDQ T')) => qs.map (PLDQ.lift (.log u hu))
  match logStage η₀ (ofL f) with
  | .no => .ret .no
  | .err => .ret .internalError
  | .ok v₀ logs roots p =>
    (ippLoop3Prog askLi η₀ (p.natDegree + 1) p 0).bind fun r =>
    match r with
    | .no => .ret .no
    | .err => .ret .internalError
    | .undecided qs => .ret (.undecided (lift qs))
    | .done a₀ acc =>
      askInt a₀ fun d => .ret <|
      match d with
      | .int v' logs' roots' =>
        .int (toL (v₀ + acc + Frac.C v')) (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumG.map Frac.C))
      | .no => .no
      | .undecided qs => .undecided (lift qs)
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

/-- **Refinement of `stepLogW`**, for every strategy whose primitives answer as `li` and `down`. -/
theorem stepLogWProg_eval (u : Lvl n) (hu : u ≠ 0) (askLi : AskLi (Lvl n) P (PLDQ T'))
    (askInt : AskInt T' P) {li : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))}
    {down : Lvl n → RunResU T'}
    (hl : letI : Differential (Lvl n) := ⟨T'.D⟩; AsksLi askLi σ li)
    (hi : AsksInt T' askInt σ down) (f : Lvl (n + 1)) :
    (stepLogWProg T' u hu askLi askInt f).eval σ = stepLogW T' u hu li down f := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hi' := fun (a : Lvl n) (k : RunResU T' → Prog P (RunResU (T'.snoc (.log u hu)))) => hi a k
  simp only [stepLogWProg, stepLogW]
  repeat' (split <;>
    try simp only [*, Prog.eval_bind, eval_ret, ippLoop3Prog_eval askLi hl])

/-- The `rde` question at exponent `i` (coefficient `i·Db₀`, presented as `D(i·b₀)`) as a tree
primitive. -/
abbrev AskRdeI (T' : Tower n) (P : Problems) : Type 1 :=
  ∀ {R : Type}, ℤ → Lvl n → (RdeOutX T' → Prog P R) → Prog P R

/-- `askRde` at exponent `i` continues with `rde (i·η₀) g'` under σ. -/
def AsksRdeI (askRde : AskRdeI T' P) (σ : Strategy P) (η₀ : Lvl n)
    (rde : Lvl n → Lvl n → RdeOutX T') : Prop :=
  ∀ {R : Type} (i : ℤ) (g' : Lvl n) (k : RdeOutX T' → Prog P R),
    (askRde i g' k).eval σ = (k (rde ((i : Lvl n) * η₀) g')).eval σ

/-- The RDEs at the exponents, in order (the pilot's `askAll`). -/
def rdeAllProg (askRde : AskRdeI T' P) (a : ℤ → Lvl n) :
    List ℤ → Prog P (List (ℤ × RdeOutX T'))
  | [] => .ret []
  | i :: is => askRde i (a i) fun o => (rdeAllProg askRde a is).bind fun rest => .ret ((i, o) :: rest)

theorem rdeAllProg_eval (askRde : AskRdeI T' P) {η₀ : Lvl n} {rde : Lvl n → Lvl n → RdeOutX T'}
    (hr : AsksRdeI T' askRde σ η₀ rde) (a : ℤ → Lvl n) :
    ∀ is : List ℤ, (rdeAllProg T' askRde a is).eval σ =
      is.map fun (i : ℤ) => (i, rde (((i : ℤ) : Lvl n) * η₀) (a i))
  | [] => rfl
  | i :: is => by
    rw [rdeAllProg, hr, Prog.eval_bind, rdeAllProg_eval askRde hr a is]; rfl

/-- **`stepExpR`'s tree**: the exp stage (no question), the RDEs at the exponents in sorted order,
then (unless an RDE failed) `int` one level down at `a 0`. -/
def stepExpRProg (b0 : Lvl n) (askRde : AskRdeI T' P) (askInt : AskInt T' P) (f : Lvl (n + 1)) :
    Prog P (RunResU (T'.snoc (.exp b0))) :=
  letI : Differential (Lvl n) := ⟨T'.D⟩
  let η₀ := T'.D b0
  match expLogStage η₀ (fun R => [R]) (ofL f) with
  | .no => .ret .no
  | .err => .ret .internalError
  | .ok v₀ logs roots s a =>
    (rdeAllProg T' askRde a (s.sort (· ≤ ·))).bind fun rs =>
    let anyErr := rs.any fun r => match r.2 with | .err => true | _ => false
    let anyNo := rs.any fun r => match r.2 with | .no => true | _ => false
    let qs : List (PLDQ (T'.snoc (.exp b0))) := rs.flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []
    if anyErr then .ret .internalError else
    askInt (a 0) fun d => .ret <|
    match d with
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

/-- **Refinement of `stepExpR`**, for every strategy whose primitives answer as `rde` (at
`η₀ = Db₀`) and `down`. -/
theorem stepExpRProg_eval (b0 : Lvl n) (askRde : AskRdeI T' P) (askInt : AskInt T' P)
    {rde : Lvl n → Lvl n → RdeOutX T'} {down : Lvl n → RunResU T'}
    (hr : AsksRdeI T' askRde σ (T'.D b0) rde) (hi : AsksInt T' askInt σ down) (f : Lvl (n + 1)) :
    (stepExpRProg T' b0 askRde askInt f).eval σ = stepExpR T' b0 rde down f := by
  have hi' := fun (a : Lvl n) (k : RunResU T' → Prog P (RunResU (T'.snoc (.exp b0)))) => hi a k
  simp only [stepExpRProg, stepExpR]
  repeat' (split <;>
    try simp only [*, Prog.eval_bind, eval_ret, eval_ite, rdeAllProg_eval T' askRde hr])
  all_goals (first | rfl | contradiction)

end Steps

/-! ## At a tower level: the `int` and `rde` questions -/

section Tower

variable {n : ℕ} (T' : Tower n)

/-- The answer to an `int` question as `down` returns it: a checked certificate is the integral;
otherwise a negative (passed-through-no rule 2). -/
def intRet {a : Lvl n} : Option (Option (TowerIntegralCert T' a)) → RunResU T'
  | some (some c) => .int c.v c.logs c.roots
  | _ => .no

/-- The answer to an `rde` question as the bodies' `rde` returns it: a checked solution, else a
negative (rule 2). -/
def rdeRet : Option (Option (Lvl n)) → RdeOutX T'
  | some (some y) => .sol y
  | _ => .no

/-- The `down` callback built from a strategy. -/
def downOf (σ : Strategy (levelClass.{u} T')) : Lvl n → RunResU T' :=
  fun a => intRet T' (σ (LQ.int a))

/-- The `rde` callback of an exp step `Dt = Db₀·t` built from a strategy: the coefficient
`g = i·Db₀` is asked presented as `D(i·b₀)` (`rde (g/Db₀·b₀) [] g'`; E3's ℚ-log data). -/
def rdeOfExp (σ : Strategy (levelClass.{u} T')) (b0 : Lvl n) : Lvl n → Lvl n → RdeOutX T' :=
  fun g g' => rdeRet T' (σ (LQ.rde (g / T'.D b0 * b0) [] g'))

/-- Ask `int a`. -/
def askIntT (a : Lvl n) (k : RunResU T' → Prog (levelClass.{u} T') R) : Prog (levelClass.{u} T') R :=
  .ask (LQ.int a) fun o => k (intRet T' o)

/-- Ask the exp step's RDE at exponent `i`: `rde (i·b₀) [] g'`. -/
def askRdeT (b0 : Lvl n) (i : ℤ) (g' : Lvl n) (k : RdeOutX T' → Prog (levelClass.{u} T') R) :
    Prog (levelClass.{u} T') R :=
  .ask (LQ.rde ((i : Lvl n) * b0) [] g') fun o => k (rdeRet T' o)

/-- **`stepLogW`'s refinement at a tower level** (ADR 0034 D7): for EVERY strategy of the level
below, its tree (asking `li` and `int`) evaluates to `stepLogW` with the callbacks built from it. -/
theorem stepLogWProg_refines (u : Lvl n) (hu : u ≠ 0) (f : Lvl (n + 1)) :
    Refines (stepLogWProg T' u hu (fun {_} => askLiT T') (fun {_} => askIntT T') f)
      (fun σ => stepLogW T' u hu (liOf T' σ) (downOf T' σ) f) :=
  fun σ _ _ => stepLogWProg_eval (σ := σ) T' u hu (fun {_} => askLiT T') (fun {_} => askIntT T')
    (li := liOf T' σ) (down := downOf T' σ) (fun _ _ _ => rfl) (fun _ _ => rfl) f

/-- **`stepExpR`'s refinement at a tower level** (ADR 0034 D7), for an exp step with `Db₀ ≠ 0`
(every regular one): for EVERY strategy of the level below, its tree (asking `rde` by ℚ-log data
and `int`) evaluates to `stepExpR` with the callbacks built from it. -/
theorem stepExpRProg_refines (b0 : Lvl n) (hb : T'.D b0 ≠ 0) (f : Lvl (n + 1)) :
    Refines (stepExpRProg T' b0 (fun {_} => askRdeT T' b0) (fun {_} => askIntT T') f)
      (fun σ => stepExpR T' b0 (rdeOfExp T' σ b0) (downOf T' σ) f) :=
  fun σ _ _ => stepExpRProg_eval (σ := σ) T' b0 (fun {_} => askRdeT T' b0)
    (fun {_} => askIntT T') (rde := rdeOfExp T' σ b0) (down := downOf T' σ)
    (fun i g' k => by
      simp only [askRdeT, rdeOfExp, Prog.eval]
      rw [mul_div_assoc, div_self hb, mul_one]) (fun _ _ => rfl) f

end Tower

end Risch.S1
