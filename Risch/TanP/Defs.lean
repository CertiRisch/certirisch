import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ

/-!
# ADR 0053 (draft v2): the tan-pullback stage, definitions

**Draft, not signed off.** Parametric trigonometric integrands that are rational functions of
`sin` and `cos` of rational multiples of one affine form `a·x + b` (`a ≠ 0`; `a, b` in a
`ConstSpan` field `K`, in particular ADR 0047's `FQ k = ℚ(c₀, …, c_k)`), with `x` nowhere else.
The run pulls the integrand back along `t = tan(θ₀/2)`, `θ₀ = q·(a·x + b)` (`q` the gcd of the
multiples), to `g ∈ K(t)` with `f = g(t)·t′`, and answers with S2's run on the base level
(`rischK₀` over `K`, ADR 0039; ADR 0044's parameters `PD`). No `i` is needed: `sin θ₀` and
`cos θ₀` are `2t/(1+t²)` and `(1−t²)/(1+t²)`, and `sin nθ₀`, `cos nθ₀` follow by the addition
laws.

- TD1 `ExprT`: the input language (ADR 0018's `ExprK` without `exp`/`log`, with `sin`, `cos`).
- TD2 `TrigFns`: `sin` and `cos` in a differential field (derivatives, addition laws, `S² + C² = 1`
  on an additive subgroup `A`); `ExprT.eval`, `ExprT.Defined`.
- TD3 `linT`, `ratOf?`, `qgcd`: affine forms, rational ratios over `ConstSpan`, the generator.
- TD4 `scn`, `pull`: the pullback to `K(t)` (`LvlK K 0`, `t` read as `x`).
- TD5 `front`, `bareX`, `inTanClass?`, `TanRefuse`, `TanProblem`, `toTan`: the class check and
  the problem, computed from `e` (rule 9c: no witness is supplied); a refusal has a typed reason.
- TD6 `TanResult`, `tanRun`: the run.
- TD7 `TanResult.Holds`, `TanValid`, `TanRefuse.Meaning`: what an answer and a refusal mean
  (ADR 0044's P-D7 with `TrigFns` in place of `ExpLog`; ADR 0052's A-D3 for the reasons).
- TD8 `Affine`, `RatTrig`, `InTanClass`: the precondition, stated without the run's functions.
- TD9 `TanCompleteOn`: ADR 0052's `CompleteOn` (A-D6) in this stage's realizations.
-/

namespace Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run
open scoped Differential

universe u

/-! ## TD1: the input language -/

/-- **TD1.** Expressions in `x` over constants `K` with `sin` and `cos`. -/
inductive ExprT (K : Type) where
  | x
  | cst (c : K)
  | add (a b : ExprT K)
  | mul (a b : ExprT K)
  | neg (a : ExprT K)
  | inv (a : ExprT K)
  | zpow (a : ExprT K) (k : ℤ)
  | sin (a : ExprT K)
  | cos (a : ExprT K)
  deriving DecidableEq

namespace ExprT

variable {K : Type}

/-- **TD1 (sugar, untrusted front end).** `tan a = sin a · (cos a)⁻¹`. -/
def tan (a : ExprT K) : ExprT K := .mul (.sin a) (.inv (.cos a))
/-- `cot a = cos a · (sin a)⁻¹`. -/
def cot (a : ExprT K) : ExprT K := .mul (.cos a) (.inv (.sin a))
/-- `sec a = (cos a)⁻¹`. -/
def sec (a : ExprT K) : ExprT K := .inv (.cos a)
/-- `csc a = (sin a)⁻¹`. -/
def csc (a : ExprT K) : ExprT K := .inv (.sin a)

/-- **TD1.** The arguments of the `sin`/`cos` nodes (pre-order, with repetitions; nested trig
nodes inside an argument are listed too). -/
def trigArgs : ExprT K → List (ExprT K)
  | .x | .cst _ => []
  | .add a b | .mul a b => trigArgs a ++ trigArgs b
  | .neg a | .inv a | .zpow a _ => trigArgs a
  | .sin a | .cos a => a :: trigArgs a

end ExprT

/-! ## TD2: the meaning of `sin` and `cos` -/

/-- **TD2. `sin` and `cos` in a differential field `L`**, on an additive subgroup `A` of
arguments: `sin`'s derivative law, the addition laws and `S² + C² = 1`. (`cos`'s derivative law
`(C a)′ = −a′·S a` follows in characteristic `0` (TP-S0c, review L-2), as do `S 0 = 0`, `C 0 = 1`,
the parity laws and the half-angle forms; the derivative laws alone do not fix `S (2a)`.) -/
structure TrigFns (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  S : L → L
  C : L → L
  deriv_S : ∀ a ∈ A, (S a)′ = a′ * C a
  S_add : ∀ a ∈ A, ∀ b ∈ A, S (a + b) = S a * C b + C a * S b
  C_add : ∀ a ∈ A, ∀ b ∈ A, C (a + b) = C a * C b - S a * S b
  pyth : ∀ a ∈ A, S a ^ 2 + C a ^ 2 = 1

namespace ExprT

variable {K : Type} [Field K] {L : Type u} [Field L] [Differential L]

/-- **TD2.** The value of `e` at `X`, constants through `σ`, `sin`/`cos` through `T`. -/
def eval (σ : K →+* L) (T : TrigFns L) (X : L) : ExprT K → L
  | .x => X
  | .cst c => σ c
  | .add a b => eval σ T X a + eval σ T X b
  | .mul a b => eval σ T X a * eval σ T X b
  | .neg a => -eval σ T X a
  | .inv a => (eval σ T X a)⁻¹
  | .zpow a k => eval σ T X a ^ k
  | .sin a => T.S (eval σ T X a)
  | .cos a => T.C (eval σ T X a)

/-- **TD2.** `e` is defined at `X`: no inverse (or negative power) of `0`, every trig argument
in `T.A`. This is definedness **as an element of `L`**: in TP-S7's model, the field of meromorphic
germs at `z₀`, it means "defined as a meromorphic germ", not "finite at `z₀`" (`1/(1 + cos x)` is
defined in every model, though it has a pole at `x = π`; review L-3). -/
def Defined (σ : K →+* L) (T : TrigFns L) (X : L) : ExprT K → Prop
  | .x | .cst _ => True
  | .add a b | .mul a b => Defined σ T X a ∧ Defined σ T X b
  | .neg a => Defined σ T X a
  | .inv a => Defined σ T X a ∧ eval σ T X a ≠ 0
  | .zpow a k => Defined σ T X a ∧ (k < 0 → eval σ T X a ≠ 0)
  | .sin a | .cos a => Defined σ T X a ∧ eval σ T X a ∈ T.A

end ExprT

/-! ## TD3: affine forms, rational ratios, the generator -/

section Front

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TD3.** `a·x + b` for an expression built from `x`, constants, `+`, `−`, `·` by a constant
and the inverse of a nonzero constant (ADR 0022's `linK`, over `K`); `none` otherwise. -/
def linT : ExprT K → Option (K × K)
  | .x => some (1, 0)
  | .cst c => some (0, c)
  | .add a b => do let (a₁, b₁) ← linT a; let (a₂, b₂) ← linT b; pure (a₁ + a₂, b₁ + b₂)
  | .neg a => do let (a₁, b₁) ← linT a; pure (-a₁, -b₁)
  | .mul a b => do
      let (a₁, b₁) ← linT a; let (a₂, b₂) ← linT b
      if a₁ = 0 then pure (b₁ * a₂, b₁ * b₂)
      else if a₂ = 0 then pure (a₁ * b₂, b₁ * b₂) else none
  | .inv a => do let (a₁, b₁) ← linT a; if a₁ = 0 ∧ b₁ ≠ 0 then pure (0, b₁⁻¹) else none
  | _ => none

/-- **TD3.** `c` as a rational, if it is one: the candidate read from `ConstSpan`'s frame of the
family `[1]` (`frame [1] c = r • frame [1] 1` when `c = r`), then checked by `(r : K) = c`. -/
def ratOf? (c : K) : Option ℚ :=
  let w := ConstSpan.frame [(1 : K)] 1
  let v := ConstSpan.frame [(1 : K)] c
  match (List.finRange (ConstSpan.width [(1 : K)])).find? (fun j => w j ≠ 0) with
  | none => none
  | some j =>
    let r := v j / w j
    if (r : K) = c then some r else none

/-- **TD3.** The positive gcd of a list of rationals (`gcd` of numerators over `lcm` of
denominators; `0` for the empty or all-zero list). Every `r` is an integer multiple of it, and it
is an integer combination of them. -/
def qgcd (rs : List ℚ) : ℚ :=
  ((rs.foldl (fun (g : ℕ) r => Nat.gcd g r.num.natAbs) 0 : ℕ) : ℚ) /
    ((rs.foldl (fun (l : ℕ) r => Nat.lcm l r.den) 1 : ℕ) : ℚ)

/-- **TD3.** The ratio of the form `(a, b)` to `(a₀, b₀)`: `r ≠ 0` with `a = r·a₀`, `b = r·b₀`.
A zero ratio (the argument `0·θ₀`, a constant) is refused, as TD8's `r ≠ 0` (review H-1). -/
def ratioTo (a₀ b₀ : K) (ab : K × K) : Option ℚ := do
  let r ← ratOf? (ab.1 / a₀)
  if r ≠ 0 ∧ ab.1 = (r : K) * a₀ ∧ ab.2 = (r : K) * b₀ then pure r else none

/-! ## TD4: the pullback to `K(t)` -/

/-- `t`, read as level 0's `x`. -/
abbrev tT : LvlK K 0 := LvlK.x 0

/-- **TD4.** `sin θ₀ = 2t/(1+t²)`. -/
def s1 : LvlK K 0 := 2 * tT / (1 + tT ^ 2)
/-- **TD4.** `cos θ₀ = (1−t²)/(1+t²)`. -/
def c1 : LvlK K 0 := (1 - tT ^ 2) / (1 + tT ^ 2)

/-- **TD4.** `(sin nθ₀, cos nθ₀)` for `n ≥ 0`, by the addition laws. -/
def scNat : ℕ → LvlK K 0 × LvlK K 0
  | 0 => (0, 1)
  | n + 1 => let p := scNat n; (p.1 * c1 + p.2 * s1, p.2 * c1 - p.1 * s1)

/-- **TD4.** `(sin nθ₀, cos nθ₀)` for `n ∈ ℤ` (parity for `n < 0`). -/
def scn (n : ℤ) : LvlK K 0 × LvlK K 0 :=
  if 0 ≤ n then scNat n.toNat else let p := scNat (-n).toNat; (-p.1, p.2)

/-- **TD4.** The multiple `n` with `arg = n·θ₀`, `θ₀ = q·(a₀x + b₀)`. -/
def mult (q : ℚ) (a₀ b₀ : K) (arg : ExprT K) : Option ℤ := do
  let ab ← linT arg
  let r ← ratioTo a₀ b₀ ab
  let m := r / q
  if m.den = 1 then pure m.num else none

/-- **TD4. The pullback** of a `TD8`-shaped expression to `K(t)`: `x` outside a trig node, a
trig argument that is not a multiple of `θ₀`, or an inverse of `0` gives `none`. -/
def pull (q : ℚ) (a₀ b₀ : K) : ExprT K → Option (LvlK K 0)
  | .x => none
  | .cst c => some (LvlK.const c)
  | .add a b => do pure ((← pull q a₀ b₀ a) + (← pull q a₀ b₀ b))
  | .mul a b => do pure ((← pull q a₀ b₀ a) * (← pull q a₀ b₀ b))
  | .neg a => do pure (-(← pull q a₀ b₀ a))
  | .inv a => do
      let v ← pull q a₀ b₀ a
      if v = 0 then none else pure v⁻¹
  | .zpow a k => do
      let v ← pull q a₀ b₀ a
      if k < 0 ∧ v = 0 then none else pure (v ^ k)
  | .sin a => do pure (scn (← mult q a₀ b₀ a)).1
  | .cos a => do pure (scn (← mult q a₀ b₀ a)).2

/-! ## TD5: the class check and the problem -/

/-- **TD5. The front half:** the first trig argument's form `(a₀, b₀)` (`a₀ ≠ 0`), every
argument's nonzero rational ratio to it (both coordinates), and `q` their gcd. No `K(t)`
arithmetic. -/
def front (e : ExprT K) : Option (ℚ × K × K) := do
  let forms ← e.trigArgs.mapM linT
  let (a₀, b₀) ← forms.head?
  if a₀ = 0 then none
  let rs ← forms.mapM (ratioTo a₀ b₀)
  let q := qgcd rs
  if q = 0 then none
  pure (q, a₀, b₀)

/-- **TD5.** `x` occurs outside every trig node. -/
def bareX : ExprT K → Bool
  | .x => true
  | .cst _ => false
  | .add a b | .mul a b => bareX a || bareX b
  | .neg a | .inv a | .zpow a _ => bareX a
  | .sin _ | .cos _ => false

/-- **TD5. The class, decided on the input alone** (ADR 0052's R1; review M-1): TP-S9
`inTanClass?_iff`. -/
def inTanClass? (e : ExprT K) : Bool := (front e).isSome && !bareX e

/-- **TD5. Why the run refused** (review M-1; meanings: `TanRefuse.Meaning`, TD7). -/
inductive TanRefuse where
  | outOfClass
  | undefined
  deriving DecidableEq, Repr

/-- **TD5.** The problem `toTan` computes from `e` (problem data only, rule 9c): the generator
`θ₀ = q·(a₀x + b₀)` and the pulled-back integrand `g = f(t)/t′`, `t′ = q·a₀·(1 + t²)/2`. -/
structure TanProblem (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  q : ℚ
  a₀ : K
  b₀ : K
  g : LvlK K 0

/-- **TD5. `toTan`:** the class check (`front`, `bareX`: `outOfClass`), then the pullback
(`none` there is an inverse of `0` in `K(t)`: `undefined`), and `g`. -/
def toTan (e : ExprT K) : Except TanRefuse (TanProblem K) :=
  match front e with
  | none => .error .outOfClass
  | some (q, a₀, b₀) =>
    if bareX e then .error .outOfClass
    else match pull q a₀ b₀ e with
      | none => .error .undefined
      | some f => .ok ⟨q, a₀, b₀, f * (2 / (LvlK.const ((q : K) * a₀) * (1 + tT ^ 2)))⟩

end Front

/-! ## TD6: the run -/

section Run

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TD6.** The stage's answer: S2's answer on the base level for the computed `g`, or a refusal
(claims nothing). -/
inductive TanResult (e : ExprT K) where
  | ran (p : TanProblem K) (hp : toTan e = .ok p) (r : RischResultK (TowerK.base : TowerK K 0) p.g)
  | refused (why : TanRefuse)

/-- **TD6. The run.** -/
def tanRun (e : ExprT K) : TanResult e :=
  match h : toTan e with
  | .error why => .refused why
  | .ok p => .ran p h (rischK₀ PD checkTowerS TowerK.base p.g)

end Run

/-! ## TD7: what an answer means -/

section Meaning

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **TD7. The meaning** in `T` at `X`, the parameters read by `κ : K →+* C` (ADR 0044's P-D7). -/
def TanResult.Holds {e : ExprT K} (κ : K →+* C) (T : TrigFns L) (X : L) : TanResult e → Prop
  | .ran _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) T X)
    | .notElementary =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval ((algebraMap C L).comp κ) T X)
    | .invalidTower _ => ¬ IsRegularTowerK (TowerK.base : TowerK K 0)
    | .unknown => True
  | .refused _ => True

end Meaning

section Valid

variable {K : Type} [Field K]

open Risch.Analytic in
/-- **TD7. Valid inputs** (ADR 0052's `Valid`, review M-1): `e` is defined in some germ model of
TP-S7's kind (parameters read by some `κ : K →+* ℂ`, any `z₀`, any `TrigFns` on `M z₀`). -/
def TanValid (e : ExprT K) : Prop :=
  ∃ (κ : K →+* ℂ) (z₀ : ℂ) (T : TrigFns (M z₀)), e.Defined ((algebraMap ℂ (M z₀)).comp κ) T (X z₀)

variable [CharZero K]

/-- **TD7. What a refusal reason claims about `e`**, for a run on the scope `S` (ADR 0052's A-D3:
only the scope reason mentions `S`): `outOfClass`, that `e` is outside `S`; `undefined`, that `e`
is defined in no germ model. `undefined` does not mention `S` (re-review L-1), so
`TanCompleteOn` is monotone in `S` (test `TanCompleteOn.mono`). -/
def TanRefuse.Meaning (S : ExprT K → Prop) (e : ExprT K) : TanRefuse → Prop
  | .outOfClass => ¬ S e
  | .undefined => ¬ TanValid e

end Valid

/-! ## TD8: the precondition, without the run's functions -/

section Class

variable {K : Type} [Field K]

/-- **TD8.** `a` is the affine form `α·x + β`, syntactically (ADR 0022's `linK` shapes). -/
inductive Affine : ExprT K → K → K → Prop
  | x : Affine .x 1 0
  | cst (c : K) : Affine (.cst c) 0 c
  | add {a b α₁ β₁ α₂ β₂} : Affine a α₁ β₁ → Affine b α₂ β₂ → Affine (.add a b) (α₁ + α₂) (β₁ + β₂)
  | neg {a α β} : Affine a α β → Affine (.neg a) (-α) (-β)
  | mulL {a b β₁ α₂ β₂} : Affine a 0 β₁ → Affine b α₂ β₂ → Affine (.mul a b) (β₁ * α₂) (β₁ * β₂)
  | mulR {a b α₁ β₁ β₂} : Affine a α₁ β₁ → α₁ ≠ 0 → Affine b 0 β₂ →
      Affine (.mul a b) (α₁ * β₂) (β₁ * β₂)
  | inv {a β} : Affine a 0 β → β ≠ 0 → Affine (.inv a) 0 β⁻¹

/-- **TD8.** `e` is a rational expression over `K` in `sin` and `cos` of rational multiples of
`θ = α·x + β`, with `x` nowhere else. -/
inductive RatTrig (α β : K) : ExprT K → Prop
  | cst (c : K) : RatTrig α β (.cst c)
  | add {a b} : RatTrig α β a → RatTrig α β b → RatTrig α β (.add a b)
  | mul {a b} : RatTrig α β a → RatTrig α β b → RatTrig α β (.mul a b)
  | neg {a} : RatTrig α β a → RatTrig α β (.neg a)
  | inv {a} : RatTrig α β a → RatTrig α β (.inv a)
  | zpow {a} (k : ℤ) : RatTrig α β a → RatTrig α β (.zpow a k)
  | sin {a} (r : ℚ) : r ≠ 0 → Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.sin a)
  | cos {a} (r : ℚ) : r ≠ 0 → Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.cos a)

variable [CharZero K]

/-- **TD8. The stage's class:** some `θ = α·x + β` with `α ≠ 0` such that `e` is rational in
`sin`, `cos` of rational multiples of `θ`, with at least one trig node. -/
def InTanClass (e : ExprT K) : Prop :=
  e.trigArgs ≠ [] ∧ ∃ α β : K, α ≠ 0 ∧ RatTrig α β e

end Class

/-! ## TD9: the stage's `CompleteOn` -/

section CompleteOnT

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TD9. ADR 0052's `CompleteOn` (A-D6) in this stage's realizations** (review M-1): sound in
every realization in which `e` is defined (TP-S3's), never refuses a valid input in scope `S`,
refuses every invalid input, and every refusal's reason is true of `e` for `S`. ADR 0052's rules
R1–R2 apply: `S` is a predicate on the input alone and `run` a specific computable `def`.
`sound` binds no `[CharZero L]` (A-D6 does): it is derivable, since `algebraMap C L` is injective
and `C` has characteristic 0 (re-review L-3). -/
structure TanCompleteOn (S : ExprT K → Prop) (run : (e : ExprT K) → TanResult e) : Prop where
  sound : ∀ (e : ExprT K) (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : K →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (T : TrigFns L) (X : L), X′ = 1 →
    e.Defined ((algebraMap C L).comp κ) T X → (run e).Holds κ T X
  total : ∀ e, TanValid e → S e → ∀ why, run e ≠ .refused why
  refused_of_invalid : ∀ e, ¬ TanValid e → ∃ why, run e = .refused why
  refused_meaning : ∀ e why, run e = .refused why → why.Meaning S e

end CompleteOnT

end Risch.TanP
