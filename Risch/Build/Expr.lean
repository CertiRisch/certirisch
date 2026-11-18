import Risch.Tower.Regular
import Risch.Tower.Uniqueness

/-!
# ADR 0008, S1: expressions and their meaning (D1, D2)

Moved from the signed-off draft (ADR 0008 v3, Appendix A; signed off 2026-11-09) unchanged,
apart from section structure and the proofs of the staged statements:

* **D1** `Expr`, `Expr.subterms` (with `ins`, `post`), `Expr.children`.
* **D2** `ExpLog` (an exp/log structure: `E` on the additive subgroup `A`, `Lg` on `P`, seven
  laws), `Expr.eval`, `Expr.Defined`, `Cond`, `Expr.conditions`, `Cond.Holds`, `Expr.LocalOK`.
* Statements proved here (S1): `Expr.defined_iff`, `Expr.defined_iff_conditions`.
* Proved in the draft and moved: the derived laws (`E_zero`, `Lg_mul`, `deriv_Lg`), `trivial`,
  `expLog_nonempty`; the re-review's `Neg1.lean` lemmas (`E_neg_mul`, `div_mem_P`,
  `neg_one_not_mem_P`, `log_add_log_neg_undefined`, `log_neg_one_undefined`); `negTwo`,
  `logNegTwo_defined` (why only `κ = −1` is `undefined`); `logConst_ne_zero`; `no_hom_charP`.

The formal tower model and `logTwo_not_forced` are in `Risch/Build/Model.lean`.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-! ## D1: expressions -/

/-- **D1.** Exp/log expressions over `ℚ(x)`. Sugar (`a − b`, `a / b`, rational powers,
hyperbolic functions, short decimals) lives in the parser (untrusted, stage S6), not here. -/
inductive Expr where
  | x
  | rat (q : ℚ)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | inv (a : Expr)
  | zpow (a : Expr) (k : ℤ)
  | exp (a : Expr)
  | log (a : Expr)
  deriving DecidableEq, Repr, Inhabited

namespace Expr

/-- Append `e` unless it is already listed (syntactic deduplication). -/
def ins (e : Expr) (acc : List Expr) : List Expr := if e ∈ acc then acc else acc ++ [e]

/-- Post-order traversal into an accumulator. -/
def post : Expr → List Expr → List Expr
  | .x, acc => ins .x acc
  | .rat q, acc => ins (.rat q) acc
  | .add a b, acc => ins (.add a b) (b.post (a.post acc))
  | .mul a b, acc => ins (.mul a b) (b.post (a.post acc))
  | .neg a, acc => ins (.neg a) (a.post acc)
  | .inv a, acc => ins (.inv a) (a.post acc)
  | .zpow a k, acc => ins (.zpow a k) (a.post acc)
  | .exp a, acc => ins (.exp a) (a.post acc)
  | .log a, acc => ins (.log a) (a.post acc)

/-- **D1.** The subterms of `e`, children first, each once (syntactic equality); `e` is last.
Every position a certificate or a report cites is an index into this list, **computed from `e`**
(rule 9c). -/
def subterms (e : Expr) : List Expr := e.post []

/-- The immediate children. -/
def children : Expr → List Expr
  | .x | .rat _ => []
  | .add a b | .mul a b => [a, b]
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => [a]

/-! ## D2: the meaning — exp/log structures -/

end Expr

/-- **D2.** An exp/log structure on a differential field `L`: `E` is defined on the additive
subgroup `A`, `Lg` on the set `P` (the "positive" elements); `E` is a homomorphism from `A` onto
`P` with inverse `Lg`, and `E` satisfies the derivative law. The derived laws are below
(`E_zero`, `Lg_mul`, `deriv_Lg`). **The intended real model** (ADR 0037, `Risch.Analytic.realS`):
the field of meromorphic germs at a point `r`, `A` the germs analytic at `r`, `P` those positive at
`r`, `E = Real.exp ∘ ·`, `Lg = Real.log ∘ ·`; a statement at every point of an interval is a
statement on the interval. So `A ≠ L`: `exp(1/x)` is undefined at `r = 0` (`conditions`). **A complex
model** (ADR 0040, `Risch.Analytic.cS`): at a real point `r`, the field of complex meromorphic germs
at `r`; `A` the germs analytic at `r` whose imaginary part on the real axis near `r` is the
restriction of a `u : ℝ → ℝ`, real-analytic on `[0, r]`, with `u 0 ∈ ℚ`; `E = Complex.exp ∘ ·`,
`P = E(A)`, `Lg = E⁻¹` on `P`. It hosts `e^{iqx}` at every real point. `iπ ∉ A`, as
`neg_one_not_mem_P` requires of every structure. The functional equations are what pin the constants:
`Lg (2 * X) = Lg X` forces `E 0 = 2` (`E_zero`, `Lg_mul`). -/
structure ExpLog (L : Type u) [Field L] [Differential L] where
  A : AddSubgroup L
  P : Set L
  E : L → L
  Lg : L → L
  P_ne_zero : ∀ p ∈ P, p ≠ 0
  E_mem : ∀ a ∈ A, E a ∈ P
  Lg_mem : ∀ p ∈ P, Lg p ∈ A
  E_add : ∀ a ∈ A, ∀ b ∈ A, E (a + b) = E a * E b
  E_Lg : ∀ p ∈ P, E (Lg p) = p
  Lg_E : ∀ a ∈ A, Lg (E a) = a
  deriv_E : ∀ a ∈ A, (E a)′ = a′ * E a

namespace ExpLog

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L)

/-- Derived: `E 0 = 1`. -/
theorem E_zero : S.E 0 = 1 := by
  have h := S.E_add 0 S.A.zero_mem 0 S.A.zero_mem
  rw [add_zero] at h
  have hne := S.P_ne_zero _ (S.E_mem 0 S.A.zero_mem)
  have : S.E 0 * (S.E 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact absurd h0 hne
  · exact sub_eq_zero.mp h1

/-- Derived: `Lg (u * v) = Lg u + Lg v` on `P` (no closure of `P` is assumed). -/
theorem Lg_mul {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : S.Lg (p * q) = S.Lg p + S.Lg q := by
  have hA := S.A.add_mem (S.Lg_mem p hp) (S.Lg_mem q hq)
  conv_lhs => rw [← S.E_Lg p hp, ← S.E_Lg q hq, ← S.E_add _ (S.Lg_mem p hp) _ (S.Lg_mem q hq)]
  exact S.Lg_E _ hA

/-- Derived: the derivative law of `Lg`. -/
theorem deriv_Lg {p : L} (hp : p ∈ S.P) : (S.Lg p)′ = p′ / p := by
  have hne := S.P_ne_zero p hp
  have h := S.deriv_E _ (S.Lg_mem p hp)
  rw [S.E_Lg p hp] at h
  rw [h, mul_div_cancel_right₀ _ hne]

/-- **Consistency of D2's axioms** (the trivial structure: `A = 0`, `P = {1}`). Not a useful
model — only `exp 0` and `log 1` are defined in it. The meaningful witnesses are the formal tower
model (`towerModel`, `e2eModel`; stated, proved in S1) and the real model (S7). -/
def trivial (L : Type u) [Field L] [Differential L] : ExpLog L where
  A := ⊥
  P := {1}
  E := fun _ => 1
  Lg := fun _ => 0
  P_ne_zero := by rintro p rfl; exact one_ne_zero
  E_mem := by intro a _; rfl
  Lg_mem := by intro p _; exact AddSubgroup.zero_mem _
  E_add := by intro a _ b _; rw [mul_one]
  E_Lg := by rintro p rfl; rfl
  Lg_E := by intro a ha; exact ((AddSubgroup.mem_bot).mp ha).symm
  deriv_E := by
    intro a ha
    rw [(AddSubgroup.mem_bot).mp ha, Derivation.map_one_eq_zero, Derivation.map_zero, zero_mul]

/-- **Consistency of D2's axioms**, as a theorem: every differential field carries an exp/log
structure (`trivial`). -/
theorem expLog_nonempty (L : Type u) [Field L] [Differential L] : Nonempty (ExpLog L) :=
  ⟨trivial L⟩

/-! The next three lemmas are the ADR 0008 re-review's (`~/scratch/review-adr8v2/d/Neg1.lean`,
`notes/reviews/2026-11-09-adr8-v2.md`, M-1), adopted unchanged apart from the namespace (theirs
was `Rev`) and these docstrings. -/

/-- `E(−a)·E a = 1` (re-review, `Neg1.lean`). -/
theorem E_neg_mul {a : L} (ha : a ∈ S.A) : S.E (-a) * S.E a = 1 := by
  rw [← S.E_add _ (S.A.neg_mem ha) _ ha, neg_add_cancel, S.E_zero]

/-- `P` is closed under quotients (re-review, `Neg1.lean`). -/
theorem div_mem_P {p q : L} (hp : p ∈ S.P) (hq : q ∈ S.P) : p / q ∈ S.P := by
  have hpA := S.Lg_mem p hp
  have hqA := S.Lg_mem q hq
  have hm := S.E_mem _ (S.A.add_mem hpA (S.A.neg_mem hqA))
  rw [S.E_add _ hpA _ (S.A.neg_mem hqA), S.E_Lg p hp] at hm
  have hq0 := S.P_ne_zero q hq
  have h1 := E_neg_mul S hqA
  rw [S.E_Lg q hq] at h1
  have : S.E (-S.Lg q) = q⁻¹ := eq_inv_of_mul_eq_one_left h1
  rwa [this, ← div_eq_mul_inv] at hm

/-- `−1 ∉ P` in characteristic 0 (re-review, `Neg1.lean`): `c = Lg(−1)` has `E(2c) = 1`, so
`2c = 0`, `c = 0` and `−1 = E 0 = 1`. **No `A` changes this**: `log(−1) = iπ` is outside every
exp/log structure. -/
theorem neg_one_not_mem_P [CharZero L] : (-1 : L) ∉ S.P := by
  intro h
  set c := S.Lg (-1) with hc
  have hcA : c ∈ S.A := S.Lg_mem _ h
  have hE : S.E c = -1 := S.E_Lg _ h
  have h2 : S.E (c + c) = 1 := by rw [S.E_add _ hcA _ hcA, hE]; ring
  have h3 : S.Lg (S.E (c + c)) = c + c := S.Lg_E _ (S.A.add_mem hcA hcA)
  have h4 : S.Lg (S.E 0) = 0 := S.Lg_E _ S.A.zero_mem
  rw [h2] at h3
  rw [S.E_zero, h3] at h4
  have hc0 : c = 0 := by
    have : (2 : L) * c = 0 := by rw [two_mul]; exact h4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne_zero
    · exact h
  rw [hc0, S.E_zero] at hE
  have : (2 : L) = 0 := by linear_combination hE
  exact two_ne_zero this

end ExpLog

namespace Expr

variable {L : Type u} [Field L] [Differential L]

/-- **D2.** The value of `e` (total: `0⁻¹ = 0`, `E` and `Lg` junk outside `A` and `P`). -/
def eval (S : ExpLog L) (X : L) : Expr → L
  | .x => X
  | .rat q => (q : L)
  | .add a b => a.eval S X + b.eval S X
  | .mul a b => a.eval S X * b.eval S X
  | .neg a => - a.eval S X
  | .inv a => (a.eval S X)⁻¹
  | .zpow a k => a.eval S X ^ k
  | .exp a => S.E (a.eval S X)
  | .log a => S.Lg (a.eval S X)

/-- **D2.** `e` is defined in `S` at `X`: every inverted argument (and every argument of a
negative power) is nonzero, every `exp` argument is in `A`, and every `log` argument is in `P`
(the **conditions**, listed by `conditions`). -/
def Defined (S : ExpLog L) (X : L) : Expr → Prop
  | .x | .rat _ => True
  | .add a b | .mul a b => a.Defined S X ∧ b.Defined S X
  | .neg a => a.Defined S X
  | .inv a => a.Defined S X ∧ a.eval S X ≠ 0
  | .zpow a k => a.Defined S X ∧ (k < 0 → a.eval S X ≠ 0)
  | .exp a => a.Defined S X ∧ a.eval S X ∈ S.A
  | .log a => a.Defined S X ∧ a.eval S X ∈ S.P

/-- **D2.** One condition for `e` to be defined (review M-1). In the real model on an interval
`I`: `nonzero a`, `a` is not identically zero on `I` (`a ≠ 0` in `L`); `expArg a`, `a` is analytic
on `I` (`a ∈ A`); `logArg a`, `a` is analytic and positive on `I` (`a ∈ P`). v1 listed only the `log` arguments and said that
"`A` is everything"; it is not, and `exp(1/x)` has a condition (`expArg (1/x)`) and no `log`. -/
-- (v3, re-review L-2: in the model these are statements about elements of `L`: `nonzero a` is
-- "not identically zero on `I`", so `1/x` on `I ∋ 0` is defined; a caller who wants a pointwise
-- meaning restricts `I`. `expArg`, `logArg` likewise as elements of `A` and `P`.)
inductive Cond where
  | nonzero (a : Expr)
  | expArg (a : Expr)
  | logArg (a : Expr)
  deriving DecidableEq, Repr

/-- **D2.** The conditions of `e`, one per `inv`, negative `zpow`, `exp` and `log` subterm,
computed from `e` in `e.subterms` order. The output of `integrateExpr` lists them (S6); the
statements assume `Defined`, which is exactly all of them (`defined_iff_conditions`). -/
def conditions (e : Expr) : List Cond :=
  e.subterms.filterMap fun
    | .inv a => some (.nonzero a)
    | .zpow a k => if k < 0 then some (.nonzero a) else none
    | .exp a => some (.expArg a)
    | .log a => some (.logArg a)
    | _ => none

/-- **D2.** What a condition says in `S` at `X`. -/
def Cond.Holds (S : ExpLog L) (X : L) : Cond → Prop
  | .nonzero a => a.eval S X ≠ 0
  | .expArg a => a.eval S X ∈ S.A
  | .logArg a => a.eval S X ∈ S.P

/-- The local condition of one node (`Defined` is these, over all subterms: `defined_iff`). -/
def LocalOK (S : ExpLog L) (X : L) : Expr → Prop
  | .inv a => a.eval S X ≠ 0
  | .zpow a k => k < 0 → a.eval S X ≠ 0
  | .exp a => a.eval S X ∈ S.A
  | .log a => a.eval S X ∈ S.P
  | _ => True

/-- Membership in `ins`. -/
@[simp] theorem mem_ins {s e : Expr} {acc : List Expr} : s ∈ ins e acc ↔ s ∈ acc ∨ s = e := by
  unfold ins; split_ifs with h
  · exact ⟨Or.inl, fun h' => h'.elim id (fun h'' => h'' ▸ h)⟩
  · simp

/-- All subterms with repetitions (children first, `e` last): `subterms` without deduplication. -/
def allSub : Expr → List Expr
  | .x => [.x]
  | .rat q => [.rat q]
  | .add a b => a.allSub ++ b.allSub ++ [.add a b]
  | .mul a b => a.allSub ++ b.allSub ++ [.mul a b]
  | .neg a => a.allSub ++ [.neg a]
  | .inv a => a.allSub ++ [.inv a]
  | .zpow a k => a.allSub ++ [.zpow a k]
  | .exp a => a.allSub ++ [.exp a]
  | .log a => a.allSub ++ [.log a]

theorem mem_post {s : Expr} (e : Expr) : ∀ acc : List Expr, s ∈ e.post acc ↔ s ∈ acc ∨ s ∈ e.allSub := by
  induction e with
  | x => intro acc; simp [post, allSub]
  | rat q => intro acc; simp [post, allSub]
  | add a b iha ihb => intro acc; simp only [post, allSub, mem_ins, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | mul a b iha ihb => intro acc; simp only [post, allSub, mem_ins, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | neg a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | inv a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | zpow a k ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | exp a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | log a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto

/-- Membership in `subterms` is membership in `allSub`. -/
theorem mem_subterms {s e : Expr} : s ∈ e.subterms ↔ s ∈ e.allSub := by
  rw [subterms, mem_post]; simp

theorem mem_subterms_add {s a b : Expr} : s ∈ (Expr.add a b).subterms ↔
    s = .add a b ∨ s ∈ a.subterms ∨ s ∈ b.subterms := by
  simp only [mem_subterms, allSub, List.mem_append, List.mem_singleton]; tauto

theorem mem_subterms_mul {s a b : Expr} : s ∈ (Expr.mul a b).subterms ↔
    s = .mul a b ∨ s ∈ a.subterms ∨ s ∈ b.subterms := by
  simp only [mem_subterms, allSub, List.mem_append, List.mem_singleton]; tauto

theorem mem_subterms_unary {s a : Expr} {f : Expr → Expr}
    (hf : (f a).allSub = a.allSub ++ [f a]) :
    s ∈ (f a).subterms ↔ s = f a ∨ s ∈ a.subterms := by
  simp only [mem_subterms, hf, List.mem_append, List.mem_singleton]; tauto

/-- `Defined` is the local condition at every subterm; in particular every obligation is in `P`.
(Statement signed off; proof: induction on `e` with `post`'s membership, stage S1.) -/
theorem defined_iff (S : ExpLog L) (X : L) (e : Expr) :
    e.Defined S X ↔ ∀ s ∈ e.subterms, s.LocalOK S X := by
  induction e with
  | x => simp [Defined, subterms, post, ins, LocalOK]
  | rat q => simp [Defined, subterms, post, ins, LocalOK]
  | add a b iha ihb =>
    simp only [Defined, iha, ihb, mem_subterms_add]
    constructor
    · rintro ⟨ha, hb⟩ s (rfl | hs | hs)
      · trivial
      · exact ha s hs
      · exact hb s hs
    · intro h; exact ⟨fun s hs => h s (.inr (.inl hs)), fun s hs => h s (.inr (.inr hs))⟩
  | mul a b iha ihb =>
    simp only [Defined, iha, ihb, mem_subterms_mul]
    constructor
    · rintro ⟨ha, hb⟩ s (rfl | hs | hs)
      · trivial
      · exact ha s hs
      · exact hb s hs
    · intro h; exact ⟨fun s hs => h s (.inr (.inl hs)), fun s hs => h s (.inr (.inr hs))⟩
  | neg a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := Expr.neg) rfl]
    constructor
    · rintro h s (rfl | hs)
      · trivial
      · exact h s hs
    · intro h s hs; exact h s (.inr hs)
  | inv a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := Expr.inv) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩
  | zpow a k ih =>
    simp only [Defined, ih, mem_subterms_unary (f := fun a => Expr.zpow a k) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩
  | exp a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := Expr.exp) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩
  | log a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := Expr.log) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩

/-- The condition (if any) one subterm contributes to `conditions`. -/
def condOf : Expr → Option Cond
  | .inv a => some (.nonzero a)
  | .zpow a k => if k < 0 then some (.nonzero a) else none
  | .exp a => some (.expArg a)
  | .log a => some (.logArg a)
  | _ => none

theorem conditions_eq (e : Expr) : e.conditions = e.subterms.filterMap condOf := by
  rfl

theorem localOK_iff_condOf (S : ExpLog L) (X : L) (s : Expr) :
    s.LocalOK S X ↔ ∀ c, condOf s = some c → c.Holds S X := by
  cases s with
  | zpow a k =>
    by_cases hk : k < 0 <;> simp [LocalOK, condOf, hk, Cond.Holds]
  | _ => simp [LocalOK, condOf, Cond.Holds]

/-- **The output's conditions are complete** (review M-1): `e` is defined exactly when every
listed condition holds. (Signed off; proved in S1 from `defined_iff`.) -/
theorem defined_iff_conditions (S : ExpLog L) (X : L) (e : Expr) :
    e.Defined S X ↔ ∀ c ∈ e.conditions, c.Holds S X := by
  rw [defined_iff, conditions_eq]
  simp only [List.mem_filterMap, localOK_iff_condOf]
  constructor
  · rintro h c ⟨s, hs, hc⟩; exact h s hs c hc
  · intro h s hs c hc; exact h c ⟨s, hs, hc⟩

end Expr

section Statements

variable {L : Type u} [Field L] [Differential L]

/-- **Characteristic `p` (checklist item 2).** No ring hom from `ℚ(x)` into a field of
characteristic `p > 0`, so Rep needs `[CharZero L]`: the trivial structure exists there, and `x`
is defined in it. (v1 had only `ZMod 2`; review L-6.) -/
theorem no_hom_charP {F : Type u} [Field F] (p : ℕ) [CharP F p] (hp : p ≠ 0) (φ : Lvl 0 →+* F) :
    False := by
  have h : (p : Lvl 0) * (p : Lvl 0)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp)
  have h2 := congrArg φ h
  rw [map_mul, map_one, map_natCast, CharP.cast_eq_zero, zero_mul] at h2
  exact zero_ne_one h2

/-- `log u + log(−u)` is defined in no structure (characteristic 0; re-review, `Neg1.lean`). -/
theorem log_add_log_neg_undefined [CharZero L] (S : ExpLog L) (u : Expr) (X : L) :
    ¬ (Expr.add (.log u) (.log (.neg u))).Defined S X := by
  rintro ⟨⟨_, hu⟩, ⟨_, hnu⟩⟩
  simp only [Expr.eval] at hu hnu
  have := S.div_mem_P hnu hu
  rw [neg_div, div_self (S.P_ne_zero _ hu)] at this
  exact S.neg_one_not_mem_P this

/-- `log(−1)` is defined in no structure (characteristic 0; re-review, `Neg1.lean`). -/
theorem log_neg_one_undefined [CharZero L] (S : ExpLog L) (X : L) :
    ¬ (Expr.log (.rat (-1))).Defined S X := by
  rintro ⟨_, h⟩
  simp only [Expr.eval, Rat.cast_neg, Rat.cast_one] at h
  exact S.neg_one_not_mem_P h

/-- The new constant is not `0`, and differs from every constant whose `E` is `1`: `κ ≠ 1`, so
`c ≠ 0` (`E 0 = 1`). (Corollary of R; for the record.) -/
theorem logConst_ne_zero [CharZero L] (S : ExpLog L) {c : L} (hc : c ∈ S.A) {κ : ℚ} (hκ : κ ≠ 1)
    (hE : S.E c = κ) : c ≠ 0 := by
  rintro rfl
  rw [S.E_zero] at hE
  have h1 : ((κ : ℚ) : L) = ((1 : ℚ) : L) := by rw [← hE, Rat.cast_one]
  exact hκ (Rat.cast_injective h1)

end Statements

section NegTwo

variable {L : Type} [Field L] [Differential L] [CharZero L]

omit [Differential L] in
theorem intCast_inj_L {n m : ℤ} (h : (n : L) = (m : L)) : n = m := Int.cast_injective h

omit [Differential L] in
theorem negTwo_zpow_inj {n m : ℤ} (h : ((-2 : L)) ^ n = (-2 : L) ^ m) : n = m := by
  have h' : (((-2 : ℚ) ^ n : ℚ) : L) = (((-2 : ℚ) ^ m : ℚ) : L) := by push_cast; exact h
  have hq := Rat.cast_injective h'
  have hsq : ((4 : ℚ)) ^ n = (4 : ℚ) ^ m := by
    have h4 : (4 : ℚ) = (-2) ^ (2 : ℤ) := by norm_num
    rw [h4, ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, hq, ← zpow_mul, mul_comm]
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 4) (by norm_num) hsq

open Classical in
/-- An exp/log structure with `−2 ∈ P`: `A = ℤ` (as constants), `E n = (−2)ⁿ` (v3). -/
noncomputable def negTwo : ExpLog L where
  A := AddSubgroup.zmultiples 1
  P := Set.range fun n : ℤ => (-2 : L) ^ n
  E := fun a => if h : ∃ n : ℤ, a = n then (-2 : L) ^ h.choose else 1
  Lg := fun p => if h : ∃ n : ℤ, p = (-2 : L) ^ n then (h.choose : L) else 0
  P_ne_zero := by
    rintro p ⟨n, rfl⟩; exact zpow_ne_zero _ (by norm_num)
  E_mem := by
    rintro a ⟨n, rfl⟩
    have h : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    simp only [dif_pos h]; exact ⟨_, rfl⟩
  Lg_mem := by
    rintro p ⟨n, rfl⟩
    have h : ∃ k : ℤ, (-2 : L) ^ n = (-2 : L) ^ k := ⟨n, rfl⟩
    simp only [dif_pos h]; exact ⟨h.choose, by simp⟩
  E_add := by
    rintro a ⟨n, rfl⟩ b ⟨m, rfl⟩
    have ha : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    have hb : ∃ k : ℤ, m • (1 : L) = k := ⟨m, by simp⟩
    have hab : ∃ k : ℤ, n • (1 : L) + m • (1 : L) = k := ⟨n + m, by simp⟩
    simp only [dif_pos ha, dif_pos hb, dif_pos hab]
    have e1 : ha.choose = n := intCast_inj_L (by rw [← ha.choose_spec]; simp)
    have e2 : hb.choose = m := intCast_inj_L (by rw [← hb.choose_spec]; simp)
    have e3 : hab.choose = n + m := intCast_inj_L (by rw [← hab.choose_spec]; simp)
    rw [e1, e2, e3, zpow_add₀ (by norm_num)]
  E_Lg := by
    rintro p ⟨n, rfl⟩
    have h : ∃ k : ℤ, (-2 : L) ^ n = (-2 : L) ^ k := ⟨n, rfl⟩
    have e : h.choose = n := (negTwo_zpow_inj h.choose_spec).symm
    have h2 : ∃ k : ℤ, ((h.choose : ℤ) : L) = k := ⟨h.choose, rfl⟩
    simp only [dif_pos h, dif_pos h2]
    rw [← intCast_inj_L h2.choose_spec, e]
  Lg_E := by
    rintro a ⟨n, rfl⟩
    have ha : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    have e1 : ha.choose = n := intCast_inj_L (by rw [← ha.choose_spec]; simp)
    simp only [dif_pos ha]
    have h : ∃ k : ℤ, (-2 : L) ^ ha.choose = (-2 : L) ^ k := ⟨_, rfl⟩
    simp only [dif_pos h]
    rw [← negTwo_zpow_inj h.choose_spec, e1]; simp
  deriv_E := by
    rintro a ⟨n, rfl⟩
    have ha : ∃ k : ℤ, n • (1 : L) = k := ⟨n, by simp⟩
    simp only [dif_pos ha]
    have hc : ((-2 : L) ^ ha.choose) = (((-2 : ℚ) ^ ha.choose : ℚ) : L) := by push_cast; rfl
    have h1 : ((((-2 : ℚ) ^ ha.choose : ℚ) : L))′ = 0 := Risch.derivation_ratCast _ _
    have h2 : (n • (1 : L))′ = 0 := by
      have hn : n • (1 : L) = ((n : ℚ) : L) := by simp
      rw [hn]; exact Risch.derivation_ratCast _ _
    rw [h2, zero_mul, hc, h1]

end NegTwo

/-- **The `undefined` rule cannot cover every `κ < 0`** (v3; the brief's wording was "`κ < 0` and
`N = 1`"): `log(−2)` is defined in an exp/log structure on `ℚ(x)` with `X′ = 1` (`negTwo`:
`A = ℤ`, `E n = (−2)ⁿ`; `E` need not be continuous). So a `logConst` report with `κ = −2` claims a
relation that can hold, and only `κ = −1` is `undefined` (`neg_one_not_mem_P`). -/
theorem logNegTwo_defined :
    letI : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
    ∃ S : ExpLog (Lvl 0), (Lvl.x 0)′ = 1 ∧ (Expr.log (.rat (-2))).Defined S (Lvl.x 0) := by
  let _ : Differential (Lvl 0) := ⟨(Tower.base : Tower 0).D⟩
  exact ⟨negTwo, Tower.D_base_x, trivial, ⟨1, by simp [Expr.eval]⟩⟩

end Risch.Build
