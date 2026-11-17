import Risch.Spec.Tower.Descent

/-!
# The integrator's transcendental core (S1): the level interface (E4–E5g)

E4: `LevelImpl`, a level's implementations by programs over the level below, with their
per-implementation obligations; `StepDecidesQ` (amendment C v2 with the re-check's L1 factoring:
`step_decides` assumes `QLogQ (T.snoc s) q` for every class, amending amendment B's). E5: the
composed implementation `implComp`, the specification program `spec`, the library oracle,
`specAnswer`. E5g: `QLogQ`, `libKind`, `P11bLevel` (the concrete implementation's interface).

ADR 0036 (signed off by the lead 2026-11-16, draft v3), Appendix A; amendment B (§13, draft v3),
Appendix C.1; amendment C (§14, signed off by the lead 2026-11-17), Appendix D.1. Built at M3.
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open scoped Differential

universe u

/-! ## E4–E5g: verbatim from Appendix A (v3) with the marked amendment-B and amendment-C edits
(Appendix D.1); `emptyClass`, `CompBelow` and `Comp` are in `Classes.lean`. -/

/-- The ℚ-log shape of a `pld` question at level `T` (`b1At_qlog`'s precondition: `η = Db`, `α` of
ℚ-log form). Other questions are unconstrained.
**Amendment C v2 (review H1):** moved above `LevelImpl`, whose `step_decides` now assumes it; an
`rdeE`/`dv` question is ℚ-log only on a P11a tower (`T.IsLogBelowExp`, where `rdeELib`/`dvLib`
are specified), with a ℚ-log coefficient for `rdeE`. P11a's trees ask them only there (P11a towers
are closed under prefixes), so `step_qlog`/`step_qlog_coeff` stay provable. -/
def QLogQ {n : ℕ} (T : Tower n) : LQ n → Prop
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ∃ b, η = T.D b ∧ QLog.IsQLogForm α
  | .prde g _ _ => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm g  -- amendment B
  | .ld α => letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm α        -- amendment B
  -- amendment C v2 (review H1): `IsLogBelowExp` folded in
  | .rdeE β _ => T.IsLogBelowExp ∧ (letI : Differential (Lvl n) := ⟨T.D⟩; QLog.IsQLogForm β)
  | .dv _ => T.IsLogBelowExp
  | _ => True

/-- **`step_decides` for one question and one tree** (amendment C v2; factored out at the re-check,
L1, so its controls can state it for a single tree). **The `QLogQ (T.snoc s) q` antecedent is
amendment C v2's (review H1), for every class**, amending amendment B's `step_decides` too: a
non-`pld` `QLogQ` question's tree, under a checked strategy decisive on it, gives a checked answer
or `.no`. -/
def StepDecidesQ {n : ℕ} (T : Tower n) (s : Step n) (q : LQ (n + 1))
    (t : Prog (levelClass.{u} T) (IOut ((levelClass.{u} (T.snoc s)).A q))) : Prop :=
  QLogQ (T.snoc s) q →  -- amendment C v2 (review H1), every class
  (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ t →
    (∃ a, t.eval σ = .ans a ∧ (levelClass.{u} (T.snoc s)).chk q a = true) ∨ t.eval σ = .no

/-- **E4a. `LevelImpl`.** For every regular tower step `T.snoc s`, an implementation of the step's
level questions by programs over the level below; and of level 0's by computation. The fields
are S1's per-implementation obligations (ADR 0034 §6.3, CLAUDE.md item 13). `pld` questions are
always `open` (passed through to the oracle): they are the leaves, at level 0 too (review L1).
`LevelImpl` is the contract SOUNDNESS needs (S24 holds for every `LevelImpl`). The never-`unknown`
and verdict statements (S23, S25, S26) need more, and are stated for `P11bLevel` (E5g, review
H1): implementations whose trees refine the P11b provenance bodies and ask only ℚ-log `pld`
questions.
**Amendment B (v2, review M3): `prde` and `ld` are IMPLEMENTED questions, not leaves.** So
`base_decides`/`step_decides` apply to them, `levelOracle` still answers only `pld`, and
`pld_open`/`base_pld_open` are unchanged. `base` answers them at level 0 by computation, with an
answer its checker accepts: exactly `prdeLib Tower.base …` for `prde`, and a correct `yes` or
`ldLib Tower.base α`'s `no` for `ld`. Their trees at a step are the P11b bodies that run `param`
and `logDeriv3` (M2), so under `step_decides` a `prde` tree must equal `prdeLib` **value by
value** under every checked, decisive strategy, and an `ld` tree's `no` must be `ldLib`'s (its
`yes` is checked semantically): M3's value-level obligations (§13.7).
**Amendment C: `rdeE` and `dv` are implemented questions** too. At an exp step of a P11a tower
their trees are P11a's `rdeExp`/`derivExp` (asking `pld` leaves and `rdeE`/`dv` one level down); at
a log step of a P11a tower and at level 0 they ask nothing (P11a's driver cites nothing there,
`rdeELib_ne_none_logTower`, C7) and return `rdeELib`'s/`dvLib`'s answer; off P11a's class they
return `.open_` (`libKind` is `none` there, so `refines` asks for it).
**Amendment C v2 (review H1): `step_decides` assumes `QLogQ (T.snoc s) q`, for EVERY class.**
Without it, off P11a's class `refines` forces `.open_` while `step_decides` forbids it for a
question-free tree (`no_question_free_open`, D.2); and a `prde` question with a non-ℚ-log
coefficient, where `prdeLib` is `none`, may have no checked answer at all (M3's obligation-1 work,
§12.8). So this also amends amendment B's `step_decides` for `prde`/`ld`, consistently with
`step_qlog`/`step_qlog_coeff` (amendment B v3). Nothing is lost: S26 starts at `int f` (`QLogQ`
`True`) and asks only `QLogQ` questions, by induction along `implComp`. Under `step_decides` an
`rdeE`/`dv` tree's `no` is true, hence the library's (`rdeELib_eq_no_of_ok`,
`dvLib_eq_no_of_ok`; its `sol` is checked directly): M3's obligation C-1 (§14.8).
**Amendment found during M4 (the lead, 2026-11-17; §14.11): `base_decides` has `step_decides`'
form** (a checked answer or `.no`), not only "not `.open_`". Otherwise a level-0 answer the checker
rejects passes `int f` through, and the specification answers `unknown` at level 0
(`base_unchecked_unknown`), so S26 and S23 would not follow from the fields. -/
structure LevelImpl where
  base : Impl emptyClass (levelClass.{u} Tower.base)
  step : ∀ {n : ℕ} (T : Tower n) (s : Step n), Impl (levelClass.{u} T) (levelClass.{u} (T.snoc s))
  base_sound : ImplSound base
  step_sound : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplSound (step T s)
  base_exact : ImplExact base
  step_exact : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplExact (step T s)
  base_decides : ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ (base q) →
      (∃ a, (base q).eval σ = .ans a ∧ (levelClass.{u} Tower.base).chk q a = true) ∨
        (base q).eval σ = .no  -- amendment found during M4 (§14.11): `step_decides`' form
  step_decides : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
      ∀ q, StepDecidesQ.{u} T s q (step T s q)  -- amendment C v2 (re-check L1: factored)
  pld_open : ∀ {n} (T : Tower n) (s : Step n) η α σ, (step T s (LQ.pld η α)).eval σ = .open_
  base_pld_open : ∀ η α σ, (base (LQ.pld η α)).eval σ = .open_

/-! ## E5: the composed class and the specification program -/

/-- **E5b.** The composed implementation of a level's questions over everything below
(S0's `flatten`, iterated; `implSound_comp` and `flatten_complete` compose its obligations). -/
def implComp (L : LevelImpl.{u}) : {n : ℕ} → (T : Tower n) → Impl (CompBelow.{u} T) (levelClass.{u} T)
  | 0, .base => L.base
  | _, .snoc T s => fun q => flatten (implComp L T) (L.step T s q)

/-- **E5d. The specification program** for `∫ f` on `T`: the tower check (data-level
`invalidTower`), then the level question `int f`, flattened through every level below. -/
def spec (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Prog (Comp.{u} T) (Res (TowerIntegralCert T f) (TowerRelation T)) :=
  match checkTower T with
  | .relation w => .ret (.invalid w)
  | _ => flatten (implComp L T) (.ask (LQ.int f) fun o => match o with
      | some (some c) => .ret (.pos c)
      | some none => .ret .neg   -- a passed-through semantic no is negative (rule 2, E3)
      | none => .ret .neg)

/-- **E5e. The library oracle:** the deterministic `combFam` answers `pld` questions (the leaves);
nothing else is asked of an oracle (every other question is implemented). -/
def levelOracle {n : ℕ} (T : Tower n) : Oracle (levelClass.{u} T) := fun q => match q with
  | .pld η α => some (combFam T η α)
  | _ => none

def oracleBelow : {n : ℕ} → (T : Tower n) → Oracle (CompBelow.{u} T)
  | 0, .base => fun e => e.elim
  | _, .snoc T _ => fun q => match q with
    | .inl q => oracleBelow T q
    | .inr q => levelOracle T q

def libOracle {n : ℕ} (T : Tower n) : Oracle (Comp.{u} T) := fun q => match q with
  | .inl q => oracleBelow T q
  | .inr q => levelOracle T q

/-- **E5f. The specification's answer** (review M4: for proofs and M5's measurement only, NOT an
entry point). S0's report of the specification program under the library oracle. The user-facing
run stays `risch`, proved to refine this tree on verdicts (S23); ARCHITECTURE v2 §2.7's decision
("`Prog` is not adopted as the executable representation") stands. `noncomputable` keeps it out
of compiled code; M5's harness evaluates a test-local copy, checked equal by `rfl`. -/
noncomputable def specAnswer (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{u} T).Q Unit :=
  report (libOracle T) (spec L T f)

/-! ## E5g: the concrete implementation's interface (review H1) -/

/-- Outcome kinds, to compare a composed implementation with a library procedure. -/
def ioutKind {A : Type} : IOut A → Option Bool
  | .ans _ => some true
  | .no => some false
  | .open_ => none

/-- The library's outcome on a level question, with the library oracle `combFam`: `int` by
`runUW`, `li` by the drivers' LimitedIntegrate, `rde` by `rdeFromParam`; `pld` is a leaf (`none`:
never implemented). -/
def libKind {n : ℕ} (T : Tower n) : LQ n → Option Bool
  | .int a => match runUW combFam T a with
    | .int .. => some true
    | .no => some false
    | _ => none
  | .li α η => match (drvs combFam T).li α η with
    | some (.sol _ _, _) => some true
    | some (.no, _) => some false
    | _ => none
  | .rde c hs g' => match rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g' with
    | .sol _ => some true
    | .no => some false
    | _ => none
  | .pld _ _ => none
  -- amendment B (v2, review M3; a definition change for sign-off): an answer iff the library
  -- answers with no cited question (`prdeLib`/`ldLib`); otherwise the question is passed through
  | .prde g M rhs => match prdeLib T g M rhs with
    | some _ => some true
    | none => none
  | .ld α => match ldLib T α with
    | some _ => some true
    | none => none
  -- amendment C (a definition change for sign-off): as `prde`/`ld`, with P11a's procedures
  | .rdeE β γ => match rdeELib T β γ with
    | some _ => some true
    | none => none
  | .dv γ => match dvLib T γ with
    | some _ => some true
    | none => none

/-- **E5g. `P11bLevel`: the concrete implementation's interface** (review H1). A `LevelImpl`
whose trees
- **ask only ℚ-log `pld` questions** (`step_qlog`: the per-step analogue of K1-S `runUW_qlog`,
  proved in the build from the site lemmas, as `runUW_qlog_all` is), and
- **refine the P11b provenance bodies** (`refines`: under the library oracle, every level question's
  composed tree has the library's outcome; the build proves it from each body's `Refines` lemma
  (D7, the pilots' `eval_eq`) by `eval_flatten`, level by level).

The build provides one, `p11bLevel`, whose trees are the P11b bodies'. S23, S25 and S26 are stated
for every `P11bLevel`, so they use nothing of `p11bLevel` beyond these fields; until M3 delivers it
they are statements about an interface with no instance yet (re-review L4; triggers 4 and 6 guard
its construction). `step_qlog` is over CHECKED strategies (re-review L1), all S26 needs.
**Amendment B (v2, review M2):** `step_qlog_coeff` asks the `prde`/`ld` questions' coefficients to
be of ℚ-log form whatever answers the tree receives (over EVERY strategy): their coefficients are a
function of the question and the tower, not of the answers (`coreG`'s `b₀ + j·η₀`, `paramPrimX0`'s
`α`s). So it covers the CORRECT strategies that `step_exact` (`ImplExact`) and `CompleteProg`
quantify over, as well as the checked ones of `step_sound`, where the conditional meanings
(`LOk`'s ℚ-log hypothesis) need it.
**Amendment B (re-review H1): both fields assume `QLogQ (T.snoc s) q`.** A `prde`/`ld` question
with a non-ℚ-log coefficient makes the library ask non-ℚ-log questions one level down (the
re-review's spy: `prde (1/(x²+1)) 1 ![1]` at `ℚ(x)(log x)` asks `ld (−1/(x²+1))`), so without the
hypothesis neither field is provable for a tree that follows the P11b bodies. Nothing is lost:
S26's composed argument starts at `int f` (`QLogQ` is `True` there), and each asked question
satisfies `QLogQ` by its parent's field, by induction along `implComp`. -/
structure P11bLevel extends LevelImpl.{u} where
  step_qlog : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
    ∀ q, QLogQ (T.snoc s) q →
      ∀ (σ : Strategy (levelClass.{u} T)), Checked σ → ∀ q' ∈ (step T s q).path σ, QLogQ T q'
  step_qlog_coeff : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
    ∀ q, QLogQ (T.snoc s) q →
      ∀ (σ : Strategy (levelClass.{u} T)), ∀ q' ∈ (step T s q).path σ,
        (∀ η α, q' ≠ LQ.pld η α) → QLogQ T q'
  refines : ∀ {n} (T : Tower n), IsRegularTower T → ∀ q : LQ n,
    ioutKind ((implComp toLevelImpl T q).eval (stratOf (oracleBelow T))) = libKind T q

end Risch.S1
