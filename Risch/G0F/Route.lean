import Risch.Route.Run4
import Risch.G0F.Total
import Risch.Build.Embed
import Risch.Route.XYLemmas

/-!
# ADR 0031 amendment R: routing G0-F into the user-facing run

Appendix A of `notes/decisions/0031-amendment-R-routing.md` (signed off by the lead, 2026-11-16, as
draft v3), verbatim apart from the imports and this line. Ids `RF1`–`RF14`, `RF2b`, `RF8a`.

* RF1 `toG0F`: the syntactic translation `Expr → G0FInput` (definition for sign-off).
* RF2–RF5: `Routed5`, `routeExpr5` (`routeExpr4` first; only where it has no verdict, `toG0F`,
  then `runG0F prF`; a refusal gives `routeExpr4`'s answer back), its meaning and verdict.
* RF6–RF14: statements.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F.Route

open Risch Risch.Build Risch.NLM Risch.G0F Risch.Route
open scoped Differential

universe u

/-! ## RF1: the translation -/

/-- The translation's state: each node's key (the radicand as written in `e`, and `q`), and the
nodes so far. -/
abbrev TrS := List (Expr × ℕ) × List Node

/-- `r^k` for an integer `k`: `r` for `k = 1`, `r⁻¹` for `k = −1`, else `r^k` or `(r^|k|)⁻¹`. -/
def zp (r : RExpr) (k : ℤ) : RExpr :=
  if k = 1 then r else if k = -1 then .inv r
  else if 0 ≤ k then .pow r k.toNat else .inv (.pow r k.natAbs)

/-- The node for radicand `a` (translated as `b`) and index `q`: an existing node with the same
key, or a new one appended. **Syntactic identity** (the lead's answer 1, 2026-11-15). -/
def nodeOf (a : Expr) (b : RExpr) (q : ℕ) : StateT TrS Option ℕ := fun s =>
  match s.1.findIdx? (· == (a, q)) with
  | some i => some (i, s)
  | none => some (s.1.length, (s.1 ++ [(a, q)], s.2 ++ [⟨b, q⟩]))

/-- **RF1a.** The term translation: `x`, rationals, `+`, `·`, `−`, `⁻¹`, integer powers; the
radical `exp(c·log a)` (`radNode?`'s form) as `root i ^ num c` with node `(a, den c)` when
`den c ≥ 2`, as `a ^ num c` when `den c = 1`. Every other `exp` or `log` is refused. -/
def trF : Expr → StateT TrS Option RExpr
  | .x => pure .x
  | .rat q => pure (.rat q)
  | .add a b => do let u ← trF a; let v ← trF b; pure (.add u v)
  | .mul a b => do let u ← trF a; let v ← trF b; pure (.mul u v)
  | .neg a => do let u ← trF a; pure (.neg u)
  | .inv a => do let u ← trF a; pure (.inv u)
  | .zpow a k => do let u ← trF a; pure (zp u k)
  | .exp (.mul (.rat c) (.log a)) => do
    let u ← trF a
    if c.den = 1 then pure (zp u c.num)
    else do
      let i ← nodeOf a u c.den
      pure (zp (.root i) c.num)
  | _ => failure

/-- **RF1. `toG0F`**: `e` as a G0-F input, computed from `e` alone (rule 9c); `none` outside the
class, or when `e` has no radical (rational integrands are v1's, through `routeExpr4`). -/
def toG0F (e : Expr) : Option G0FInput :=
  match (trF e).run ([], []) with
  | some (f, (_, ns)) => if ns.isEmpty then none else some ⟨ns, f⟩
  | none => none

/-! ## RF2–RF5: the run -/

/-- **RF2.** The answer of the extended run: `routeExpr4`'s (`base`), or `runG0F`'s on `toG0F e`. -/
inductive Routed5 (e : Expr) where
  | base (r : Routed4 e)
  | g0f (inp : G0FInput) (r : G0FResult inp)

/-- G0-F's producer (untrusted; its certificates are checked by `checkG0F`). -/
abbrev ProducerF := G0FInput → Option G0FCert

/-- **RF2b (v2, review H-1). The allowlist**: `routeExpr4`'s answer is ADR 0008's checked
report of kind `rootOverLog` (the kind every measured G0-F answer replaces). Only such an answer
may be replaced; every other report kind (`undefined` above all: a proved diagnosis that `e` is
defined nowhere), `unknown` with its cited questions, `invalidTower`, `ran` and every routed answer
is kept. -/
def rootOverLog4 {e : Expr} : Routed4 e → Bool
  | .base (.base (.base (.direct (.report _ o _)))) => decide (o.kind = .rootOverLog)
  | _ => false

/-- **RF3. The run.** `routeExpr4` first; only where its answer is a `rootOverLog` report (RF2b),
`toG0F e` and then `runG0F prF`; no translation or a refusal gives `routeExpr4`'s answer back.
`routeExpr4` is evaluated once (`let`), so a `base` exit does not recompute it. -/
def routeExpr5 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr) : Routed5 e :=
  let r4 := routeExpr4 pr pr2 e
  if rootOverLog4 r4 then
    match toG0F e with
    | none => .base r4
    | some inp =>
      match runG0F prF inp with
      | .refused _ => .base r4
      | r => .g0f inp r
  else .base r4

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **RF4. The meaning**: `routeExpr4`'s on `base`; on `g0f`, the integrand has an elementary
integral, and every realization of `inp` that reads `x` as `X` and the integrand as `e`'s value
satisfies ADR 0031's D7 (the run's certificate holds there). -/
def Routed5.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed5 e → Prop
  | .base r => r.Holds C S X
  | .g0f inp r => HasElementaryIntegral L (e.eval S X) ∧
      ∀ R : G0FRealization inp C L, R.ev (Lvl.x 0) = X → R.srcVal = e.eval S X → r.Holds R

end Meaning

/-- **RF5. The verdict.** -/
def Routed5.verdict {e : Expr} : Routed5 e → Option Bool
  | .base r => r.verdict
  | .g0f _ (.integral ..) => some true
  | .g0f _ (.refused _) => none

/-! ## RF6–RF9: where it acts -/

/-- A `rootOverLog` report has no verdict. -/
lemma verdict_of_rootOverLog4 {e : Expr} (r : Routed4 e) (h : rootOverLog4 r = true) :
    r.verdict = none := by
  unfold rootOverLog4 at h
  split at h
  · rfl
  · cases h

/-- **RF8a (v2, review H-1: the allowlist).** Unless `routeExpr4`'s answer is a `rootOverLog`
report, the extended run is `routeExpr4`'s answer: an `undefined` report, `unknown` with its cited
questions, `invalidTower` and every verdict are kept. -/
theorem routeExpr5_base_of_not_rootOverLog (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) (h : rootOverLog4 (routeExpr4 pr pr2 e) = false) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; rw [h]; rfl

/-- **RF6 (conservativity).** Where `routeExpr4` has a verdict, the extended run is its answer. -/
theorem routeExpr5_base_of_verdict (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) {b : Bool} (h : (routeExpr4 pr pr2 e).verdict = some b) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  apply routeExpr5_base_of_not_rootOverLog
  cases hr : rootOverLog4 (routeExpr4 pr pr2 e)
  · rfl
  · rw [verdict_of_rootOverLog4 _ hr] at h; cases h

/-- **RF7 (no answer lost, no flip; same producers).** -/
theorem routeExpr5_verdict_of (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (b : Bool) (h : (routeExpr4 pr pr2 e).verdict = some b) :
    (routeExpr5 pr pr2 prF e).verdict = some b := by
  rw [routeExpr5_base_of_verdict pr pr2 prF e h]; exact h

/-- **RF8 (the fall-backs).** No translation, or a refusal of `runG0F`: `routeExpr4`'s answer. -/
theorem routeExpr5_base_of_none (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (ht : toG0F e = none) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; split <;> simp only [ht]

theorem routeExpr5_base_of_refused (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (e : Expr) {inp : G0FInput} (ht : toG0F e = some inp) {why : RefuseReason}
    (hr : runG0F prF inp = .refused why) :
    routeExpr5 pr pr2 prF e = .base (routeExpr4 pr pr2 e) := by
  unfold routeExpr5; dsimp only; split <;> simp only [ht, hr]

/-- **RF9 (provenance, rule 9c).** A `g0f` answer comes after `routeExpr4` answered a
`rootOverLog` report (RF2b; so no verdict), its input is `toG0F e` (computed from `e` alone), its result is `runG0F prF` on it, and it is an
`integral` whose certificate is the producer's, checked. -/
theorem routeExpr5_g0f (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (inp : G0FInput) (r : G0FResult inp) (h : routeExpr5 pr pr2 prF e = .g0f inp r) :
    rootOverLog4 (routeExpr4 pr pr2 e) = true ∧ (routeExpr4 pr pr2 e).verdict = none ∧
      toG0F e = some inp ∧ r = runG0F prF inp ∧
      ∃ c hc ics, r = .integral c hc ics ∧ prF inp = some c := by
  unfold routeExpr5 at h
  dsimp only at h
  split at h
  · rename_i hl
    have hv := verdict_of_rootOverLog4 _ hl
    split at h
    · cases h
    · rename_i inp' ht
      split at h
      · cases h
      · rename_i r' hr'
        cases h
        refine ⟨hl, hv, ht, rfl, ?_⟩
        cases hrun : runG0F prF inp with
        | refused w => exact absurd hrun (hr' w)
        | integral c hc ics =>
          exact ⟨c, hc, ics, rfl, (runG0F_integral_eq prF inp hrun).1⟩
  · cases h


/-! ## RF10: the bridge (the router's meaning gives a realization of `toG0F e`) -/

section Bridge

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)

/-- The roots read off `S`: node `i` with key `(a, q)` is `E((1/q)·Lg a)`. -/
noncomputable def rOf (ks : List (Expr × ℕ)) (i : ℕ) : L :=
  S.E ((((ks.getD i (.x, 1)).2 : ℚ)⁻¹ : L) * S.Lg ((ks.getD i (.x, 1)).1.eval S X))

/-- A well-formed state: keys and nodes aligned; each key's radicand defined with value in `P`,
`q ≥ 2`; each node's base reads its radicand's value under every extension of the keys. -/
def WF (s : TrS) : Prop :=
  s.1.length = s.2.length ∧ ∀ i < s.1.length,
    (s.2.getD i default).q = (s.1.getD i (.x, 1)).2 ∧ 2 ≤ (s.1.getD i (.x, 1)).2 ∧
    (s.1.getD i (.x, 1)).1.Defined S X ∧ (s.1.getD i (.x, 1)).1.eval S X ∈ S.P ∧
    (((s.1.getD i (.x, 1)).2 : ℚ)⁻¹ : L) * S.Lg ((s.1.getD i (.x, 1)).1.eval S X) ∈ S.A ∧
    ∀ ks, s.1 <+: ks → (s.2.getD i default).base.evalL X (rOf S X ks) =
      (s.1.getD i (.x, 1)).1.eval S X

lemma getD_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length)
    (d : α) : l₁.getD i d = l₂.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalL_zp (x : L) (r : ℕ → L) (u : RExpr) (k : ℤ) :
    (zp u k).evalL x r = u.evalL x r ^ k := by
  unfold zp
  split
  · rename_i hk; subst hk; simp
  · split
    · rename_i _ hk; subst hk; simp [RExpr.evalL]
    · split
      · rename_i hk; simp only [RExpr.evalL]
        rw [← zpow_natCast, Int.toNat_of_nonneg hk]
      · rename_i hk; simp only [RExpr.evalL]
        rw [← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg (by omega), neg_neg]

/-- The value of a radical node: with `c·Lg a ∈ A` and `a ∈ P`, `E(c·Lg a) = (E((1/den c)·Lg a))^{num c}`
and `E((1/q)·Lg a)^q = a` (Bézout: `(1/den c)·Lg a ∈ A`). -/
lemma rad_value [CharZero L] {a : L} (ha : a ∈ S.P) {c : ℚ} (hc : (c : L) * S.Lg a ∈ S.A) :
    ((c.den : ℚ)⁻¹ : L) * S.Lg a ∈ S.A ∧
    S.E ((c : L) * S.Lg a) = S.E (((c.den : ℚ)⁻¹ : L) * S.Lg a) ^ c.num ∧
    S.E (((c.den : ℚ)⁻¹ : L) * S.Lg a) ^ (c.den : ℤ) = a := by
  have hLg : S.Lg a ∈ S.A := S.Lg_mem a ha
  have hB : ((c.den : ℚ))⁻¹ ∈ ratSub S (S.Lg a) :=
    inv_den_mem _ ((mem_ratSub S).mpr hc) ((mem_ratSub S).mpr (by simpa using hLg))
  have hmem : ((((c.den : ℚ))⁻¹ : ℚ) : L) * S.Lg a ∈ S.A := (mem_ratSub S).mp hB
  have hden : ((c.den : ℚ) : L) ≠ 0 := by exact_mod_cast c.den_nz
  refine ⟨by exact_mod_cast hmem, ?_, ?_⟩
  · rw [← E_zsmul S (by exact_mod_cast hmem)]
    congr 1
    rw [← mul_assoc]; congr 1
    conv_lhs => rw [← Rat.num_div_den c]
    push_cast; ring
  · rw [← E_zsmul S (by exact_mod_cast hmem), ← mul_assoc]
    have : ((c.den : ℤ) : L) * (((c.den : ℚ))⁻¹ : L) = 1 := by
      push_cast; exact mul_inv_cancel₀ (by exact_mod_cast c.den_nz)
    rw [this, one_mul, S.E_Lg a ha]

/-- `nodeOf`: an existing key's index, or a new node appended. -/
lemma nodeOf_spec {a : Expr} {b : RExpr} {q : ℕ} {s s' : TrS} {i : ℕ}
    (h : nodeOf a b q s = some (i, s')) :
    (s' = s ∧ i < s.1.length ∧ s.1.getD i (.x, 1) = (a, q)) ∨
    (s' = (s.1 ++ [(a, q)], s.2 ++ [⟨b, q⟩]) ∧ i = s.1.length) := by
  unfold nodeOf at h
  split at h
  · rename_i j hj
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left
    obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    refine ⟨rfl, hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    simpa using hget
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    right; exact ⟨rfl, rfl⟩

variable [CharZero L]

/-- **The translation reads `e`.** From a well-formed state, `trF e` gives a well-formed state
extending it, and a term that evaluates (under every extension of the keys) to `e`'s value. -/
theorem trF_spec : ∀ (e : Expr) (s : TrS) (u : RExpr) (s' : TrS), trF e s = some (u, s') →
    WF S X s → e.Defined S X →
    WF S X s' ∧ s.1 <+: s'.1 ∧ s.2 <+: s'.2 ∧
      ∀ ks, s'.1 <+: ks → u.evalL X (rOf S X ks) = e.eval S X
  | .x, s, u, s', h, hs, _ => by
    simp only [trF, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, List.prefix_refl _, List.prefix_refl _, fun _ _ => rfl⟩
  | .rat q, s, u, s', h, hs, _ => by
    simp only [trF, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, List.prefix_refl _, List.prefix_refl _, fun _ _ => rfl⟩
  | .add a b, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, ⟨ub, s2⟩, h2, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    obtain ⟨w2, p2, q2, e2⟩ := trF_spec b s1 ub s2 h2 w1 hd.2
    refine ⟨w2, p1.trans p2, q1.trans q2, fun ks hk => ?_⟩
    simp only [RExpr.evalL, Expr.eval]
    rw [e1 ks (p2.trans hk), e2 ks hk]
  | .mul a b, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, ⟨ub, s2⟩, h2, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    obtain ⟨w2, p2, q2, e2⟩ := trF_spec b s1 ub s2 h2 w1 hd.2
    refine ⟨w2, p1.trans p2, q1.trans q2, fun ks hk => ?_⟩
    simp only [RExpr.evalL, Expr.eval]
    rw [e1 ks (p2.trans hk), e2 ks hk]
  | .neg a, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd
    exact ⟨w1, p1, q1, fun ks hk => by simp only [RExpr.evalL, Expr.eval]; rw [e1 ks hk]⟩
  | .inv a, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    exact ⟨w1, p1, q1, fun ks hk => by simp only [RExpr.evalL, Expr.eval]; rw [e1 ks hk]⟩
  | .zpow a k, s, u, s', h, hs, hd => by
    simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hd.1
    exact ⟨w1, p1, q1, fun ks hk => by rw [evalL_zp, e1 ks hk]; rfl⟩
  | .exp e₀, s, u, s', h, hs, hd => by
    cases e₀ with
    | mul b₀ d₀ =>
      cases b₀ with
      | rat c =>
        cases d₀ with
        | log a =>
          obtain ⟨⟨-, hda, haP⟩, hcA⟩ := hd
          simp only [Expr.eval] at hcA haP ⊢
          obtain ⟨hmem, hval, hpow⟩ := rad_value S haP hcA
          simp only [trF, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff] at h
          obtain ⟨⟨ua, s1⟩, h1, h3⟩ := h
          obtain ⟨w1, p1, q1, e1⟩ := trF_spec a s ua s1 h1 hs hda
          split at h3
          · -- `den c = 1`: an integer power
            rename_i hden
            simp only [Option.some.injEq, Prod.mk.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            refine ⟨w1, p1, q1, fun ks hk => ?_⟩
            rw [evalL_zp, e1 ks hk, hval]
            congr 1
            simp only [hden, Nat.cast_one, inv_one, Rat.cast_one, one_mul, Int.cast_one, zpow_one] at hpow ⊢
            exact hpow.symm
          · -- a radical node
            rename_i hden
            simp only [StateT.bind, bind, Option.bind_eq_some_iff] at h3
            obtain ⟨⟨i, s2⟩, hn, h4⟩ := h3
            simp only [StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at h4
            obtain ⟨rfl, rfl⟩ := h4
            have hroot : ∀ ks, s2.1 <+: ks → i < s2.1.length → s2.1.getD i (.x, 1) = (a, c.den) →
                (zp (.root i) c.num).evalL X (rOf S X ks) = S.E ((c : L) * S.Lg (a.eval S X)) := by
              intro ks hk hi hget
              rw [evalL_zp, hval]
              simp only [RExpr.evalL, rOf]
              rw [← getD_of_prefix hk hi, hget]
            rcases nodeOf_spec hn with ⟨rfl, hi, hget⟩ | ⟨rfl, rfl⟩
            · exact ⟨w1, p1, q1, fun ks hk => hroot ks hk hi hget⟩
            · have hlen : s1.1.length < (s1.1 ++ [(a, c.den)]).length := by simp
              have hget : (s1.1 ++ [(a, c.den)]).getD s1.1.length (.x, 1) = (a, c.den) := by simp
              refine ⟨⟨by simp [w1.1], fun j hj => ?_⟩, p1.trans (List.prefix_append _ _),
                q1.trans (List.prefix_append _ _), fun ks hk => hroot ks hk hlen hget⟩
              simp only [List.length_append, List.length_singleton] at hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
              · obtain ⟨hq, h2, hD, hP, hA, hb⟩ := w1.2 j hj
                have hj2 : j < s1.2.length := w1.1 ▸ hj
                rw [← getD_of_prefix (List.prefix_append _ _) hj, ← getD_of_prefix (List.prefix_append _ _) hj2]
                exact ⟨hq, h2, hD, hP, hA, fun ks hk => hb ks ((List.prefix_append _ _).trans hk)⟩
              · have hj2 : s1.2.length = s1.1.length := w1.1.symm
                rw [hget]
                have hn2 : (s1.2 ++ [(⟨ua, c.den⟩ : Node)]).getD s1.1.length default = ⟨ua, c.den⟩ := by
                  rw [← hj2]; simp
                rw [hn2]
                refine ⟨rfl, ?_, hda, haP, by simpa using hmem, fun ks hk => e1 ks ((List.prefix_append _ _).trans hk)⟩
                have := c.den_nz; omega
        | _ => simp [trF, failure, StateT.failure] at h
      | _ => simp [trF, failure, StateT.failure] at h
    | _ => simp [trF, failure, StateT.failure] at h
  | .log _, _, _, _, h, _, _ => by simp [trF, failure, StateT.failure] at h

/-- **RF10 (the bridge).** Under E2E's hypotheses, an input in G0-F's class read in `S` at `X`
gives a realization of `toG0F e` reading `x` as `X` and the integrand as `e`'s value: node `i`
with key `(a, q)` is `E((1/q)·Lg a)`, a `q`-th root of `a` (Bézout). -/
theorem exists_reads {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (hX : X′ = 1) {e : Expr}
    {inp : G0FInput} (ht : toG0F e = some inp) (hdef : e.Defined S X) :
    ∃ R : G0FRealization inp C L, R.ev (Lvl.x 0) = X ∧ R.srcVal = e.eval S X := by
  unfold toG0F at ht
  split at ht
  · rename_i f ks ns hr
    split at ht
    · cases ht
    simp only [Option.some.injEq] at ht
    subst ht
    have hs0 : WF S X ([], []) := ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    obtain ⟨w, -, -, hf⟩ := trF_spec S X e ([], []) f (ks, ns) hr hs0 hdef
    obtain ⟨φ, -, hφ⟩ := exists_base X hX
    refine ⟨⟨φ, by rw [hφ, hX], rOf S X ks, ?_, hconst, hC⟩, hφ, ?_⟩
    · intro i hi
      have hi' : i < ks.length := w.1 ▸ hi
      obtain ⟨hq, h2, -, hP, hA, hb⟩ := w.2 i hi'
      simp only at hq h2 hb ⊢
      rw [hq, hφ, hb ks (List.prefix_refl _)]
      simp only [rOf]
      rw [← E_nsmul S hA, ← mul_assoc]
      have : (((ks.getD i (.x, 1)).2 : ℕ) : L) * ((((ks.getD i (.x, 1)).2 : ℚ))⁻¹ : L) = 1 := by
        push_cast; exact mul_inv_cancel₀ (by exact_mod_cast (by omega : (ks.getD i (.x, 1)).2 ≠ 0))
      rw [this, one_mul, S.E_Lg _ hP]
    · show f.evalL (φ (Lvl.x 0)) (rOf S X ks) = e.eval S X
      rw [hφ]; exact hf ks (List.prefix_refl _)
  · cases ht

end Bridge

/-! ## RF11–RF14: soundness -/

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

lemma base_eq {pr : Producers} {pr2 : Producers2} {prF : ProducerF} {e : Expr} {r : Routed4 e}
    (h : routeExpr5 pr pr2 prF e = .base r) : r = routeExpr4 pr pr2 e := by
  unfold routeExpr5 at h
  dsimp only at h
  split at h
  · split at h
    · injection h with h; exact h.symm
    · split at h
      · injection h with h; exact h.symm
      · cases h
  · injection h with h; exact h.symm

/-- **RF11 (soundness).** Under E2E's hypotheses every answer holds (RF4): amendment R's RR9 on
`base`; ADR 0031's S5 and S6 on `g0f`, through the bridge (RF10). -/
theorem routeExpr5_sound (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr5 pr pr2 prF e).Holds C S X := by
  generalize hr : routeExpr5 pr pr2 prF e = r
  cases r with
  | base r =>
    rw [base_eq hr]
    exact routeExpr4_sound pr pr2 e hconst hC S X hX hgen hdef
  | g0f inp r =>
    obtain ⟨-, -, ht, rfl, c, hc, ics, hrun, -⟩ := routeExpr5_g0f pr pr2 prF e inp _ hr
    haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
    obtain ⟨R, -, hRs⟩ := exists_reads S X hconst hC hX ht hdef
    exact ⟨hRs ▸ runG0F_hasElementaryIntegral prF inp R hrun,
      fun R' _ _ => runG0F_sound prF inp R'⟩

/-- **RF12 (W8b's form).** A `true` verdict is an elementary integral (any constants). -/
theorem routeExpr5_integral (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr5 pr pr2 prF e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have hH := routeExpr5_sound pr pr2 prF e hconst hC S X hX hgen hdef
  generalize hr : routeExpr5 pr pr2 prF e = r at h hH
  cases r with
  | base r =>
    rw [base_eq hr] at h
    exact routeExpr4_integral pr pr2 e hconst hC S X hX hgen hdef h
  | g0f inp r => exact hH.1.anyConstants

/-- **RF13 (W8c's form).** A `false` verdict that holds means no elementary integral (a `g0f`
answer is never `false`: ADR 0031's S7). -/
theorem verdict5_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed5 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict4_false_holds r h hH
  | g0f inp r =>
    cases r with
    | integral c hc ics => simp [Routed5.verdict] at h
    | refused w => simp [Routed5.verdict] at h

end Sound

/-- **RF14 (W8d's form, no flip).** No `true`/`false` pair from two runs (any producers, G0-F's
included) on one `e` with a model of E2E's hypotheses.

**Its `hmod` is not discharged on G0-F's corpus (v2, review M-2).** ADR 0030's `modelCheck` with
its canonical certificate accepts single quadratic radicals only, and accepts none of the 71
genus-0 entries (checked: `modelCheck e (canonCert e) = false` on all 71; `true` on the controls
`x·√(x+1)` and `eHi`). Inputs in `toG0F`'s class can be defined in no structure (`P` is
torsion-free: `x^{1/3}·(−x)^{1/3}`), and then RF11–RF14 say nothing about them. **Named follow-up
NV-G0F:** a model certificate for G0-F's class (ADR 0030's checker, multi-radical visits), which
would discharge `hmod` on the answered entries. -/
theorem routed5_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) (prF prF' : ProducerF) :
    ¬ ((routeExpr5 pr pr2 prF e).verdict = some true ∧
      (routeExpr5 pr' pr2' prF' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, S, X, hX, hconst, hC, hgen, hdef⟩ := hmod
  exact verdict5_false_holds (C := AlgebraicClosure ℚ) _ h₂
    (routeExpr5_sound pr' pr2' prF' e hconst hC S X hX hgen hdef)
    (routeExpr5_integral pr pr2 prF e hconst hC S X hX hgen hdef h₁)

end Risch.G0F.Route
