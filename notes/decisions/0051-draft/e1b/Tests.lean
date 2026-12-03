import Risch.Roots.FQ.Complete

/-!
# S2b-E1b-i draft: guards (appended to `Draft.lean` by `assemble.sh`)

B1 over `K₀` run on small questions `α = m·η + Dz/z` at level `0` (the base `K₀(x)`, `Dx = 1`), over
`ℚ` with `ℚ`'s finder and over `ℚ(c₀)` with `FQ 0`'s, through `b1FamK`'s computable body (the
statements are `sorry`, whose proofs are erased). Degenerate settings (§ the ADR's rows).
-/

namespace Risch.S2b.E1b.T
open CompPoly Risch Risch.Exp Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots Risch.FF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : Risch.TB.FQRep := fun x => repTO x

def ans {K : Type} : ExpLogDerivAns K → String
  | .yes m _ => s!"yes {m}"
  | .no => "no"
  | .undecided => "undecided"

-- over `ℚ`
def TQ : TowerK ℚ 0 := .base
def xQ : LvlK ℚ 0 := LvlK.x 0
def BQ (η α : LvlK ℚ 0) : String := ans (b1FamK (K₀ := ℚ) rootFinderQ TQ η α)
-- degenerate: α = 0 answers `yes 0` (z = 1)
#guard BQ 1 0 == "yes 0"
-- α = 2·η
#guard BQ 1 2 == "yes 2"
-- α = Dx/x (z = x, m = 0)
#guard BQ 1 (1 / xQ) == "yes 0"
-- α = 3·η + Dx/x
#guard BQ 1 (3 + 1 / xQ) == "yes 3"
-- m ∉ ℤ: α = η/2
#guard BQ 1 (1 / 2) == "no"
-- a rational log coefficient that is not an integer: α = (1/2)·Dx/x (z would be √x)
#guard BQ 1 (1 / (2 * xQ)) == "no"

-- over `ℚ(c₀)` with `FQ 0`'s finder (decision 2)
abbrev F0 := FQ 0
def c0 : F0 := FQ.fvar 0 0
def TF : TowerK F0 0 := .base
def xF : LvlK F0 0 := LvlK.x 0
def cF (c : F0) : LvlK F0 0 := LvlK.cst 0 c
def BF (η α : LvlK F0 0) : String := ans (b1FamK (rootFinderFQ repT) TF η α)
-- the `K₀` log coefficient: α = c₀·Dx/x is not `m + Dz/z` (its log's coefficient is not rational)
#guard BF 1 (cF c0 / xF) == "no"
-- an honest twin: α = Dx/x + 2
#guard BF 1 (1 / xF + 2) == "yes 2"
-- η with a `K₀` coefficient: η = c₀, α = 2·c₀ (m = 2)
#guard BF (cF c0) (cF (2 * c0)) == "yes 2"
-- η = c₀, α = c₀/2 (m = 1/2): no
#guard BF (cF c0) (cF (c0 / 2)) == "no"

/-! ## The review's probes, made permanent (review L-3) -/

-- P1, P6 (honest controls for review M-1): irrational residues, outside `K₀`. B1 over `K₀` answers
-- `undecided` (a root sum), where `expFam` answers `no` (truth: no). Off the call shape; the M-1
-- lemma is that the run never asks such a question at a call shape.
#guard BQ 1 (1 / (xQ ^ 2 - 2)) == "undecided"
#guard (match Risch.Exp.expFam TQ 1 (1 / (xQ ^ 2 - 2)) with | .no => true | _ => false)
#guard BF 1 (1 / (xF ^ 2 - cF c0)) == "undecided"
-- P2: negative `m`, α = −η + Dx/x
#guard BQ 1 (-1 + 1 / xQ) == "yes -1"
-- P4: `m` fixed by a (B) row only (`η = c₀/x`, so (A)'s `m` column `D vη` is `0`)
#guard BF (cF c0 / xF) (cF (2 * c0) / xF + 1 / (xF + 1)) == "yes 2"
#guard BF (cF c0 / xF) (cF (2 * c0) / xF + 1 / (2 * (xF + 1))) == "no"
#guard BF (cF c0 / xF) (cF (3 / 2 * c0) / xF) == "no"
#guard BF (cF c0 / xF) (-(cF c0) / xF) == "yes -1"

section W
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
-- W1–W6 (rule 9c): `b1CoreK` on hand-built, non-canonical certificates, each checked
def cQ (η : LvlK ℚ 0) (v : LvlK ℚ 0) (ls : List (ℚ × LvlK ℚ 0)) : TowerIntegralCertK TQ η := ⟨v, ls, []⟩
def chkQ {f : LvlK ℚ 0} (c : TowerIntegralCertK TQ f) : Bool := checkTowerIntegralK TQ f c
def coreQ (η α : LvlK ℚ 0) (cη : TowerIntegralCertK TQ η) (cα : TowerIntegralCertK TQ α) : String :=
  s!"{chkQ cη}/{chkQ cα}:{ans (b1CoreK TQ η α (.int cη) (.int cα))}"
-- W1: α = 1/x (yes 0) in four encodings, η = 1 with an offset `v`
#guard coreQ 1 (1 / xQ) (cQ 1 (xQ + 7) []) (cQ _ 0 [(1, xQ)]) == "true/true:yes 0"
#guard coreQ 1 (1 / xQ) (cQ 1 xQ []) (cQ _ 0 [(1/2, xQ ^ 2)]) == "true/true:yes 0"
#guard coreQ 1 (1 / xQ) (cQ 1 xQ []) (cQ _ 0 [(2, xQ), (-1, xQ)]) == "true/true:yes 0"
#guard coreQ 1 (1 / xQ) (cQ 1 xQ []) (cQ _ 0 [(-1, 1 / xQ)]) == "true/true:yes 0"
-- W2: α = 1/(2x) (no) in two encodings
#guard coreQ 1 (1 / (2 * xQ)) (cQ 1 xQ []) (cQ _ 0 [(1/2, xQ)]) == "true/true:no"
#guard coreQ 1 (1 / (2 * xQ)) (cQ 1 xQ []) (cQ _ 0 [(1/4, xQ ^ 2)]) == "true/true:no"
-- W3: constant log arguments
#guard coreQ 1 (1 / xQ) (cQ 1 xQ [(5, 2)]) (cQ _ 0 [(1, xQ), (3, 7)]) == "true/true:yes 0"
def cF' (η v : LvlK F0 0) (ls : List (F0 × LvlK F0 0)) : TowerIntegralCertK TF η := ⟨v, ls, []⟩
def chkF {f : LvlK F0 0} (c : TowerIntegralCertK TF f) : Bool := checkTowerIntegralK TF f c
def coreF (η α : LvlK F0 0) (cη : TowerIntegralCertK TF η) (cα : TowerIntegralCertK TF α) : String :=
  s!"{chkF cη}/{chkF cα}:{ans (b1CoreK TF η α (.int cη) (.int cα))}"
-- W4: α = c₀/x (no) in three encodings
#guard coreF 1 (cF c0 / xF) (cF' 1 xF []) (cF' _ 0 [(c0, xF)]) == "true/true:no"
#guard coreF 1 (cF c0 / xF) (cF' 1 xF []) (cF' _ 0 [(c0 / 2, xF ^ 2)]) == "true/true:no"
#guard coreF 1 (cF c0 / xF) (cF' 1 xF []) (cF' _ 0 [(c0 + 1, xF), (-1, xF)]) == "true/true:no"
-- W5: η = (c₀/2)·log x²; α = (3c₀ + 1)/x (yes 3), (3c₀ + ½)/x (no)
#guard coreF (cF c0 / xF) (cF (3 * c0 + 1) / xF) (cF' _ 0 [(c0 / 2, xF ^ 2)]) (cF' _ 0 [(3 * c0 + 1, xF)]) ==
  "true/true:yes 3"
#guard coreF (cF c0 / xF) (cF (3 * c0 + 1/2) / xF) (cF' _ 0 [(c0 / 2, xF ^ 2)])
  (cF' _ 0 [(3 * c0 + 1/2, xF)]) == "true/true:no"
-- W6: ℚ-dependent `K₀` coefficients split differently in η and α
#guard coreF (cF c0 / xF) (cF (2 * c0) / xF) (cF' _ 0 [(c0 + 1, xF), (-1, xF)]) (cF' _ 0 [(c0, xF), (c0, xF)]) ==
  "true/true:yes 2"
end W

-- W7: the incomplete (empty) finder: `undecided` wherever a log is needed, never wrong
def BQe (η α : LvlK ℚ 0) : String := ans (b1FamK (K₀ := ℚ) (RootFinder.empty ℚ) TQ η α)
#guard [BQe 1 (1 / xQ), BQe 1 2, BQe 1 (1 / 2), BQe 1 (1 / (2 * xQ)), BQe 1 (3 + 1 / xQ)] ==
  ["undecided", "yes 2", "no", "undecided", "undecided"]

section R
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
open Risch.P11b
-- R1: B-S5e's comparison at a constant `b` (`fc = 0`, off the call shape since review L-2): the
-- two bodies still agree
def cmp {n : ℕ} (T : Tower n) (b g : Lvl n) (i : ℤ) : String :=
  match rdeFromParam (drvs Risch.B1.combFam T).param ((i : Lvl n) * T.D b) g,
      rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g with
  | .sol y, .sol y' => s!"sol/sol same={decide (y = y')}"
  | .no, .no => "no/no"
  | _, _ => "other"
abbrev x0 : Lvl 0 := LvlK.x 0
#guard [cmp Tower.base 5 x0 1, cmp Tower.base 5 (1 / x0) 1, cmp Tower.base 0 (2 * x0 + 3) 2] ==
  ["sol/sol same=true", "no/no", "sol/sol same=true"]
end R


section K1K
/-! ### E1b-K degenerate rows (the lead, 2026-12-02: `drvsK_k0log`, `b1AtK_k0log`) -/
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
open Risch.P11b Risch.QLog

def orcU {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] : ElemOracleFamK K₀ :=
  fun _ _ _ => .undecided

/-- The questions the parametric driver asks at `T` for `Dy + f·y = g` (oracle `undecided`). -/
def qsParam {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] {n : ℕ}
    (T : TowerK K₀ n) (f g : LvlK K₀ n) : List (PLDQ T) :=
  match (drvsOrcK orcU T).param f 1 ![g] with | some (_, qs) => qs | none => []

/-- A question's `α`: its run certificate has no root sum, and B1 decides it. -/
def qOK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] (F : RootFinder K₀)
    {n : ℕ} (T : TowerK K₀ n) (q : PLDQ T) : Bool :=
  let Tq := T.prefix q.j (by have := q.hj; omega)
  (match integrateWithK F (b1BelowK F q.j) Tq q.α with | .int c => c.roots.isEmpty | _ => false) &&
  (match b1FamK F Tq (Tq.D q.b) q.α with | .undecided => false | _ => true)

def rowQ {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] (F : RootFinder K₀)
    {n : ℕ} (T : TowerK K₀ n) (f g : LvlK K₀ n) : ℕ × Bool :=
  let qs := qsParam T f g
  (qs.length, qs.all (qOK F T))

abbrev x1 : LvlK ℚ 1 := LvlK.x 1
abbrev t1 : LvlK ℚ 1 := LvlK.t 0
def TE : TowerK ℚ 1 := TowerK.base.snoc (.exp xQ)
abbrev xF1 : LvlK F0 1 := LvlK.x 1
abbrev tF1 : LvlK F0 1 := LvlK.t 0
def TEF : TowerK F0 1 := TowerK.base.snoc (.exp (cF c0 * xF))

-- K-1 zero multiplier (`i = 0`, `f = 0`) and nonzero ones, level 1 over `ℚ`: every asked question
-- has a root-free certificate and is decided by B1
#guard [rowQ rootFinderQ TE 0 (1 / (t1 - 2)), rowQ rootFinderQ TE 0 (t1 / (t1 + x1) ^ 2),
  rowQ rootFinderQ TE (TE.D x1) (1 / (t1 - 2)), rowQ rootFinderQ TE 1 (1 / (t1 - 2))] ==
  [(0, true), (2, true), (2, true), (2, true)]
-- K-2 the same over `ℚ(c₀)`, `Dt = c₀·t` (a coefficient outside `ℚ`)
#guard [rowQ (rootFinderFQ repT) TEF 0 (1 / (tF1 - 2)),
  rowQ (rootFinderFQ repT) TEF (TEF.D (LvlK.up (cF c0 * xF))) (1 / (tF1 - 2))] ==
  [(0, true), (2, true)]
-- K-3 `α = 0`, `η = 0` (`Db = 0`), repeated factors (`2/(x−1)`), two logs; K-4 `hF` is needed
-- (the empty finder: `undecided` on an in-form `α`); K-5 `hα` is needed (`1/(x²−2)`, residues
-- `±1/(2√2)`: `undecided`), against its honest twin `2x/(x²−2)`
#guard [BQ 1 0, BQ 0 0, BQ 0 (2 / (xQ - 1)), BQ 1 (2 / (xQ - 1)), BQ 1 (1 / xQ + 2 / (xQ - 1)),
  BQe 1 (1 / xQ + 2 / (xQ - 1)), BQ 1 (1 / (xQ ^ 2 - 2)), BQ 1 ((2 * xQ) / (xQ ^ 2 - 2))] ==
  ["yes 0", "yes 0", "yes 0", "yes 0", "yes 0", "undecided", "undecided", "yes 0"]
-- K-6 over `ℚ(c₀)`: `α = 0`, `η = 0`, a `K₀` residue (`c₀/x`: no), mixed, `α = η = c₀`
#guard [BF 1 0, BF 0 0, BF 1 (cF c0 / xF), BF 1 (cF c0 / xF + 2 / (xF - 1)), BF (cF c0) (cF c0)] ==
  ["yes 0", "yes 0", "no", "no", "yes 1"]

/-- K-7 the zero derivation: only `0` is in `K₀`-log form (the form is not vacuous). -/
theorem k0log_zero_derivation :
    letI : Differential ℚ := ⟨0⟩
    ¬ IsK₀LogForm (RingHom.id ℚ) (1 : ℚ) := by
  letI : Differential ℚ := ⟨0⟩
  rintro ⟨c, hs, -, h⟩
  have hz : ∀ y : ℚ, (0 : Derivation ℤ ℚ ℚ) y = 0 := fun _ => rfl
  simp only [hz, zero_div, mul_zero, zero_add, List.map_const', List.sum_replicate,
    smul_zero] at h
  exact one_ne_zero h
end K1K


section T2
/-! ### E1b-T2 degenerate rows (`drvsK_total_k0`, `runXE_dynOrc_int_or_no`) -/
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
open Risch.P11b

def runS {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] {n : ℕ}
    (F : RootFinder K₀) (orc : ElemOracleFamK K₀) (T : TowerK K₀ n) (f : LvlK K₀ n) : String :=
  match runXE (RunParamsE.dynOrc F orc) T f with
  | .int _ _ r => s!"int roots={r.length}" | .no => "no" | .internalError => "ERR"
  | .notYetImplemented => "NYI"

def orcBad {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] : ElemOracleFamK K₀ :=
  fun _ _ _ => .yes 1 1

-- T-1 honest controls: the run answers (`int`/`no`) on level-1 inputs, any oracle (no question is
-- asked at level 1: the coefficient RDE runs at the base); `f = 0`; the base level (`j = 0`)
#guard [runS rootFinderQ orcU TE t1, runS rootFinderQ orcU TE (x1 * t1),
  runS rootFinderQ orcU TE (t1 / x1), runS rootFinderQ orcU TE (t1 ^ 2 / x1),
  runS rootFinderQ orcU TE 0, runS rootFinderQ orcU TQ (1 / xQ), runS rootFinderQ orcU TQ 0] ==
  ["int roots=0", "int roots=0", "no", "no", "int roots=0", "int roots=0", "int roots=0"]
def parS {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] {n : ℕ}
    (orc : ElemOracleFamK K₀) (T : TowerK K₀ n) (f g : LvlK K₀ n) : String :=
  match (drvsOrcK orc T).param f 1 ![g] with
  | some (_, qs) => s!"some qs={qs.length}" | none => "NONE"
-- T-2 `hdec` is needed: the `undecided` oracle leaves 2 cited questions at a level-1 call shape;
-- T-3 `hc` is needed: an incorrect oracle (`yes 1 1` everywhere) makes the drivers fail (`none`);
-- T-4 the honest twin: B1 decides, nothing cited; T-5 the base level cites nothing (`j = 0`)
#guard [parS orcU TE (TE.D x1) (1 / (t1 - 2)), parS orcBad TE (TE.D x1) (1 / (t1 - 2)),
  parS (b1FamK rootFinderQ) TE (TE.D x1) (1 / (t1 - 2)), parS orcBad TE 0 (t1 / (t1 + x1) ^ 2),
  parS (b1FamK rootFinderQ) TE 0 (t1 / (t1 + x1) ^ 2), parS orcU TQ 1 (1 / xQ)] ==
  ["some qs=2", "NONE", "some qs=0", "NONE", "some qs=0", "some qs=0"]
/-- T-11 **non-vacuity** of T2's hypotheses (the lead, 2026-12-02): the classical oracle (`yes` with a
chosen witness when `α = m·η + Dz/z` holds, else `no`) is correct and never `undecided`, so it satisfies
`OracleCorrectAllK` and `DecidesBelowK _ j` at every level `j`, on every (real) tower. -/
noncomputable def orcClassical {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] :
    ElemOracleFamK K₀ := fun {j} T η α => by
  classical
  letI : Differential (LvlK K₀ j) := ⟨T.D⟩
  exact if h : IsExpLogDerivElt η α then .yes h.choose h.choose_spec.choose else .no

theorem orcClassical_correct {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] :
    OracleCorrectAllK (orcClassical (K₀ := K₀)) := by
  intro j T _ η α _
  classical
  letI : Differential (LvlK K₀ j) := ⟨T.D⟩
  unfold orcClassical
  by_cases h : IsExpLogDerivElt η α
  · simp only [dif_pos h]
    exact h.choose_spec.choose_spec
  · simp only [dif_neg h]
    exact h

theorem orcClassical_decides {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    (j : ℕ) : DecidesBelowK (orcClassical (K₀ := K₀)) j := by
  intro i _ T _ b α _
  classical
  unfold orcClassical
  dsimp only
  split <;> exact fun h => by cases h

/-- T-11 on a real tower: at `ℚ(x)(eˣ)`'s base `ℚ(x)`, the classical oracle decides `1/x` against
`η = Dx = 1`. -/
example : orcClassical (K₀ := ℚ) TQ (TQ.D xQ) (1 / xQ) ≠ .undecided :=
  orcClassical_decides 1 0 (by omega) TQ IsRegularTowerK.base xQ (1 / xQ) (by
    have hD : TQ.D xQ = 1 := Tower.D_base_x
    refine ⟨0, [(1, xQ)], fun p hp => by
      rw [List.mem_singleton] at hp; subst hp; exact LvlK.x_ne_zero (K := ℚ) 0, ?_⟩
    show 1 / xQ = TQ.D 0 + _
    simp [hD])

end T2


section E2
/-! ### E2 rows (`dynOrc_sound`; the lead, 2026-12-03) -/
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- E2-1 non-vacuity: the always-`undecided` oracle is correct (it never claims anything). -/
theorem orcU_correct {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] :
    OracleCorrectAllK (orcU (K₀ := K₀)) := by
  intro j T _ η α _
  trivial

def orcNo {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] : ElemOracleFamK K₀ :=
  fun _ _ _ => .no

/-- E2-2 `hc` is needed: the always-`no` oracle is not correct (at `ℚ(x)`, `η = Dx = 1` is not a
log-derivative radical, and `α = 0 = 0·η + D1/1`). -/
theorem orcNo_not_correct : ¬ OracleCorrectAllK (orcNo (K₀ := ℚ)) := by
  intro h
  have hD : (TowerK.base : TowerK ℚ 0).D (LvlK.x 0) = 1 := Tower.D_base_x
  have hηr : letI : Differential (LvlK ℚ 0) := ⟨(TowerK.base : TowerK ℚ 0).D⟩
      ¬ IsLogDerivRadical ((TowerK.base : TowerK ℚ 0).D (LvlK.x 0)) := by
    rw [deriv_isLogDerivRadical_iffK _ IsRegularTowerK.base]
    rintro ⟨r, hr⟩
    rw [hD] at hr
    simp [Risch.combQK] at hr
  have := h TowerK.base IsRegularTowerK.base ((TowerK.base : TowerK ℚ 0).D (LvlK.x 0)) 0 hηr
  apply this
  exact ⟨0, 1, one_ne_zero, by simp⟩

-- E2-3 honest controls (the run with the correct `undecided` oracle answers `int` on integrable
-- inputs, incl. `f = 0` and the base level): rows T-1 above (`runS rootFinderQ orcU …`).
#guard [runS rootFinderQ orcU TE t1, runS rootFinderQ orcU TE 0, runS rootFinderQ orcU TQ (1 / xQ),
  runS rootFinderQ orcU TQ 0] == ["int roots=0", "int roots=0", "int roots=0", "int roots=0"]
end E2

end Risch.S2b.E1b.T
