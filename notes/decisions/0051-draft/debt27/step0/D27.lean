import Risch.S2b.IntegrateESound
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots

/-!
# ADR 0051 S2b-P: guards

**Known debt 27's in-scope mechanism (2026-12-07; permanent guard, the lead).** C′ =
`exp(2e)·exp(x+e)·exp(x+e+e²)·exp(e²/2)·exp(e)` over `FQ 0` (`e = exp 1`) passes `sfIn`, has no log in
an exp argument, and is in `InTransClass` (checked by hand: every exp algebraic over the field
generated so far lies in it). The builder re-bases position 15 twice through the genE `try1` flip,
takes the `newE` fallback, and gives a ledger that is not free: no descent, `freeE` false, and the
run refuses `notFree` with every proposer. So C-S2 is false on `S2bInR` as first stated; the lead
(2026-12-07) narrows the scope to exclude an x-free exp inside an x-dependent exp's argument.
These guards change when known debt 27 is fixed (an ADR 0055 amendment): the fix must update them
and record the new answers in the ADR.

Controls: the same inputs without the fallback (`exp(e)` before `exp(x+e)`; without `exp(e)`;
without `exp(e²/2)`) give free ledgers.
-/

namespace D27

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.Roots

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x



def DY (m : ℕ) : RunParamsE (FQ m) := Risch.S2b.E1b.RunParamsE.dyn (rootFinderFQ (k := m) repT)
def run {k : ℕ} (e : ExprK (FQ k)) : String :=
  match integrateE DY (fun _ _ _ => []) zrNone ptNone true (towerBuilderFQ k) repT e with
  | .viaP .. => "viaP" | .ranAbs .. => "abs" | .ranGen .. => "gen" | .ranAbsW .. => "absW"
  | .ranGenW .. => "genW" | .ranRel .. => "rel"
  | .refused (.builder _) => "refused builder" | .refused (.unchecked _) => "refused unchecked"
  | .refused .notFree => "refused notFree" | .refused .undecided => "refused undecided"
def cert {k : ℕ} (e : ExprK (FQ k)) : String :=
  let cf := cfFQ repT k (nEL e)
  match (towerBuilderFQ k).build repT e with
  | .error _ => "builderErr"
  | .ok c => match repOfC cf.ι (nEL e) cf.σ (e.mapC cf.ι) c with
    | .error _ => "uncheckd"
    | .ok o => s!"hasW={c.hasW} desc={o.descent.isSome} len={o.ledger.length} free={ledgerFreeB cf c.ledger}"
def q {k : ℕ} (a : ℤ) (b : ℕ) : ExprK (FQ k) := .cst (((a : ℚ) / b : ℚ) : FQ k)
def p (k : ℕ) (i : ℕ) : ExprK (FQ k) :=
  .cst (FQ.fvar k ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def go : String → IO Unit
  | "R-3.2.1-135" => do
    let e : ExprK (FQ 9) := (.mul (.zpow (.add (p 9 0) (.mul (p 9 1) (.log (.mul (p 9 6) (.exp (.mul (p 9 9) (.log (.mul (.inv (.add (p 9 4) (.mul (p 9 5) .x))) (.add (p 9 2) (.mul (p 9 3) .x)))))))))) (2)) (.zpow (.add (p 9 7) (.mul (p 9 8) .x)) (3)))
    IO.println s!"start R-3.2.1-135 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.2.1-161" => do
    let e : ExprK (FQ 9) := (.mul (.zpow (.add (p 9 0) (.mul (p 9 1) (.log (.mul (p 9 6) (.exp (.mul (p 9 9) (.log (.mul (.inv (.add (p 9 4) (.mul (p 9 5) .x))) (.add (p 9 2) (.mul (p 9 3) .x)))))))))) (-2)) (.inv (.add (p 9 7) (.mul (p 9 8) .x))))
    IO.println s!"start R-3.2.1-161 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.2.1-47" => do
    let e : ExprK (FQ 8) := (.mul (.inv (.add (p 8 0) (.mul (p 8 1) (.log (.mul (p 8 6) (.exp (.mul (p 8 8) (.log (.mul (.inv (.add (p 8 4) (.mul (p 8 5) .x))) (.add (p 8 2) (.mul (p 8 3) .x))))))))))) (.inv (.add (.mul (p 8 2) (p 8 7)) (.mul (.mul (p 8 3) (p 8 7)) .x))))
    IO.println s!"start R-3.2.1-47 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.3-1191" => do
    let e : ExprK (FQ 11) := (.mul (.mul (.inv (.add (p 11 6) (.mul (p 11 7) .x))) (.zpow (.add (p 11 8) (.mul (p 11 9) .x)) (-3))) (.add (p 11 0) (.mul (p 11 1) (.log (.mul (p 11 2) (.exp (.mul (p 11 11) (.log (.mul (p 11 3) (.exp (.mul (p 11 10) (.log (.add (p 11 4) (.mul (p 11 5) .x))))))))))))))
    IO.println s!"start R-3.3-1191 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.2.2-233" => do
    let e : ExprK (FQ 9) := (.mul (.mul (.zpow (.add (.mul (p 9 4) (p 9 8)) (.mul (.mul (p 9 5) (p 9 8)) .x)) (-3)) (.add (p 9 0) (.mul (p 9 1) (.log (.mul (p 9 6) (.exp (.mul (p 9 9) (.log (.mul (.inv (.add (p 9 4) (.mul (p 9 5) .x))) (.add (p 9 2) (.mul (p 9 3) .x))))))))))) (.add (.mul (p 9 2) (p 9 7)) (.mul (.mul (p 9 3) (p 9 7)) .x)))
    IO.println s!"start R-3.2.2-233 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.2.1-37" => do
    let e : ExprK (FQ 8) := (.mul (.zpow (.add (p 8 0) (.mul (p 8 1) (.log (.mul (p 8 6) (.exp (.mul (p 8 8) (.log (.mul (.inv (.add (p 8 4) (.mul (p 8 5) .x))) (.add (p 8 2) (.mul (p 8 3) .x)))))))))) (2)) (.zpow (.add (.mul (p 8 2) (p 8 7)) (.mul (.mul (p 8 3) (p 8 7)) .x)) (-4)))
    IO.println s!"start R-3.2.1-37 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.2.2-398" => do
    let e : ExprK (FQ 5) := (.mul (.mul (.zpow (.add (p 5 0) (.mul (p 5 1) .x)) (2)) (.zpow (.add (p 5 2) (.mul (p 5 3) .x)) (-4))) (.inv (.log (.mul (p 5 4) (.exp (.mul (p 5 5) (.log (.mul (.inv (.add (p 5 2) (.mul (p 5 3) .x))) (.add (p 5 0) (.mul (p 5 1) .x))))))))))
    IO.println s!"start R-3.2.2-398 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.2.3-108" => do
    let e : ExprK (FQ 15) := (.mul (.mul (.inv (.add (p 15 14) (.mul (p 15 15) (.log (.mul (p 15 8) (.exp (.mul (p 15 10) (.log (.add (p 15 6) (.mul (p 15 7) .x)))))))))) (.inv (.add (.mul (p 15 6) (p 15 9)) (.mul (.mul (p 15 7) (p 15 9)) .x)))) (.log (.mul (p 15 4) (.exp (.mul (p 15 13) (.log (.mul (.mul (p 15 5) (.exp (.mul (p 15 11) (.log (.add (p 15 0) (.mul (p 15 1) .x)))))) (.exp (.mul (p 15 12) (.log (.add (p 15 2) (.mul (p 15 3) .x))))))))))))
    IO.println s!"start R-3.2.3-108 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.2.1-25" => do
    let e : ExprK (FQ 8) := (.mul (.zpow (.add (.mul (p 8 2) (p 8 7)) (.mul (.mul (p 8 3) (p 8 7)) .x)) (-3)) (.add (p 8 0) (.mul (p 8 1) (.log (.mul (p 8 6) (.exp (.mul (p 8 8) (.log (.mul (.inv (.add (p 8 4) (.mul (p 8 5) .x))) (.add (p 8 2) (.mul (p 8 3) .x)))))))))))
    IO.println s!"start R-3.2.1-25 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.5-28" => do
    let e : ExprK (FQ 4) := (.mul (.mul (.inv .x) (.zpow (.add (.mul (p 4 0) (.exp (.mul (p 4 3) (.log .x)))) (.mul (p 4 1) (.zpow (.log (.mul (p 4 2) (.exp (.mul (p 4 4) (.log .x))))) (2)))) (2))) (.log (.mul (p 4 2) (.exp (.mul (p 4 4) (.log .x))))))
    IO.println s!"start R-3.5-28 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.1.5-69" => do
    let e : ExprK (FQ 5) := (.mul (.mul (.zpow .x (3)) (.zpow (.add (p 5 0) (.mul (p 5 1) (.log (.mul (p 5 2) (.exp (.mul (p 5 5) (.log .x))))))) (2))) (.log (.mul (p 5 3) (.add (.inv (p 5 3)) (.mul (p 5 4) (.zpow .x (2)))))))
    IO.println s!"start R-3.1.5-69 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.1.5-29" => do
    let e : ExprK (FQ 4) := (.mul (.add (p 4 0) (.mul (p 4 1) (.log (.mul (p 4 2) (.exp (.mul (p 4 4) (.log .x))))))) (.log (.add (q (1) 1) (.mul (p 4 3) .x))))
    IO.println s!"start R-3.1.5-29 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "R-3.1.5-434" => do
    let e : ExprK (FQ 3) := (.zpow (.log (.mul (p 3 1) (.exp (.mul (p 3 3) (.log (.mul (p 3 0) (.exp (.mul (p 3 2) (.log .x))))))))) (2))
    IO.println s!"start R-3.1.5-434 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | "C-x_pow_c0_plus_x_pow_c1" => do
    let e : ExprK (FQ 1) := (.add (.exp (.mul (p 1 0) (.log .x))) (.exp (.mul (p 1 1) (.log .x))))
    IO.println s!"start C-x_pow_c0_plus_x_pow_c1 size={e.subterms.length}"; (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let c := cert e
    IO.println s!"cert {c} ms={(← IO.monoMsNow) - t0}"; (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let a := run e
    IO.println s!"run {a} ms={(← IO.monoMsNow) - t1}"; (← IO.getStdout).flush
  | s => IO.println s!"unknown {s}"
end D27

def main (args : List String) : IO Unit := do
  for a in args do D27.go a
