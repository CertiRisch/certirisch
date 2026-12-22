import Risch.AlgC.M3.PrinOfInf3
import Risch.AlgC.M2.RB.PrinKFast

/-!
# ADR 0065 C7a speed-up (a): `prinOfK3`'s condition columns with each place's `y`-powers expanded once (`@[csimp]`)

Compiled code only (the lead, 2026-12-21, ADR 0065 §29.18). The signed body M3-D35 `prinOfK3` (ADR 0060 §11r) builds
its matrix one column per unknown, `M2.condAllK` on each monomial (and the rows at infinity, `condInfK3`); each
`condAllK` expands, at every listed place, the series `yser^i` (`i < n`), which do not depend on the column. As
`M2.prinOfKF` does for M2-D16 `prinOfK` (c7a-speed, §29.12), `prinOfK3F` expands them once per call (`M2.supPre`) and
reuses them for the row count and every column. `prinOfK3_eq_F` proves `prinOfK3 = prinOfK3F` (from `M2.condAllK_eq`),
so the signed definition, its statements and its proofs are unchanged; the `@[csimp]` changes only the compiled code of
definitions compiled after this file is imported (`RunK1.lean`, the module that calls `prinOfK3`, imports it).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.AlgC Risch.AlgC.M1

/-- `prinOfK3` with the places' `y`-powers `pre` given (`M2.supPre C s`, computed by the caller: once per call in
`prinOfK3F`, once per factor in `RunK1.rbFactorLS`), for the row count and every column. -/
def prinOfK3P {K : Type} [Field K] [DecidableEq K] {W : Type}
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (pre : List (List (List (List (Poly K))))) (m : Mults) :
    Option (Risch.GC.PCert K) :=
  let n := C.n
  let mdeg := ((Risch.GC.K.superF C).getD 0).natDegree
  let g := Nat.gcd n mdeg
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let us := M1.unknowns n mdeg δ.natDegree (g * minInf m.inf)
  let preX := M2.supPreX s (M2.xLen us)
  let col : ℕ × ℕ → List K := fun c =>
    M2.condMonoK C s pre preX m c.1 c.2 ++ condInfK3 C s m δ.natDegree c
  let rows := (M2.condAllKP C s pre m (M2.monoUK n 0 0) ++ condInfK3 C s m δ.natDegree (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (Risch.Linear.kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match M2.invOfK C u δ δ' (g * maxInf m.inf) with
    | none => none
    | some u' =>
      let pc : Risch.GC.PCert K := ⟨u, aexp, u', aexp'⟩
      if M2.checkPrinRestP C (M2.mcPowK C) s pre m (M2.zeroOnK s) pc then some pc
      else none

/-- `prinOfK3` with the places' `y`-powers expanded once (`M2.supPre`), for the row count and every column. -/
def prinOfK3F {K : Type} [Field K] [DecidableEq K] {W : Type}
    (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  prinOfK3P C s (M2.supPre C s) m

/-- **`prinOfK3 = prinOfK3F`** (compiled code only). -/
@[csimp] theorem prinOfK3_eq_F : @prinOfK3 = @prinOfK3F := by
  funext K _ _ W C s m
  have h : M2.condAllK C s = fun mD u => M2.condAllKP C s (M2.supPre C s) mD u :=
    funext fun mD => funext fun u => M2.condAllK_eq C s mD u
  simp only [prinOfK3, prinOfK3F, prinOfK3P, M2.condMonoK_eq, M2.checkPrinRest_eq_P]
  rw [h]
  rfl

end Risch.AlgC.M3
