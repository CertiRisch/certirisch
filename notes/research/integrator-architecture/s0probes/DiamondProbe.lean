/- Probe: does rewriting inside a goal containing `stepLogW`'s body work (a) as is, (b) with
`levelDataK` locally reducible? Two naive lemmas, each in both settings. -/
import Risch.P11b.Spec.RunWAll
namespace Probe
open Risch Risch.P11b Risch.Run Risch.Exp
open scoped Differential
variable {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
  (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T'))) (down : Lvl n → RunResU T')

section A
theorem naive_no (f : Lvl (n + 1))
    (h : letI : Differential (Lvl n) := ⟨T'.D⟩; logStage (T'.D u / u) (ofL f) = .no) :
    stepLogW T' u hu LI down f = .no := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold stepLogW; simp only [h]

theorem naive_int (f : Lvl (n + 1)) v₀ logs roots p a₀ acc v' logs' roots'
    (h1 : letI : Differential (Lvl n) := ⟨T'.D⟩; logStage (T'.D u / u) (ofL f) = .ok v₀ logs roots p)
    (h2 : letI : Differential (Lvl n) := ⟨T'.D⟩
      ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 = .done a₀ acc)
    (h3 : down a₀ = .int v' logs' roots') :
    stepLogW T' u hu LI down f = .int (toL (v₀ + acc + Frac.C v'))
      (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2)) (roots ++ roots'.map (RootSumG.map Frac.C)) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold stepLogW; simp only [h1, h2, h3]
end A

section B
attribute [local reducible] levelDataK
theorem naive_int_red (f : Lvl (n + 1)) v₀ logs roots p a₀ acc v' logs' roots'
    (h1 : letI : Differential (Lvl n) := ⟨T'.D⟩; logStage (T'.D u / u) (ofL f) = .ok v₀ logs roots p)
    (h2 : letI : Differential (Lvl n) := ⟨T'.D⟩
      ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 = .done a₀ acc)
    (h3 : down a₀ = .int v' logs' roots') :
    stepLogW T' u hu LI down f = .int (toL (v₀ + acc + Frac.C v'))
      (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2)) (roots ++ roots'.map (RootSumG.map Frac.C)) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold stepLogW; simp only [h1, h2, h3]
end B
end Probe
