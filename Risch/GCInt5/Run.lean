import Risch.GCInt5.Defs

/-!
# ADR 0035 (GI5a): the run's exits (GI5-S4, GI5-S5)

Both are definitional: they unfold `rischGC5` (GI5-D3) case by case. GI5-S5's `logPartUnproved`
clause uses `charLog = true → inv = true` (`checkPrin` contains `checkInv`'s conjuncts) for the
branch where an inverse fails.
-/

set_option linter.unusedSectionVars false

namespace Risch.GCInt

open Risch.GC

/-- `checkPrin` contains `checkInv`'s conjuncts. -/
lemma checkInv_of_checkPrin {C : Curve} {c : GCert} {mD mE : Mults} {pc : PCert}
    (h : checkPrin C c.B c.mc c.Bi c.mci c.s mD mE pc = true) : checkInv C c pc = true := by
  unfold checkPrin at h
  unfold checkInv
  simp only [Bool.and_eq_true] at h ⊢
  tauto

/-- `charLog = true` gives every inverse. -/
lemma inv_of_charLog {C : Curve} {c : GCert} {ρ : RVals ℚ} {ts : List LogTerm}
    (h : charLog C c ρ ts = true) : (ts.all fun t => checkInv C c t.pc) = true := by
  unfold charLog at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact fun t ht => checkInv_of_checkPrin (h.1 t ht)

/-- **GI5-S4. Conservativity:** where ADR 0032's run answers, GI5a gives the same answer with no
log terms. -/
theorem rischGC5_conservative (prod : GInput → GCert5) (inp : GInput) (c : GCert) :
    (rischGC (fun i => (prod i).base) inp = .integral c → rischGC5 prod inp = .integral c []) ∧
    (rischGC (fun i => (prod i).base) inp = .notElementary c →
      rischGC5 prod inp = .notElementary c []) := by
  have e : rischGC (fun i => (prod i).base) inp = rischGC (fun _ => (prod inp).base) inp := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [e] at h <;> simp only [rischGC5, h]

/-- Closes the `eq_comm`/`and_comm` residue of GI5-S5's leaves. -/
local macro "fin5" : tactic => `(tactic| first
  | (intros; exact eq_comm)
  | (intros; constructor <;> intro h <;> obtain ⟨h₁, h₂⟩ := h <;> subst h₁ <;> subst h₂ <;>
      exact ⟨rfl, rfl⟩))

/-- **GI5-S5. Every exit, exactly** (in the run's order; v2: exhaustive, review M-2, and the H-2
routing). `inv`: every log term's inverse checks; `run₁`: ADR 0032's run on the computed remainder.
`logPartUnproved` and `remainder` are told apart by the characterization check `charLog` only. -/
theorem rischGC5_iff (prod : GInput → GCert5) (inp : GInput) :
    let c5 := prod inp
    let c := c5.base
    let base := rischGC (fun _ => c) inp
    let resid := base = .refused .residueFinite ∨ base = .refused .residueAtInfinity
    let inv := c5.logs.all fun t => checkInv inp.C c t.pc
    let g₁ := remG inp.C.n c c5.logs
    let run₁ := rischGC (fun _ => c.withRem g₁ c5.rem) (toInput inp.C c.B g₁)
    let ok := fun v => readRes inp.C c c5.rw = some v ∧ firstIrr c.s v = none
    (∀ r, rischGC5 prod inp = .refused (.base r) ↔
      base = .refused r ∧ r ≠ .residueFinite ∧ r ≠ .residueAtInfinity) ∧
    (rischGC5 prod inp = .refused .residueCheckFailed ↔ resid ∧ readRes inp.C c c5.rw = none) ∧
    (∀ A, rischGC5 prod inp = .refused (.residuesIrrational A) ↔
      resid ∧ ∃ v, readRes inp.C c c5.rw = some v ∧ firstIrr c.s v = some A) ∧
    (∀ D, rischGC5 prod inp = .refused (.logPartUnproved D) ↔
      resid ∧ ∃ v, ok v ∧ D = scaleD (denLcm (ratRes c.s v)) (ratRes c.s v) ∧
        (inv = false ∨ ((∃ r', run₁ = .refused r') ∧ charLog inp.C c (ratRes c.s v) c5.logs = false))) ∧
    (∀ r, rischGC5 prod inp = .refused (.remainder r) ↔
      resid ∧ ∃ v, ok v ∧ inv = true ∧ run₁ = .refused r ∧
        charLog inp.C c (ratRes c.s v) c5.logs = true) ∧
    (∀ c' ts, rischGC5 prod inp = .integral c' ts ↔
      (ts = [] ∧ base = .integral c') ∨
      (ts = c5.logs.map LogTerm.out ∧ resid ∧ (∃ v, ok v) ∧ inv = true ∧ run₁ = .integral c')) ∧
    (∀ c' ts, rischGC5 prod inp = .notElementary c' ts ↔
      (ts = [] ∧ base = .notElementary c') ∨
      (ts = c5.logs.map LogTerm.out ∧ resid ∧ (∃ v, ok v) ∧ inv = true ∧ run₁ = .notElementary c')) := by
  intro c5 c base resid inv g₁ run₁ ok
  have hdef : rischGC5 prod inp = match base with
      | .integral c' => .integral c' []
      | .notElementary c' => .notElementary c' []
      | .refused r =>
        if r = .residueFinite ∨ r = .residueAtInfinity then
          match readRes inp.C c c5.rw with
          | none => .refused .residueCheckFailed
          | some v =>
            match firstIrr c.s v with
            | some A => .refused (.residuesIrrational A)
            | none =>
              if !inv then .refused (.logPartUnproved (scaleD (denLcm (ratRes c.s v)) (ratRes c.s v)))
              else
                match run₁ with
                | .integral c' => .integral c' (c5.logs.map LogTerm.out)
                | .notElementary c' => .notElementary c' (c5.logs.map LogTerm.out)
                | .refused r' => if charLog inp.C c (ratRes c.s v) c5.logs then .refused (.remainder r')
                    else .refused (.logPartUnproved (scaleD (denLcm (ratRes c.s v)) (ratRes c.s v)))
        else .refused (.base r) := rfl
  rw [hdef]
  rcases hb : base with c₀ | c₀ | r
  · simp [resid, hb, and_comm]
  · simp [resid, hb, and_comm]
  · by_cases hr : r = .residueFinite ∨ r = .residueAtInfinity
    · have hres : resid := by rcases hr with hr | hr <;> simp [resid, hb, hr]
      simp only [hr, ite_true]
      rcases hv : readRes inp.C c c5.rw with _ | v
      · have hnok : ∀ x, ¬ ok x := fun x h => by simp [ok, hv] at h
        rcases hr with rfl | rfl <;> simp [hres, hnok]
      · rcases hA : firstIrr c.s v with _ | A
        · have hokv : ∀ x, ok x ↔ x = v := fun x => by
            simp only [ok, hv, Option.some.injEq]
            constructor
            · rintro ⟨rfl, -⟩; rfl
            · rintro rfl; exact ⟨rfl, hA⟩
          cases hi : inv
          · rcases hr with rfl | rfl <;> simp [hres, hokv, hA] <;> fin5
          · rcases h1 : run₁ with c₁ | c₁ | r₁
            · rcases hr with rfl | rfl <;> simp [hres, hokv, hA] <;> fin5
            · rcases hr with rfl | rfl <;> simp [hres, hokv, hA] <;> fin5
            · cases hch : charLog inp.C c (ratRes c.s v) c5.logs
              · rcases hr with rfl | rfl <;> simp [hres, hokv, hA, hch] <;> fin5
              · rcases hr with rfl | rfl <;> simp [hres, hokv, hA, hch]
        · have hnok : ∀ x, ¬ ok x := fun x h => by
            obtain ⟨h1, h2⟩ := h
            rw [hv, Option.some.injEq] at h1
            subst h1; rw [hA] at h2; cases h2
          rcases hr with rfl | rfl <;> simp [hres, hA, hnok]
    · have hres : ¬ resid := by simp [resid, hb]; tauto
      simp only [hr, ite_false]
      simp [hres]
      tauto

end Risch.GCInt
