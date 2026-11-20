import Risch.GCInt5b.Remainder

/-!
# GI5b-S4, S5 (ADR 0043): conservativity over GI5a; every exit of `rischGC5b`, exactly
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly

namespace Risch.GCInt

open Risch.GC

/-- **GI5b-S4. Conservativity over GI5a** (proved): every GI5a result other than
`residuesIrrational` is GI5b's, unchanged. -/
theorem rischGC5b_conservative (prod : GInput → GCert5b) (inp : GInput)
    (h : ∀ A, rischGC5 (fun i => (prod i).c5) inp ≠ .refused (.residuesIrrational A)) :
    rischGC5b prod inp = .gi5a (rischGC5 (fun i => (prod i).c5) inp) := by
  have e : rischGC5 (fun i => (prod i).c5) inp = rischGC5 (fun _ => (prod inp).c5) inp := rfl
  rw [e] at h ⊢
  unfold rischGC5b
  dsimp only
  split
  · next A hA => exact absurd hA (h A)
  · rfl

/-- **GI5b-S5. Every exit exactly** (the run's order). -/
theorem rischGC5b_iff (prod : GInput → GCert5b) (inp : GInput) :
    let cb := prod inp
    let c := cb.c5.base
    let g₁ := remGB inp.C.n c cb.c5.logs cb.rts
    let c₁ := c.withRem g₁ cb.rem
    let ok := (cb.c5.logs.all fun t => checkInv inp.C c t.pc) &&
      (cb.rts.all fun rt => checkRoot inp.C c rt)
    let run := rischGC (fun _ => c₁) (toInput inp.C c.B g₁)
    (∀ r, rischGC5b prod inp = .gi5a r ↔ rischGC5 (fun _ => cb.c5) inp = r ∧
        ∀ A, r = .refused (.residuesIrrational A) → readRes inp.C c cb.c5.rw = none) ∧
    (∀ c' ts rts, rischGC5b prod inp = .integral c' ts rts ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .integral c' ∧
        ts = cb.c5.logs.map LogTerm.out ∧ rts = cb.rts) ∧
    (∀ c' ts rts, rischGC5b prod inp = .notElementary c' ts rts ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .notElementary c' ∧
        ts = cb.c5.logs.map LogTerm.out ∧ rts = cb.rts) ∧
    (∀ r, rischGC5b prod inp = .refused (.remainder r) ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .refused r ∧
        remZero inp.C c₁ cb.rw2 = true) ∧
    (∀ A v, rischGC5b prod inp = .refused (.logPartUnproved A v) ↔
        rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
        readRes inp.C c cb.c5.rw = some v ∧
        (ok = false ∨ ∃ r, run = .refused r ∧ remZero inp.C c₁ cb.rw2 = false)) := by
  intro cb c g₁ c₁ ok run
  have hdef : rischGC5b prod inp = match rischGC5 (fun _ => cb.c5) inp with
      | .refused (.residuesIrrational A) =>
        match readRes inp.C c cb.c5.rw with
        | none => .gi5a (.refused (.residuesIrrational A))
        | some v =>
          if !(cb.c5.logs.all fun t => checkInv inp.C c t.pc) ||
              !(cb.rts.all fun rt => checkRoot inp.C c rt) then .refused (.logPartUnproved A v)
          else
            match run with
            | .integral c' => .integral c' (cb.c5.logs.map LogTerm.out) cb.rts
            | .notElementary c' => .notElementary c' (cb.c5.logs.map LogTerm.out) cb.rts
            | .refused r' => if remZero inp.C c₁ cb.rw2 then .refused (.remainder r')
                else .refused (.logPartUnproved A v)
      | r => .gi5a r := rfl
  rw [hdef]
  rcases h5 : rischGC5 (fun _ => cb.c5) inp with ⟨c', ts⟩ | ⟨c', ts⟩ | r
  · simp
  · simp
  · rcases r with r | _ | A | D | r
    · simp
    · simp
    · rcases hv : readRes inp.C c cb.c5.rw with _ | v
      · simp
      · simp only [ok]
        cases ha : (cb.c5.logs.all fun t => checkInv inp.C c t.pc) <;>
          cases hb : (cb.rts.all fun rt => checkRoot inp.C c rt)
        · simp [-Prod.exists, -Prod.forall]
        · simp [-Prod.exists, -Prod.forall]
        · simp [-Prod.exists, -Prod.forall]
        · rcases hr : run with c₀ | c₀ | r₀
          · simp [-Prod.exists, -Prod.forall]
            rintro _ _ _ rfl
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          · simp [-Prod.exists, -Prod.forall]
            rintro _ _ _ rfl
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          · cases hz : remZero inp.C c₁ cb.rw2 <;> simp [-Prod.exists, -Prod.forall]
    · simp
    · simp

end Risch.GCInt
