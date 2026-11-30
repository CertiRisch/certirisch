import Risch.GC.K.Rep
import Risch.G5.K.Defs

/-!
# ADR 0038: the checks' projections, the torsion certificate, the run's provenance

* **G5-S2** `checkK5_discRank`: `checkK5` contains `discRank5`.
* **G5-S4** `checkTor5_sound`: a passing torsion certificate makes `m·D` principal (ADR 0029's
  `Risch.GC.K.prin_sound` on the extended support, padding and scaling by `Risch.G5.Pad`).
* **G5-S7** `rischG5_src`: where every answer of the run comes from (unconditional).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

open Risch.GCInt CompPoly

/-- D.2's `extSK`, `extDK` are K0-2b's `extS`, `extD` (`Risch.GC.K.Pad`), by definition. -/
lemma extSK_eqK (s : WSuppK K W) (ext : List (FibreWK K W)) : extSK s ext = Risch.GC.K.extS s ext := rfl
/-- D.2 reads `main`'s field-free `G5.scaleM` (D-3); K0-2b's `Risch.GC.K.scaleM` is the same text. -/
lemma scaleM_eqK (k : ℤ) (Dm : Mults) : Risch.G5.scaleM k Dm = Risch.GC.K.scaleM k Dm := rfl
lemma extDK_eqK (Dm : Mults) (ext : List (FibreWK K W)) : extDK Dm ext = Risch.GC.K.extD Dm ext := rfl

section Statements

variable (inp : (TorInput5K K W)) [Fact (Irreducible inp.C.toPolyK)]

set_option linter.unusedSectionVars false in
/-- **G5-S2.** `checkK5` contains `discRank5` (projection). -/
theorem checkK5_discRankK (c : (KCert5K K W)) (h : checkK5K S D inp c = true) : discRank5K S D inp c = true := by
  unfold checkK5K at h
  unfold discRank5K
  cases hf : Risch.GC.K.superF inp.C with
  | none => simp [hf] at h
  | some f =>
    cases hR : D.atPrime c.p inp.C.n with
    | none => simp [hf, hR] at h
    | some R =>
      simp only [hf, hR, checkPrinK, Bool.and_eq_true] at h ⊢
      tauto

/-- The shape of `D` on the extended support, from `Risch.GC.K.checkMults` of `k·D` padded. -/
lemma len_of_checkMults_extK (s : (WSuppK K W)) (ext : List (FibreWK K W)) (D : Mults) (k : ℤ)
    (h : Risch.GC.K.checkMults (Risch.GC.K.extS s ext) (Risch.GC.K.scaleM k (Risch.GC.K.extD D ext)) = true) : D.fin.length = s.fins.length := by
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at h
  have := h.1.1
  simp only [Risch.GC.K.scaleM, Risch.GC.K.extD, Risch.GC.K.extS, List.length_map, List.length_append] at this
  omega

/-- **G5-S4 (soundness of the torsion certificate).** -/
theorem checkTor5_soundK (c : (TCert5K K W)) (h : checkTor5K S inp c = true) :
    ∃ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P) ∧ Risch.GC.K.PrincipalRel inp.C E 0 a := by
  unfold checkTor5K at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hold, -⟩, hp⟩ := h
  simp only [extSK_eqK, extDK_eqK, scaleM_eqK] at hp
  have hsupp' : checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci (Risch.GC.K.extS (Risch.GC.K.repS inp.s c.rep) c.ext) = true := by
    simp only [checkPrinK, extSK_eqK, extDK_eqK, Bool.and_eq_true] at hp
    exact hp.1.1.1.1.1.1.1.1.1
  have hs := Risch.GC.K.checkSupp_of_repOld inp.C inp.B inp.mc inp.Bi inp.mci inp.s c.rep c.ext hold hsupp'
  have hrs := Risch.GC.K.checkSupp_of_extS inp.C inp.B inp.mc inp.Bi inp.mci _ c.ext hsupp'
  have hlen : inp.D.fin.length = (Risch.GC.K.repS inp.s c.rep).fins.length := by
    have hm := hp
    simp only [checkPrinK, extSK_eqK, extDK_eqK, Bool.and_eq_true] at hm
    exact len_of_checkMults_extK (Risch.GC.K.repS inp.s c.rep) c.ext inp.D c.m hm.1.1.1.1.1.1.1.1.2
  obtain ⟨D, E, hD, hE, hrel⟩ := Risch.GC.K.prin_sound S inp.C inp.B inp.mc inp.Bi inp.mci _ _ _ _ hp
  refine ⟨D, Risch.GC.K.aElem inp.C inp.B (Risch.GC.K.extS (Risch.GC.K.repS inp.s c.rep) c.ext) c.pc, ?_, ?_⟩
  · funext P
    rw [hD, Risch.GC.K.wdivFun_scaleM, Risch.GC.K.wdivFun_extD inp.C (Risch.GC.K.repS inp.s c.rep) c.ext inp.D hlen,
      Risch.GC.K.wdivFun_repS inp.B inp.mc inp.Bi inp.mci inp.s c.rep inp.D hs hrs]
  · have hE0 : E = 0 := by
      ext P
      rw [hE, Risch.GC.K.wdivFun_scaleM]
      simp
    rw [← hE0]
    exact hrel

end Statements

section Run

variable {β : Type*}

/-- The first answer of `f` on `0, …, n − 1`. -/
lemma findSome_range_eq_someK (f : ℕ → Option β) :
    ∀ (n : ℕ) (r : β), (List.range n).findSome? f = some r →
      ∃ p < n, f p = some r ∧ ∀ q < p, f q = none
  | 0, r, h => by simp at h
  | n + 1, r, h => by
    rw [List.range_succ, List.findSome?_append] at h
    cases h1 : (List.range n).findSome? f with
    | some r' =>
      rw [h1] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      obtain ⟨p, hp, hfp, hq⟩ := findSome_range_eq_someK f n r' h1
      exact ⟨p, by omega, hfp, hq⟩
    | none =>
      rw [h1] at h
      simp only [Option.none_or, List.findSome?_singleton] at h
      refine ⟨n, by omega, h, fun q hq => ?_⟩
      exact List.findSome?_eq_none_iff.1 h1 q (List.mem_range.2 hq)

end Run

section Src

variable (prod : (Prod5K K W)) (inp : (TorInput5K K W))

lemma stepG5_ne_refusedK (p : ℕ) (r : G5Refuse) : stepG5K S D prod inp p ≠ some (.refused r) := by
  unfold stepG5K
  split
  · split <;> simp
  · split <;> simp
  · simp

variable {S} in
lemma stepG5_nonTorsionK (p : ℕ) (c : (KCert5K K W)) (h : stepG5K S D prod inp p = some (.nonTorsion c)) :
    prod inp p = some (.inl c) ∧ c.p = p ∧ checkK5K S D inp c = true := by
  unfold stepG5K at h
  split at h
  · rename_i c' hc'
    split at h
    · rename_i hck
      simp only [Option.some.injEq, G5ResultK.nonTorsion.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      exact ⟨hc', hck.1, hck.2⟩
    · simp at h
  · split at h <;> simp at h
  · simp at h

variable {S} in
lemma stepG5_torsionK (p : ℕ) (t : (TCert5K K W)) (h : stepG5K S D prod inp p = some (.torsion t)) :
    prod inp p = some (.inr t) ∧ checkTor5K S inp t = true := by
  unfold stepG5K at h
  split at h
  · split at h <;> simp at h
  · rename_i t' ht'
    split at h
    · rename_i hck
      simp only [Option.some.injEq, G5ResultK.torsion.injEq] at h
      subst h
      exact ⟨ht', hck⟩
    · simp at h
  · simp at h

lemma searchG5_eqK (b : Bounds5) :
    searchG5K S D prod inp b = (List.range (b.maxP + 1)).findSome? (stepG5K S D prod inp) := by
  unfold searchG5K
  rw [List.head?_filterMap]

variable {S} in
lemma searchG5_someK (b : Bounds5) (r : (G5ResultK K W)) (h : searchG5K S D prod inp b = some r) :
    ∃ p ≤ b.maxP, stepG5K S D prod inp p = some r ∧ ∀ q < p, stepG5K S D prod inp q = none := by
  rw [searchG5_eqK S D] at h
  obtain ⟨p, hp, h1, h2⟩ := findSome_range_eq_someK _ _ _ h
  exact ⟨p, by omega, h1, h2⟩

lemma searchG5_noneK (b : Bounds5) :
    searchG5K S D prod inp b = none ↔ ∀ p ≤ b.maxP, stepG5K S D prod inp p = none := by
  rw [searchG5_eqK, List.findSome?_eq_none_iff]
  constructor
  · intro h p hp; exact h p (List.mem_range.2 (by omega))
  · intro h p hp; exact h p (by have := List.mem_range.1 hp; omega)

lemma searchG5_ne_refusedK (b : Bounds5) (r : G5Refuse) :
    searchG5K S D prod inp b ≠ some (.refused r) := by
  intro h
  obtain ⟨p, -, hp, -⟩ := searchG5_someK D prod inp b _ h
  exact stepG5_ne_refusedK S D prod inp p r hp

end Src

section Statements

variable (inp : (TorInput5K K W)) [Fact (Irreducible inp.C.toPolyK)]

set_option linter.unusedSectionVars false in
/-- **G5-S7 (where every answer comes from).** Unconditional. -/
theorem rischG5_srcK (prod : (Prod5K K W)) (b : Bounds5) :
    (∀ c, rischG5K S D prod inp b = .nonTorsion c →
      inScope5K inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5K S D inp c = true ∧ ∀ q < p, stepG5K S D prod inp q = none) ∧
    (∀ t, rischG5K S D prod inp b = .torsion t →
      inScope5K inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5K S inp t = true ∧ ∀ q < p, stepG5K S D prod inp q = none) ∧
    (rischG5K S D prod inp b = .refused .outOfScope ↔ inScope5K inp.C = false) ∧
    (rischG5K S D prod inp b = .refused (.noCertificate b) ↔
      inScope5K inp.C = true ∧ ∀ p ≤ b.maxP, stepG5K S D prod inp p = none) := by
  unfold rischG5K
  cases hs : inScope5K inp.C with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, Bool.true_eq_false,
      iff_false]
    cases hr : searchG5K S D prod inp b with
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, G5ResultK.refused.injEq,
        not_false_eq_true]
      exact iff_of_true trivial ((searchG5_noneK S D prod inp b).1 hr)
    | some r =>
      simp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        subst hc
        obtain ⟨p, hp, h1, h2⟩ := searchG5_someK D prod inp b _ hr
        obtain ⟨a1, a2, a3⟩ := stepG5_nonTorsionK D prod inp p c h1
        exact ⟨p, hp, a1, a2, a3, h2⟩
      · intro t ht
        subst ht
        obtain ⟨p, hp, h1, h2⟩ := searchG5_someK D prod inp b _ hr
        obtain ⟨a1, a2⟩ := stepG5_torsionK D prod inp p t h1
        exact ⟨p, hp, a1, a2, h2⟩
      · intro h; subst h; exact searchG5_ne_refusedK S D prod inp b _ hr
      · constructor
        · intro h; subst h; exact absurd hr (searchG5_ne_refusedK S D prod inp b _)
        · intro h
          rw [(searchG5_noneK S D prod inp b).2 h] at hr
          exact absurd hr (by simp)

end Statements

end Risch.G5.K
