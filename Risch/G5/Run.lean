import Risch.G5.Rep

/-!
# ADR 0038: the checks' projections, the torsion certificate, the run's provenance

* **G5-S2** `checkK5_discRank`: `checkK5` contains `discRank5`.
* **G5-S4** `checkTor5_sound`: a passing torsion certificate makes `m·D` principal (ADR 0029's
  `prin_sound` on the extended support, padding and scaling by `Risch.G5.Pad`).
* **G5-S7** `rischG5_src`: where every answer of the run comes from (unconditional).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt CompPoly

section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

set_option linter.unusedSectionVars false in
/-- **G5-S2.** `checkK5` contains `discRank5` (projection). -/
theorem checkK5_discRank (c : KCert5) (h : checkK5 inp c = true) : discRank5 inp c = true := by
  unfold checkK5 at h
  unfold discRank5
  cases hf : superF inp.C with
  | none => simp [hf] at h
  | some f =>
    simp only [hf, checkPrin, Bool.and_eq_true] at h ⊢
    tauto

/-- The shape of `D` on the extended support, from `checkMults` of `k·D` padded. -/
lemma len_of_checkMults_ext (s : WSupp) (ext : List FibreW) (D : Mults) (k : ℤ)
    (h : checkMults (extS s ext) (scaleM k (extD D ext)) = true) : D.fin.length = s.fins.length := by
  simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at h
  have := h.1.1
  simp only [scaleM, extD, extS, List.length_map, List.length_append] at this
  omega

/-- **G5-S4 (soundness of the torsion certificate).** -/
theorem checkTor5_sound (c : TCert5) (h : checkTor5 inp c = true) :
    ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by
  unfold checkTor5 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hold, -⟩, hp⟩ := h
  have hsupp' : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true := by
    simp only [checkPrin, Bool.and_eq_true] at hp
    exact hp.1.1.1.1.1.1.1.1.1
  have hs := checkSupp_of_repOld inp.C inp.B inp.mc inp.Bi inp.mci inp.s c.rep c.ext hold hsupp'
  have hrs := checkSupp_of_extS inp.C inp.B inp.mc inp.Bi inp.mci _ c.ext hsupp'
  have hlen : inp.D.fin.length = (repS inp.s c.rep).fins.length := by
    have hm := hp
    simp only [checkPrin, Bool.and_eq_true] at hm
    exact len_of_checkMults_ext (repS inp.s c.rep) c.ext inp.D c.m hm.1.1.1.1.1.1.1.1.2
  obtain ⟨D, E, hD, hE, hrel⟩ := prin_sound inp.C inp.B inp.mc inp.Bi inp.mci _ _ _ _ hp
  refine ⟨D, aElem inp.C inp.B (extS (repS inp.s c.rep) c.ext) c.pc, ?_, ?_⟩
  · funext P
    rw [hD, wdivFun_scaleM, wdivFun_extD inp.C (repS inp.s c.rep) c.ext inp.D hlen,
      wdivFun_repS inp.B inp.mc inp.Bi inp.mci inp.s c.rep inp.D hs hrs]
  · have hE0 : E = 0 := by
      ext P
      rw [hE, wdivFun_scaleM]
      simp
    rw [← hE0]
    exact hrel

end Statements

section Run

variable {β : Type*}

/-- The first answer of `f` on `0, …, n − 1`. -/
lemma findSome_range_eq_some (f : ℕ → Option β) :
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
      obtain ⟨p, hp, hfp, hq⟩ := findSome_range_eq_some f n r' h1
      exact ⟨p, by omega, hfp, hq⟩
    | none =>
      rw [h1] at h
      simp only [Option.none_or, List.findSome?_singleton] at h
      refine ⟨n, by omega, h, fun q hq => ?_⟩
      exact List.findSome?_eq_none_iff.1 h1 q (List.mem_range.2 hq)

end Run

section Src

variable (prod : Prod5) (inp : TorInput5)

lemma stepG5_ne_refused (p : ℕ) (r : G5Refuse) : stepG5 prod inp p ≠ some (.refused r) := by
  unfold stepG5
  split
  · split <;> simp
  · split <;> simp
  · simp

lemma stepG5_nonTorsion (p : ℕ) (c : KCert5) (h : stepG5 prod inp p = some (.nonTorsion c)) :
    prod inp p = some (.inl c) ∧ c.p = p ∧ checkK5 inp c = true := by
  unfold stepG5 at h
  split at h
  · rename_i c' hc'
    split at h
    · rename_i hck
      simp only [Option.some.injEq, G5Result.nonTorsion.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      exact ⟨hc', hck.1, hck.2⟩
    · simp at h
  · split at h <;> simp at h
  · simp at h

lemma stepG5_torsion (p : ℕ) (t : TCert5) (h : stepG5 prod inp p = some (.torsion t)) :
    prod inp p = some (.inr t) ∧ checkTor5 inp t = true := by
  unfold stepG5 at h
  split at h
  · split at h <;> simp at h
  · rename_i t' ht'
    split at h
    · rename_i hck
      simp only [Option.some.injEq, G5Result.torsion.injEq] at h
      subst h
      exact ⟨ht', hck⟩
    · simp at h
  · simp at h

lemma searchG5_eq (b : Bounds5) :
    searchG5 prod inp b = (List.range (b.maxP + 1)).findSome? (stepG5 prod inp) := by
  unfold searchG5
  rw [List.head?_filterMap]

lemma searchG5_some (b : Bounds5) (r : G5Result) (h : searchG5 prod inp b = some r) :
    ∃ p ≤ b.maxP, stepG5 prod inp p = some r ∧ ∀ q < p, stepG5 prod inp q = none := by
  rw [searchG5_eq] at h
  obtain ⟨p, hp, h1, h2⟩ := findSome_range_eq_some _ _ _ h
  exact ⟨p, by omega, h1, h2⟩

lemma searchG5_none (b : Bounds5) :
    searchG5 prod inp b = none ↔ ∀ p ≤ b.maxP, stepG5 prod inp p = none := by
  rw [searchG5_eq, List.findSome?_eq_none_iff]
  constructor
  · intro h p hp; exact h p (List.mem_range.2 (by omega))
  · intro h p hp; exact h p (by have := List.mem_range.1 hp; omega)

lemma searchG5_ne_refused (b : Bounds5) (r : G5Refuse) :
    searchG5 prod inp b ≠ some (.refused r) := by
  intro h
  obtain ⟨p, -, hp, -⟩ := searchG5_some prod inp b _ h
  exact stepG5_ne_refused prod inp p r hp

end Src

section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

set_option linter.unusedSectionVars false in
/-- **G5-S7 (where every answer comes from).** Unconditional. -/
theorem rischG5_src (prod : Prod5) (b : Bounds5) :
    (∀ c, rischG5 prod inp b = .nonTorsion c →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5 inp c = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (∀ t, rischG5 prod inp b = .torsion t →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5 inp t = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧
    (rischG5 prod inp b = .refused (.noCertificate b) ↔
      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by
  unfold rischG5
  cases hs : inScope5 inp.C with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, Bool.true_eq_false,
      iff_false]
    cases hr : searchG5 prod inp b with
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, G5Result.refused.injEq,
        not_false_eq_true]
      exact iff_of_true trivial ((searchG5_none prod inp b).1 hr)
    | some r =>
      simp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        subst hc
        obtain ⟨p, hp, h1, h2⟩ := searchG5_some prod inp b _ hr
        obtain ⟨a1, a2, a3⟩ := stepG5_nonTorsion prod inp p c h1
        exact ⟨p, hp, a1, a2, a3, h2⟩
      · intro t ht
        subst ht
        obtain ⟨p, hp, h1, h2⟩ := searchG5_some prod inp b _ hr
        obtain ⟨a1, a2⟩ := stepG5_torsion prod inp p t h1
        exact ⟨p, hp, a1, a2, h2⟩
      · intro h; subst h; exact searchG5_ne_refused prod inp b _ hr
      · constructor
        · intro h; subst h; exact absurd hr (searchG5_ne_refused prod inp b _)
        · intro h
          rw [(searchG5_none prod inp b).2 h] at hr
          exact absurd hr (by simp)

end Statements

end Risch.G5
