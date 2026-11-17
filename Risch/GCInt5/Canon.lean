import Risch.GCInt5.Emb

/-!
# ADR 0035 (GI5a): the log part is canonical (GI5-S9a, GI5-S9b)

**GI5-S9a.** Two `integral` answers give `gVal = h₁′ + lp₁ = h₂′ + lp₂` (GI5-S3), so
`lp₁ − lp₂ = v′`. With `N` a common denominator of the coefficients, an element `W ≠ 0` has
`W′/W = N·(lp₁ − lp₂) = (N v)′` (`exists_logDeriv_eq`), so `ord_p W = res_p((N v)′) = 0` at every
`DPlace` (`DPlace.res_logDeriv`, `DPlace.res_deriv`); ADR 0032's `GReal.complete` gives `W′ = 0`,
hence `lp₁ = lp₂`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

section Powers

variable {F : Type*} [Field F] [CharZero F] [Differential F]

/-- An integer multiple of a logarithmic derivative is one. -/
lemma exists_logDeriv_int (k : ℤ) {u : F} (hu : u ≠ 0) :
    ∃ V : F, V ≠ 0 ∧ Differential.logDeriv V = (k : F) * Differential.logDeriv u := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact ⟨u ^ m, pow_ne_zero _ hu, by rw [Differential.logDeriv_pow]; push_cast; rfl⟩
  · refine ⟨1 / u ^ m, one_div_ne_zero (pow_ne_zero _ hu), ?_⟩
    rw [Differential.logDeriv_div _ _ one_ne_zero (pow_ne_zero _ hu), Differential.logDeriv_one,
      Differential.logDeriv_pow]
    push_cast; ring

/-- **Rational combinations of logarithmic derivatives:** some `N > 0` and `W ≠ 0` have
`W′/W = N·Σ qₜ·uₜ′/uₜ`. -/
lemma exists_logDeriv_eq (l : List (ℚ × F)) (hl : ∀ p ∈ l, p.2 ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ W : F, W ≠ 0 ∧
      Differential.logDeriv W = (N : F) * (l.map fun p => (p.1 : F) * Differential.logDeriv p.2).sum := by
  induction l with
  | nil => exact ⟨1, one_pos, 1, one_ne_zero, by simp [Differential.logDeriv_one]⟩
  | cons p l ih =>
    obtain ⟨N, hN, W, hW, hWd⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hu := hl p List.mem_cons_self
    obtain ⟨V, hV, hVd⟩ := exists_logDeriv_int (p.1.num * N) hu
    refine ⟨N * p.1.den, Nat.mul_pos hN p.1.den_pos, W ^ p.1.den * V,
      mul_ne_zero (pow_ne_zero _ hW) hV, ?_⟩
    rw [Differential.logDeriv_mul _ _ (pow_ne_zero _ hW) hV, Differential.logDeriv_pow, hWd, hVd,
      List.map_cons, List.sum_cons]
    have hq : (p.1 : F) * (p.1.den : F) = (p.1.num : F) := by
      exact_mod_cast Rat.mul_den_eq_num p.1
    push_cast
    linear_combination (-(↑N * Differential.logDeriv p.2)) * hq

lemma list_sum_map_neg {α : Type*} (l : List α) (f : α → F) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]

end Powers

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma DPlace.res_sub (p : DPlace Ck L) (z z' : L) : p.res (z - z') = p.res z - p.res z' := by
  have h := p.res_add (z - z') z'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma DPlace.res_natCast_mul (p : DPlace Ck L) (N : ℕ) (z : L) : p.res ((N : L) * z) = (N : Ck) * p.res z := by
  rw [show (N : L) = algebraMap Ck L (N : Ck) by simp, p.res_const_mul]

/-- **Two log parts with the same residues on a family are equal** (the core of GI5-S9a/b). -/
lemma GReal.logPart_eq_of_res (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (c₁ c₂ : GCert) (t₁ t₂ : List (ℚ × PCert)) (hu₁ : ∀ t ∈ t₁, R.uVal c₁.B c₁.s t.2 ≠ 0)
    (hu₂ : ∀ t ∈ t₂, R.uVal c₂.B c₂.s t.2 ≠ 0)
    (hres : letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
      ∀ p : DPlace Ck L, R.Fam c p → p.res (R.logPart c₁ t₁ - R.logPart c₂ t₂) = 0) :
    R.logPart c₁ t₁ = R.logPart c₂ t₂ := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  set l := (t₁.map fun t => (t.1, R.uVal c₁.B c₁.s t.2)) ++
    (t₂.map fun t => (-t.1, R.uVal c₂.B c₂.s t.2)) with hl
  have hl0 : ∀ p ∈ l, p.2 ≠ 0 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp; exact hu₁ t ht
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp; exact hu₂ t ht
  have hsum : (l.map fun p => (p.1 : L) * Differential.logDeriv p.2).sum =
      R.logPart c₁ t₁ - R.logPart c₂ t₂ := by
    rw [hl, List.map_append, List.sum_append, List.map_map, List.map_map, GReal.logPart,
      GReal.logPart, sub_eq_add_neg, ← list_sum_map_neg]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp [Function.comp_apply, eq_ratCast]
  obtain ⟨N, hN, W, hW, hWd⟩ := exists_logDeriv_eq l hl0
  rw [hsum] at hWd
  have hord : ∀ p : DPlace Ck L, R.Fam c p → (p.φ W).order = 0 := by
    intro p hp
    have h1 := p.res_logDeriv hW
    rw [show W′ / W = Differential.logDeriv W from rfl, hWd, p.res_natCast_mul, hres p hp,
      mul_zero] at h1
    exact_mod_cast h1.symm
  have hW' := R.complete c hc W hW hord
  have h0 : Differential.logDeriv W = 0 := (Differential.logDeriv_eq_zero W).2 hW'
  rw [hWd] at h0
  have hN' : (N : L) ≠ 0 := by exact_mod_cast hN.ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hN')

/-- A curve check on the base certificate, from any answer. -/
lemma checkCurveG_of_answer {prod : GInput → GCert5} {inp : GInput} {c' : GCert}
    {ts : List (ℚ × PCert)}
    (h : rischGC5 prod inp = .integral c' ts ∨ rischGC5 prod inp = .notElementary c' ts) :
    checkCurveG inp (prod inp).base = true := by
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  rcases h with h | h
  · rcases (hiff.2.2.2.2.2.1 c' ts).1 h with ⟨-, hb⟩ | ⟨-, hres, -⟩
    · exact (rischGC_answer (Or.inl hb)).2.1
    · exact (rischGC_resid hres).1
  · rcases (hiff.2.2.2.2.2.2 c' ts).1 h with ⟨-, hb⟩ | ⟨-, hres, -⟩
    · exact (rischGC_answer (Or.inr hb)).2.1
    · exact (rischGC_resid hres).1

/-- **GI5-S9a. The log part is canonical for `integral` answers** (rule 9c; v2, review L-1: no
shared base needed). Two producers whose runs answer `integral` give the same log part in every
realization. -/
theorem rischGC5_logPart_canonical_int (p₁ p₂ : GInput → GCert5) (inp : GInput) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .integral c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .integral c₂ t₂) (R : GReal inp Ck L) :
    R.logPart c₁ t₁ = R.logPart c₂ t₂ := by
  have hc := checkCurveG_of_answer (Or.inl h₁)
  have e₁ := rischGC5_sound p₁ inp R
  have e₂ := rischGC5_sound p₂ inp R
  rw [h₁] at e₁
  rw [h₂] at e₂
  obtain ⟨hu₁, hg₁⟩ := e₁
  obtain ⟨hu₂, hg₂⟩ := e₂
  refine R.logPart_eq_of_res _ hc c₁ c₂ t₁ t₂ hu₁ hu₂ fun p _ => ?_
  have hv : R.logPart c₁ t₁ - R.logPart c₂ t₂ = (R.antider c₂ - R.antider c₁)′ := by
    rw [map_sub]; linear_combination hg₂ - hg₁
  rw [hv, p.res_deriv]

/-- ADR 0032's run answers only after its residue checks. -/
lemma rischGC_answer_nil {i : GInput} {d c' : GCert}
    (h : rischGC (fun _ => d) i = .integral c' ∨ rischGC (fun _ => d) i = .notElementary c') :
    checkNil i.C d.mc d.hw.r d.k d.Q = true ∧ checkResInf i.C d = true := by
  unfold rischGC at h
  by_cases h1 : checkCurveG i d = true <;> simp only [h1, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases h2 : checkSrcG i d = true <;> simp only [h2, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases h3 : checkHerm i.C d.B d.dw d.g d.hw = true <;> simp only [h3, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases h4 : checkNil i.C d.mc d.hw.r d.k d.Q = true <;> simp only [h4, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  by_cases h5 : checkResInf i.C d = true <;> simp only [h5, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, or_self] at h
  exact ⟨h4, h5⟩

/-- **A `notElementary` answer's remainder has no residue on the base family:** at every family
place of the base certificate, `res_p(gVal − logPart) = 0`. -/
lemma GReal.res_notElem (R : GReal inp Ck L) (prod : GInput → GCert5) {c' : GCert}
    {ts : List (ℚ × PCert)} (h : rischGC5 prod inp = .notElementary c' ts)
    [Fact (Irreducible inp.C.toPolyK)] :
    ∀ p : DPlace Ck L, R.Fam (prod inp).base p → p.res (R.gVal - R.logPart c' ts) = 0 := by
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  set c := (prod inp).base with hcdef
  intro p hp
  rcases (hiff.2.2.2.2.2.2 c' ts).1 h with ⟨rfl, hb⟩ | ⟨rfl, hres, -, hinv, h1⟩
  · obtain ⟨rfl, hc, hs, hh⟩ := rischGC_answer (Or.inr hb)
    obtain ⟨hn, hi⟩ := rischGC_answer_nil (Or.inr hb)
    have hr := R.res_fam c hc hh hn hi p hp
    rw [show R.logPart c [] = 0 by simp [GReal.logPart], sub_zero, R.herm_sound c hc hs hh,
      p.res_add, p.res_deriv, zero_add]
    exact hr
  · obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
    obtain ⟨-, hrem⟩ := R.eVal_remG c hc hs hh (prod inp).logs hinv
    set g₁ := remG inp.C.n c (prod inp).logs with hg₁def
    obtain ⟨rfl, hc₁, hs₁, hh₁⟩ := rischGC_answer (Or.inr h1)
    obtain ⟨hn₁, hi₁⟩ := rischGC_answer_nil (Or.inr h1)
    have hr := (R.toRem c.B g₁).res_fam _ hc₁ hh₁ hn₁ hi₁ p hp
    have key := (R.toRem c.B g₁).herm_sound _ hc₁ hs₁ hh₁
    have key2 := (R.toRem c.B g₁).gVal_eq _ hc₁ hs₁ hh₁
    rw [key2, R.toRem_eVal, R.toRem_eVal, R.toRem_eVal] at key
    rw [R.toRem_eVal] at hr
    rw [show (c.withRem g₁ (prod inp).rem).B = c.B from rfl,
      show (c.withRem g₁ (prod inp).rem).g = g₁ from rfl, hrem] at key
    change p.res (R.gVal - R.logPart c _) = 0
    rw [key, p.res_add, p.res_deriv, zero_add]
    exact hr

/-- A `notElementary` answer's `u`s are nonzero (its inverses were checked). -/
lemma GReal.notElem_u_ne (R : GReal inp Ck L) (prod : GInput → GCert5) {c' : GCert}
    {ts : List (ℚ × PCert)} (h : rischGC5 prod inp = .notElementary c' ts) :
    ∀ t ∈ ts, R.uVal c'.B c'.s t.2 ≠ 0 := by
  have hiff := rischGC5_iff prod inp
  simp only at hiff
  rcases (hiff.2.2.2.2.2.2 c' ts).1 h with ⟨rfl, -⟩ | ⟨rfl, hres, -, hinv, h1⟩
  · simp
  · obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
    obtain ⟨hu, -⟩ := R.eVal_remG _ hc hs hh (prod inp).logs hinv
    obtain ⟨rfl, -⟩ := rischGC_answer (Or.inr h1)
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact hu t' ht'

/-- **GI5-S9b. The log part is canonical for `notElementary` answers** (rule 9c), for producers
whose base certificates list the same witnesses over `∞` (`hb`, narrowed in v2 to the field the
proof uses: ADR 0032's family `GReal.Fam` reads only `s.inf.places`). The cross-base version is
F-1. Mixed pairs are excluded by GI5-S8. -/
theorem rischGC5_logPart_canonical_ne (p₁ p₂ : GInput → GCert5) (inp : GInput)
    (hb : (p₁ inp).base.s.inf.places = (p₂ inp).base.s.inf.places) (c₁ c₂ : GCert)
    (t₁ t₂ : List (ℚ × PCert)) (h₁ : rischGC5 p₁ inp = .notElementary c₁ t₁)
    (h₂ : rischGC5 p₂ inp = .notElementary c₂ t₂) (R : GReal inp Ck L) :
    R.logPart c₁ t₁ = R.logPart c₂ t₂ := by
  have hc := checkCurveG_of_answer (Or.inr h₁)
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hfam : ∀ p : DPlace Ck L, R.Fam (p₁ inp).base p → R.Fam (p₂ inp).base p := by
    intro p hp
    unfold GReal.Fam at hp ⊢
    rwa [← hb]
  refine R.logPart_eq_of_res _ hc c₁ c₂ t₁ t₂ (R.notElem_u_ne p₁ h₁) (R.notElem_u_ne p₂ h₂)
    fun p hp => ?_
  have e₁ := R.res_notElem p₁ h₁ p hp
  have e₂ := R.res_notElem p₂ h₂ p (hfam p hp)
  rw [p.res_sub] at e₁ e₂ ⊢
  linear_combination e₂ - e₁

end Risch.GCInt
