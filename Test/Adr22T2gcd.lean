import Risch.Trig.TransferLemmas

/-!
# ADR 0022 amendment T2-gcd: S-T2c and the guards (signed off 2026-12-19)

- `chooseQOld`: the former T2 body (ADR 0022 as signed), the reference of S-T2c; it lives here only.
- **S-T2c `chooseQ_eq_old`** (with `h0`, the zero case): wherever the former body answered on a list without `0`, the
  new `chooseQ` gives the same `q`. Text as frozen (`~/scratch/trig-gcd/frozen-v1/DraftT2gcd.lean`, sha256
  `a8a4bfc9…f9e25b`).
- **Negative control** (the lead): S-T2c without `h0` is false, at `[0, 2]` (`r / 0 = 0` in Lean, so the former body
  answers `0`).
- The frozen draft's `#guard`s: the new cases, the old cases, the degenerate ones, and the two mutant controls.
-/

namespace Risch.Trig.T2gcdTest

open Risch.Trig

/-- The former T2 body (ADR 0022 as signed 2026-11-12). -/
def chooseQOld (rs : List ℚ) : Option ℚ :=
  let cands := rs.filter fun q => rs.all fun r => (r / q).den = 1
  cands.foldl (fun acc q => match acc with
    | none => some q
    | some p => if |q| < |p| then some q else some p) none

/-- The step of `leastAbs` (and of the former body's fold). -/
def stepA (acc : Option ℚ) (q : ℚ) : Option ℚ := match acc with
  | none => some q
  | some p => if |q| < |p| then some q else some p

lemma leastAbs_eq (l : List ℚ) : leastAbs l = l.foldl stepA none := rfl

/-- Not yet at the minimum `μ`. -/
def Prov (μ : ℚ) : Option ℚ → Prop
  | none => True
  | some a => μ < |a|

def Settled (μ : ℚ) (acc : Option ℚ) : Prop := ∃ m, acc = some m ∧ |m| = μ

lemma step_prov {μ x : ℚ} {a : Option ℚ} (ha : Prov μ a) (hx : μ < |x|) : Prov μ (stepA a x) := by
  cases a with
  | none => exact hx
  | some a => simp only [stepA]; split_ifs <;> assumption

lemma step_settle {μ x : ℚ} {a : Option ℚ} (ha : Prov μ a) (hx : |x| = μ) : stepA a x = some x := by
  cases a with
  | none => rfl
  | some a => simp only [stepA, Prov] at ha ⊢; rw [ite_eq_left (hx ▸ ha)]

lemma step_settled {μ x : ℚ} {a : Option ℚ} (ha : Settled μ a) (hx : μ ≤ |x|) : stepA a x = a := by
  obtain ⟨m, rfl, hm⟩ := ha
  simp only [stepA]; rw [ite_eq_right (by rw [hm]; exact not_lt.mpr hx)]

lemma prov_or_settled {μ : ℚ} : ∀ (l : List ℚ) (a : Option ℚ), (∀ y ∈ l, μ ≤ |y|) →
    (Prov μ a ∨ Settled μ a) → (Prov μ (l.foldl stepA a) ∨ Settled μ (l.foldl stepA a)) ∧
      ((∃ y ∈ l, |y| = μ) → Settled μ (l.foldl stepA a)) := by
  intro l
  induction l with
  | nil => intro a _ h; exact ⟨h, fun ⟨y, hy, _⟩ => absurd hy List.not_mem_nil⟩
  | cons x l ih =>
    intro a hl ha
    have hx := hl x List.mem_cons_self
    have hl' : ∀ y ∈ l, μ ≤ |y| := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons]
    have hnext : Prov μ (stepA a x) ∨ Settled μ (stepA a x) := by
      rcases ha with ha | ha
      · rcases lt_or_eq_of_le hx with h | h
        · exact Or.inl (step_prov ha h)
        · exact Or.inr ⟨x, step_settle ha h.symm, h.symm⟩
      · exact Or.inr (by rw [step_settled ha hx]; exact ha)
    refine ⟨(ih _ hl' hnext).1, ?_⟩
    rintro ⟨y, hy, hyμ⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · -- `x` itself is at the minimum: settled after it, and it stays settled
      have hs : Settled μ (stepA a y) := by
        rcases ha with ha | ha
        · exact ⟨y, step_settle ha hyμ, hyμ⟩
        · rw [step_settled ha hx]; exact ha
      rcases (ih _ hl' (Or.inr hs)).1 with hp | hp
      · -- a settled accumulator never becomes provisional
        exfalso
        have key : ∀ (l : List ℚ) (b : Option ℚ), (∀ z ∈ l, μ ≤ |z|) → Settled μ b → l.foldl stepA b = b := by
          intro l; induction l with
          | nil => intro b _ _; rfl
          | cons z l ih2 =>
            intro b hz hb
            simp only [List.foldl_cons]
            rw [step_settled hb (hz z List.mem_cons_self)]
            exact ih2 b (fun w hw => hz w (List.mem_cons_of_mem _ hw)) hb
        rw [key l _ hl' hs] at hp
        obtain ⟨m, hm, hmμ⟩ := hs
        rw [hm] at hp; simp only [Prov] at hp; rw [hmμ] at hp; exact lt_irrefl _ hp
      · exact hp
    · exact (ih _ hl' hnext).2 ⟨y, hy, hyμ⟩

/-- Filtering out elements strictly above the minimum does not change the fold. -/
lemma fold_filter {μ : ℚ} (p : ℚ → Bool) : ∀ (l : List ℚ) (a1 a2 : Option ℚ),
    (∀ y ∈ l, μ ≤ |y|) → (∀ y ∈ l, |y| = μ → p y = true) →
    ((a1 = a2 ∧ Settled μ a1) ∨ (Prov μ a1 ∧ Prov μ a2)) →
    ((l.foldl stepA a1 = (l.filter p).foldl stepA a2 ∧ Settled μ (l.foldl stepA a1)) ∨
      (Prov μ (l.foldl stepA a1) ∧ Prov μ ((l.filter p).foldl stepA a2))) := by
  intro l
  induction l with
  | nil => intro a1 a2 _ _ h; simpa using h
  | cons x l ih =>
    intro a1 a2 hl hp h
    have hx := hl x List.mem_cons_self
    have hl' : ∀ y ∈ l, μ ≤ |y| := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hp' : ∀ y ∈ l, |y| = μ → p y = true := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ite_true, List.foldl_cons]
      apply ih _ _ hl' hp'
      rcases h with ⟨rfl, hs⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨rfl, by rw [step_settled hs hx]; exact hs⟩
      · rcases lt_or_eq_of_le hx with hlt | heq
        · exact Or.inr ⟨step_prov h1 hlt, step_prov h2 hlt⟩
        · refine Or.inl ⟨by rw [step_settle h1 heq.symm, step_settle h2 heq.symm], ?_⟩
          exact ⟨x, step_settle h1 heq.symm, heq.symm⟩
    · simp only [hpx, Bool.false_eq_true, ite_false]
      have hgt : μ < |x| := lt_of_le_of_ne hx (fun he => hpx (hp x List.mem_cons_self he.symm))
      apply ih _ _ hl' hp'
      rcases h with ⟨rfl, hs⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨step_settled hs hx, by rw [step_settled hs hx]; exact hs⟩
      · exact Or.inr ⟨step_prov h1 hgt, h2⟩

lemma abs_ge_of_zmult {q y : ℚ} (hy0 : y ≠ 0) (h : y ∈ AddSubgroup.zmultiples q) : |q| ≤ |y| := by
  obtain ⟨n, rfl⟩ := h
  change |q| ≤ |n • q|
  rw [zsmul_eq_mul, abs_mul]
  have hn : n ≠ 0 := by rintro rfl; simp at hy0
  have : (1 : ℚ) ≤ |(n : ℚ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  nlinarith [abs_nonneg q]

lemma zmult_of_den_one {r q : ℚ} (h : (r / q).den = 1) (hq : q ≠ 0) : r ∈ AddSubgroup.zmultiples q := by
  refine ⟨(r / q).num, ?_⟩
  change (r / q).num • q = r
  rw [zsmul_eq_mul]
  have := Rat.coe_int_num_of_den_eq_one h
  rw [this, div_mul_cancel₀ _ hq]

/-- **S-T2c.** -/
theorem chooseQ_eq_old {rs : List ℚ} (h0 : ∀ r ∈ rs, r ≠ 0) {q : ℚ} (h : chooseQOld rs = some q) :
    chooseQ rs = some q := by
  set c : ℚ → Bool := fun q => rs.all fun r => (r / q).den = 1 with hc
  have hold : (rs.filter c).foldl stepA none = some q := h
  -- `q` is listed, nonzero, and divides every `r`
  have hqc : q ∈ rs.filter c := by
    obtain ⟨hp | hs, -⟩ := prov_or_settled (μ := 0) (rs.filter c) none (fun y _ => abs_nonneg y) (Or.inl trivial)
    · have hmem : ∀ (l : List ℚ) (a : Option ℚ), l.foldl stepA a = some q → a = some q ∨ q ∈ l := by
        intro l; induction l with
        | nil => intro a h; exact Or.inl h
        | cons x l ih =>
          intro a h
          rcases ih _ h with h | h
          · cases a with
            | none => cases h; exact Or.inr List.mem_cons_self
            | some p =>
              simp only [stepA] at h
              split_ifs at h
              · cases h; exact Or.inr List.mem_cons_self
              · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      rcases hmem _ _ hold with h | h
      · cases h
      · exact h
    · have hmem : ∀ (l : List ℚ) (a : Option ℚ), l.foldl stepA a = some q → a = some q ∨ q ∈ l := by
        intro l; induction l with
        | nil => intro a h; exact Or.inl h
        | cons x l ih =>
          intro a h
          rcases ih _ h with h | h
          · cases a with
            | none => cases h; exact Or.inr List.mem_cons_self
            | some p =>
              simp only [stepA] at h
              split_ifs at h
              · cases h; exact Or.inr List.mem_cons_self
              · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      rcases hmem _ _ hold with h | h
      · cases h
      · exact h
  obtain ⟨hqrs, hcq⟩ := List.mem_filter.mp hqc
  have hq0 : q ≠ 0 := h0 q hqrs
  have hdivq : ∀ r ∈ rs, r ∈ AddSubgroup.zmultiples q := fun r hr =>
    zmult_of_den_one (by simpa using List.all_eq_true.mp hcq r hr) hq0
  have hge : ∀ y ∈ rs, |q| ≤ |y| := fun y hy => abs_ge_of_zmult (h0 y hy) (hdivq y hy)
  -- every element of least `|y|` passes the filter
  have hpass : ∀ y ∈ rs, |y| = |q| → c y = true := by
    intro y hy hyq
    have hy' : y = q ∨ y = -q := abs_eq_abs.mp hyq
    simp only [hc, List.all_eq_true, decide_eq_true_eq]
    intro r hr
    rcases hy' with rfl | rfl
    · simpa using List.all_eq_true.mp hcq r hr
    · rw [div_neg, Rat.neg_den]; simpa using List.all_eq_true.mp hcq r hr
  -- the least-`|r|` element of `rs` is `q`
  have hla : leastAbs rs = some q := by
    rw [leastAbs_eq]
    rcases fold_filter (μ := |q|) c rs none none hge hpass (Or.inr ⟨trivial, trivial⟩) with ⟨he, -⟩ | ⟨hp, -⟩
    · rw [he, hold]
    · exfalso
      have := (prov_or_settled (μ := |q|) rs none hge (Or.inl trivial)).2 ⟨q, hqrs, rfl⟩
      obtain ⟨m, hm, hmq⟩ := this
      rw [hm] at hp; simp only [Prov] at hp; rw [hmq] at hp; exact lt_irrefl _ hp
  -- the gcd is `|q|`
  obtain ⟨hg0, -, hdiv, hmem⟩ := ratGcd_fold_spec rs 0 le_rfl
  set g := rs.foldl ratGcd 0 with hg
  have hqg : q ∈ AddSubgroup.zmultiples g := hdiv q hqrs
  have hgq : g ∈ AddSubgroup.zmultiples q := hmem _ (AddSubgroup.zero_mem _) hdivq
  have hgabs : g = |q| := by
    obtain ⟨n, hn⟩ := hqg; obtain ⟨m, hm⟩ := hgq
    change n • g = q at hn; change m • q = g at hm
    rw [zsmul_eq_mul] at hn hm
    have hnm : ((n * m : ℤ) : ℚ) = 1 := by
      have : (n : ℚ) * m * q = 1 * q := by rw [one_mul, mul_assoc, hm, hn]
      push_cast; exact mul_right_cancel₀ hq0 this
    have hnm' : n * m = 1 := by exact_mod_cast hnm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hnm' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [← hm]; simp only [Int.cast_one, one_mul]
      rcases le_or_gt 0 q with hq | hq
      · rw [abs_of_nonneg hq]
      · exfalso; have : g = q := by rw [← hm]; simp
        linarith
    · rw [← hm]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rcases le_or_gt 0 q with hq | hq
      · exfalso
        have : g = -q := by rw [← hm]; simp
        have : q = 0 := by linarith
        exact hq0 this
      · rw [abs_of_neg hq]
  unfold chooseQ
  dsimp only
  rw [← hg, hgabs, ite_eq_right (abs_ne_zero.mpr hq0), hla]
  simp only [Option.some.injEq]
  split_ifs with hneg
  · rw [abs_of_neg hneg, neg_neg]
  · rw [abs_of_nonneg (not_lt.mp hneg)]

-- the negative control (the lead): S-T2c without `h0` is false, at `[0, 2]`
example : chooseQOld [0, 2] = some 0 := by norm_num [chooseQOld]
example : chooseQ [0, 2] = some 2 := by norm_num [chooseQ, leastAbs, ratGcd]
example : ¬ ∀ (rs : List ℚ) (q : ℚ), chooseQOld rs = some q → chooseQ rs = some q := by
  intro h
  have := h [0, 2] 0 (by norm_num [chooseQOld])
  norm_num [chooseQ, leastAbs, ratGcd] at this

#guard chooseQ [2, 3] == some 1
#guard chooseQ [1/2, 1/3] == some (1/6)
#guard chooseQ [-2, 3] == some (-1)
#guard chooseQ [4, 6] == some 2
#guard chooseQ [] == none
#guard chooseQ [0] == none
#guard chooseQ [2, 1] == some 1 && chooseQOld [2, 1] == some 1
#guard chooseQ [-2, 4] == some (-2) && chooseQOld [-2, 4] == some (-2)
#guard chooseQ [3, -3] == some 3 && chooseQOld [3, -3] == some 3
#guard chooseQOld [2, 3] == none
-- item 2's degenerate rows: one element, repeated, all zero, a zero beside nonzeros, denominators with signs
#guard chooseQ [5] == some 5 && chooseQOld [5] == some 5
#guard chooseQ [-1/3] == some (-1/3) && chooseQOld [-1/3] == some (-1/3)
#guard chooseQ [2, 2, 2] == some 2 && chooseQOld [2, 2, 2] == some 2
#guard chooseQ [0, 0] == none
#guard chooseQ [0, -3, 6] == some 3   -- the least |r| is 0, so the sign is +
#guard chooseQ [-3/4, 1/6] == some (1/12)   -- gcd(3/4, 1/6) = 1/12; the least |r| is 1/6
-- the zero-multipliers row: the former body answers `0` when `0` is listed; S-T2c excludes it by `h0`
#guard chooseQOld [0, 2] == some 0 && chooseQ [0, 2] == some 2
-- controls: the mutants S-T2c and the sign rule catch
#guard (leastAbs [2, 3]) == some 2   -- "least |r|" alone gives 2, not a divisor of 3
#guard ([-2, 4].foldl ratGcd 0) == 2  -- "no sign" gives 2 where the old answer is -2

end Risch.Trig.T2gcdTest
