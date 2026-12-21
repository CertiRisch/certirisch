import Mathlib.Algebra.MvPolynomial.Basic
import Risch.Lint.DroppedHyp

/-!
# ADR 0047 part P: sparse recursive polynomials over `ℤ` with their meaning

ADR 0047 (the flat multivariate field `FQ k`; signed off by the lead 2026-11-21 as draft v2,
Appendix A). `SP` is an integer, or a polynomial `Σ cᵥ^e · aₑ` in a variable `v` whose coefficients
use only lower variables. P-D1–P-D9: the type, the normalizer `mkP`, the total operations (`neg`,
`scale`, `add`, `mul`; no `partial`, no `implemented_by`), the zero test, the meaning `den` in
`MvPolynomial ℕ ℤ`, well-formedness `WF` and its decidable check `wfB`, and the untrusted
simplifier's arithmetic (`divExact`, `gcd`; with fuel, outputs checked by multiplying back).
P-S1–P-S7 (proved): every operation is a homomorphism for `den`, keeps well-formedness, and the
zero test is complete on well-formed polynomials.
-/

set_option autoImplicit false

namespace Risch.FF

/-- **P-D1.** Sparse recursive polynomials over `ℤ`. -/
inductive SP where
  | c : ℤ → SP
  | p : ℕ → List (ℕ × SP) → SP

namespace SP

/-- **P-D2.** The zero test (complete on well-formed polynomials: P-S6). -/
def isZero : SP → Bool
  | c 0 => true
  | _ => false

/-- **P-D2.** Normalize a term list in variable `v`: drop zero coefficients; a lone constant term is
its coefficient; no term is `0`. -/
def mkP (v : ℕ) (ts : List (ℕ × SP)) : SP :=
  match ts.filter (fun t => !t.2.isZero) with
  | [] => c 0
  | [(0, a)] => a
  | ts => p v ts

mutual
/-- **P-D3.** -/
def neg : SP → SP
  | c a => c (-a)
  | p v ts => p v (negT ts)
def negT : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, a) :: ts => (e, neg a) :: negT ts
end

mutual
/-- **P-D3.** -/
def scale (k : ℤ) : SP → SP
  | c a => c (k * a)
  | p v ts => if k == 0 then c 0 else p v (scaleT k ts)
def scaleT (k : ℤ) : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, a) :: ts => (e, scale k a) :: scaleT k ts
end

mutual
/-- **P-D3.** `x + y`, by the top variables. -/
def add : SP → SP → SP
  | c a, c b => c (a + b)
  | p v ts, c b => mkP v (add0 ts (c b))
  | c a, p w us => mkP w (add0 us (c a))
  | p v ts, p w us =>
    if v = w then mkP v (addT ts us)
    else if w < v then mkP v (add0 ts (p w us))
    else mkP w (add0 us (p v ts))
termination_by x y => sizeOf x + sizeOf y
/-- Add `y` into the exponent-0 coefficient of a term list. -/
def add0 : List (ℕ × SP) → SP → List (ℕ × SP)
  | [], y => [(0, y)]
  | (d, a) :: ts, y => if d = 0 then (0, add a y) :: ts else (d, a) :: add0 ts y
termination_by ts y => sizeOf ts + sizeOf y
/-- Merge two term lists of the same variable (sorted by decreasing exponent). -/
def addT : List (ℕ × SP) → List (ℕ × SP) → List (ℕ × SP)
  | [], us => us
  | ts, [] => ts
  | (d, a) :: ts, (e, b) :: us =>
    if d > e then (d, a) :: addT ts ((e, b) :: us)
    else if d < e then (e, b) :: addT ((d, a) :: ts) us
    else (d, add a b) :: addT ts us
termination_by ts us => sizeOf ts + sizeOf us
end

mutual
/-- **P-D3.** -/
def mul : SP → SP → SP
  | c a, y => scale a y
  | x, c b => scale b x
  | p v ts, p w us =>
    if w < v then mkP v (mulL ts (p w us))
    else if v < w then mkP w (mulL us (p v ts))
    else mkP v (mulTT ts us)
termination_by x y => sizeOf x + sizeOf y
def mulL : List (ℕ × SP) → SP → List (ℕ × SP)
  | [], _ => []
  | (d, a) :: ts, y => (d, mul a y) :: mulL ts y
termination_by ts y => sizeOf ts + sizeOf y
def mulTT : List (ℕ × SP) → List (ℕ × SP) → List (ℕ × SP)
  | [], _ => []
  | (d, a) :: ts, us => addT (mulTerm d a us) (mulTT ts us)
termination_by ts us => sizeOf ts + sizeOf us
def mulTerm (d : ℕ) (a : SP) : List (ℕ × SP) → List (ℕ × SP)
  | [] => []
  | (e, b) :: us => (d + e, mul a b) :: mulTerm d a us
termination_by us => sizeOf a + sizeOf us
end

open MvPolynomial

/-- **P-D5. The meaning:** `c a ↦ a`, `p v ts ↦ Σ X_v^e · ⟦a⟧`. -/
noncomputable def den : SP → MvPolynomial ℕ ℤ
  | c a => C a
  | p v ts => denT v ts
where denT (v : ℕ) : List (ℕ × SP) → MvPolynomial ℕ ℤ
  | [] => 0
  | (e, a) :: ts => X v ^ e * den a + denT v ts

theorem den_isZero {x : SP} (h : x.isZero = true) : den x = 0 := by
  match x, h with
  | c 0, _ => simp [den]

theorem denT_filter (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (ts.filter fun t => !t.2.isZero) = den.denT v ts
  | [] => rfl
  | (e, a) :: ts => by
    by_cases h : a.isZero = true
    · simp [List.filter, h, den.denT, den_isZero h, denT_filter v ts]
    · simp [List.filter, h, den.denT, denT_filter v ts]

/-- **P-S1.** `mkP` keeps the meaning. -/
theorem den_mkP (v : ℕ) (ts : List (ℕ × SP)) : den (mkP v ts) = den.denT v ts := by
  rw [← denT_filter v ts]
  unfold mkP
  split
  · rename_i h; rw [h]; simp [den, den.denT]
  · rename_i a h; rw [h]; simp [den.denT]
  · rename_i l _ _; simp [den]

mutual
/-- **P-S2.** -/
theorem den_neg : ∀ x : SP, den (neg x) = - den x
  | c a => by simp [neg, den]
  | p v ts => by simp only [neg, den]; exact denT_negT v ts
theorem denT_negT (v : ℕ) : ∀ ts : List (ℕ × SP), den.denT v (negT ts) = - den.denT v ts
  | [] => by simp [negT, den.denT]
  | (e, a) :: ts => by simp only [negT, den.denT, den_neg a, denT_negT v ts]; ring
end

mutual
/-- **P-S2.** -/
theorem den_scale (k : ℤ) : ∀ x : SP, den (scale k x) = C k * den x
  | c a => by simp [scale, den]
  | p v ts => by
    by_cases hk : k = 0
    · subst hk; simp [scale, den]
    · simp only [scale, den, beq_iff_eq, hk, ite_false]; exact denT_scaleT k v ts
theorem denT_scaleT (k : ℤ) (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (scaleT k ts) = C k * den.denT v ts
  | [] => by simp [scaleT, den.denT]
  | (e, a) :: ts => by simp only [scaleT, den.denT, den_scale k a, denT_scaleT k v ts]; ring
end

mutual
/-- **P-S3.** -/
theorem den_add : ∀ x y : SP, den (add x y) = den x + den y
  | c a, c b => by simp [add, den]
  | p v ts, c b => by
    rw [add, den_mkP, denT_add0]; simp [den]
  | c a, p w us => by
    rw [add, den_mkP, denT_add0]; simp [den]; ring
  | p v ts, p w us => by
    unfold add
    split_ifs with h1 h2
    · subst h1; rw [den_mkP, denT_addT]; simp [den]
    · rw [den_mkP, denT_add0]; simp [den]
    · rw [den_mkP, denT_add0]; simp [den]; ring
termination_by x y => sizeOf x + sizeOf y
theorem denT_add0 (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (add0 ts y) = den.denT v ts + den y
  | [], y => by simp [add0, den.denT]
  | (d, a) :: ts, y => by
    unfold add0
    split_ifs with h
    · subst h; simp only [den.denT, den_add a y, pow_zero, one_mul]; ring
    · simp only [den.denT, denT_add0 v ts y]; ring
termination_by ts y => sizeOf ts + sizeOf y
theorem denT_addT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (addT ts us) = den.denT v ts + den.denT v us
  | [], us => by simp [addT, den.denT]
  | (d, a) :: ts, [] => by simp [addT, den.denT]
  | (d, a) :: ts, (e, b) :: us => by
    unfold addT
    split_ifs with h1 h2
    · simp only [den.denT, denT_addT v ts ((e, b) :: us)]; ring
    · simp only [den.denT, denT_addT v ((d, a) :: ts) us]; ring
    · have : d = e := by omega
      subst this
      simp only [den.denT, den_add a b, denT_addT v ts us]; ring
termination_by ts us => sizeOf ts + sizeOf us
end

mutual
/-- **P-S4.** -/
theorem den_mul : ∀ x y : SP, den (mul x y) = den x * den y
  | c a, y => by rw [mul, den_scale]; simp [den]
  | p v ts, c b => by simp only [mul, den_scale]; simp [den]; ring
  | p v ts, p w us => by
    unfold mul
    split_ifs with h1 h2
    · rw [den_mkP, denT_mulL]; simp [den]
    · rw [den_mkP, denT_mulL]; simp [den]; ring
    · have : v = w := by omega
      subst this
      rw [den_mkP, denT_mulTT]; simp [den]
termination_by x y => sizeOf x + sizeOf y
theorem denT_mulL (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (mulL ts y) = den.denT v ts * den y
  | [], y => by simp [mulL, den.denT]
  | (d, a) :: ts, y => by
    simp only [mulL, den.denT, den_mul a y, denT_mulL v ts y]; ring
termination_by ts y => sizeOf ts + sizeOf y
theorem denT_mulTT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (mulTT ts us) = den.denT v ts * den.denT v us
  | [], us => by simp [mulTT, den.denT]
  | (d, a) :: ts, us => by
    simp only [mulTT, denT_addT, denT_mulTerm v d a us, denT_mulTT v ts us, den.denT]; ring
termination_by ts us => sizeOf ts + sizeOf us
theorem denT_mulTerm (v d : ℕ) (a : SP) : ∀ us : List (ℕ × SP),
    den.denT v (mulTerm d a us) = X v ^ d * den a * den.denT v us
  | [] => by simp [mulTerm, den.denT]
  | (e, b) :: us => by
    simp only [mulTerm, den.denT, den_mul a b, denT_mulTerm v d a us, pow_add]; ring
termination_by us => sizeOf a + sizeOf us
end


/-! ## P-D6–P-D7: well-formedness, and the variables a polynomial uses -/

/-- **P-D6.** `x` uses only variables `< b`. -/
def varsBelow (b : ℕ) : SP → Prop
  | c _ => True
  | p v _ => v < b

mutual
/-- **P-D7. Well-formed:** in `p v ts`, the exponents strictly decrease, the leading one is
positive, every coefficient is nonzero, well-formed and uses only variables `< v`. -/
def WF : SP → Prop
  | c _ => True
  | p v ts => WFT v ts ∧ ∃ e a ts', ts = (e, a) :: ts' ∧ 0 < e
def WFT (v : ℕ) : List (ℕ × SP) → Prop
  | [] => True
  | (e, a) :: ts => a.isZero = false ∧ WF a ∧ varsBelow v a ∧ (∀ t ∈ ts, t.1 < e) ∧ WFT v ts
end

/-! ## P-D9: the decidable well-formedness check (for the untrusted simplifier's outputs) -/

/-- **P-D9.** `x` uses only variables `< b`, decided. -/
def bdB (b : ℕ) : SP → Bool
  | c _ => true
  | p v _ => decide (v < b)

mutual
/-- **P-D9.** Well-formedness, decided. -/
def wfB : SP → Bool
  | c _ => true
  | p v ts => wfTB v ts && (match ts with | (e, _) :: _ => decide (0 < e) | [] => false)
def wfTB (v : ℕ) : List (ℕ × SP) → Bool
  | [] => true
  | (e, a) :: ts => !a.isZero && wfB a && bdB v a && ts.all (fun t => decide (t.1 < e)) && wfTB v ts
end

/-! ## Build: P-S5, P-S6, P-S7 -/

theorem bdB_sound {b : ℕ} {x : SP} (h : bdB b x = true) : varsBelow b x := by
  cases x <;> simp_all [bdB, varsBelow]

theorem varsBelow_mono {a b : ℕ} (h : a ≤ b) : ∀ {x : SP}, varsBelow a x → varsBelow b x
  | c _, _ => trivial
  | p _ _, hx => by simp only [varsBelow] at *; omega

/-- The list invariant of the operations' intermediate term lists (review L-3): strictly
decreasing exponents, coefficients well-formed and below `v`; zero coefficients allowed. -/
def SL (v : ℕ) : List (ℕ × SP) → Prop
  | [] => True
  | (e, a) :: ts => WF a ∧ varsBelow v a ∧ (∀ t ∈ ts, t.1 < e) ∧ SL v ts

theorem WFT.sl {v : ℕ} : ∀ {ts : List (ℕ × SP)}, WFT v ts → SL v ts
  | [], _ => trivial
  | _ :: _, ⟨_, h1, h2, h3, h4⟩ => ⟨h1, h2, h3, WFT.sl h4⟩

theorem sl_filter {v : ℕ} (f : ℕ × SP → Bool) : ∀ {ts : List (ℕ × SP)}, SL v ts → SL v (ts.filter f)
  | [], _ => trivial
  | (e, a) :: ts, ⟨h1, h2, h3, h4⟩ => by
    rw [List.filter_cons]
    split
    · exact ⟨h1, h2, fun t ht => h3 t (List.mem_of_mem_filter ht), sl_filter f h4⟩
    · exact sl_filter f h4

theorem wft_of_sl {v : ℕ} : ∀ {ts : List (ℕ × SP)}, SL v ts → (∀ t ∈ ts, t.2.isZero = false) →
    WFT v ts
  | [], _, _ => trivial
  | (e, a) :: ts, ⟨h1, h2, h3, h4⟩, hz =>
    ⟨hz _ List.mem_cons_self, h1, h2, h3, wft_of_sl h4 fun t ht => hz t (List.mem_cons_of_mem _ ht)⟩

/-- `mkP` turns an `SL` list into a well-formed polynomial below any bound above `v`. -/
theorem wf_mkP {v : ℕ} {ts : List (ℕ × SP)} (h : SL v ts) :
    WF (mkP v ts) ∧ ∀ b, v < b → varsBelow b (mkP v ts) := by
  have hs := sl_filter (fun t => !t.2.isZero) h
  have hz : ∀ t ∈ ts.filter (fun t => !t.2.isZero), t.2.isZero = false := by
    intro t ht; have := (List.mem_filter.mp ht).2; simpa using this
  have hw := wft_of_sl hs hz
  unfold mkP
  generalize ts.filter (fun t => !t.2.isZero) = l at hw ⊢
  match l, hw with
  | [], _ => exact ⟨trivial, fun _ _ => trivial⟩
  | [(0, a)], ⟨_, h1, h2, _, _⟩ => exact ⟨h1, fun b hb => varsBelow_mono (Nat.le_of_lt hb) h2⟩
  | [(e + 1, a)], hw => exact ⟨⟨hw, e + 1, a, [], rfl, Nat.succ_pos e⟩, fun b hb => hb⟩
  | (e, a) :: t :: ts', hw =>
    have he : 0 < e := Nat.lt_of_le_of_lt (Nat.zero_le _) (hw.2.2.2.1 t List.mem_cons_self)
    rcases e with _ | e
    · exact absurd he (Nat.lt_irrefl 0)
    · exact ⟨⟨hw, e + 1, a, t :: ts', rfl, he⟩, fun b hb => hb⟩

/-! ### `neg` and `scale` -/

theorem isZero_c (a : ℤ) : (c a).isZero = decide (a = 0) := by
  by_cases h : a = 0
  · subst h; rfl
  · simp only [h, decide_false]
    unfold isZero; split
    · rename_i h'; cases h'; exact absurd rfl h
    · rfl

theorem isZero_neg : ∀ x : SP, (neg x).isZero = x.isZero
  | c a => by simp [neg, isZero_c]
  | p _ _ => by simp [neg, isZero]

theorem varsBelow_neg {b : ℕ} : ∀ {x : SP}, varsBelow b x → varsBelow b (neg x)
  | c _, _ => trivial
  | p _ _, h => by simpa [neg, varsBelow] using h

mutual
theorem wf_neg' : ∀ x : SP, WF x → WF (neg x)
  | c _, _ => trivial
  | p v ts, ⟨hw, e, a, ts', heq, he⟩ => by
    subst heq
    exact ⟨wfT_negT v _ hw, e, neg a, negT ts', rfl, he⟩
theorem wfT_negT (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts → WFT v (negT ts)
  | [], _ => trivial
  | (e, a) :: ts, ⟨h0, h1, h2, h3, h4⟩ =>
    ⟨by rw [isZero_neg]; exact h0, wf_neg' a h1, varsBelow_neg h2,
      fun t ht => by
        obtain ⟨u, hu, h⟩ := mem_negT ts ht
        rw [h]; exact h3 u hu,
      wfT_negT v ts h4⟩
theorem mem_negT : ∀ (ts : List (ℕ × SP)) {t : ℕ × SP}, t ∈ negT ts → ∃ u ∈ ts, t.1 = u.1
  | [], _, h => by simp [negT] at h
  | (e, a) :: ts, t, h => by
    simp only [negT, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(e, a), List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, h1⟩ := mem_negT ts h
      exact ⟨u, List.mem_cons_of_mem _ hu, h1⟩
end

theorem wf_neg {b : ℕ} {x : SP} (hx : WF x) (bx : varsBelow b x) :
    WF (neg x) ∧ varsBelow b (neg x) := ⟨wf_neg' x hx, varsBelow_neg bx⟩

theorem isZero_scale {k : ℤ} (hk : k ≠ 0) : ∀ x : SP, (scale k x).isZero = x.isZero
  | c a => by simp [scale, isZero_c, hk]
  | p _ _ => by simp [scale, hk, isZero]

theorem varsBelow_scale {b : ℕ} (k : ℤ) : ∀ {x : SP}, varsBelow b x → varsBelow b (scale k x)
  | c _, _ => trivial
  | p _ _, h => by
    simp only [scale]; split
    · trivial
    · exact h

mutual
theorem wf_scale' {k : ℤ} (hk : k ≠ 0) : ∀ x : SP, WF x → WF (scale k x)
  | c _, _ => trivial
  | p v ts, ⟨hw, e, a, ts', heq, he⟩ => by
    subst heq
    simp only [scale, beq_iff_eq, hk, ite_false]
    exact ⟨wfT_scaleT hk v _ hw, e, scale k a, scaleT k ts', rfl, he⟩
theorem wfT_scaleT {k : ℤ} (hk : k ≠ 0) (v : ℕ) : ∀ ts : List (ℕ × SP), WFT v ts → WFT v (scaleT k ts)
  | [], _ => trivial
  | (e, a) :: ts, ⟨h0, h1, h2, h3, h4⟩ =>
    ⟨by rw [isZero_scale hk]; exact h0, wf_scale' hk a h1, varsBelow_scale k h2,
      fun t ht => by
        obtain ⟨u, hu, h⟩ := mem_scaleT k ts ht
        rw [h]; exact h3 u hu,
      wfT_scaleT hk v ts h4⟩
theorem mem_scaleT (k : ℤ) : ∀ (ts : List (ℕ × SP)) {t : ℕ × SP}, t ∈ scaleT k ts → ∃ u ∈ ts, t.1 = u.1
  | [], _, h => by simp [scaleT] at h
  | (e, a) :: ts, t, h => by
    simp only [scaleT, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(e, a), List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, h1⟩ := mem_scaleT k ts h
      exact ⟨u, List.mem_cons_of_mem _ hu, h1⟩
end

/-- `scale` keeps well-formedness for every factor (`scale 0 x` is `c 0`). -/
theorem wf_scale (k : ℤ) {x : SP} (hx : WF x) : WF (scale k x) := by
  by_cases hk : k = 0
  · subst hk; cases x <;> simp [scale, WF]
  · exact wf_scale' hk x hx

/-! ### `add` -/

/-- Exponents of `add0` and `addT` come from their inputs (or are 0). -/
theorem fst_add0 : ∀ (ts : List (ℕ × SP)) (y : SP) {t : ℕ × SP}, t ∈ add0 ts y →
    t.1 = 0 ∨ ∃ u ∈ ts, t.1 = u.1
  | [], y, t, h => by simp [add0] at h; left; rw [h]
  | (d, a) :: ts, y, t, h => by
    unfold add0 at h
    split_ifs at h with hd
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · left; rfl
      · right; exact ⟨t, List.mem_cons_of_mem _ h, rfl⟩
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · right; exact ⟨(d, a), List.mem_cons_self, rfl⟩
      · rcases fst_add0 ts y h with h0 | ⟨u, hu, h1⟩
        · left; exact h0
        · right; exact ⟨u, List.mem_cons_of_mem _ hu, h1⟩

theorem fst_addT : ∀ (ts us : List (ℕ × SP)) {t : ℕ × SP}, t ∈ addT ts us →
    (∃ u ∈ ts, t.1 = u.1) ∨ ∃ u ∈ us, t.1 = u.1
  | [], us, t, h => by simp only [addT] at h; right; exact ⟨t, h, rfl⟩
  | (d, a) :: ts, [], t, h => by simp only [addT] at h; left; exact ⟨t, h, rfl⟩
  | (d, a) :: ts, (e, b) :: us, t, h => by
    unfold addT at h
    split_ifs at h with h1 h2
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · left; exact ⟨_, List.mem_cons_self, rfl⟩
      · rcases fst_addT ts ((e, b) :: us) h with ⟨u, hu, h'⟩ | h'
        · left; exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩
        · right; exact h'
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · right; exact ⟨_, List.mem_cons_self, rfl⟩
      · rcases fst_addT ((d, a) :: ts) us h with h' | ⟨u, hu, h'⟩
        · left; exact h'
        · right; exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · left; exact ⟨_, List.mem_cons_self, rfl⟩
      · rcases fst_addT ts us h with ⟨u, hu, h'⟩ | ⟨u, hu, h'⟩
        · left; exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩
        · right; exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩
termination_by ts us => ts.length + us.length

mutual
/-- **P-S5 (core).** -/
theorem wf_add' : ∀ (x y : SP) (b : ℕ), WF x → WF y → varsBelow b x → varsBelow b y →
    WF (add x y) ∧ varsBelow b (add x y)
  | c _, c _, _, _, _, _, _ => by rw [add]; exact ⟨trivial, trivial⟩
  | p v ts, c b', b, hx, _, bx, _ => by
    rw [add]
    have := wf_mkP (sl_add0 v ts (c b') hx.1.sl trivial trivial)
    exact ⟨this.1, this.2 b bx⟩
  | c a', p w us, b, _, hy, _, by' => by
    rw [add]
    have := wf_mkP (sl_add0 w us (c a') hy.1.sl trivial trivial)
    exact ⟨this.1, this.2 b by'⟩
  | p v ts, p w us, b, hx, hy, bx, by' => by
    unfold add
    split_ifs with h1 h2
    · subst h1
      have := wf_mkP (sl_addT v ts us hx.1.sl hy.1.sl)
      exact ⟨this.1, this.2 b bx⟩
    · have := wf_mkP (sl_add0 v ts (p w us) hx.1.sl hy h2)
      exact ⟨this.1, this.2 b bx⟩
    · have hvw : v < w := by omega
      have := wf_mkP (sl_add0 w us (p v ts) hy.1.sl hx hvw)
      exact ⟨this.1, this.2 b by'⟩
termination_by x y => sizeOf x + sizeOf y
theorem sl_add0 (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP), SL v ts → WF y → varsBelow v y →
    SL v (add0 ts y)
  | [], y, _, hy, by' => by rw [add0]; exact ⟨hy, by', fun _ h => by simp at h, trivial⟩
  | (d, a) :: ts, y, ⟨h1, h2, h3, h4⟩, hy, by' => by
    unfold add0
    split_ifs with hd
    · subst hd
      have := wf_add' a y v h1 hy h2 by'
      exact ⟨this.1, this.2, h3, h4⟩
    · refine ⟨h1, h2, fun t ht => ?_, sl_add0 v ts y h4 hy by'⟩
      rcases fst_add0 ts y ht with h0 | ⟨u, hu, h'⟩
      · rw [h0]; omega
      · rw [h']; exact h3 u hu
termination_by ts y => sizeOf ts + sizeOf y
theorem sl_addT (v : ℕ) : ∀ ts us : List (ℕ × SP), SL v ts → SL v us → SL v (addT ts us)
  | [], us, _, hu => by simpa [addT] using hu
  | (d, a) :: ts, [], ht, _ => by simpa [addT] using ht
  | (d, a) :: ts, (e, b) :: us, ⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4⟩ => by
    unfold addT
    split_ifs with hde hed
    · refine ⟨h1, h2, fun t ht => ?_, sl_addT v ts ((e, b) :: us) h4 ⟨g1, g2, g3, g4⟩⟩
      rcases fst_addT ts ((e, b) :: us) ht with ⟨u, hu, h'⟩ | ⟨u, hu, h'⟩
      · rw [h']; exact h3 u hu
      · rw [h']; simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hde
        · exact Nat.lt_trans (g3 u hu) hde
    · refine ⟨g1, g2, fun t ht => ?_, sl_addT v ((d, a) :: ts) us ⟨h1, h2, h3, h4⟩ g4⟩
      rcases fst_addT ((d, a) :: ts) us ht with ⟨u, hu, h'⟩ | ⟨u, hu, h'⟩
      · rw [h']; simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hed
        · exact Nat.lt_trans (h3 u hu) hed
      · rw [h']; exact g3 u hu
    · have hde' : d = e := by omega
      subst hde'
      have := wf_add' a b v h1 g1 h2 g2
      refine ⟨this.1, this.2, fun t ht => ?_, sl_addT v ts us h4 g4⟩
      rcases fst_addT ts us ht with ⟨u, hu, h'⟩ | ⟨u, hu, h'⟩
      · rw [h']; exact h3 u hu
      · rw [h']; exact g3 u hu
termination_by ts us => sizeOf ts + sizeOf us
end

/-- **P-S5.** -/
theorem wf_add {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (add x y) ∧ varsBelow b (add x y) := wf_add' x y b hx hy bx by'

/-! ### `mul` -/

theorem fst_mulL : ∀ (ts : List (ℕ × SP)) (y : SP) {t : ℕ × SP}, t ∈ mulL ts y → ∃ u ∈ ts, t.1 = u.1
  | [], _, _, h => by simp [mulL] at h
  | (d, a) :: ts, y, t, h => by
    rw [mulL] at h
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, h'⟩ := fst_mulL ts y h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

theorem fst_mulTerm (d : ℕ) (a : SP) : ∀ (us : List (ℕ × SP)) {t : ℕ × SP}, t ∈ mulTerm d a us →
    ∃ u ∈ us, t.1 = d + u.1
  | [], _, h => by simp [mulTerm] at h
  | (e, b) :: us, t, h => by
    rw [mulTerm] at h
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, h'⟩ := fst_mulTerm d a us h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

mutual
/-- **P-S5 (core).** -/
theorem wf_mul' : ∀ (x y : SP) (b : ℕ), WF x → WF y → varsBelow b x → varsBelow b y →
    WF (mul x y) ∧ varsBelow b (mul x y)
  | c a, y, b, _, hy, _, by' => by
    rw [mul]; exact ⟨wf_scale a hy, varsBelow_scale a by'⟩
  | p v ts, c b', b, hx, _, bx, _ => by
    rw [mul]
    · exact ⟨wf_scale b' hx, varsBelow_scale b' bx⟩
    · intro _ h; cases h
  | p v ts, p w us, b, hx, hy, bx, by' => by
    unfold mul
    split_ifs with h1 h2
    · have := wf_mkP (sl_mulL v ts (p w us) hx.1.sl hy h1)
      exact ⟨this.1, this.2 b bx⟩
    · have := wf_mkP (sl_mulL w us (p v ts) hy.1.sl hx h2)
      exact ⟨this.1, this.2 b by'⟩
    · have hvw : v = w := by omega
      subst hvw
      have := wf_mkP (sl_mulTT v ts us hx.1.sl hy.1.sl)
      exact ⟨this.1, this.2 b bx⟩
termination_by x y => sizeOf x + sizeOf y
theorem sl_mulL (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP), SL v ts → WF y → varsBelow v y →
    SL v (mulL ts y)
  | [], _, _, _, _ => by rw [mulL]; trivial
  | (d, a) :: ts, y, ⟨h1, h2, h3, h4⟩, hy, by' => by
    rw [mulL]
    have := wf_mul' a y v h1 hy h2 by'
    refine ⟨this.1, this.2, fun t ht => ?_, sl_mulL v ts y h4 hy by'⟩
    obtain ⟨u, hu, h'⟩ := fst_mulL ts y ht
    rw [h']; exact h3 u hu
termination_by ts y => sizeOf ts + sizeOf y
theorem sl_mulTT (v : ℕ) : ∀ ts us : List (ℕ × SP), SL v ts → SL v us → SL v (mulTT ts us)
  | [], _, _, _ => by rw [mulTT]; trivial
  | (d, a) :: ts, us, ⟨h1, h2, h3, h4⟩, hu => by
    rw [mulTT]
    exact sl_addT v _ _ (sl_mulTerm v d a us h1 h2 hu) (sl_mulTT v ts us h4 hu)
termination_by ts us => sizeOf ts + sizeOf us
theorem sl_mulTerm (v d : ℕ) (a : SP) : ∀ us : List (ℕ × SP), WF a → varsBelow v a → SL v us →
    SL v (mulTerm d a us)
  | [], _, _, _ => by rw [mulTerm]; trivial
  | (e, b) :: us, ha, ba, ⟨g1, g2, g3, g4⟩ => by
    rw [mulTerm]
    have := wf_mul' a b v ha g1 ba g2
    refine ⟨this.1, this.2, fun t ht => ?_, sl_mulTerm v d a us ha ba g4⟩
    obtain ⟨u, hu, h'⟩ := fst_mulTerm d a us ht
    rw [h']; have := g3 u hu; omega
termination_by us => sizeOf a + sizeOf us
end

/-- **P-S5.** -/
theorem wf_mul {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (mul x y) ∧ varsBelow b (mul x y) := wf_mul' x y b hx hy bx by'

/-! ### P-S7: the check is sound -/

mutual
theorem wfB_sound' : ∀ x : SP, wfB x = true → WF x
  | c _, _ => trivial
  | p v ts, h => by
    simp only [wfB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨wfTB_sound v ts h1, ?_⟩
    match ts, h2 with
    | (e, a) :: ts', h2 => exact ⟨e, a, ts', rfl, by simpa using h2⟩
theorem wfTB_sound (v : ℕ) : ∀ ts : List (ℕ × SP), wfTB v ts = true → WFT v ts
  | [], _ => trivial
  | (e, a) :: ts, h => by
    simp only [wfTB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨h0, wfB_sound' a h1, bdB_sound h2, h3, wfTB_sound v ts h4⟩
end

theorem wfB_sound {x : SP} (h : wfB x = true) : WF x := wfB_sound' x h

/-! ### P-S6: zero-test completeness -/

open MvPolynomial

theorem coeff_X_pow_mul_aux (w e : ℕ) (q : MvPolynomial ℕ ℤ) (m : ℕ →₀ ℕ) :
    (X w ^ e * q).coeff m = if e ≤ m w then q.coeff (m - Finsupp.single w e) else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  simp [Finsupp.single_le_iff]

theorem coeff_add_aux (q r : MvPolynomial ℕ ℤ) (m : ℕ →₀ ℕ) :
    (q + r).coeff m = q.coeff m + r.coeff m := by
  simp [AddMonoidAlgebra.coeff_add]

mutual
/-- **(Review L-3.)** A well-formed polynomial below `i` has no monomial using variable `i`. -/
theorem den_vars : ∀ x : SP, WF x → ∀ i, varsBelow i x → ∀ m, (den x).coeff m ≠ 0 → m i = 0
  | c a, _, i, _, m, h => by
    simp only [den, coeff_C] at h
    split_ifs at h with hm
    · rw [← hm]; rfl
    · exact absurd rfl h
  | p w ts, hx, i, hi, m, h => denT_vars w ts hx.1 i hi m h
theorem denT_vars (w : ℕ) : ∀ ts : List (ℕ × SP), WFT w ts → ∀ i, w < i → ∀ m,
    (den.denT w ts).coeff m ≠ 0 → m i = 0
  | [], _, _, _, m, h => by simp [den.denT] at h
  | (e, a) :: ts, ⟨_, h1, h2, _, h4⟩, i, hi, m, h => by
    simp only [den.denT, coeff_add_aux] at h
    by_cases h' : (X w ^ e * den a).coeff m = 0
    · rw [h', zero_add] at h; exact denT_vars w ts h4 i hi m h
    · rw [coeff_X_pow_mul_aux] at h'
      split_ifs at h' with hle
      · have := den_vars a h1 i (varsBelow_mono (Nat.le_of_lt hi) h2) _ h'
        simpa [Finsupp.tsub_apply, Finsupp.single_apply, Nat.ne_of_lt hi] using this
      · exact absurd rfl h'
end

theorem denT_coeff_eq_zero (v e₀ : ℕ) (M : ℕ →₀ ℕ) (hM : M v = e₀) :
    ∀ ts : List (ℕ × SP), WFT v ts → (∀ t ∈ ts, t.1 < e₀) → (den.denT v ts).coeff M = 0
  | [], _, _ => by simp [den.denT]
  | (e, a) :: ts, ⟨_, h1, h2, _, h4⟩, hb => by
    have he : e < e₀ := hb _ List.mem_cons_self
    simp only [den.denT, coeff_add_aux, coeff_X_pow_mul_aux]
    rw [if_pos (show e ≤ M v by omega), denT_coeff_eq_zero v e₀ M hM ts h4
      (fun t ht => hb t (List.mem_cons_of_mem _ ht)), add_zero]
    by_contra hne
    have := den_vars a h1 v h2 _ hne
    simp [Finsupp.tsub_apply, hM] at this
    omega

theorem den_ne_zero : ∀ x : SP, WF x → x.isZero = false → den x ≠ 0
  | c a, _, h => by
    simp only [isZero_c, decide_eq_false_iff_not] at h
    intro h'
    apply h
    have : (C a : MvPolynomial ℕ ℤ) = C 0 := by rw [map_zero]; exact h'
    exact MvPolynomial.C_injective ℕ ℤ this
  | p v [], ⟨_, _, _, _, heq, _⟩, _ => by cases heq
  | p v ((e₀, a₀) :: ts'), ⟨hw, _⟩, _ => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hw
    have hne := den_ne_zero a₀ h1 h0
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp hne
    have hm₀v : m₀ v = 0 := den_vars a₀ h1 v h2 m₀ hm₀
    intro hzero
    have hc : (den (p v ((e₀, a₀) :: ts'))).coeff (m₀ + Finsupp.single v e₀) = (den a₀).coeff m₀ := by
      simp only [den, den.denT, coeff_add_aux, coeff_X_pow_mul_aux]
      rw [if_pos (by simp [hm₀v]), add_tsub_cancel_right,
        denT_coeff_eq_zero v e₀ _ (by simp [hm₀v]) ts' h4 h3, add_zero]
    rw [hzero] at hc
    simp at hc
    exact hm₀ hc.symm
termination_by x => sizeOf x
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem (List.mem_cons_self (a := (e₀, a₀)) (l := ts'))
  simp at this
  omega

/-- **P-S6. Zero-test completeness.** -/
theorem den_eq_zero_iff {x : SP} (hx : WF x) : den x = 0 ↔ x.isZero = true := by
  constructor
  · intro h
    by_contra h'
    exact den_ne_zero x hx (by simpa using h') h
  · exact den_isZero

/-! ## P-D8: the untrusted simplifier's arithmetic (outputs checked by multiplying back)

Exact division and the gcd, with fuel (no `partial`): an exhausted run returns `none` or `1`, which
the checks turn into "no simplification". Nothing about them is proved or needed. -/

def lvl : SP → ℤ
  | c _ => -1
  | p v _ => v
def terms (v : ℕ) (x : SP) : List (ℕ × SP) :=
  match x with
  | p w ts => if w = v then ts else if x.isZero then [] else [(0, x)]
  | _ => if x.isZero then [] else [(0, x)]
def deg (v : ℕ) (x : SP) : ℕ := match terms v x with | [] => 0 | (d, _) :: _ => d
def lc (v : ℕ) (x : SP) : SP := match terms v x with | [] => c 0 | (_, a) :: _ => a
def monoMul (v d : ℕ) (a : SP) : SP :=
  if d = 0 then a else mkP v ((terms v a).map fun (e, b) => (e + d, b))
def sub (x y : SP) : SP := add x (neg y)
def one : SP := c 1
def isOne : SP → Bool
  | c 1 => true
  | _ => false
def lint : SP → ℤ
  | c a => a
  | p _ [] => 0
  | p _ ((_, a) :: _) => lint a
def normSign (x : SP) : SP := if lint x < 0 then neg x else x

def divExact : ℕ → SP → SP → Option SP
  | 0, _, _ => none
  | f + 1, x, y =>
    if y.isZero then none
    else if x.isZero then some (c 0)
    else match x, y with
    | c a, c b => if a % b = 0 then some (c (a / b)) else none
    | x, y =>
      if x.lvl < y.lvl then none
      else if y.lvl < x.lvl then do
        let v := x.lvl.toNat
        let qs ← (terms v x).mapM fun (d, a) => do pure (d, ← divExact f a y)
        pure (mkP v qs)
      else
        let v := x.lvl.toNat
        let dy := deg v y
        let ly := lc v y
        let rec go : ℕ → SP → List (ℕ × SP) → Option SP
          | 0, _, _ => none
          | g + 1, r, q =>
            if r.isZero then some (mkP v q.reverse)
            else if r.lvl < (v : ℤ) then none
            else
              let dr := deg v r
              if dr < dy then none
              else do
                let qc ← divExact f (lc v r) ly
                let t := monoMul v (dr - dy) qc
                go g (sub r (mul t y)) ((dr - dy, qc) :: q)
        go (deg v x + 2) x []

def prem (v : ℕ) (a b : SP) : SP :=
  let db := deg v b
  let lb := lc v b
  let rec go : ℕ → SP → SP
    | 0, r => r
    | g + 1, r =>
      if r.isZero || r.lvl < (v : ℤ) then r
      else
        let dr := deg v r
        if dr < db then r
        else go g (sub (mul lb r) (mul (monoMul v (dr - db) (lc v r)) b))
  go (deg v a + 2) a

/-! ### The modular coprimality test (ADR 0051, FQ fix D1; P-D8)

Before the pseudo-remainder sequence, `gcd` evaluates every variable below the main one at a fixed point and reduces
mod the prime `modP`, and takes the gcd of the two images over `ℤ/modP`. The test is used only when both leading
coefficients survive (so both degrees in the main variable are kept). Then a common factor of positive degree would
keep its degree in the images (its leading coefficient divides theirs, by Gauss's lemma), so a constant image gcd
means the two inputs have no common factor of positive degree, which is exactly when `prs` returns `one`. Any other
outcome falls back to `prs`. Like the rest of P-D8 this is untrusted (outputs are checked by multiplying back). -/

/-- The prime of the test, `2³¹ − 1`. -/
def modP : ℕ := 2147483647

/-- The evaluation point: variable `w` goes to `ptMod w`. -/
def ptMod (w : ℕ) : ℕ := (w * 2654435761 + 97) % modP

/-- `b ^ e mod modP`. -/
def powModP (b e : ℕ) : ℕ :=
  if _h : e = 0 then 1 else ((if e % 2 = 1 then b else 1) * powModP (b * b % modP) (e / 2)) % modP
termination_by e
decreasing_by omega

mutual
/-- Every variable evaluated at `ptMod`, mod `modP`. -/
def evalMod : SP → ℕ
  | c a => (a % (modP : ℤ)).toNat
  | p w ts => evalModT w ts
def evalModT (w : ℕ) : List (ℕ × SP) → ℕ
  | [] => 0
  | (e, a) :: ts => (powModP (ptMod w) e * evalMod a + evalModT w ts) % modP
end

/-- The image of `x` in `(ℤ/modP)[v]`, dense, highest coefficient first (`deg v x + 1` entries). -/
def imageMod (v : ℕ) (x : SP) : List ℕ :=
  ((terms v x).foldl (fun arr t => arr.set! t.1 (evalMod t.2))
    (Array.replicate (deg v x + 1) 0)).toList.reverse

/-- `a mod b` over `ℤ/modP` (highest coefficient first; `b` monic: its first entry is `1`), with fuel. -/
def remModP : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, _ => a
  | f + 1, a, b =>
    let a := a.dropWhile (· == 0)
    match a with
    | [] => []
    | a₀ :: _ =>
      if a.length < b.length then a
      else
        let b' := b ++ List.replicate (a.length - b.length) 0
        remModP f (List.zipWith (fun x y => (x + modP - a₀ * y % modP) % modP) a b').tail b

/-- `b` made monic over `ℤ/modP` (its first entry nonzero): one inversion, by Fermat. -/
def monicModP : List ℕ → List ℕ
  | [] => []
  | b₀ :: bs => let i := powModP b₀ (modP - 2); 1 :: bs.map (fun y => y * i % modP)

/-- The number of coefficients of `gcd(a, b)` over `ℤ/modP` (1: a nonzero constant), with fuel. Each step makes the
divisor monic once, so the remainder loop does no inversions. -/
def gcdLenModP : ℕ → List ℕ → List ℕ → ℕ
  | 0, a, _ => (a.dropWhile (· == 0)).length
  | f + 1, a, b =>
    match b.dropWhile (· == 0) with
    | [] => (a.dropWhile (· == 0)).length
    | b => let b := monicModP b; gcdLenModP f b (remModP (a.length + 1) a b)

/-- The lowest exponent of `v` in `x` (`0` when `x` has a constant term in `v`). -/
def lowExp (v : ℕ) (x : SP) : ℕ := ((terms v x).getLast?.map (·.1)).getD 0

/-- **The test:** both leading coefficients survive the evaluation and the reduction mod `modP` (so the degrees in
`v` are kept), and the images have a constant gcd. Then `x` and `y` have no common factor of positive degree in
`v`. -/
def coprimeModB (v : ℕ) (x y : SP) : Bool :=
  -- both divisible by `v` (no constant term in `v`): then `v` divides both images, so the test below cannot fire;
  -- skipping it changes nothing (R-3.1.4-98 makes tens of thousands of calls on monomials `v^d`)
  if lowExp v x != 0 && lowExp v y != 0 then false else
  let ix := imageMod v x
  let iy := imageMod v y
  ix.head! != 0 && iy.head! != 0 && gcdLenModP (ix.length + iy.length + 2) ix iy == 1

mutual
def content : ℕ → SP → SP
  | 0, _ => one
  | _ + 1, c a => c a.natAbs
  | f + 1, p _ ts => ts.foldl (fun g t => if g.isOne then g else gcd f g t.2) (c 0)
def gcd : ℕ → SP → SP → SP
  | 0, _, _ => one
  | f + 1, x, y =>
    if x.isZero then normSign y
    else if y.isZero then normSign x
    else match x, y with
    | c a, c b => c (Int.gcd a b)
    | c a, y => if a.natAbs = 1 then one else gcd f (c a) (content f y)
    | x, c b => if b.natAbs = 1 then one else gcd f (content f x) (c b)
    | x, y =>
      if x.lvl < y.lvl then gcd f x (content f y)
      else if y.lvl < x.lvl then gcd f (content f x) y
      else
        let v := x.lvl.toNat
        let cx := content f x
        let cy := content f y
        let g0 := gcd f cx cy
        let px := (divExact (f + 64) x cx).getD x
        let py := (divExact (f + 64) y cy).getD y
        if coprimeModB v px py then mul g0 one else mul g0 (prs f v px py)
def prs : ℕ → ℕ → SP → SP → SP
  | 0, _, _, _ => one
  | f + 1, v, a, b =>
    let (a, b) := if deg v a < deg v b then (b, a) else (a, b)
    let r := prem v a b
    if r.isZero then normSign b
    else if r.lvl < (v : ℤ) || deg v r = 0 then one
    else prs f v b ((divExact (f + 64) r (content f r)).getD r)
end

/-- The fuel for one gcd. -/
def fuel : ℕ := 4096

end SP

end Risch.FF
