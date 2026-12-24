import Risch.Display.AtomsSound

/-!
# ADR 0078: the looser comparison of two printed formulas (the lead, 2026-12-24)

A route's theorem is about its own tree `a`; the formula shown reads back as `b`. Often `a` and `b` differ only in
writing: `1/3` or `(1)/3`, grouping, where a sign, a number or a division stands in a product, `1/√3` or `(1/3)·√3`,
`u^q` or `exp(q·log u)`. `looseSame a b` accepts exactly the pairs with the same normal form `nf`, compared by the
strict `Atoms.same`. **Use** (the lead's rule 3): only to carry over *where* a route's claim holds; "exactly as shown"
itself needs `checkA` on `b`, or the strict comparison.
-/

namespace Risch.Display.Atoms

open Risch.Printed

/-- The rational coefficient and the other factors, in order, of a product. -/
def facs : DExpr → ℚ × List DExpr
  | .rat q => (q, [])
  | .mul a b => ((facs a).1 * (facs b).1, (facs a).2 ++ (facs b).2)
  | e => (1, [e])

/-- The terms of a sum, in order. -/
def terms : DExpr → List DExpr
  | .add a b => terms a ++ terms b
  | e => [e]

/-- `f₁·(f₂·(…))`, `1` for no factor. -/
def prodD : List DExpr → DExpr
  | [] => .rat 1
  | [f] => f
  | f :: l => .mul f (prodD l)

/-- `f₁ + (f₂ + (…))`, `0` for no term. -/
def sumD : List DExpr → DExpr
  | [] => .rat 0
  | [f] => f
  | f :: l => .add f (sumD l)

def isInv : DExpr → Bool
  | .inv _ => true
  | _ => false

/-- A product written one way: the number first (none for `1`), the other factors in order, the divisions last. -/
def mulN (e : DExpr) : DExpr :=
  let l := (facs e).2.filter (fun f => !isInv f) ++ (facs e).2.filter isInv
  if l.isEmpty then .rat (facs e).1 else if (facs e).1 = 1 then prodD l else .mul (.rat (facs e).1) (prodD l)

/-- `a⁻¹`: a number's inverse is a number, `1/√r = (1/r)·√r`. -/
def invN : DExpr → DExpr
  | .rat q => if q = 0 then .inv (.rat q) else .rat q⁻¹
  | .rpow (.rat r) q => if q = 1/2 ∧ 0 < r then mulN (.mul (.rat r⁻¹) (.rpow (.rat r) q)) else .inv (.rpow (.rat r) q)
  | a => .inv a

/-- `exp a`: `exp(q·log u) = u^q`. -/
def expN : DExpr → DExpr
  | .mul (.rat q) (.log u) => .rpow u q
  | a => .exp a

/-- **The normal form.** -/
def nf : DExpr → DExpr
  | .add a b => sumD (terms (.add (nf a) (nf b)))
  | .mul a b => mulN (.mul (nf a) (nf b))
  | .neg a => mulN (.mul (.rat (-1)) (nf a))
  | .inv a => invN (nf a)
  | .exp a => expN (nf a)
  | .zpow a k => .zpow (nf a) k
  | .rpow a q => .rpow (nf a) q
  | .log a => .log (nf a) | .abs a => .abs (nf a) | .sin a => .sin (nf a) | .cos a => .cos (nf a)
  | .tan a => .tan (nf a) | .cot a => .cot (nf a) | .sec a => .sec (nf a) | .csc a => .csc (nf a)
  | .sinh a => .sinh (nf a) | .cosh a => .cosh (nf a) | .tanh a => .tanh (nf a) | .coth a => .coth (nf a)
  | .sech a => .sech (nf a) | .csch a => .csch (nf a) | .arctan a => .arctan (nf a)
  | .arcsin a => .arcsin (nf a) | .arccos a => .arccos (nf a) | .floor a => .floor (nf a)
  | e => e

/-- **The looser comparison:** the same normal form. -/
def looseSame (a b : DExpr) : Bool := same (nf a) (nf b)

/-- Same domain, same value there. -/
def Agree (env : ℕ → ℝ) (t : ℝ) (a b : DExpr) : Prop :=
  (a.DefinedAt env t ↔ b.DefinedAt env t) ∧ (a.DefinedAt env t → a.val env t = b.val env t)

variable {env : ℕ → ℝ} {t : ℝ}

theorem Agree.trans {a b c : DExpr} (h : Agree env t a b) (k : Agree env t b c) : Agree env t a c :=
  ⟨h.1.trans k.1, fun ha => (h.2 ha).trans (k.2 (h.1.1 ha))⟩

theorem Agree.symm {a b : DExpr} (h : Agree env t a b) : Agree env t b a := ⟨h.1.symm, fun hb => (h.2 (h.1.2 hb)).symm⟩

theorem prodD_spec : ∀ l : List DExpr, ((prodD l).DefinedAt env t ↔ ∀ f ∈ l, f.DefinedAt env t) ∧
    (prodD l).val env t = (l.map (DExpr.val env t)).prod
  | [] => by simp [prodD, DExpr.DefinedAt, DExpr.val]
  | [f] => by simp [prodD]
  | f :: g :: l => by
    have h := prodD_spec (g :: l)
    refine ⟨?_, ?_⟩
    · rw [prodD, DExpr.DefinedAt, h.1]; simp
      exact fun h => by simp at h
    · rw [prodD, DExpr.val, h.2]; simp
      exact fun h => by simp at h

theorem sumD_spec : ∀ l : List DExpr, ((sumD l).DefinedAt env t ↔ ∀ f ∈ l, f.DefinedAt env t) ∧
    (sumD l).val env t = (l.map (DExpr.val env t)).sum
  | [] => by simp [sumD, DExpr.DefinedAt, DExpr.val]
  | [f] => by simp [sumD]
  | f :: g :: l => by
    have h := sumD_spec (g :: l)
    refine ⟨?_, ?_⟩
    · rw [sumD, DExpr.DefinedAt, h.1]; simp
      exact fun h => by simp at h
    · rw [sumD, DExpr.val, h.2]; simp
      exact fun h => by simp at h

theorem facs_spec (e : DExpr) : (e.DefinedAt env t ↔ ∀ f ∈ (facs e).2, f.DefinedAt env t) ∧
    e.val env t = (facs e).1 * ((facs e).2.map (DExpr.val env t)).prod := by
  induction e with
  | rat q => simp [facs, DExpr.DefinedAt, DExpr.val]
  | mul a b iha ihb =>
    refine ⟨?_, ?_⟩
    · rw [DExpr.DefinedAt, iha.1, ihb.1]; simp only [facs, List.mem_append]; exact ⟨fun h f hf => hf.elim (h.1 f) (h.2 f),
        fun h => ⟨fun f hf => h f (.inl hf), fun f hf => h f (.inr hf)⟩⟩
    · rw [DExpr.val, iha.2, ihb.2]; simp only [facs, List.map_append, List.prod_append]; push_cast; ring
  | _ => simp [facs]

theorem terms_spec (e : DExpr) : (e.DefinedAt env t ↔ ∀ f ∈ terms e, f.DefinedAt env t) ∧
    e.val env t = ((terms e).map (DExpr.val env t)).sum := by
  induction e with
  | add a b iha ihb =>
    refine ⟨?_, ?_⟩
    · rw [DExpr.DefinedAt, iha.1, ihb.1]; simp only [terms, List.mem_append]; exact ⟨fun h f hf => hf.elim (h.1 f) (h.2 f),
        fun h => ⟨fun f hf => h f (.inl hf), fun f hf => h f (.inr hf)⟩⟩
    · rw [DExpr.val, iha.2, ihb.2]; simp only [terms, List.map_append, List.sum_append]
  | _ => simp [terms]

theorem sumD_agree (e : DExpr) : Agree env t (sumD (terms e)) e := by
  have h := terms_spec (env := env) (t := t) e
  have k := sumD_spec (env := env) (t := t) (terms e)
  exact ⟨k.1.trans h.1.symm, fun _ => k.2.trans h.2.symm⟩

theorem mulN_agree (e : DExpr) : Agree env t (mulN e) e := by
  have h := facs_spec (env := env) (t := t) e
  set l := (facs e).2.filter (fun f => !isInv f) ++ (facs e).2.filter isInv with hl
  have hp : l.Perm (facs e).2 := by
    rw [hl]
    simpa using (List.perm_append_comm).trans (List.filter_append_perm isInv (facs e).2)
  have k := prodD_spec (env := env) (t := t) l
  have hd : (∀ f ∈ l, f.DefinedAt env t) ↔ e.DefinedAt env t := by
    rw [h.1]; exact ⟨fun H f hf => H f (hp.mem_iff.2 hf), fun H f hf => H f (hp.mem_iff.1 hf)⟩
  have hv : e.val env t = (facs e).1 * (l.map (DExpr.val env t)).prod := by rw [h.2, (hp.map _).prod_eq]
  unfold mulN
  simp only [← hl]
  split_ifs with h0 h1
  · have : l = [] := by simpa using h0
    rw [this] at hd hv
    exact ⟨by simpa [DExpr.DefinedAt] using hd, fun _ => by rw [hv]; simp [DExpr.val]⟩
  · exact ⟨k.1.trans hd, fun _ => by rw [k.2, hv, h1]; simp⟩
  · refine ⟨?_, fun _ => by rw [DExpr.val, k.2, hv]; simp [DExpr.val]⟩
    rw [DExpr.DefinedAt, k.1, hd]; simp [DExpr.DefinedAt]

theorem invN_agree (a : DExpr) : Agree env t (invN a) (.inv a) := by
  unfold invN
  split
  · rename_i q
    split_ifs with h
    · exact ⟨Iff.rfl, fun _ => rfl⟩
    · exact ⟨by simp [DExpr.DefinedAt, DExpr.val, h], fun _ => by simp [DExpr.val]⟩
  · rename_i r q
    split_ifs with h
    · have hr : (0 : ℝ) < r := by exact_mod_cast h.2
      refine (mulN_agree _).trans ⟨?_, fun _ => ?_⟩
      · simp only [DExpr.DefinedAt, DExpr.val, true_and, hr, ne_eq, true_iff]
        exact (Real.rpow_pos_of_pos hr _).ne'
      · have hs : Real.rpow (r : ℝ) (q : ℝ) = Real.sqrt r := by
          rw [h.1, Real.sqrt_eq_rpow]; norm_num
        simp only [DExpr.val, hs]
        have h2 := Real.mul_self_sqrt hr.le
        have h3 := (Real.sqrt_pos.2 hr).ne'
        push_cast
        field_simp
        nlinarith [h2]
    · exact ⟨Iff.rfl, fun _ => rfl⟩
  · exact ⟨Iff.rfl, fun _ => rfl⟩

theorem expN_agree (a : DExpr) : Agree env t (expN a) (.exp a) := by
  unfold expN
  split
  · rename_i q u
    refine ⟨by simp [DExpr.DefinedAt], fun h => ?_⟩
    have hu : 0 < u.val env t := h.2
    change Real.rpow _ _ = _
    simp only [DExpr.val]
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hu, mul_comm]
  · exact ⟨Iff.rfl, fun _ => rfl⟩

/-- A formula and its normal form are defined at the same points and equal there. -/
theorem nf_agree (e : DExpr) : Agree env t (nf e) e := by
  induction e with
  | add a b iha ihb =>
    refine (sumD_agree _).trans ⟨and_congr iha.1 ihb.1, fun h => ?_⟩
    simp only [DExpr.val]; rw [iha.2 h.1, ihb.2 h.2]
  | mul a b iha ihb =>
    refine (mulN_agree _).trans ⟨and_congr iha.1 ihb.1, fun h => ?_⟩
    simp only [DExpr.val]; rw [iha.2 h.1, ihb.2 h.2]
  | neg a ih =>
    refine (mulN_agree _).trans ⟨by simpa [DExpr.DefinedAt] using ih.1, fun h => ?_⟩
    simp only [DExpr.val]; rw [ih.2 h.2]; push_cast; ring
  | inv a ih =>
    refine (invN_agree _).trans ⟨?_, fun h => by simp only [DExpr.val]; rw [ih.2 h.1]⟩
    simp only [DExpr.DefinedAt]; exact ⟨fun h => ⟨ih.1.1 h.1, ih.2 h.1 ▸ h.2⟩, fun h => ⟨ih.1.2 h.1, (ih.2 (ih.1.2 h.1)).symm ▸ h.2⟩⟩
  | exp a ih => exact (expN_agree _).trans ⟨ih.1, fun h => by simp only [DExpr.val]; rw [ih.2 h]⟩
  | x | param | rat | pi | algRoot | y => exact ⟨Iff.rfl, fun _ => rfl⟩
  | _ a =>
    rename_i ih
    refine ⟨?_, fun h => ?_⟩
    · simp only [nf, DExpr.DefinedAt]
      first
        | exact ih.1
        | exact ⟨fun h => ⟨ih.1.1 h.1, by rw [← ih.2 h.1]; exact h.2⟩, fun h => ⟨ih.1.2 h.1, by rw [ih.2 (ih.1.2 h.1)]; exact h.2⟩⟩
    · simp only [nf, DExpr.val]
      rw [ih.2 (by first | exact h | exact h.1)]

/-- **Signed 2026-12-24.** If `looseSame a b`, then `a` and `b` are defined at the same points, and equal there. -/
theorem looseSame_sound {a b : DExpr} (h : looseSame a b = true) (env : ℕ → ℝ) (t : ℝ) :
    (a.DefinedAt env t ↔ b.DefinedAt env t) ∧ (a.DefinedAt env t → a.val env t = b.val env t) :=
  (nf_agree a).symm.trans (same_eq h ▸ nf_agree b)

/-- **The strict comparison, `y` included** (A-D1's `same` never equates `y` with `y`): for typed curves. -/
def sameY : DExpr → DExpr → Bool
  | .y, .y => true
  | .add a b, .add c d | .mul a b, .mul c d => sameY a c && sameY b d
  | .neg a, .neg b | .inv a, .inv b | .exp a, .exp b | .log a, .log b | .abs a, .abs b | .arctan a, .arctan b => sameY a b
  | .zpow a k, .zpow b l => sameY a b && k == l
  | .rpow a p, .rpow b q => sameY a b && p == q
  | a, b => same a b

/-- **Signed 2026-12-24.** `sameY` accepts only the same tree. -/
theorem sameY_eq {a b : DExpr} (h : sameY a b = true) : a = b := by
  induction a, b using sameY.induct <;> simp_all [sameY]
  exact same_eq h

end Risch.Display.Atoms
