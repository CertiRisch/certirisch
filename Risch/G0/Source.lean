import Risch.G0.Param

/-!
# G0-Q: the source (ADR 0009, stage S2b: G11, G12)

* **G11** `toT_sound` (the meaning lemma): a source expression written in `t` (`toT`) is, in every
  realization, the source expression evaluated in `x`, `y` and the generators. Its core,
  `toT_eval`, holds for any ring hom: induction on the expression, `x` and `y` by hypothesis
  (G1 in a realization), `gen i` by `genVal`, the field operations since `ρ` is a ring hom;
  `toT` refuses to invert `0`, so the inverses agree.
* **G12** `checkSrc_sound`: with both checks, the stored integrand and each stored step argument
  are their source counterparts, evaluated in `x` and `y`.
-/

universe u

namespace Risch.G0

open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- `genAt` names the generator `genVal` evaluates. -/
lemma genAt_eq_some {m i : ℕ} {v : Lvl m} (h : genAt m i = some v) {L : Type u} [Field L]
    (ρ : Lvl m →+* L) : ρ v = genVal ρ i := by
  unfold genAt at h
  unfold genVal
  split_ifs at h ⊢ with hi
  cases h; rfl

/-- **The core of G11**, for any ring hom: if `x` and `y` are `ρ(X(t))` and `ρ(Y(t))`, a source
expression written in `t` maps to the source expression evaluated in `x`, `y` and the
generators. -/
theorem toT_eval {c : ParamCert} {m : ℕ} {L : Type u} [Field L] (ρ : Lvl m →+* L) {x y : L}
    (hX : x = ρ (from0 m c.X)) (hY : y = ρ (from0 m c.Y)) {e : XYExpr} {v : Lvl m}
    (he : toT c m e = some v) : ρ v = e.eval x y (genVal ρ) := by
  induction e generalizing v with
  | x => cases he; exact hX.symm
  | y => cases he; exact hY.symm
  | gen i => exact genAt_eq_some he ρ
  | rat q => cases he; simp [XYExpr.eval]
  | add a b iha ihb =>
    simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_add, iha ha, ihb hb]; rfl
  | neg a iha =>
    simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_neg, iha ha]; rfl
  | mul a b iha ihb =>
    simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_mul, iha ha, ihb hb]; rfl
  | inv a iha =>
    simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at he
    obtain ⟨va, ha, he⟩ := he
    split_ifs at he with h0
    cases he
    rw [map_inv₀, iha ha]; rfl
  | pow a k iha =>
    simp only [toT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_pow, iha ha]; rfl

set_option linter.unusedSectionVars false in
/-- **G11** (ADR 0009, signed off; the meaning lemma). With a checked certificate, a source
expression written in `t` is, in every realization, the source expression evaluated in `x` and
`y`. -/
theorem toT_sound {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (R : OrigRealization inp C L) {e : XYExpr} {v : Lvl inp.m} (he : toT c inp.m e = some v) :
    R.ρ v = R.srcVal e := by
  obtain ⟨hX, hY, -⟩ := checkParam_sound hc R
  exact toT_eval R.ρ hX hY he

/-- A check over `(l.zip l').zipIdx` that reads only the pair applies to the entries of `l` and
`l'` at the same index. -/
lemma all_zip_zipIdx {α β : Type*} {l : List α} {l' : List β} {P : α × β → Bool}
    (h : (l.zip l').zipIdx.all (fun q => P q.1) = true) {i : ℕ} {a : α} {b : β}
    (ha : l[i]? = some a) (hb : l'[i]? = some b) : P (a, b) = true := by
  rw [List.all_eq_true] at h
  have hz : (l.zip l')[i]? = some (a, b) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨ha, hb⟩
  exact h ((a, b), i) (List.mem_zipIdx_iff_getElem?.2 hz)

set_option linter.unusedSectionVars false in
/-- **G12** (ADR 0009, signed off; the stored problem is the source). With both checks, the stored
integrand is the source integrand, and each stored step argument is its source argument, in every
realization. -/
theorem checkSrc_sound {inp : G0Input} {c : ParamCert} (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (R : OrigRealization inp C L) :
    R.ρ inp.f = R.srcVal inp.src.f ∧
    ∀ (i : ℕ) (s : SrcStep) (p : StepKind × Lvl inp.m), inp.src.steps[i]? = some s →
      (argsTop inp.T)[i]? = some p → p.1 = s.kind ∧ R.ρ p.2 = R.srcVal s.arg := by
  simp only [checkSrc, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨-, hsteps⟩, hf⟩ := hs
  refine ⟨toT_sound hc R hf, fun i s p hs hp => ?_⟩
  have h := all_zip_zipIdx (P := fun q => decide (q.1.kind = q.2.1) &&
    decide (toT c inp.m q.1.arg = some q.2.2)) hsteps hs hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.symm, toT_sound hc R h.2⟩

end Risch.G0
