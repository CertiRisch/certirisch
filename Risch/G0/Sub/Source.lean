import Risch.G0.Sub.Defs
import Risch.G0.Realize

/-!
# G0-Q through the substitution: the certificate and the source (ADR 0010, stage S1: J1, J2, J3, J8)

* **J1** `checkParamS_sound`: ADR 0009's G1 argument with `θ₀` in place of `x`: `IsParam.realize`
  gives `θ₀ = X(t)` and `y = Y(t)`, and the chain rule on level 0 (`chain_rule0`) gives
  `X′(t)·t′ = θ₀′`.
* **J2** `toTS_sound` (the meaning lemma): its core `toTS_eval` holds for any ring hom, given
  `x`, `y` and `θ₀` as the images of `xImg`, `Y(t)` and `X(t)`: induction on the expression;
  `gen (i+1)` by `genVal`; `toTS` refuses to invert `0`.
* **J3** `checkSrcS_sound`: step 0 by `stepOK`'s first branch, steps `i ≥ 1` by its second, the
  integrand by J2.
* **J8** `checkParamS_unique`: G8 on `toG0`.
-/

universe u

namespace Risch.G0.Sub

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## Bookkeeping: `zTop`, `srcGen` -/

lemma genAt_zero {m : ℕ} (hm : 1 ≤ m) : genAt m 0 = some (Lvl.gens m ⟨1, by omega⟩) := by
  unfold genAt
  split_ifs with h
  · rfl
  · omega

lemma zTop_eq {m : ℕ} (hm : 1 ≤ m) : zTop m = Lvl.gens m ⟨1, by omega⟩ := by
  rw [zTop, genAt_zero hm]; rfl

/-- `z` is `genVal`'s generator `0`. -/
lemma map_zTop {m : ℕ} (hm : 1 ≤ m) {L : Type u} [Field L] (ρ : Lvl m →+* L) :
    ρ (zTop m) = genVal ρ 0 := by
  rw [zTop_eq hm]
  unfold genVal
  split_ifs with h
  · rfl
  · omega

/-- The generator of level 1, seen at level `m ≥ 1`, is not `0`. -/
lemma gens_one_ne_zero : (m : ℕ) → (hm : 1 ≤ m) → Lvl.gens m ⟨1, by omega⟩ ≠ 0
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    have : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
    rw [this, Lvl.gens_last]
    exact Lvl.t_ne_zero 0
  | m + 2, _ => by
    have : (⟨1, by omega⟩ : Fin (m + 3)) = Fin.castSucc ⟨1, by omega⟩ := rfl
    rw [this, Lvl.gens_castSucc]
    intro h
    apply gens_one_ne_zero (m + 1) (by omega)
    apply Lvl.up_injective
    rw [h, map_zero]

lemma zTop_ne_zero {m : ℕ} (hm : 1 ≤ m) : zTop m ≠ 0 := by
  rw [zTop_eq hm]; exact gens_one_ne_zero m hm

/-- `gen (i+1)` names the stored generator `srcGen` evaluates. -/
lemma genAt_succ_eq_some {m i : ℕ} {v : Lvl m} (h : genAt m (i + 1) = some v) {L : Type u}
    [Field L] (ρ : Lvl m →+* L) (ev : Lvl 0 →+* L) : ρ v = srcGen ρ ev (i + 1) :=
  genAt_eq_some h ρ

/-! ## J1 -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

set_option linter.unusedSectionVars false in
/-- **J1** (ADR 0010, signed off). A checked certificate gives, in every realization,
`θ₀ = X(t)`, `y = Y(t)`, and the chain rule `X′(t)·t′ = θ₀′`. -/
theorem checkParamS_sound {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (R : SubRealization inp C L) :
    R.ev (Lvl.x 0) = R.ρ (from0 inp.m c.X) ∧ R.y = R.ρ (from0 inp.m c.Y) ∧
      R.ρ (from0 inp.m (Tower.base.D c.X)) * (R.ρ (from0 inp.m (Lvl.x 0)))′ =
        (R.ev (Lvl.x 0))′ := by
  obtain ⟨_, h⟩ := checkParam_isParam (inp := inp.toG0) hc
  let e : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  have he : ∀ g, e g = toR0 g := fun _ => rfl
  let ev' : RatFunc ℚ →+* L := R.ev.comp e.symm.toRingHom
  let ρ' : RatFunc ℚ →+* L := (R.ρ.comp (from0 inp.m)).comp e.symm.toRingHom
  have hev' : ∀ g, ev' (toR0 g) = R.ev g := fun g => by
    simp [ev', ← he]
  have hρ' : ∀ g, ρ' (toR0 g) = R.ρ (from0 inp.m g) := fun g => by
    simp [ρ', ← he]
  have hC : ∀ q, ev' (RatFunc.C q) = ρ' (RatFunc.C q) := fun q =>
    congrArg (fun F : ℚ →+* L => F q) (RingHom.ext_rat (ev'.comp RatFunc.C) (ρ'.comp RatFunc.C))
  have hy : R.y ^ inp.n = ev' (toR0 inp.a) := by rw [hev']; exact R.rad
  have hρX : ρ' RatFunc.X = coordVal ev' (inp.coord.map toR0) R.y := by
    rw [← toR0_x, hρ', R.coord, coordVal_toR0]
    simp only [hev']
  obtain ⟨h1, h2⟩ := h.realize ev' ρ' R.y hC hy hρX
  rw [hρ', ← toR0_x, hev'] at h1
  rw [hρ'] at h2
  refine ⟨h1.symm, h2.symm, ?_⟩
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  have hcr := chain_rule0 (R.ρ.comp (from0 inp.m)) c.X
  simp only [RingHom.comp_apply] at hcr
  rw [← h1, hcr]

/-! ## J2 -/

/-- **The core of J2**, for any ring hom: if `x`, `y` and `θ₀` are the images of `xImg`, `Y(t)`
and `X(t)`, a source expression written in `t` maps to the source expression evaluated in `x`,
`y` and the source generators. -/
theorem toTS_eval {k : SubKind} {c : ParamCert} {m : ℕ} {M : Type u} [Field M] (ρ : Lvl m →+* M)
    (ev : Lvl 0 →+* M) {x y : M} (hx : ρ (xImg k m) = x) (hy : y = ρ (from0 m c.Y))
    (hθ : ev (Lvl.x 0) = ρ (from0 m c.X)) {e : XYExpr} {v : Lvl m}
    (he : toTS k c m e = some v) : ρ v = e.eval x y (srcGen ρ ev) := by
  induction e generalizing v with
  | x => cases he; exact hx
  | y => cases he; exact hy.symm
  | gen i =>
    cases i with
    | zero => cases he; exact hθ.symm
    | succ i => exact genAt_succ_eq_some he ρ ev
  | rat q => cases he; simp [XYExpr.eval]
  | add a b iha ihb =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_add, iha ha, ihb hb]; rfl
  | neg a iha =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_neg, iha ha]; rfl
  | mul a b iha ihb =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_mul, iha ha, ihb hb]; rfl
  | inv a iha =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at he
    obtain ⟨va, ha, he⟩ := he
    split_ifs at he with h0
    cases he
    rw [map_inv₀, iha ha]; rfl
  | pow a k' iha =>
    simp only [toTS, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_pow, iha ha]; rfl

set_option linter.unusedSectionVars false in
/-- **J2** (ADR 0010, signed off; the meaning lemma). With a checked certificate,
`ρ(toTS e) = ⟦e⟧(x, y, θ)`. -/
theorem toTS_sound {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (R : SubRealization inp C L) {e : XYExpr} {v : Lvl inp.m}
    (he : toTS inp.kind c inp.m e = some v) : R.ρ v = R.srcVal e := by
  obtain ⟨hθ, hy, -⟩ := checkParamS_sound hc R
  exact toTS_eval R.ρ R.ev R.x_img hy hθ he

/-! ## J3 -/

/-- A check over `(l.zip l').zipIdx` applies to the entries of `l` and `l'` at the same index,
with that index. -/
lemma all_zip_zipIdx_idx {α β : Type*} {l : List α} {l' : List β} {P : (α × β) × ℕ → Bool}
    (h : (l.zip l').zipIdx.all P = true) {i : ℕ} {a : α} {b : β}
    (ha : l[i]? = some a) (hb : l'[i]? = some b) : P ((a, b), i) = true := by
  rw [List.all_eq_true] at h
  have hz : (l.zip l')[i]? = some (a, b) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨ha, hb⟩
  exact h ((a, b), i) (List.mem_zipIdx_iff_getElem?.2 hz)

/-- `checkSrcS`'s clauses. -/
lemma checkSrcS_iff {inp : SubInput} {c : ParamCert} :
    checkSrcS inp c = true ↔ inp.kind.ok = true ∧ 1 ≤ inp.m ∧ inp.src.steps.length = inp.m ∧
      (inp.src.steps.zip (argsTop inp.T)).zipIdx.all (stepOK inp c) = true ∧
      toTS inp.kind c inp.m inp.src.f = some inp.f := by
  simp [checkSrcS, and_assoc]

/-- `checkSrcS`, step by step, without a realization: each source step has its stored step, and
`stepOK` holds on the pair. -/
lemma checkSrcS_step {inp : SubInput} {c : ParamCert} (hs : checkSrcS inp c = true) (i : ℕ)
    (s : SrcStep) (hi : inp.src.steps[i]? = some s) :
    ∃ p, (argsTop inp.T)[i]? = some p ∧ stepOK inp c ((s, p), i) = true := by
  obtain ⟨-, -, hlen, hsteps, -⟩ := checkSrcS_iff.mp hs
  obtain ⟨p, hp⟩ : ∃ p, (argsTop inp.T)[i]? = some p := by
    apply Option.isSome_iff_exists.1
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp [argsTop_length, ← hlen, this]
  exact ⟨p, hp, all_zip_zipIdx_idx hsteps hi hp⟩

/-- Step 0 of `checkSrcS`, without a realization. -/
lemma checkSrcS_step0 {inp : SubInput} {c : ParamCert} (hs : checkSrcS inp c = true) :
    ∃ s, inp.src.steps[0]? = some s ∧ s.kind = inp.kind.srcKind ∧
      toTS inp.kind c inp.m s.arg = some (zTop inp.m) ∧
      (argsTop inp.T)[0]? = some (inp.kind.storedKind, from0 inp.m c.X) := by
  obtain ⟨-, hm, hlen, -, -⟩ := checkSrcS_iff.mp hs
  obtain ⟨s, hs0⟩ : ∃ s, inp.src.steps[0]? = some s :=
    Option.isSome_iff_exists.1 (by simp [hlen]; omega)
  obtain ⟨p, hp, hok⟩ := checkSrcS_step hs 0 s hs0
  simp only [stepOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hk, ha⟩, hpk⟩, hpv⟩ := hok
  refine ⟨s, hs0, hk, ha, ?_⟩
  rw [hp, ← hpk, ← hpv]

/-- Steps `i ≥ 1` of `checkSrcS`, without a realization. -/
lemma checkSrcS_stepSucc {inp : SubInput} {c : ParamCert} (hs : checkSrcS inp c = true) (i : ℕ)
    (s : SrcStep) (p : StepKind × Lvl inp.m) (hi : inp.src.steps[i + 1]? = some s)
    (hp : (argsTop inp.T)[i + 1]? = some p) :
    p.1 = s.kind ∧ toTS inp.kind c inp.m s.arg = some p.2 := by
  obtain ⟨p', hp', hok⟩ := checkSrcS_step hs (i + 1) s hi
  rw [hp] at hp'
  cases hp'
  simp only [stepOK, Nat.add_one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.symm, hok.2⟩

set_option linter.unusedSectionVars false in
/-- **J3** (ADR 0010, signed off). With both checks: `ρ f` is the source integrand; step 0 of the
source has the substitution's kind and its argument's value is `ρ z`, and the stored step 0 is
the inverted kind with argument `X(t)`; every later stored step is its source step. -/
theorem checkSrcS_sound {inp : SubInput} {c : ParamCert} (hc : checkParamS inp c = true)
    (hs : checkSrcS inp c = true) (R : SubRealization inp C L) :
    R.ρ inp.f = R.srcVal inp.src.f ∧
    (∃ s, inp.src.steps[0]? = some s ∧ s.kind = inp.kind.srcKind ∧
      R.ρ (zTop inp.m) = R.srcVal s.arg ∧
      (argsTop inp.T)[0]? = some (inp.kind.storedKind, from0 inp.m c.X)) ∧
    ∀ (i : ℕ) (s : SrcStep) (p : StepKind × Lvl inp.m), inp.src.steps[i + 1]? = some s →
      (argsTop inp.T)[i + 1]? = some p → p.1 = s.kind ∧ R.ρ p.2 = R.srcVal s.arg := by
  obtain ⟨-, -, -, -, hf⟩ := checkSrcS_iff.mp hs
  obtain ⟨s, hs0, hk, ha, hp0⟩ := checkSrcS_step0 hs
  refine ⟨toTS_sound hc R hf, ⟨s, hs0, hk, toTS_sound hc R ha, hp0⟩, fun i s p hi hp => ?_⟩
  obtain ⟨hk', hv⟩ := checkSrcS_stepSucc hs i s p hi hp
  exact ⟨hk', toTS_sound hc R hv⟩

/-! ## J8 -/

/-- **J8** (ADR 0010, signed off; rule 9c). Two checked certificates are equal (G8 on `toG0`). -/
theorem checkParamS_unique {inp : SubInput} {c₁ c₂ : ParamCert}
    (h₁ : checkParamS inp c₁ = true) (h₂ : checkParamS inp c₂ = true) : c₁ = c₂ :=
  checkParam_unique (inp := inp.toG0) h₁ h₂

end Risch.G0.Sub
