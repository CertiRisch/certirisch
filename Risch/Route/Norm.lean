import Risch.Route.Run2Final

/-!
# ADR 0024, Q1–Q3 and W1–W5: radicand normalization and its transfer

Signed off as ADR 0024 draft v2 (lead, 2026-11-14; `notes/decisions/0024-radicand-normalization.md`,
Appendix A). From `toXY e`'s problem `y² = a` on route `g0` (`a ∈ ℚ(x)` rational), `normXY`
computes (rule 9c) a normalized problem `Y² = P` with `P` a polynomial, `y = Y·g`, and the source
rewritten with `y := Y·g`. W1–W5: its specification and the transfer of realizations and answers.
-/

universe u

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open CompPoly CPolynomial
open scoped Differential

/-! ## Q1: the radicand's normal form (computed) -/

/-- **Q1 (untrusted helper).** Yun's factorization (`Poly.yun`, untrusted) split into the square
part and the squarefree rest: for `M = lc·A₁·A₂²⋯Aₘᵐ`, `c = ∏ Aᵢ^⌊i/2⌋` and `Q = ∏_{i odd} Aᵢ`,
so that `M = lc·c²·Q`. Runs in compiled code (`#eval`), never in the kernel. Nothing is proved
about it: `radNorm` checks, by multiplication, the identity the transfer needs. -/
def sqSplit (M : Poly ℚ) : Poly ℚ × Poly ℚ :=
  let l := Poly.yun M
  ((l.mapIdx fun i a => a ^ ((i + 1) / 2)).prod,
   (l.mapIdx fun i a => if (i + 1) % 2 = 1 then a else 1).prod)

/-- **Q1.** A normalized radicand: `Y² = P`, with `y = Y·g`. -/
structure RadNorm where
  P : Lvl 0
  g : Lvl 0

/-- **Q1. The run's check** on a split `(c, Q)` of `M = N·D` (`a = N/D` reduced): `P = lc(M)·Q`,
`g = c/D`, returned only if `a ≠ 0`, `g²·P = a` (so `y := Y·g` turns `Y² = P` into `y² = a`),
`P` a polynomial, and `g ≠ 1` (there is something to normalize: otherwise ADR 0014/0017's own
Hyp-family run already saw this problem). Multiplication and comparison only. -/
def radNormWith (a : Lvl 0) (cq : Poly ℚ × Poly ℚ) : Option RadNorm :=
  let f : Frac ℚ := a
  let M := f.1.num * f.1.den
  let P : Lvl 0 := Frac.ofP (CPolynomial.C M.leadingCoeff * cq.2)
  let g : Lvl 0 := Frac.ofP cq.1 / Frac.ofP f.1.den
  if a ≠ 0 ∧ g ^ 2 * P = a ∧ isPoly P = true ∧ g ≠ 1 then some ⟨P, g⟩ else none

/-- **Q1. `radNorm`:** the run's check on `sqSplit`'s split of `N·D`. Computed from `a` only;
the split is untrusted (any split that passes the check is sound, W1/W4); squarefreeness of `P`
is not checked here but by Hyp's `checkCurve` (the Bézout witness), as for every Hyp input. -/
def radNorm (a : Lvl 0) : Option RadNorm :=
  let f : Frac ℚ := a
  radNormWith a (sqSplit (f.1.num * f.1.den))

/-! ## Q2: the source rewritten with `y := Y·g` (computed) -/

/-- **Q2.** A polynomial over `ℚ` as an `XYExpr` in `x`: `Σ cᵢ·xⁱ` over the nonzero `cᵢ`. -/
def polyXY (p : Poly ℚ) : XYExpr :=
  (List.range (p.natDegree + 1)).foldl
    (fun acc i => if p.coeff i = 0 then acc else .add acc (.mul (.rat (p.coeff i)) (.pow .x i)))
    (.rat 0)

/-- **Q2.** An element `N/D` of `ℚ(x)` (reduced form) as an `XYExpr` in `x`. -/
def lvlXY (g : Lvl 0) : XYExpr :=
  .mul (polyXY (show Frac ℚ from g).1.num) (.inv (polyXY (show Frac ℚ from g).1.den))

/-- **Q2.** Substitute `y := y·w` (`w` an `XYExpr` in `x`). Syntactic. -/
def ySubst (w : XYExpr) : XYExpr → XYExpr
  | .x => .x
  | .y => .mul .y w
  | .gen i => .gen i
  | .rat q => .rat q
  | .add a b => .add (ySubst w a) (ySubst w b)
  | .neg a => .neg (ySubst w a)
  | .mul a b => .mul (ySubst w a) (ySubst w b)
  | .inv a => .inv (ySubst w a)
  | .pow a k => .pow (ySubst w a) k

/-- **Q2.** The source with `y := y·w` in every step argument and in the integrand. -/
def srcSubst (w : XYExpr) (s : Source) : Source :=
  ⟨s.steps.map fun st => ⟨st.kind, ySubst w st.arg⟩, ySubst w s.f⟩

/-! ## Q3: the normalized problem (computed from `toXY e`'s problem) -/

/-- **Q3.** The normalized problem and the factor `g` (`y = Y·g`). Problem data only, computed. -/
structure NormProblem where
  q : XYProblem
  g : Lvl 0

/-- **Q3. `normXY`:** on route `g0` with `n = 2`, when `radNorm` normalizes the radicand: route
`g0`, `n = 2`, radicand `P`, and the source with `y := Y·g`. Computed from `p` only (rule 9c). -/
def normXY (p : XYProblem) : Option NormProblem :=
  if p.kind = .g0 ∧ p.n = 2 then
    (radNorm p.a).map fun r => ⟨⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩, r.g⟩
  else none


/-! ## Helpers for W2–W5 (stage N1; not signed off, proved)

`polyXY p` denotes `polyVal p = Σ cᵢ·xⁱ` (in `toH` and in every evaluation), so `lvlXY g` denotes
`g`; `y := y·lvlXY g` multiplies the `y`-coordinate by `g` (`toH_ySubst`) and the value of `y` by
`ev g` (`eval_ySubst'`). `realNorm`/`realDenorm`/`realNormK` are W4's realizations. -/

/-- The value in `ℚ(x)` of `polyXY p`: `Σ cᵢ·xⁱ`. -/
noncomputable def polyVal (p : Poly ℚ) : Lvl 0 :=
  ((List.range (p.natDegree + 1)).map fun i => ((p.coeff i : ℚ) : Lvl 0) * Lvl.x 0 ^ i).sum

lemma toR0_polyVal (p : Poly ℚ) :
    toR0 (polyVal p) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.toPoly) := by
  rw [polyVal, map_list_sum, List.map_map]
  conv_rhs => rw [p.toPoly.as_sum_range_C_mul_X_pow]
  rw [← CPolynomial.natDegree_toPoly, map_sum]
  induction (p.natDegree + 1) with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Function.comp_apply, map_mul, map_pow, map_ratCast, toR0_x, ← CPolynomial.coeff_toPoly]
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [eq_ratCast (RatFunc.C (K := ℚ))]


lemma hpow_x (P : Lvl 0) (i : ℕ) : HElt.pow P ⟨Lvl.x 0, 0⟩ i = ⟨Lvl.x 0 ^ i, 0⟩ := by
  induction i with
  | zero => rfl
  | succ k ih => simp only [HElt.pow, ih, HElt.mul, HElt.mk.injEq]; constructor <;> ring

lemma toH_polyXY_fold (P : Lvl 0) (p : Poly ℚ) (l : List ℕ) (acc : XYExpr) (v : Lvl 0)
    (h : toH P acc = some ⟨v, 0⟩) :
    toH P (l.foldl (fun acc i => if p.coeff i = 0 then acc
        else .add acc (.mul (.rat (p.coeff i)) (.pow .x i))) acc) =
      some ⟨v + (l.map fun i => ((p.coeff i : ℚ) : Lvl 0) * Lvl.x 0 ^ i).sum, 0⟩ := by
  induction l generalizing acc v with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with hc
    · rw [ih acc v h, hc]; simp
    · rw [ih _ (v + ((p.coeff i : ℚ) : Lvl 0) * Lvl.x 0 ^ i)]
      · rw [add_assoc]
      · simp only [toH, h, hpow_x, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          HElt.add, HElt.mul, HElt.mk.injEq, Option.some.injEq]
        constructor <;> ring

lemma toH_polyXY (P : Lvl 0) (p : Poly ℚ) : toH P (polyXY p) = some ⟨polyVal p, 0⟩ := by
  rw [polyXY, toH_polyXY_fold P p _ _ 0 (by simp [toH]), zero_add, polyVal]

lemma eval_polyXY_fold {M : Type u} [Field M] (x Y : M) (θ : ℕ → M) (p : Poly ℚ) (l : List ℕ)
    (acc : XYExpr) :
    (l.foldl (fun acc i => if p.coeff i = 0 then acc
        else .add acc (.mul (.rat (p.coeff i)) (.pow .x i))) acc).eval x Y θ =
      acc.eval x Y θ + (l.map fun i => ((p.coeff i : ℚ) : M) * x ^ i).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with hc
    · rw [ih acc, hc]; simp
    · rw [ih]; simp only [XYExpr.eval]; ring

lemma eval_polyXY {M : Type u} [Field M] (ev : Lvl 0 →+* M) (Y : M) (θ : ℕ → M) (p : Poly ℚ) :
    (polyXY p).eval (ev (Lvl.x 0)) Y θ = ev (polyVal p) := by
  rw [polyXY, eval_polyXY_fold, polyVal, map_list_sum, List.map_map]
  simp [XYExpr.eval, Function.comp_def, map_ratCast]


lemma polyVal_den_ne (g : Lvl 0) : polyVal (show Frac ℚ from g).1.den ≠ 0 := by
  intro h
  have h1 := congrArg toR0 h
  rw [toR0_polyVal, map_zero, ← (toR0_num_denom g).2] at h1
  exact RatFunc.denom_ne_zero _ ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h1)

lemma polyVal_div (g : Lvl 0) :
    polyVal (show Frac ℚ from g).1.num / polyVal (show Frac ℚ from g).1.den = g := by
  apply toR0_injective
  rw [map_div₀, toR0_polyVal, toR0_polyVal, toR0_eq]

lemma toH_lvlXY (P g : Lvl 0) : toH P (lvlXY g) = some ⟨g, 0⟩ := by
  have hd := polyVal_den_ne g
  simp only [lvlXY, toH, toH_polyXY, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    HElt.inv?]
  have hd2 : polyVal (show Frac ℚ from g).1.den ^ 2 - 0 ^ 2 * P ≠ 0 := by simpa using hd
  simp only [hd2, ↓reduceIte, Option.bind_some, HElt.mul, HElt.mk.injEq, Option.some.injEq]
  refine ⟨?_, by ring⟩
  convert polyVal_div g using 1
  field_simp
  ring

lemma eval_lvlXY {M : Type u} [Field M] (ev : Lvl 0 →+* M) (Y : M) (θ : ℕ → M) (g : Lvl 0) :
    (lvlXY g).eval (ev (Lvl.x 0)) Y θ = ev g := by
  simp only [lvlXY, XYExpr.eval, eval_polyXY]
  rw [← map_inv₀, ← map_mul, ← div_eq_mul_inv, polyVal_div]


/-- W2's induction: with `g ≠ 0`, `g²·P = a`. -/
lemma toH_ySubst {a P g : Lvl 0} (hP : g ^ 2 * P = a) (e : XYExpr) :
    toH P (ySubst (lvlXY g) e) = (toH a e).map fun u => ⟨u.a, u.b * g⟩ := by
  have hmul : ∀ u v : HElt, HElt.mul P ⟨u.a, u.b * g⟩ ⟨v.a, v.b * g⟩ =
      ⟨(HElt.mul a u v).a, (HElt.mul a u v).b * g⟩ := by
    intro u v; simp only [HElt.mul, HElt.mk.injEq, ← hP]; constructor <;> ring
  have hpow : ∀ (u : HElt) (k : ℕ), HElt.pow P ⟨u.a, u.b * g⟩ k =
      ⟨(HElt.pow a u k).a, (HElt.pow a u k).b * g⟩ := by
    intro u k
    induction k with
    | zero => simp [HElt.pow]
    | succ k ih => rw [HElt.pow, HElt.pow, ih, hmul]
  induction e with
  | x => simp [ySubst, toH]
  | y =>
    simp only [ySubst, toH, toH_lvlXY, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.map_some, HElt.mul, Option.some.injEq, HElt.mk.injEq]
    constructor <;> ring
  | gen i => simp [ySubst, toH]
  | rat q => simp [ySubst, toH]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [ySubst, toH, Option.bind_eq_bind, Option.pure_def, ih₁, ih₂]
    cases toH a e₁ <;> cases toH a e₂ <;> simp [HElt.add, add_mul]
  | neg e₁ ih₁ =>
    simp only [ySubst, toH, Option.bind_eq_bind, Option.pure_def, ih₁]
    cases toH a e₁ <;> simp [HElt.neg]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [ySubst, toH, Option.bind_eq_bind, Option.pure_def, ih₁, ih₂]
    cases toH a e₁ <;> cases toH a e₂ <;> simp [hmul]
  | inv e₁ ih₁ =>
    simp only [ySubst, toH, Option.bind_eq_bind, ih₁]
    cases toH a e₁ with
    | none => rfl
    | some u =>
      have hn : u.a ^ 2 - (u.b * g) ^ 2 * P = u.a ^ 2 - u.b ^ 2 * a := by rw [← hP]; ring
      simp only [Option.map_some, Option.bind_some, HElt.inv?, hn]
      split_ifs <;> simp; ring
  | pow e₁ k ih₁ =>
    simp only [ySubst, toH, Option.bind_eq_bind, Option.pure_def, ih₁]
    cases toH a e₁ <;> simp [hpow]

/-- W3's induction (any `w` with a constant value `c`). -/
lemma eval_ySubst' {M : Type u} [Field M] (x : M) (w : XYExpr) (c Y : M) (θ : ℕ → M)
    (hw : ∀ Y', w.eval x Y' θ = c) (f : XYExpr) :
    (ySubst w f).eval x Y θ = f.eval x (Y * c) θ := by
  induction f with
  | y => simp [ySubst, XYExpr.eval, hw]
  | x | gen | rat => rfl
  | add a b iha ihb => simp [ySubst, XYExpr.eval, iha, ihb]
  | neg a iha => simp [ySubst, XYExpr.eval, iha]
  | mul a b iha ihb => simp [ySubst, XYExpr.eval, iha, ihb]
  | inv a iha => simp [ySubst, XYExpr.eval, iha]
  | pow a k iha => simp [ySubst, XYExpr.eval, iha]

lemma hasGen_ySubst (w : XYExpr) (f : XYExpr) (h : (ySubst w f).hasGen = false) :
    f.hasGen = false := by
  induction f with
  | y => rfl
  | x | rat => rfl
  | gen => simp [ySubst, XYExpr.hasGen] at h
  | add a b iha ihb | mul a b iha ihb =>
    simp only [ySubst, XYExpr.hasGen, Bool.or_eq_false_iff] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | neg a iha | inv a iha | pow a k iha =>
    simp only [ySubst, XYExpr.hasGen] at h ⊢; exact iha h


section TransferHelpers

variable {C M : Type u} [Field C] [Field M] [Differential M] [Algebra C M]

/-- W4's realization: `Y = y/ev(g)`. -/
def realNorm {a P g A B : Lvl 0} {f : XYExpr} (R : HypRealization ⟨a, f, A, B⟩ C M)
    (hg : g ≠ 0) (hP : g ^ 2 * P = a) (A' B' : Lvl 0) :
    HypRealization ⟨P, ySubst (lvlXY g) f, A', B'⟩ C M where
  ev := R.ev
  y := R.y / R.ev g
  x_deriv := R.x_deriv
  rad := by
    have hg' : R.ev g ≠ 0 := (map_ne_zero R.ev).mpr hg
    have h := R.rad
    change R.y ^ 2 = R.ev a at h
    change (R.y / R.ev g) ^ 2 = R.ev P
    have e : R.ev a = R.ev g ^ 2 * R.ev P := by rw [← map_pow, ← map_mul, hP]
    rw [div_pow, h, e]
    field_simp
  const := R.const
  constants := R.constants
  gen := by
    rw [eq_top_iff, ← R.gen, IntermediateField.adjoin_le_iff]
    rintro z (⟨c, rfl⟩ | hz)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨c, rfl⟩)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      have hg' : R.ev g ≠ 0 := (map_ne_zero R.ev).mpr hg
      have hm := mul_mem (IntermediateField.subset_adjoin C (Set.range R.ev ∪ {R.y / R.ev g})
        (Or.inr rfl)) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨g, rfl⟩))
      rwa [div_mul_cancel₀ _ hg'] at hm

/-- W4′'s realization: `y = Y·ev(g)`. -/
def realDenorm {a P g A B : Lvl 0} {f : XYExpr}
    (R : HypRealization ⟨P, ySubst (lvlXY g) f, A, B⟩ C M)
    (hg : g ≠ 0) (hP : g ^ 2 * P = a) (A' B' : Lvl 0) :
    HypRealization ⟨a, f, A', B'⟩ C M where
  ev := R.ev
  y := R.y * R.ev g
  x_deriv := R.x_deriv
  rad := by
    have h := R.rad
    change R.y ^ 2 = R.ev P at h
    change (R.y * R.ev g) ^ 2 = R.ev a
    have e : R.ev a = R.ev g ^ 2 * R.ev P := by rw [← map_pow, ← map_mul, hP]
    rw [mul_pow, h, e]
    ring
  const := R.const
  constants := R.constants
  gen := by
    rw [eq_top_iff, ← R.gen, IntermediateField.adjoin_le_iff]
    rintro z (⟨c, rfl⟩ | hz)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨c, rfl⟩)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      have hg' : R.ev g ≠ 0 := (map_ne_zero R.ev).mpr hg
      have hm := div_mem (IntermediateField.subset_adjoin C (Set.range R.ev ∪ {R.y * R.ev g})
        (Or.inr rfl)) (IntermediateField.subset_adjoin _ _ (Or.inl ⟨g, rfl⟩))
      rwa [mul_div_cancel_right₀ _ hg'] at hm

lemma realNorm_srcVal {a P g A B : Lvl 0} {f : XYExpr}
    (R : HypRealization ⟨a, f, A, B⟩ C M) (hg : g ≠ 0) (hP : g ^ 2 * P = a) (A' B' : Lvl 0) :
    (realNorm R hg hP A' B').srcVal = R.srcVal := by
  have hg' : R.ev g ≠ 0 := (map_ne_zero R.ev).mpr hg
  change (ySubst (lvlXY g) f).eval (R.ev (Lvl.x 0)) (R.y / R.ev g) (fun _ => 0) =
    f.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)
  rw [eval_ySubst' _ _ (R.ev g) _ _ (fun Y' => eval_lvlXY R.ev Y' _ g), div_mul_cancel₀ _ hg']

lemma realDenorm_srcVal {a P g A B : Lvl 0} {f : XYExpr}
    (R : HypRealization ⟨P, ySubst (lvlXY g) f, A, B⟩ C M) (hg : g ≠ 0) (hP : g ^ 2 * P = a)
    (A' B' : Lvl 0) : (realDenorm R hg hP A' B').srcVal = R.srcVal := by
  change f.eval (R.ev (Lvl.x 0)) (R.y * R.ev g) (fun _ => 0) =
    (ySubst (lvlXY g) f).eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)
  rw [eval_ySubst' _ _ (R.ev g) _ _ (fun Y' => eval_lvlXY R.ev Y' _ g)]

/-- W4″'s realization over `K`. -/
def realNormK {F : Type} [Field F] [DecidableEq F] [CharZero F]
    {a P g A B : Lvl 0} {f : XYExpr} (R : HypRealizationK F ⟨a, f, A, B⟩ C M)
    (hg : g ≠ 0) (hP : g ^ 2 * P = a) (A' B' : Lvl 0) :
    HypRealizationK F ⟨P, ySubst (lvlXY g) f, A', B'⟩ C M :=
  { realNorm R.toHypRealization hg hP A' B' with evK := R.evK, agree := R.agree }

end TransferHelpers

-- W4's statements carry the section's `[IsAlgClosed C] [CharZero C]` (signed off) without
-- using them; the linter's suggested `omit` would change the statements.
set_option linter.unusedSectionVars false

/-! ## Statements W1–W5 (signed off; proved in stage N1) -/

/-- **W1 (the run's check).** A normalized radicand satisfies the identity the transfer needs:
`a ≠ 0`, `g ≠ 0`, `g²·P = a`, `P` a polynomial, `g ≠ 1`. (No property of Yun's algorithm is
used: the identity is checked by multiplication in `radNormWith`; `g ≠ 0` follows from
`a ≠ 0`.) -/
theorem radNorm_spec {a : Lvl 0} {r : RadNorm} (h : radNorm a = some r) :
    a ≠ 0 ∧ r.g ≠ 0 ∧ r.g ^ 2 * r.P = a ∧ isPoly r.P = true ∧ r.g ≠ 1 := by
  unfold radNorm radNormWith at h
  simp only at h
  split_ifs at h with hc
  cases h
  obtain ⟨ha, he, hp, h1⟩ := hc
  have key : ∀ g P b : Lvl 0, b ≠ 0 → g ^ 2 * P = b → g ≠ 0 := by
    intro g P b hb hgb hg
    apply hb
    rw [← hgb, hg]
    ring
  exact ⟨ha, key _ _ _ ha he, he, hp, h1⟩

/-- **W1′ (provenance of the problem).** The normalized problem is computed from `p`: route `g0`,
`n = 2`, `radNorm p.a`'s `P` and the source with `y := Y·g`. -/
theorem normXY_spec {p : XYProblem} {nq : NormProblem} (h : normXY p = some nq) :
    p.kind = .g0 ∧ p.n = 2 ∧ ∃ r, radNorm p.a = some r ∧ nq.g = r.g ∧
      nq.q = ⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩ := by
  unfold normXY at h
  split_ifs at h with hk
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨hk.1, hk.2, r, hr, rfl, rfl⟩

/-- **W2 (the algebraic transfer).** In the basis `{1, Y}` of `ℚ(x)[Y]/(Y² − P)` the normalized
source is the original's in `{1, y}` with the `y`-coordinate multiplied by `g` (`a + b·y =
a + (b·g)·Y`); in particular one is defined (no inverse of norm `0`) iff the other is. -/
theorem toH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq) :
    toH nq.q.a nq.q.src.f = (toH p.a p.src.f).map fun u => ⟨u.a, u.b * nq.g⟩ := by
  obtain ⟨-, -, r, hr, hg, hq'⟩ := normXY_spec hq
  obtain ⟨-, -, hP, -, -⟩ := radNorm_spec hr
  rw [hq', hg]
  exact toH_ySubst hP p.src.f

/-- **W2′.** Hyp's source check on the normalized input is the source check on the original
problem (rational radicand) with the stored `B` divided by `g`. -/
theorem checkSrcH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (s : HypStored) : checkSrcH (nq.q.toHyp s) = checkSrcH (p.toHyp ⟨s.A, s.B / nq.g⟩) := by
  obtain ⟨-, -, r, hr, hg, -⟩ := normXY_spec hq
  obtain ⟨-, hg0, -, -, -⟩ := radNorm_spec hr
  rw [← hg] at hg0
  have h2 := toH_norm hq
  simp only [checkSrcH, XYProblem.toHyp]
  rw [h2]
  cases toH p.a p.src.f with
  | none => rfl
  | some u =>
    simp only [Option.map_some]
    exact decide_eq_decide.mpr (by rw [eq_div_iff hg0])

/-- **W3 (the value transfer).** Evaluating `y := Y·g`'s source at `Y` is evaluating the
original at `Y·ev(g)`, for any ring hom `ev : ℚ(x) →+* M` (`x ↦ ev x`) and generators. -/
theorem eval_ySubst {M : Type u} [Field M] (ev : Lvl 0 →+* M) (g : Lvl 0) (Y : M) (θ : ℕ → M)
    (f : XYExpr) :
    (ySubst (lvlXY g) f).eval (ev (Lvl.x 0)) Y θ = f.eval (ev (Lvl.x 0)) (Y * ev g) θ := by
  exact eval_ySubst' _ _ (ev g) Y θ (fun Y' => eval_lvlXY ev Y' θ g) f

section Transfer

variable {C M : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field M] [Differential M]
  [Algebra C M]

/-- **W4 (the transfer lemma).** A realization of the original curve `y² = a` (any stored
`A`, `B`) gives one of the normalized curve `Y² = P` (any stored `A'`, `B'`) with the same `ev`,
`Y = y/ev(g)`, the same field (`gen`) and the same source value. -/
theorem hypRealization_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (A B A' B' : Lvl 0) (R : HypRealization ⟨p.a, p.src.f, A, B⟩ C M) :
    ∃ R' : HypRealization ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M,
      R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal := by
  obtain ⟨-, -, r, hr, hg, hq'⟩ := normXY_spec hq
  obtain ⟨-, hg0, hP, -, -⟩ := radNorm_spec hr
  obtain ⟨q, g'⟩ := nq
  simp only at hq' hg
  subst hq' hg
  exact ⟨realNorm R hg0 hP A' B', rfl, rfl, realNorm_srcVal R hg0 hP A' B'⟩

/-- **W4′ (the converse).** A realization of `Y² = P` gives one of `y² = a` with `y = Y·ev(g)`,
the same field and the same source value: `ℚ(x, y) = ℚ(x, Y)`. -/
theorem hypRealization_denorm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (A B A' B' : Lvl 0) (R' : HypRealization ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M) :
    ∃ R : HypRealization ⟨p.a, p.src.f, A, B⟩ C M,
      R.ev = R'.ev ∧ R.y = R'.y * R'.ev nq.g ∧ R.srcVal = R'.srcVal := by
  obtain ⟨-, -, r, hr, hg, hq'⟩ := normXY_spec hq
  obtain ⟨-, hg0, hP, -, -⟩ := radNorm_spec hr
  obtain ⟨q, g'⟩ := nq
  simp only at hq' hg
  subst hq' hg
  exact ⟨realDenorm R' hg0 hP A B, rfl, rfl, realDenorm_srcVal R' hg0 hP A B⟩

/-- **W4″ (over `ℚ(√d)`).** W4 for ADR 0015's realizations (the same `evK`). -/
theorem hypRealizationK_norm {F : Type} [Field F] [DecidableEq F] [CharZero F] {p : XYProblem}
    {nq : NormProblem} (hq : normXY p = some nq) (A B A' B' : Lvl 0)
    (R : HypRealizationK F ⟨p.a, p.src.f, A, B⟩ C M) :
    ∃ R' : HypRealizationK F ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M,
      R'.ev = R.ev ∧ R'.evK = R.evK ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal := by
  obtain ⟨-, -, r, hr, hg, hq'⟩ := normXY_spec hq
  obtain ⟨-, hg0, hP, -, -⟩ := radNorm_spec hr
  obtain ⟨q, g'⟩ := nq
  simp only at hq' hg
  subst hq' hg
  exact ⟨realNormK R hg0 hP A' B', rfl, rfl, rfl,
    realNorm_srcVal R.toHypRealization hg0 hP A' B'⟩

/-- **W5 (Hyp's answers read on the original curve).** For any realization of `y² = a`, Hyp's
answer on the normalized input holds there: `integral` with the antiderivative's `y`-part
`(h + b)/g · y` (the certificate's `(h + b)·Y`), `notElementary` as stated. -/
theorem rischHyp_norm_orig {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C M) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = R.ev s.A + (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants M R.srcVal
    | .refused _ => True := by
  obtain ⟨-, -, r, hr, hg, hq'⟩ := normXY_spec hq
  obtain ⟨-, hg0, hP, -, -⟩ := radNorm_spec hr
  obtain ⟨q, g'⟩ := nq
  simp only at hq' hg
  subst hq' hg
  have H := rischHyp_soundOdd prod
    ((⟨.g0, 2, r.P, srcSubst (lvlXY r.g) p.src⟩ : XYProblem).toHyp s)
    (realNorm R hg0 hP s.A s.B)
  have hv := realNorm_srcVal R hg0 hP s.A s.B
  generalize rischHyp prod _ = res at H ⊢
  rcases res with ⟨c, h, hb⟩ | ⟨c, h, hl⟩ | why
  · obtain ⟨h1, h2⟩ := H
    refine ⟨hasGen_ySubst _ _ h1, hv.symm.trans (h2.trans ?_)⟩
    change R.ev s.A + ((R.ev c.h + R.ev c.lin.solVal) * (R.y / R.ev r.g))′ = _
    congr 2
    ring
  · obtain ⟨h1, h2⟩ := H
    refine ⟨hasGen_ySubst _ _ h1, ?_⟩
    convert h2 using 2
    exact hv.symm
  · trivial

/-- **W5′ (HypB's answers on the original curve).** Through W4's realization. -/
theorem rischHypB_norm_orig {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C M) :
    ∃ R' : HypRealization (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypB prodA prodL (nq.q.toHyp s)).Holds R' := by
  obtain ⟨-, -, r, hr, hg, hq'⟩ := normXY_spec hq
  obtain ⟨-, hg0, hP, -, -⟩ := radNorm_spec hr
  obtain ⟨q, g'⟩ := nq
  simp only at hq' hg
  subst hq' hg
  exact ⟨realNorm R hg0 hP s.A s.B, rfl, rfl, realNorm_srcVal R hg0 hP s.A s.B,
    rischHypB_sound prodA prodL _ _⟩

/-- **W5″ (HypK's answers on the original curve).** Through W4″'s realization. -/
theorem rischHypK_norm_orig {F : Type} [Field F] [DecidableEq F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK F)) (s s₀ : HypStored)
    (R : HypRealizationK F (p.toHyp s₀) C M) :
    ∃ R' : HypRealizationK F (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypK prodA prodL prodK (nq.q.toHyp s)).Holds R' := by
  obtain ⟨-, -, r, hr, hg, hq'⟩ := normXY_spec hq
  obtain ⟨-, hg0, hP, -, -⟩ := radNorm_spec hr
  obtain ⟨q, g'⟩ := nq
  simp only at hq' hg
  subst hq' hg
  exact ⟨realNormK R hg0 hP s.A s.B, rfl, rfl, realNorm_srcVal R.toHypRealization hg0 hP s.A s.B,
    rischHypK_sound prodA prodL prodK _ _⟩

end Transfer

end Risch.Route
