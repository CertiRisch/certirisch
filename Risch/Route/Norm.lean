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


/-! ## Statements W1–W5 (signed off; `sorry` until proved in stage N1) -/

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
  sorry

/-- **W2′.** Hyp's source check on the normalized input is the source check on the original
problem (rational radicand) with the stored `B` divided by `g`. -/
theorem checkSrcH_norm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (s : HypStored) : checkSrcH (nq.q.toHyp s) = checkSrcH (p.toHyp ⟨s.A, s.B / nq.g⟩) := by
  sorry

/-- **W3 (the value transfer).** Evaluating `y := Y·g`'s source at `Y` is evaluating the
original at `Y·ev(g)`, for any ring hom `ev : ℚ(x) →+* M` (`x ↦ ev x`) and generators. -/
theorem eval_ySubst {M : Type u} [Field M] (ev : Lvl 0 →+* M) (g : Lvl 0) (Y : M) (θ : ℕ → M)
    (f : XYExpr) :
    (ySubst (lvlXY g) f).eval (ev (Lvl.x 0)) Y θ = f.eval (ev (Lvl.x 0)) (Y * ev g) θ := by
  sorry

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
  sorry

/-- **W4′ (the converse).** A realization of `Y² = P` gives one of `y² = a` with `y = Y·ev(g)`,
the same field and the same source value: `ℚ(x, y) = ℚ(x, Y)`. -/
theorem hypRealization_denorm {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (A B A' B' : Lvl 0) (R' : HypRealization ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M) :
    ∃ R : HypRealization ⟨p.a, p.src.f, A, B⟩ C M,
      R.ev = R'.ev ∧ R.y = R'.y * R'.ev nq.g ∧ R.srcVal = R'.srcVal := by
  sorry

/-- **W4″ (over `ℚ(√d)`).** W4 for ADR 0015's realizations (the same `evK`). -/
theorem hypRealizationK_norm {F : Type} [Field F] [DecidableEq F] [CharZero F] {p : XYProblem}
    {nq : NormProblem} (hq : normXY p = some nq) (A B A' B' : Lvl 0)
    (R : HypRealizationK F ⟨p.a, p.src.f, A, B⟩ C M) :
    ∃ R' : HypRealizationK F ⟨nq.q.a, nq.q.src.f, A', B'⟩ C M,
      R'.ev = R.ev ∧ R'.evK = R.evK ∧ R'.y = R.y / R.ev nq.g ∧ R'.srcVal = R.srcVal := by
  sorry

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
  sorry

/-- **W5′ (HypB's answers on the original curve).** Through W4's realization. -/
theorem rischHypB_norm_orig {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C M) :
    ∃ R' : HypRealization (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypB prodA prodL (nq.q.toHyp s)).Holds R' := by
  sorry

/-- **W5″ (HypK's answers on the original curve).** Through W4″'s realization. -/
theorem rischHypK_norm_orig {F : Type} [Field F] [DecidableEq F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK F)) (s s₀ : HypStored)
    (R : HypRealizationK F (p.toHyp s₀) C M) :
    ∃ R' : HypRealizationK F (nq.q.toHyp s) C M, R'.ev = R.ev ∧ R'.y = R.y / R.ev nq.g ∧
      R'.srcVal = R.srcVal ∧ (rischHypK prodA prodL prodK (nq.q.toHyp s)).Holds R' := by
  sorry

end Transfer

end Risch.Route
