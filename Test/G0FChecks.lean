import Risch

/-!
# ADR 0031 (G0-F): Appendix B, the tests

Verbatim from the signed-off ADR (draft v3), except §4 (the controls' data), which is in
`Test/G0FControls.lean` with the controls. Certificate data are untrusted producer output
(`g0f_producer.py`) or written by hand.
-/

/-! Test helpers (ADR 0009's generated-test header: `tl`, `th`, `qq`, `tag`). -/

open Risch Risch.Run Risch.G0 Risch.G0F

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
/-- The generator `θ_j` at level `k` (0 if `j ≥ k`; never used so). -/
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
/-- A rational constant at level `k`. -/
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)

def tag : {i : G0Input} → G0Result i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"



/-- (Test helper, v2, review M-2; not for sign-off.) The input as Mathematica text, each node
expanded as `(base)^(1/q)`: printed by Lean from the `G0FInput` the statements speak about, and
compared numerically with the Rubi text by `srccheck.py` (principal branches). `fuel` bounds the
node expansion. -/
def Risch.G0F.RExpr.toMathF (nodes : List Risch.G0F.Node) (k : ℕ) : Risch.G0F.RExpr → String
  | .x => "x"
  | .rat q => s!"({q.num}/{q.den})"
  | .add a b => s!"({toMathF nodes k a} + {toMathF nodes k b})"
  | .neg a => s!"(-({toMathF nodes k a}))"
  | .mul a b => s!"({toMathF nodes k a} * {toMathF nodes k b})"
  | .inv a => s!"(1/({toMathF nodes k a}))"
  | .pow a n => s!"(({toMathF nodes k a})^{n})"
  | .root i =>
    match k with
    | 0 => "Indeterminate"
    | k' + 1 => s!"(({toMathF nodes k' (nodes.getD i default).base})^(1/{(nodes.getD i default).q}))"
termination_by e => (k, sizeOf e)

/-- The printer with fuel `#nodes + 1` (a base names only earlier nodes). -/
def Risch.G0F.RExpr.toMath (e : Risch.G0F.RExpr) (nodes : List Risch.G0F.Node) : String :=
  e.toMathF nodes (nodes.length + 1)

/-! # ADR 0031 draft v2, Appendix B: tests (compiled appended to Appendix A)

Certificate data are untrusted producer output (`g0f_producer.py`) or written by hand. Only
`#guard`s count for the mutation harness. -/

namespace Risch.G0F.Tests
open Risch Risch.Run Risch.G0 Risch.G0F

abbrev xx : Lvl 0 := Lvl.x 0

/-! ## 1. Honest inputs -/

-- (a) `√x·√(4x)`: two branch classes (`w = ±2x`); both factors certified
def I1 : G0FInput := ⟨[⟨.x, 2⟩, ⟨.mul (.rat 4) .x, 2⟩], .mul (.root 0) (.root 1)⟩
def fp : Factor := ⟨[-2 * xx, 1], [xx], xx, 2 * xx⟩
def fm : Factor := ⟨[2 * xx, 1], [xx], xx, -2 * xx⟩
def C1 : G0FCert := ⟨[], [fp, fm]⟩
#guard checkParamF fp
#guard checkParamF fm
#guard checkG0F I1 C1
#guard (runG0F (fun _ => some C1) I1).tag == "integral"
-- the two classes are real: in `A`, `(E − 2x)·(E + 2x) = 0` but neither factor is `0`
def A1 : Option (List AW × AW) := ((evalAll I1).run []).map (·.1)
#guard match A1 with
  | some (bs, e) => !AW.isZero 2 (AW.evalPoly (qsOf I1.nodes) bs 2 fp.F e) &&
      !AW.isZero 2 (AW.evalPoly (qsOf I1.nodes) bs 2 fm.F e) &&
      AW.isZero 2 (AW.mul (qsOf I1.nodes) bs 2 (AW.evalPoly (qsOf I1.nodes) bs 2 fp.F e)
        (AW.evalPoly (qsOf I1.nodes) bs 2 fm.F e))
  | none => false

-- (b) `√(1 + √x)` (nested): one class, `F = w⁴ − 2w² + 1 − x`, `x = (s² − 1)²`, `w = s`
def I2 : G0FInput := ⟨[⟨.x, 2⟩, ⟨.add (.rat 1) (.root 0), 2⟩], .root 1⟩
def f2 : Factor := ⟨[1 - xx, 0, -2, 0, 1], [0, 1], (xx ^ 2 - 1) ^ 2, xx⟩
def C2 : G0FCert := ⟨[], [f2]⟩
#guard checkParamF f2
#guard checkG0F I2 C2
#guard (runG0F (fun _ => some C2) I2).tag == "integral"

-- (c) `1/√(1 + √x)`: an inverse that needs a witness, `T₁⁻¹ = T₁·(1 − T₀)/(1 − x)`
def u3 : AW := .p [.p [.c 0, .c 0], .p [.c (1 / (1 - xx)), .c (-1 / (1 - xx))]]
-- (producer output for `1/Sqrt[1 + Sqrt[x]]`)
def E3I : G0FInput := ⟨[⟨.x, 2⟩, ⟨(.add (.rat (1 : ℚ)) (.root 0)), 2⟩], (.mul (.rat (1 : ℚ)) (.inv (.root 1)))⟩
def E3C : G0FCert := ⟨[(.p [(.p [(.c ((qq 0 (0)))), (.c ((qq 0 (0))))]), (.p [(.c (((qq 0 (-1))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1))))), (.c (((qq 0 (1))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1)))))])])], [⟨[((qq 0 (-1))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1))), (qq 0 (0)), ((qq 0 (2))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1))), (qq 0 (0)), (qq 0 (1))], [(qq 0 (0)), (qq 0 (1)), (qq 0 (0)), (qq 0 (0))], ((qq 0 (1) * (tl 0) ^ 4) + (qq 0 (-2) * (tl 0) ^ 2) + (qq 0 (1))) / ((qq 0 (1) * (tl 0) ^ 4)), (qq 0 (1) * (tl 0))⟩]⟩
#guard checkG0F E3I E3C
#guard (runG0F (fun _ => some E3C) E3I).tag == "integral"

-- (d) degenerate integrands: `0`, a constant, `x` (no nodes): `F = w − c(x)`, `X = s`, `W = c(s)`
def I4 : G0FInput := ⟨[], .rat 0⟩
def f4 : Factor := ⟨[0, 1], [xx], xx, 0⟩
#guard checkG0F I4 ⟨[], [f4]⟩
#guard (runG0F (fun _ => some ⟨[], [f4]⟩) I4).tag == "integral"
def I5 : G0FInput := ⟨[], .rat 3⟩
#guard checkG0F I5 ⟨[], [⟨[-3, 1], [xx], xx, 3⟩]⟩
def I6 : G0FInput := ⟨[], .x⟩
#guard checkG0F I6 ⟨[], [⟨[-xx, 1], [xx], xx, xx⟩]⟩

-- `neg`, `pow` and an inverse in level 0
#guard checkG0F ⟨[], .neg .x⟩ ⟨[], [⟨[xx, 1], [xx], xx, -xx⟩]⟩
#guard checkG0F ⟨[], .pow .x 2⟩ ⟨[], [⟨[-xx ^ 2, 1], [xx], xx, xx ^ 2⟩]⟩
#guard checkG0F ⟨[], .inv .x⟩ ⟨[], [⟨[-1 / xx, 1], [xx], xx, 1 / xx⟩]⟩
#guard checkG0F ⟨[⟨.x, 2⟩], .pow (.root 0) 3⟩ ⟨[], [⟨[-xx ^ 3, 0, 1], [0, 1 / xx], xx ^ 2, xx ^ 3⟩]⟩

-- trailing zero coefficients are the same polynomial (honest; `degW` ignores them)
#guard checkG0F I1 ⟨[], [⟨[-2 * xx, 1, 0, 0], [xx], xx, 2 * xx⟩, fm]⟩

/-! ## 2. Forgeries (rule 9b) and negative controls (rule 9) -/

-- one branch class only: the product does not annihilate `E` in `A`
#guard !checkG0F I1 ⟨[], [fp]⟩
#guard !checkG0F I1 ⟨[], [fm]⟩
-- no factor at all (the empty product is `1`)
#guard !checkG0F I1 ⟨[], []⟩
-- a zero factor makes the product `0` (annihilation vacuous): refused by `deg F ≥ 1`
def fzero : Factor := ⟨[0], [xx], xx, 0⟩
#guard !checkG0F I1 ⟨[], [fp, fzero]⟩
#guard match A1 with
  | some (bs, e) => AW.isZero 2 ((([fp, fzero].map fun fa => AW.evalPoly (qsOf I1.nodes) bs 2 fa.F e)).foldl
      (AW.mul (qsOf I1.nodes) bs 2) (AW.one 2))
  | none => false
-- a nonzero constant factor: `deg F = 0`
#guard !checkParamF ⟨[1], [xx], xx, 0⟩
-- a reducible factor `w² − x²` with the parametrization of one root (`X = s`, `W = s`):
-- `F(X, W) = 0` and the coordinate hold, `deg X = 1 ≠ 2` refuses it
def fred : Factor := ⟨[-xx ^ 2, 0, 1], [xx, 0], xx, xx⟩
#guard !checkParamF fred
#guard ((fred.F.zipIdx.map fun p => subst fred.X p.1 * fred.W ^ p.2).sum) = 0
#guard evalCoord fred.coord fred.X fred.W = Lvl.x 0
-- a non-birational parametrization of `f2` (`s ↦ s²`): `F(X, W) = 0` holds; refused by the
-- coordinate (`coord = w` gives `s²`, not `s`; review L-3), and `deg X = 8 ≠ 4` as well
def f2nb : Factor := ⟨f2.F, [0, 1], (xx ^ 4 - 1) ^ 2, xx ^ 2⟩
#guard !checkParamF f2nb
#guard ((f2nb.F.zipIdx.map fun p => subst f2nb.X p.1 * f2nb.W ^ p.2).sum) = 0
-- a wrong coordinate (`s ↦ 2s`)
#guard !checkParamF ⟨f2.F, [0, 2], f2.X, f2.W⟩
-- another curve's parametrization
#guard !checkParamF ⟨f2.F, fp.coord, fp.X, fp.W⟩
-- a degenerate parametrization `X = W = 0`
#guard !checkParamF ⟨f2.F, [0, 1], 0, 0⟩
-- inverse witnesses: perturbed, missing, extra
#guard !checkG0F E3I ⟨[.p [.p [.c 0, .c 0], .p [.c (2 / (1 - xx)), .c (-1 / (1 - xx))]]], E3C.factors⟩
#guard !checkG0F E3I ⟨E3C.invs ++ [u3], E3C.factors⟩
#guard !checkG0F E3I ⟨[], E3C.factors⟩
#guard !checkG0F I2 ⟨[u3], [f2]⟩
-- nodes: index `q < 2`; a base that uses a later node; an out-of-range node in the integrand
#guard !checkG0F ⟨[⟨.x, 1⟩], .root 0⟩ ⟨[], [⟨[-xx, 1], [xx], xx, xx⟩]⟩
#guard !checkG0F ⟨[⟨.root 1, 2⟩, ⟨.x, 2⟩], .root 1⟩ ⟨[], [f2]⟩
#guard !checkG0F ⟨[⟨.x, 2⟩], .root 1⟩ ⟨[], [f2]⟩
-- inverting zero
#guard !checkG0F ⟨[], .inv (.rat 0)⟩ ⟨[], [f4]⟩
-- a non-reduced algebra (`T² = 0`): no witness inverts `T`
#guard !checkG0F ⟨[⟨.rat 0, 2⟩], .inv (.root 0)⟩ ⟨[.p [.c 0, .c 1]], [f4]⟩

-- (mutation run 1) forgeries isolating single conjuncts
-- a zero factor with a constant `X` passes everything but `deg F ≥ 1` (M8)
def fzero2 : Factor := ⟨[0], [0, 1], 0, xx⟩
#guard !checkParamF fzero2
#guard ((fzero2.F.zipIdx.map fun p => subst fzero2.X p.1 * fzero2.W ^ p.2).sum) = 0 &&
  evalCoord fzero2.coord fzero2.X fzero2.W = Lvl.x 0 && degX fzero2.X = degW fzero2.F
#guard !checkG0F I1 ⟨[], [fp, fzero2]⟩
-- a parametrization off the curve with the right coordinate and degree (M9)
def foff : Factor := ⟨[-2 * xx, 1], [xx], xx, 3 * xx⟩
#guard !checkParamF foff
#guard evalCoord foff.coord foff.X foff.W = Lvl.x 0 && degX foff.X = degW foff.F
-- a bogus inverse witness (`0`) turns `1/√(1 + √x)` into `0`, which `F = w` would certify (M14)
#guard !checkG0F E3I ⟨[.c 0], [f4]⟩
#guard checkParamF f4

-- the run's refusals
#guard (runG0F (fun _ => none) I1).tag == "refused:noCertificate"
#guard (runG0F (fun _ => some ⟨[], [fp]⟩) I1).tag == "refused:certificateRejected"

/-! ## 3. Statement-level control (ADR 0028 H-1's lesson): the source equation pins `ρ`

For `F = w² − x` (`√x`), `X = s²`, `W = s`, the deck map `σ : s ↦ −s` fixes `X` and negates `W`.
Without the source equation `ρ(W) = E`, the meaning's `∃ ρ` admits `ρ ∘ σ` as well as `ρ`, so it
would hold for a certificate read on the other branch; with it, `ρ` is unique (S4, S8). -/

def fSq : Factor := ⟨[-xx, 0, 1], [0, 1], xx ^ 2, xx⟩
def sig : Lvl 0 := -Lvl.x 0
#guard checkParamF fSq
#guard subst sig fSq.X = fSq.X
#guard subst sig fSq.W = -fSq.W
#guard 1 ≤ degX sig

/-- **Control.** Any `ρ` with `ρ(X) = x` gives a second one, `ρ ∘ σ`, with the same `X`-value and
the opposite `W`-value: the `∃ ρ` of a meaning without the source equation is not pinned. -/
theorem ctl_two_rhos {L : Type} [Field L] (ρ : Lvl 0 →+* L) (hd : 1 ≤ degX sig)
    (hX : subst sig fSq.X = fSq.X) (hW : subst sig fSq.W = -fSq.W) :
    (ρ.comp (substHom sig hd)) fSq.X = ρ fSq.X ∧ (ρ.comp (substHom sig hd)) fSq.W = -ρ fSq.W := by
  refine ⟨?_, ?_⟩
  · rw [RingHom.comp_apply, substHom_apply, hX]
  · rw [RingHom.comp_apply, substHom_apply, hW, map_neg]

/-! ## 5. The v1 review's extra tests (L-4; its `ctl/Extra.lean`) -/

-- honest: an exact inverse at level 1 (`√x / x`), the path mutant R8 breaks
def J1 : G0FInput := ⟨[⟨.x, 2⟩], .mul (.root 0) (.inv .x)⟩
def g1 : Factor := ⟨[-1 / xx, 0, 1], [0, 1], 1 / xx ^ 2, xx⟩
#guard checkParamF g1
#guard checkG0F J1 ⟨[], [g1]⟩
-- honest: `√(x²)`, two classes `±x`; one class, or the same factor twice, refused
def J2 : G0FInput := ⟨[⟨.pow .x 2, 2⟩], .root 0⟩
def hp : Factor := ⟨[-xx, 1], [xx], xx, xx⟩
def hm : Factor := ⟨[xx, 1], [xx], xx, -xx⟩
#guard checkG0F J2 ⟨[], [hp, hm]⟩
#guard !checkG0F J2 ⟨[], [hp]⟩
#guard !checkG0F J2 ⟨[], [hp, hp]⟩
-- forgery: inverting a zero divisor (`1/(√1 − 1)`; zero in the realization `r = 1`)
def J3 : G0FInput := ⟨[⟨.rat 1, 2⟩], .inv (.add (.root 0) (.rat (-1)))⟩
#guard !checkG0F J3 ⟨[.p [.c (1/2), .c (1/2)]], [⟨[0, 1], [xx], xx, 0⟩]⟩
#guard !checkG0F J3 ⟨[.p [.c (-1/2), .c (1/2)]], [⟨[0, 1], [xx], xx, 0⟩]⟩
-- honest: a sign-flipped parametrization of the right class (`W = −s`, `coord = −w`)
def J4 : G0FInput := ⟨[⟨.x, 2⟩], .root 0⟩
#guard checkG0F J4 ⟨[], [⟨[-xx, 0, 1], [0, -1], xx ^ 2, -xx⟩]⟩
-- forgery: the right `F`, the coordinate of the other sign (`coord = −w` with `W = s`)
#guard !checkG0F J4 ⟨[], [⟨[-xx, 0, 1], [0, -1], xx ^ 2, xx⟩]⟩

end Risch.G0F.Tests
