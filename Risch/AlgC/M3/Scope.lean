import Risch.AlgC.M2.RB.Answer
import Risch.G5.Defs

/-!
# ADR 0060 stage S1: milestone 3's class K1, its scope and the `S·Qⁿ` normalization

Signed off with ADR 0060 v3 (2026-12-02), Appendix A part 1, verbatim:
* M3-D1 `kumGenus`, M3-D2 `kumSqf`: the curves;
* M3-D3 `normSQ`, M3-D3b `normC`, M3-D3c `normIn`, M3-D3d `kumIn`, M3-D4 `S3`: the normalization and
  the scope;
* M3-D5 `toYE`, M3-D5b `mapAns`: answers on `normIn inp` read back on `inp`;
* M3-S0 `kumGenus_eq_supGenus`, M3-S0b `kumSqf_of_superM1`.

**Cyclic-specific** (ADR 0060 §11): all of this is the class's own definition (`yⁿ = T`); class P
defines its own.
-/

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open scoped Differential

/-- **M3-D1. The genus of `yⁿ = T`, `T` squarefree of degree `d`** (Riemann–Hurwitz: `d` points of
index `n`, and `gcd(n, d)` places at infinity of index `n / gcd(n, d)`). -/
def kumGenus (n d : ℕ) : ℕ := ((n - 1) * (d - 1) + 1 - Nat.gcd n d) / 2

/-- **M3-D2. K1's curves:** `yⁿ = T`, `T` squarefree, genus `≥ 1` (`superM1` without
`gcd(n, deg T) = 1`). -/
def kumSqf (C : Curve) : Bool :=
  match superF C with
  | some T => sqfreeQ T && decide (1 ≤ kumGenus C.n T.natDegree)
  | none => false

/-- **M3-D3. The `S·Qⁿ` split of `T`:** with Yun's `T = c·A₁·A₂²⋯Aₘᵐ` (`Risch.Poly.yun`, monic
`Aₖ`), `S = c·Π_{k ≡ 1 (n)} Aₖ` and `Q = Π Aₖ^{⌊k/n⌋}`, when every `k mod n` is `0` or `1`; otherwise
`none` (exponent patterns such as `T₁T₂²` for `n = 3`, class K2, out of scope). Yun's trivial
factors (`Aₖ = 1`, an absent multiplicity) are ignored (draft guard `T₂·L⁴`, `n = 3`). -/
def normSQ (n : ℕ) (T : PQ) : Option (PQ × PQ) :=
  let l := Risch.Poly.yun T
  if (List.range l.length).all (fun i => (i + 1) % n ≤ 1 || l.getD i 1 == 1) then
    some (pC T.leadingCoeff *
        ((List.range l.length).map fun i => if (i + 1) % n = 1 then l.getD i 1 else 1).prod,
      ((List.range l.length).map fun i => l.getD i 1 ^ ((i + 1) / n)).prod)
  else none

/-- `yⁿ = S` as a curve. -/
def supC (n : ℕ) (S : PQ) : Curve := ⟨n, -S :: List.replicate (n - 1) 0⟩

/-- **M3-D3b.** The normalized curve `wⁿ = S` and `Q` (`y = Q·w`). -/
def normC (C : Curve) : Option (Curve × PQ) :=
  match superF C with
  | some T => (normSQ C.n T).map fun sq => (supC C.n sq.1, sq.2)
  | none => none

/-- **M3-D3c. The normalized input:** `Σ numᵢ yⁱ / den = Σ (numᵢ·Qⁱ) wⁱ / den`. -/
def normIn (inp : AlgInput) : AlgInput :=
  match normC inp.C with
  | some (C', Q) => ⟨C', (List.range inp.num.length).map fun i => inp.num.getD i 0 * Q ^ i, inp.den⟩
  | none => inp

/-- **M3-D3d.** The curve normalizes to a K1 curve. -/
def kumIn (C : Curve) : Bool :=
  match normC C with
  | some (C', _) => kumSqf C'
  | none => false

/-- **M3-D4. Milestone 3's scope `S₃`** (R1: a predicate on the input alone). -/
def S3 (inp : AlgInput) : Prop := kumIn inp.C = true ∧ inp.den ≠ 0

/-! ## Answers on the normalized input, read back -/

/-- A polynomial in `x` over `ℚ[z]` (coefficient list) times `Q ∈ ℚ[x]`. -/
def xmulQ (a : List PQ) (Q : PQ) : List PQ :=
  (List.range (a.length + Q.natDegree)).map fun m =>
    ((List.range (m + 1)).map fun j => a.getD j 0 * pC (Q.coeff (m - j))).sum

/-- **M3-D5. `w ↦ y/Q` on an element:** `Σ aₖ wᵏ / δ = Σ aₖ Q^{M−k} yᵏ / (δ·Q^M)`, `M = len − 1`. -/
def toYE (Q : PQ) (a : AElt) : AElt :=
  let M := a.num.length - 1
  ⟨(List.range a.num.length).map fun k => xmulQ (a.num.getD k []) (Q ^ (M - k)), xmulQ a.den (Q ^ M)⟩

/-- **M3-D5b. Answers on `normIn inp` as answers on `inp`.** -/
def mapAns (inp : AlgInput) (Q : PQ) : AlgResult2 (normIn inp) → AlgResult2 inp
  | .integral a => .integral ⟨toYE Q a.v, a.blocks.map fun b => (b.1, b.2.map fun cu => (cu.1, toYE Q cu.2))⟩
  | .notElementary => .notElementary
  | .refused w => .refused w

/-! ## Statements -/

/-- **M3-S0. On `gcd(n, d) = 1` the genus is G5's.** -/
theorem kumGenus_eq_supGenus (n d : ℕ) (h : Nat.gcd n d = 1) : kumGenus n d = supGenus n d := by
  simp [kumGenus, supGenus, h]

/-- **M3-S0b. `superM1` curves are K1 curves, unnormalized.** -/
theorem kumSqf_of_superM1 (C : Curve) (h : superM1 C = true) : kumSqf C = true := by
  unfold superM1 inScope5 at h
  unfold kumSqf
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hge⟩, hsq⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsq, by rw [kumGenus_eq_supGenus _ _ hg]; exact hge⟩

end Risch.AlgC.M3
