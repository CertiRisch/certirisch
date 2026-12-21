import Risch.C7b.Defs

/-!
# ADR 0065 C7b: the front end's statements (S1, S2, S2c)

Statements signed off as draft v1.1 (ADR 0065 §28.41, §28.42), copied verbatim from
`~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean`.
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

section Statements

variable {L : Type} [Field L] [Differential L]

local notation "τ" => CPolynomial.toPoly

/-- **C7b-S1 (grouping and scope).** `toXYm`'s radicals are pairwise distinct (base, kind) pairs (so two radical
nodes with the same base are one radical; a real cube root `cbrtE u` is one radical of index 3, kind cube), at
least two; each index is the lcm of its nodes' denominators and `≥ 2`; every
radical node with `c ∉ ℤ` belongs to the radical of its base; each radicand is free of `exp`/`log`, computes to its
value `aᵢ ∈ ℚ(x)`, and is not constant. -/
theorem toXYm_groups {e : Expr} {p : XYMProblem} (hp : toXYm e = some p) :
    (List.zip p.bases p.cube).Nodup ∧ p.cube.length = p.bases.length ∧ p.n.length = p.bases.length ∧
    p.a.length = p.bases.length ∧ 2 ≤ p.bases.length ∧
    (∀ i (hi : i < p.bases.length),
      (p.cube.getD i false = true → p.n.getD i 0 = 3 ∧ cbrtE p.bases[i] ∈ e.subterms) ∧
      (p.cube.getD i false = false →
        p.n.getD i 0 = ((e.subterms.filterMap fun s => match radNode? s with
          | some (c, b) =>
            if b = p.bases[i] ∧ c.den ≠ 1 ∧ (cubeNode? (cubeBases e) c b).isNone then some c.den else none
          | none => none).foldl Nat.lcm 1)) ∧
      2 ≤ p.n.getD i 0 ∧
      (p.bases[i].subterms.any isExpLog) = false ∧
      toLvl0 (some (Lvl.x 0)) (fun _ => none) p.bases[i] = some (p.a.getD i 0) ∧
      isConstQ (p.a.getD i 0) = false) ∧
    (∀ s ∈ e.subterms, ∀ c b, radNode? s = some (c, b) → c.den ≠ 1 → (cubeNode? (cubeBases e) c b).isNone →
      ∃ i < p.bases.length, p.bases[i]? = some b ∧ p.cube.getD i false = false) ∧
    (∀ u, cbrtE u ∈ e.subterms → ∃ i < p.bases.length, p.bases[i]? = some u ∧ p.cube.getD i false = true) := by
  sorry

/-- **C7b-S2 (`toXYm`'s semantics; the analogue of `toXY_g0_def`).** Under definedness: radicals
`rᵢ = E(Lg(bᵢ)/nᵢ)` (the user's roots), and for a cube radical `rᵢ = u·E(−⅓·Lg(u²))` (main's lowering of `∛u`; the
real cube root in the real reading, `cube_real`) with `rᵢ ≠ 0`, `rᵢ^nᵢ = aᵢ(X)`; the steps' laws; the source's value is `e`'s;
the generated fields agree; the source is defined. -/
theorem toXYm_def [CharZero L] (e : Expr) (p : XYMProblem) (hp : toXYm e = some p) (S : ExpLog L) (X : L)
    (hdef : e.Defined S X) :
    ∃ (r θ : ℕ → L),
      (∀ i < p.n.length, p.cube.getD i false = false →
        r i = S.E ((((p.n.getD i 1 : ℚ)⁻¹ : ℚ) : L) * S.Lg ((p.bases.getD i .x).eval S X))) ∧
      (∀ i < p.n.length, p.cube.getD i false = true →
        r i = (p.bases.getD i .x).eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg (((p.bases.getD i .x).eval S X) ^ 2))) ∧
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) ∧
      (∀ i < p.n.length, r i ≠ 0) ∧
      (∀ (i : ℕ) (st : MStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X r θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X r θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X r θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X r θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length))) ∧
      (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) ∧
      MDef X r θ p.src.f := by
  sorry

/-- **C7b-S2c (which realization `∛` nodes get).** In the reals, where `u ≠ 0`, the cube radical's value
`u·exp(−⅓·log(u²))` is the real cube root `sign u·|u|^(1/3)`, and its cube is `u`. -/
theorem cube_real (u : ℝ) (hu : u ≠ 0) :
    u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2)) = (SignType.sign u : ℝ) * |u| ^ ((1 : ℝ) / 3) ∧
      (u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2))) ^ 3 = u := by
  sorry

end Statements

end Risch.C7b
