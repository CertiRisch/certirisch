import Risch

/-!
# ADR 0007 K1-B / K1-H restated on option 2: machine-checked controls

`risch_ne_unknown` is proved (`Risch/QLog/Headline.lean`). These checks show that the components
are not vacuous and that their hypotheses are needed (ADR 0007, "B1–B3 and the headline restated
on option 2" and the B2 stage statements; drafts `~/scratch/k1b/Draft.lean`, `B2Controls.lean`).

* **The gap is closed** (Appendix H's `GapCheck`, flipped by option 2): `fastRationalRoots` finds
  both residues `1` and `1 + P` (`P` the product of the primes below 2000), `restQ` is constant
  (K1-B0's instance), and integrating `α_P` one level down gives a root-free certificate (K1-B2's
  instance). `b1At 1 T1 1 α_P` itself is `yes 0` by K1-B3 but is not evaluated here: B1 builds
  `(t − 2)^(1 + P)` (`notes/p14-slow-inputs.md`, factored-witness follow-up). Residues `1` and `7`:
  B1 and `combFam` answer `yes 0`.
* **Hypotheses are needed:** K1-B0 without rational roots (`z² − 2`: rest of degree 2); K1-B2
  without ℚ-log form (`1/(x² − 2)`: a root sum); K1-B3 without ℚ-log form (`1/(x² + 1)`:
  `undecided`); B2-R3 without ℚ-log form (the base stage on `1/(x² − 2)`: a root sum); B2-D
  without `hη` (`laurent_coeff0_needs_hη`, proved).
* **Honest inputs** on the base stage: residues `1` and `1 + P`, `0`, a derivative (`−1/x²`, a
  repeated factor) and a polynomial emit no root sum.
-/

namespace Risch.Test.QLogHeadline

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1 Risch.QLog CompPoly.CPolynomial
open scoped Differential

def P : ℤ := ((List.range 2000).filter Nat.Prime).foldl (fun a p => a * (p : ℤ)) 1
def T1 : Tower 1 := Tower.base.snoc (.exp (Lvl.x 0))
def t : Lvl 1 := Lvl.t 0
/-- `α_g = D(t − 1)/(t − 1) + (1 + g)·D(t − 2)/(t − 2)` in `ℚ(x)(eˣ)`: ℚ-log form, `= 0·1 + Dz/z`. -/
def α (g : ℤ) : Lvl 1 := t / (t - 1) + ((1 + g : ℤ) : Lvl 1) * t / (t - 2)

def ans {j : ℕ} : ExpLogDerivAns (Lvl j) → String
  | .yes m _ => s!"yes {m}" | .no => "no" | .undecided => "undecided"
def roots {j : ℕ} {T : Tower j} {f : Lvl j} : IntOut T f → Option ℕ
  | .int c => some c.roots.length | _ => none

-- K1-B0's instance: both residues found, `restQ` constant
#guard Poly.fastRationalRoots ((X - C 1) * (X - C ((1 + P : ℤ) : ℚ))) == [1, ((1 + P : ℤ) : ℚ)]
#guard (Run.restQ (Run.sqfreeQ ((X - C 1) * (X - C ((1 + P : ℤ) : ℚ))))).natDegree == 0
-- K1-B0 needs its hypothesis: an irrational residue pair leaves a non-constant rest
#guard (Run.restQ (Run.sqfreeQ (X ^ 2 - C 2 : Poly ℚ))).natDegree == 2
-- K1-B2's instance (`j = 1`, `α_P`): root-free (one root sum before option 2)
#guard roots (integrateWith (b1Below 1) T1 (α P)) == some 0
-- K1-B3's instance with residues 1 and 7
#guard ans (b1At 1 T1 1 (α 6)) == "yes 0"
#guard ans (combFam T1 1 (α 6)) == "yes 0"
-- K1-B3 needs ℚ-log form: `1/(x² + 1)` (residues ±i/2) stays undecided
#guard ans (b1At 0 Tower.base 1 (1 / (Lvl.x 0 ^ 2 + 1))) == "undecided"
-- K1-B2 needs ℚ-log form: `1/(x² − 2)` (residues ±1/(2√2)) still gets a root sum
#guard roots (integrateWith (b1Below 0) Tower.base (1 / (Lvl.x 0 ^ 2 - 2))) == some 1

/-- **B2-D needs `hη`** (machine-checked): over `ℚ(x)` with `η₀ = 1/(x² − 2)` (not of ℚ-log
form), the Laurent polynomial `η₀ = Dt/t` has ℚ-log form in `ℚ(x)(t)`, but its `t⁰`
coefficient `η₀` has not (`not_qlog_irrational`). -/
theorem laurent_coeff0_needs_hη :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ ∀ (η₀ : Lvl 0) (s : Finset ℤ) (a : ℤ → Lvl 0), (0 : ℤ) ∉ s →
      (letI : Differential (Frac (Lvl 0)) := ⟨Frac.derivation (C η₀ * X)⟩;
        IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i)) → IsQLogForm (a 0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  intro H
  set η₀ : Lvl 0 := 1 / (Lvl.x 0 ^ 2 - 2)
  apply not_qlog_irrational
  refine H η₀ ∅ (fun _ => η₀) (by simp) ?_
  let _ : Differential (Frac (Lvl 0)) := ⟨Frac.derivation (C η₀ * X)⟩
  refine ⟨0, [(1, Frac.X)], by simpa using Frac.X_ne_zero, ?_⟩
  show _ = Frac.derivation (C η₀ * X) 0 + _
  simp only [insert_empty_eq, Finset.sum_singleton, zpow_zero, mul_one, map_zero, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_one, one_mul]
  rw [Frac.derivation_X_of_C_mul_X, mul_div_assoc, div_self Frac.X_ne_zero, mul_one]

/-! Honest-input and hypothesis controls on the run's base level (`baseRun`: `logStage` with
`K = ℚ`, `Dx = 1`; B2-R3). -/
def nRoots (f : Frac ℚ) : Option ℕ :=
  match baseRun f with
  | .int _ _ roots => some roots.length
  | _ => none
def x : Frac ℚ := Frac.X
-- B2-R3's instance: residues 1 and 1 + P (ℚ-log form): no root sum (option 2)
#guard nRoots (1 / (x - 1) + ((1 + P : ℤ) : Frac ℚ) / (x - 2)) == some 0
-- B2-R3 needs ℚ-log form: `1/(x² − 2)`: one root sum
#guard nRoots (1 / (x ^ 2 - 2)) == some 1
-- degenerate inputs: `0`, a derivative with a repeated factor, a polynomial
#guard nRoots 0 == some 0
#guard nRoots (-1 / x ^ 2) == some 0
#guard nRoots (x ^ 3 + 1) == some 0

end Risch.Test.QLogHeadline
