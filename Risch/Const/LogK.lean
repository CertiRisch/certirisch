import Risch.Const.Lawful
import Risch.Run.S14

/-!
# ADR 0039 D5, D6a, D6b: root sums, contributions and the certificate over a constant field `K₀`

D5 (`RootSumC`, `rootOkC`) and D6a–D6b signed off by the lead (ADR 0039 Part 1 2026-11-17, Part 2
2026-11-18; Appendices A and C). Each is today's `ℚ` definition with `ℚ ↦ K₀` and the cast
`Rat.castHom` replaced by an embedding `ι : K₀ →+* K`; the conservativity lemmas (`rootOkC_ofQ`,
`psListK_ofQ`, `powerSumsK_ofQ`, `contribK_ofQ`, `checkTowerIntegralK_ofQ`) show the `ℚ` instance is
today's code.
-/

namespace Risch.S2

open Risch Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## D5: the log part's residue over the constant field `K₀` -/

/-- **D5.** A root sum over `K₀`. -/
structure RootSumC (K₀ K : Type*) [Field K₀] [Field K] where
  R : Poly K₀
  S : Poly K
  u : Poly K₀
  v : Poly K₀
  A : Poly K
  B : K
  Q : Poly K
  e : K₀
  g : Poly K
  H : Poly K

/-- The `ℚ` instance. -/
def RootSumC.ofQ {K : Type*} [Field K] (rs : RootSumG K) : RootSumC ℚ K :=
  ⟨rs.R, rs.S, rs.u, rs.v, rs.A, rs.B, rs.Q, rs.e, rs.g, rs.H⟩

section RootC
variable {K₀ : Type*} [Field K₀] [DecidableEq K₀]
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **D5.** The per-root-sum check over `K₀` (`rootOkG` with `ℚ ↦ K₀`, `Rat.castHom ↦ ι`). -/
def rootOkC (ι : K₀ →+* K) (rs : RootSumC K₀ K) : Bool :=
  decide (rs.R ≠ 0) && decide (1 ≤ rs.R.natDegree) && decide (rs.R.eval 0 ≠ 0) &&
  decide (rs.u * rs.R + rs.v * CompPoly.CPolynomial.derivative rs.R = 1) &&
  decide (rs.B ≠ 0) && decide (rs.e ≠ 0) &&
  decide (rs.g = 0 ∨ rs.g.natDegree < rs.R.natDegree) &&
  decide (rs.S * rs.A - CompPoly.CPolynomial.C rs.B =
    CompPoly.CPolynomial.mapRingHom ι rs.R * rs.Q) &&
  decide (CompPoly.CPolynomial.C (ι rs.e) * CompPoly.CPolynomial.X * dz rs.S * rs.A =
    rs.g + CompPoly.CPolynomial.mapRingHom ι rs.R * rs.H)

/-- **S6 (proved; conservativity).** At `K₀ = ℚ` the check is today's `rootOkG`. -/
theorem rootOkC_ofQ (rs : RootSumG K) : rootOkC (Rat.castHom K) (RootSumC.ofQ rs) = rootOkG rs :=
  rfl

end RootC

/-! ## D6a. Power sums and root-sum contributions over `K₀` (`psList`/`contribG` are over `ℚ`) -/

section PS
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

/-- One Newton step over `K₀` (`psNext` with `ℚ ↦ K₀`). -/
def psNextK (e : ℕ → K₀) (n k : ℕ) (ps : List K₀) : K₀ :=
  if k = 0 then (n : K₀) else
    (-1) ^ (k + 1) * k * e k -
      ∑ i ∈ Finset.range (k + 1), if 0 < i ∧ i < k then (-1) ^ i * e i * ps.getD (k - i) 0 else 0

/-- The first `k` power sums over `K₀`. -/
def psListK (e : ℕ → K₀) (n : ℕ) : ℕ → List K₀
  | 0 => []
  | k + 1 => psListK e n k ++ [psNextK e n k (psListK e n k)]

/-- `eᵢ` over `K₀`. -/
def esymmK (r : Poly K₀) (i : ℕ) : K₀ :=
  if i ≤ r.natDegree then (-1) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff else 0

/-- The power sums `p₀ … p_{n−1}` of `R ∈ K₀[z]`. -/
def powerSumsK (r : Poly K₀) : List K₀ := psListK (esymmK r) r.natDegree r.natDegree

/-- **(proved; conservativity)** `psListK` at `K₀ = ℚ` is `psList`. -/
theorem psListK_ofQ (e : ℕ → ℚ) (n : ℕ) : ∀ k, psListK e n k = psList e n k
  | 0 => rfl
  | k + 1 => by
    simp only [psListK, psList, psListK_ofQ e n k]
    rfl

/-- **(proved; conservativity)** `powerSumsK` at `ℚ` is `powerSumsC`. -/
theorem powerSumsK_ofQ (r : Poly ℚ) : powerSumsK r = powerSumsC r := by
  unfold powerSumsK powerSumsC
  rw [psListK_ofQ]
  rfl

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **D6a.** A root sum's contribution `(Σⱼ pⱼ·gⱼ)/(e·B)` over `K₀` (`contribG` with `ℚ ↦ K₀`). -/
def contribK (ι : K₀ →+* K) (rs : RootSumC K₀ K) : K :=
  (∑ j ∈ Finset.range rs.R.natDegree, ι ((powerSumsK rs.R).getD j 0) * rs.g.coeff j) /
    (ι rs.e * rs.B)

/-- **(proved; conservativity)** at `K₀ = ℚ` the contribution is `contribG`'s. -/
theorem contribK_ofQ [Differential K] (rs : RootSumG K) :
    contribK (Rat.castHom K) (RootSumC.ofQ rs) = contribG rs := by
  simp only [contribK, contribG, RootSumC.ofQ, powerSumsK_ofQ, eq_ratCast]

/-- A root sum mapped along a ring hom of the level (as `RootSumG.map`). -/
def RootSumC.map {K' : Type} [Field K'] [DecidableEq K'] (φ : K →+* K') (rs : RootSumC K₀ K) :
    RootSumC K₀ K' :=
  ⟨rs.R, CompPoly.CPolynomial.mapRingHom φ rs.S, rs.u, rs.v,
    CompPoly.CPolynomial.mapRingHom φ rs.A, φ rs.B, CompPoly.CPolynomial.mapRingHom φ rs.Q, rs.e,
    CompPoly.CPolynomial.mapRingHom φ rs.g, CompPoly.CPolynomial.mapRingHom φ rs.H⟩

/-- **(proved)** `ofQ` commutes with `map`. -/
theorem RootSumC.ofQ_map {K' : Type} [Field K'] [DecidableEq K'] (φ : K →+* K') (rs : RootSumG K) :
    RootSumC.ofQ (RootSumG.map φ rs) = (RootSumC.ofQ rs).map φ := rfl

end PS

/-! ## D6b. The certificate over `K₀` and its check (S14′ with `ℚ ↦ K₀`, `(q : Lvl n) ↦ LvlK.cst n c`) -/

section Cert
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **D6b.** `v`, logs `(cᵢ, uᵢ)` with `cᵢ ∈ K₀`, root sums over `K₀`. -/
structure TowerIntegralCertK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) where
  v : LvlK K₀ n
  logs : List (K₀ × LvlK K₀ n)
  roots : List (RootSumC K₀ (LvlK K₀ n))

/-- **D6b. The check** (computable): `f = Dv + Σ cᵢ·Duᵢ/uᵢ + Σ contributions`, every `cᵢ, uᵢ ≠ 0`,
every root sum passing `rootOkC` with `ι := LvlK.cst n`. -/
def checkTowerIntegralK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (c : TowerIntegralCertK T f) :
    Bool :=
  letI : Differential (LvlK K₀ n) := ⟨T.D⟩
  c.logs.all (fun cu => decide (cu.1 ≠ 0) && decide (cu.2 ≠ 0)) &&
  c.roots.all (rootOkC (LvlK.cst n)) &&
  decide (f = T.D c.v + (c.logs.map fun cu => LvlK.cst n cu.1 * (T.D cu.2 / cu.2)).sum +
    (c.roots.map (contribK (LvlK.cst n))).sum)

/-- The `ℚ` certificate as one over `K₀ = ℚ`. -/
def _root_.Risch.TowerIntegralCert.toK {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) :
    TowerIntegralCertK T f :=
  ⟨c.v, c.logs, c.roots.map RootSumC.ofQ⟩

theorem cst_eq_cast : ∀ (n : ℕ) (q : ℚ), LvlK.cst (K := ℚ) n q = (q : Lvl n) :=
  fun n q => eq_ratCast (LvlK.cst (K := ℚ) n) q

theorem cst_eq_castHom (n : ℕ) : LvlK.cst (K := ℚ) n = Rat.castHom (Lvl n) :=
  RingHom.ext fun q => cst_eq_cast n q

/-- **(proved; conservativity, trigger 3)** at `K₀ = ℚ` the check is today's `checkTowerIntegral`. -/
theorem checkTowerIntegralK_ofQ {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) :
    checkTowerIntegralK T f c.toK = checkTowerIntegral T f c := by
  unfold checkTowerIntegralK checkTowerIntegral TowerIntegralCert.toK
  simp only [cst_eq_castHom, List.all_map, List.map_map, Function.comp_def, Rat.coe_castHom]
  have h2 : ∀ rs : RootSumG (Lvl n),
      (letI : Differential (Lvl n) := ⟨T.D⟩; contribK (Rat.castHom (Lvl n)) (RootSumC.ofQ rs)) =
        contrib T rs := fun rs => by
    let _ : Differential (Lvl n) := ⟨T.D⟩
    exact contribK_ofQ rs
  simp only [h2]
  rfl

end Cert


end Risch.S2
