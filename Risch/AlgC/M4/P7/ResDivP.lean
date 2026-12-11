import Risch.AlgC.M4.P7.PrimeAuxP
import Risch.AlgC.M4.P6.SupportP
import Risch.AlgC.M4.P4.S1
import Risch.AlgC.M2.RB.Run2

/-!
# ADR 0062 P7-D2 (D): the residue divisor on class P (`resDivP`; §2.28.22, amended §2.28.25)

`resDivP F S inp N = (m, s, mD)`, all computed from `inp` (rule 9c):
- `s = supportP F S inp N` (P6-D3);
- at a finite witness `w`, the reading `resReadFinP inp w`: the constant coefficient of `a(α_w, y₀_w) mod μ_w`, with
  `a = aCoords` (P4's `a(x, y) = G·t mod V`), times `e_w`;
- at a witness at infinity, `resReadInfP inp w`: the constant coefficient of `ρ(y₀_w) mod μ_w` (P4's `ρ`);
- `m` is the common denominator of all readings, and `mD` is `m` times each.
The readings use only `α_w`, `ys₀_w`, `μ_w`, `e_w`, which do not depend on the precision `N`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3
  Risch.AlgC.M4.P4 Risch.AlgC.M4.P6

variable {W : Type} [Inhabited W]

/-- `a(x, y)` as a list in `y` over `ℚ[x]` (P4's `aCoords` for the run's Hermite data). -/
def aListP (inp : AlgInput) : List PQ := aCoords inp.C.n (hermP inp.C (gP inp)).r (hermP inp.C (gP inp)).t

/-- `ρ(Y)` as a list in `Y` with constant coefficients in `x`. -/
def rhoListP (inp : AlgInput) : List PQ :=
  (List.range ((rhoP inp.C (hermP inp.C (gP inp)).r).natDegree + 1)).map fun k =>
    pC ((rhoP inp.C (hermP inp.C (gP inp)).r).coeff k)

/-- The reading at a finite witness: the constant coefficient of `a(α_w, y₀_w) mod μ_w`. -/
def resReadFinP (inp : AlgInput) (w : PlaceWK ℚ W) : ℚ :=
  ((evalPtK (aListP inp) w.α (lget w.ys 0)).modByMonic w.μ).coeff 0

/-- The reading at a witness at infinity: the constant coefficient of `ρ(y₀_w) mod μ_w`. -/
def resReadInfP (inp : AlgInput) (w : PlaceWK ℚ W) : ℚ :=
  ((evalPtK (rhoListP inp) w.α (lget w.ys 0)).modByMonic w.μ).coeff 0

/-- **P7-D2 `resDivP`.** -/
def resDivP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) : ℕ × WSuppK ℚ W × Mults :=
  let s := supportP F S inp N
  let qs : List (List ℚ) := s.fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w
  let qi : List ℚ := s.inf.places.map (resReadInfP inp)
  let m := denLcmL (qs.flatten ++ qi)
  (m, s, ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), qi.map fun q : ℚ => (q * (m : ℚ)).num⟩)

section Basic

variable (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ)

lemma resDivP_m : 1 ≤ (resDivP F S inp N).1 := denLcmL_pos _

lemma resDivP_s : (resDivP F S inp N).2.1 = supportP F S inp N := rfl

theorem checkMults_resDivP : Risch.GC.K.checkMults (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 = true := by
  simp only [resDivP, Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map,
    and_true, true_and]
  intro fm hfm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp [List.getElem_zip]

end Basic

end Risch.AlgC.M4.P7
