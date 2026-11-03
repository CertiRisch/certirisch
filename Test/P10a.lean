import Risch

/-!
# P10a tests (ADR 0005 P10a; checklist items 2–3, review L-6)

* **IPP step, executed** over `k = ℚ(x)`, `t = log x` (`Dt = 1/x`), with P4's executable `polyDM`:
  - `∫ log x`: `lc p = 1 = Dx`, witness `(b, c) = (x, 0)`: `q₀ = x·t`, and `p − Dq₀ = −1` has
    degree `0 < 1` (`ipp_next`);
  - `∫ (log x)²`: witness `(x, 0)`, `p − Dq₀ = −2t`, degree `1 < 2`;
  - **degenerate witness** `(b, c) = (0, 0)` on `∫ log x` (honest `b = x`): the IPP check
    `lc p = Db + c·Dt` rejects it, and the degree does not drop.
* **Honest-input controls for `ipp_no`**: on `∫ log x` and `∫ (log x)²` the hypothesis "no
  `(b, c)`" is false (a witness is exhibited and proved), so `ipp_no` does not fire.
* **`exists_W`'s hypothesis `hA` is load-bearing**: for the non-constant `A = (1  x)` over `ℚ(x)`
  and `vec = (0, 1)`, `vec` vanishes on every constant kernel vector, yet no `W` exists.
* **Array versions vs P6's** on small inputs (`#guard`s comparing the two, beyond the agreement
  theorems).
-/

namespace Risch.P10aTest

open Risch Risch.Linear CompPoly
open scoped Differential

/-! ## The IPP step, executed -/

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

abbrev k := Frac ℚ

def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body

def x : k := Frac.X
def P (l : List k) : Poly k := CPolynomial.ofArray l.toArray
/-- `Dt = 1/x` (`t = log x`). -/
def η₀ : k := 1 / x
def ηlog : Poly k := P [η₀]

/-- The IPP check on a witness: `lc p = Db + c·Dt`, `c′ = 0`. -/
def ippCheck (p : Poly k) (b c : k) : Bool :=
  withDx (p.leadingCoeff == b′ + c * η₀ && c′ == 0)

/-- `p − D q₀` with `q₀ = c/(m+1)·t^{m+1} + b·t^m`. -/
def ippNext (p : Poly k) (b c : k) : Poly k :=
  let m := p.natDegree
  withDx (p - Poly.polyDM ηlog (CPolynomial.C (c / (m + 1)) * CPolynomial.X ^ (m + 1) +
    CPolynomial.C b * CPolynomial.X ^ m))

-- `∫ log x`: `p = t`
#guard ippCheck (P [0, 1]) x 0
#guard ippNext (P [0, 1]) x 0 == P [-1]
#guard (ippNext (P [0, 1]) x 0).natDegree < 1
-- `∫ (log x)²`: `p = t²`
#guard ippCheck (P [0, 0, 1]) x 0
#guard ippNext (P [0, 0, 1]) x 0 == P [0, -2]
-- `deg p = 0` (`ipp_next` without `hm`): `p = 1`, witness `(x, 0)`, `q₀ = x`, `p − Dq₀ = 0`
#guard ippCheck (P [1]) x 0
#guard ippNext (P [1]) x 0 == 0
-- degenerate witness `(0, 0)` on `∫ log x`: rejected, and no reduction
#guard !ippCheck (P [0, 1]) 0 0
#guard (ippNext (P [0, 1]) 0 0).natDegree == 1
-- a non-constant `c` is rejected too
#guard !ippCheck (P [0, 1]) 0 x

/-! ## Honest-input controls for `ipp_no` (proved, over `Lvl 0 = ℚ(x)`) -/

/-- `∫ log x`: `lc p = 1 = D(x) + 0·Dt`, so `ipp_no`'s hypothesis fails. -/
theorem ipp_no_not_fire_log :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ∃ b c : Lvl 0, c′ = 0 ∧ (1 : Lvl 0) = b′ + c * (1 / Lvl.x 0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  refine ⟨Lvl.x 0, 0, Derivation.map_zero _, ?_⟩
  rw [zero_mul, add_zero]
  exact Tower.D_base_x.symm

/-! ## `exists_W`: the constancy hypothesis is load-bearing -/

/-- Over `ℚ(x)`, `A = (1  x)` is not constant. Every constant kernel vector is `0`, so
`vec = (0, 1)` vanishes on it; but `W·1 = 0`, `W·x = 1` has no solution. -/
theorem exists_W_needs_hA :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    (∀ c : Fin 2 → Lvl 0, Rde.IsConstVec c →
        (∀ _l : Fin 1, ∑ j, (![1, Lvl.x 0] : Fin 2 → Lvl 0) j * c j = 0) →
        ∑ j, (![0, 1] : Fin 2 → Lvl 0) j * c j = 0) ∧
      ¬ ∃ W : Fin 1 → Lvl 0, ∀ j, ∑ l, W l * (![1, Lvl.x 0] : Fin 2 → Lvl 0) j =
        (![0, 1] : Fin 2 → Lvl 0) j := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  have hx : (Lvl.x 0)′ = 1 := Tower.D_base_x
  refine ⟨fun c hc hker => ?_, fun ⟨W, hW⟩ => ?_⟩
  · have h0 := hker 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 ⊢
    -- `c₀ + x·c₁ = 0` with constants: differentiate, `c₁ = 0`
    have hd : (c 0 + Lvl.x 0 * c 1)′ = 0 := by rw [h0]; exact Derivation.map_zero _
    rw [Derivation.map_add, Derivation.leibniz, hc 0, hc 1, hx, smul_zero, smul_eq_mul,
      mul_one, zero_add, zero_add] at hd
    rw [hd, zero_mul, zero_add]
  · have h0 := hW 0
    have h1 := hW 1
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1

/-! ## Array versions vs P6's, on small inputs -/

def M3 : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 2, 3], ![2, 4, 7]]
def M3a : Array (Array ℚ) := #[#[1, 2, 3], #[2, 4, 7]]
#guard (kernelArr 2 3 M3a).map (fun v => (List.finRange 3).map (Arr.toVec 3 v)) ==
  (kernel 2 3 M3).map fun v => (List.finRange 3).map v
#guard (kernelArr 2 3 M3a).length == 1
def showSum (r : (Fin 3 → ℚ) ⊕ (Fin 2 → ℚ)) : List ℚ ⊕ List ℚ :=
  r.map (fun v => (List.finRange 3).map v) (fun v => (List.finRange 2).map v)
#guard showSum ((solveArr 2 3 M3a #[1, 3]).map (Arr.toVec 3) (Arr.toVec 2)) ==
  showSum (solve 2 3 M3 ![1, 3])
-- an inconsistent system: rows `(1, 2)`, `(2, 4)`, right side `(1, 3)`
def M2a : Array (Array ℚ) := #[#[1, 2], #[2, 4]]
#guard match solveArr 2 2 M2a #[1, 3] with
  | .inr y => Arr.toVec 2 y 0 * 1 + Arr.toVec 2 y 1 * 3 != 0 &&
      Arr.toVec 2 y 0 * 1 + Arr.toVec 2 y 1 * 2 == 0 && Arr.toVec 2 y 0 * 2 + Arr.toVec 2 y 1 * 4 == 0
  | .inl _ => false
-- ConstantSystem on a small system over `ℚ(x)`: the row `(1, x) · (c₀, c₁) = 0`
def E1 : List (EqnArr k) := [(#[1, x], 0)]
#guard withDx ((constantSystemArr 2 E1).map (fun e => ((List.finRange 2).map (Arr.toVec 2 e.1), e.2)) ==
  (constantSystem (E1.map fun e => (Arr.toVec 2 e.1, e.2))).map fun e => ((List.finRange 2).map e.1, e.2))
#guard withDx ((constantSystemArr 2 E1).all fun e => (List.finRange 2).all fun j => (Arr.toVec 2 e.1 j)′ == 0)

end Risch.P10aTest
