import Risch.AlgC.M1.OrdRedComp

/-!
# ADR 0062 P6-D8 (§2.27.3 C): the rows of `ordRedP` at a place, computation

At a place `w` of the support (`μ, α, e, ys` after the lift), with `c` conditions:
* `e = 1`: the y-branch. `x = ᾱ + t` and `Y(t)` with `F̄(ᾱ + t, Y) = 0`, `Y(0) = ȳ₀`, by Hensel's linear step with
  `κ = F̄_y(ᾱ, ȳ₀)⁻¹` mod `μ̄` (`normXgcd`).
* `e > 1`: the x-branch. `y = ȳ₀ + t` and `X(t)` with `F̄(X, ȳ₀ + t) = 0`, `X(0) = ᾱ`, with `κ = F̄_x(ᾱ, ȳ₀)⁻¹`.

This is the choice `parP` makes on the reduced curve (§2.27.3 B), under the reduction hypotheses of P6-S4.
The rows say: the first `c` coefficients of `b(X(t), Y(t)) = Σ_{(k,l)} v_{kl}·X(t)ˡ·Y(t)ᵏ` vanish in
`𝔽_p[θ]/(μ̄)`. The same routine gives the rows at infinity, on `F̄*`.

Milestone 1's truncated series arithmetic (`oMul`, `oPow`, `oRedP`) is reused unchanged. `F̄` is the list of its
`y`-coefficients `F̄_k ∈ 𝔽_p[x]`.
-/

namespace Risch.AlgC.M4.P6

open CompPoly Risch.GC Risch.AlgC.M1

section OrdRows

variable (p : ℕ) [Fact p.Prime]

/-- `P(X)` for `P ∈ 𝔽_p[x]` and a truncated series `X`, to `c` terms, mod `μ`. -/
def oCompX (c : ℕ) (μ : PF p) (P : PF p) (X : List (PF p)) : List (PF p) :=
  (List.range c).map fun i =>
    (((List.range (P.natDegree + 1)).map fun j =>
      CPolynomial.C (P.coeff j) * (oPow p c μ X j).getD i 0).sum).modByMonic μ

/-- `F(X, Y) = Σ_k F_k(X)·Yᵏ`, to `c` terms, mod `μ`. -/
def oEvalF (c : ℕ) (μ : PF p) (F : List (PF p)) (X Y : List (PF p)) : List (PF p) :=
  (List.range c).map fun i =>
    (((List.range F.length).map fun k =>
      (oMul p c μ (oCompX p c μ (F.getD k 0) X) (oPow p c μ Y k)).getD i 0).sum).modByMonic μ

/-- `∂F/∂y` as a list. -/
def dYList (F : List (PF p)) : List (PF p) :=
  (List.range (F.length - 1)).map fun k => CPolynomial.C ((k + 1 : ℕ) : ZMod p) * F.getD (k + 1) 0

/-- `∂F/∂x` as a list. -/
def dXList (F : List (PF p)) : List (PF p) := F.map CPolynomial.derivative

/-- `G(α, y₀)` mod `μ`. -/
def oEvalPt (μ : PF p) (G : List (PF p)) (α y₀ : PF p) : PF p :=
  (oEvalF p 1 μ G [α] [y₀]).getD 0 0

/-- An inverse mod `μ` (`normXgcd`'s first cofactor), as M1's `oInv`. -/
def oInvP (μ d : PF p) : PF p := (CPolynomial.normXgcd d μ 0).2.1.modByMonic μ

/-- One Hensel step: `Zᵢ = −κ·[tⁱ] G(Z<ᵢ)`. -/
def hStep (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) (Z : List (PF p)) (i : ℕ) :
    List (PF p) :=
  if i = 0 then [z₀.modByMonic μ] else Z ++ [(-(κ * (ev (i + 1) Z).getD i 0)).modByMonic μ]

/-- The branch to `c` terms. -/
def hList (c : ℕ) (μ κ z₀ : PF p) (ev : ℕ → List (PF p) → List (PF p)) : List (PF p) :=
  (List.range c).foldl (hStep p μ κ z₀ ev) []

/-- The parametrization at a place, to `c` terms: `(X(t), Y(t))`. -/
def branchP (c : ℕ) (F : List (PF p)) (w : PlaceW) : List (PF p) × List (PF p) :=
  let μ := oRedP p w.μ
  let α := (oRedP p w.α).modByMonic μ
  let y₀ := (oRedP p (lget w.ys 0)).modByMonic μ
  if w.e = 1 then
    ([α, 1], hList p c μ (oInvP p μ (oEvalPt p μ (dYList p F) α y₀)) y₀
      fun c' Z => oEvalF p c' μ F [α, 1] Z)
  else
    (hList p c μ (oInvP p μ (oEvalPt p μ (dXList p F) α y₀)) α (fun c' Z => oEvalF p c' μ F Z [y₀, 1]),
      [y₀, 1])

/-- The columns: `X(t)ˡ·Y(t)ᵏ` for each unknown `(k, l)`. -/
def colsP (c : ℕ) (μ : PF p) (U : List (ℕ × ℕ)) (XY : List (PF p) × List (PF p)) : List (List (PF p)) :=
  U.map fun kl => oMul p c μ (oPow p c μ XY.1 kl.2) (oPow p c μ XY.2 kl.1)

/-- The rows of a place: coordinates in `𝔽_p[θ]/(μ̄)` of the first `c` coefficients. -/
def rowsPlaceP (F : List (PF p)) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ)) : List (List (ZMod p)) :=
  let μ := oRedP p w.μ
  let cols := colsP p c μ U (branchP p c F w)
  (List.range c).flatMap fun i => (List.range μ.natDegree).map fun r =>
    cols.map fun S => (S.getD i 0).coeff r

/-- The number of conditions at a finite place: `ord q̄ + N·m = e·a + N·m` (`e = 1`: `a + N·m`). -/
def condP (e a : ℕ) (N : ℕ) (m : ℤ) : ℕ := ((e : ℤ) * a + N * m).toNat

/-- All finite rows for `N·D`. -/
def rowsFinP (F : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) (U : List (ℕ × ℕ)) :
    List (List (ZMod p)) :=
  (List.range s.fins.length).flatMap fun i =>
    let fw := s.fins.getD i default
    let a := (denExp s m N).getD i 0
    (List.range fw.places.length).flatMap fun j =>
      let w := fw.places.getD j default
      rowsPlaceP p F w (condP w.e a N ((m.fin.getD i []).getD j 0)) U

/-- A place's rows are among all the finite rows. -/
lemma rowsPlace_sub_fin (F : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) (U : List (ℕ × ℕ)) (i j : ℕ)
    (hi : i < s.fins.length) (hj : j < (s.fins.getD i default).places.length) (ρ : List (ZMod p))
    (hρ : ρ ∈ rowsPlaceP p F ((s.fins.getD i default).places.getD j default)
      (condP ((s.fins.getD i default).places.getD j default).e ((denExp s m N).getD i 0) N
        ((m.fin.getD i []).getD j 0)) U) :
    ρ ∈ rowsFinP p F s m N U := by
  rw [rowsFinP, List.mem_flatMap]
  exact ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hρ⟩⟩

end OrdRows

end Risch.AlgC.M4.P6
