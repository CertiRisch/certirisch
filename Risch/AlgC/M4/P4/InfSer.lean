import Risch.AlgC.M4.P4.ResInf

/-!
# ADR 0062 P4-D3/D4: the branch at infinity and `ρ`, computed

Over `A = ℚ[Y]/(topF)` (elements: `PQ` reduced mod `topB`), truncated power series in `t` are lists of `PQ`.
- `infSerP C K`: the branch `Y(t) = c₀ + c₁t + … + c_K t^K` of `F̃(t, Y) = 0` with `c₀ = Y` (the generic root `β`), by
  `c_m = −[tᵐ]F̃(t, Y_{<m})·topF′(β)⁻¹`.
- `rhoP C r`: the residue at the normalized place over `β` of `r = (Σ Gₖ yᵏ)/V` (`V` monic):
  `ρ = −[t^K]((Σₖ Pₖ(t)·Y(t)ᵏ)·Ṽ(t)⁻¹)` with `Pₖ(t) = t^{B−k}Gₖ(1/t)`, `Ṽ(t) = t^{deg V}V(1/t)`, `K = B + 1 − deg V`.
-/

namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt

/-- Reduction modulo `topF`. -/
def amod (C : Curve) (p : PQ) : PQ := p % topB C

/-- Truncated product (to `t^K`), reduced mod `topF`. -/
def sMul (C : Curve) (K : ℕ) (a b : List PQ) : List PQ :=
  (List.range (K + 1)).map fun m => amod C (((List.range (m + 1)).map fun i => lget a i * lget b (m - i)).sum)

/-- Truncated sum. -/
def sAdd (K : ℕ) (a b : List PQ) : List PQ := (List.range (K + 1)).map fun m => lget a m + lget b m

/-- A polynomial in `t` over `ℚ` as a series. -/
def polySer (p : PQ) : List PQ := (List.range (p.natDegree + 1)).map fun j => pC (p.coeff j)

/-- `F̃`'s coefficient of `Yʲ`, a polynomial in `t`. -/
def ftil (C : Curve) (j : ℕ) : PQ := if j = C.n then 1 else lget C.atInf.low j

/-- `F̃(t, Y(t))` to `t^K` (Horner in `Y`). -/
def fEval (C : Curve) (K : ℕ) (Y : List PQ) : List PQ :=
  (List.range (C.n + 1)).reverse.foldl (fun acc j => sAdd K (sMul C K acc Y) (polySer (ftil C j))) []

/-- `topF′(β)⁻¹` in `A` (Bézout). -/
def dInv (C : Curve) : PQ := (CPolynomial.normXgcd (topB C) (CPolynomial.derivative (topB C))).2.2

/-- **P4-D3.** The branch at infinity to `t^K`. -/
def infSerP (C : Curve) (K : ℕ) : List PQ :=
  (List.range K).foldl (fun Y m => Y ++ [amod C (-(lget (fEval C K Y) (m + 1)) * dInv C)]) [amod C pX]

/-- The inverse of a series with constant term `1` over `ℚ`, to `t^K`. -/
def sInv1 (K : ℕ) (a : List PQ) : List PQ :=
  (List.range K).foldl (fun v m =>
    v ++ [-(((List.range (m + 1)).map fun j => lget a (j + 1) * lget v (m - j)).sum)]) [1]

/-- `t^K`'s power of a series. -/
def sPow (C : Curve) (K : ℕ) (Y : List PQ) : ℕ → List PQ
  | 0 => [1]
  | k + 1 => sMul C K (sPow C K Y k) Y

/-- The pole-order bound `B = max_k (deg Gₖ + k)`. -/
def bndG (n : ℕ) (c : List PQ) : ℕ := ((List.range n).map fun k => (lget c k).natDegree + k).foldl max 0

/-- **P4-D3′.** `ρ`, the residue of `r dx` at the normalized place over `β`, in `A`. -/
def rhoP (C : Curve) (r : BElt) : PQ :=
  let B := bndG C.n r.c
  let D := r.d.natDegree
  if B + 1 < D then 0 else
  let K := B + 1 - D
  let Y := infSerP C K
  let P : ℕ → List PQ := fun k => (List.range (B - k + 1)).map fun j => pC ((lget r.c k).coeff (B - k - j))
  let Vr : List PQ := (List.range (D + 1)).map fun j => pC (r.d.coeff (D - j))
  let S := ((List.range C.n).map fun k => sMul C K (P k) (sPow C K Y k)).foldl (sAdd K) []
  let H := sMul C K S (sInv1 K Vr)
  amod C (-(lget H K))

end Risch.AlgC.M4.P4
