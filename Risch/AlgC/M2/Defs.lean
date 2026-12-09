import Risch.AlgC.M1.PrimeB
import Risch.G5.K.Defs
import Risch.GC.Generic
import Risch.NumField.RootModFast
import Risch.NatFindImpl

/-!
# ADR 0058 part A, S3: route (a)'s definitions (Appendix A, signed off 2026-11-28)

The computable definitions of route (a) (A.2), step a1's (A.3), M2-S2's over `K` (A.4) and step a3's
`degWK` (A.6), verbatim from the signed Appendix A:

* the point: `zOrder`, `nonWeierA` (M2-D3), `x0A` (M2-D3b), `taylorExp`;
* the prime: `powResMod` (K0-P3's predicate, decided), `primeOKA` (M2-D4), `primeOfA` (M2-D5);
* step a1: `wronskianD` (M2-D6′), `taylorPS`, `holoFn`, `taylorDetR` (M2-D11);
* `scaleInvL` (M2-S2d's left inverse) and `degWK`.
-/

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open scoped Differential

/-- The fixed order of integers `0, 1, −1, 2, −2, …` (the `k`-th). -/
def zOrder (k : ℕ) : ℤ := if k % 2 = 1 then (((k + 1) / 2 : ℕ) : ℤ) else -((k / 2 : ℕ) : ℤ)

/-- **M2-D3 (new). A route (a) abscissa:** `T(x₀) ≠ 0` and `Ŵ(x₀) ≠ 0`, with `Ŵ(x₀)` G5's
Taylor determinant at `y_A = 1` (G5-D4). -/
def nonWeierA (n : ℕ) (f : PQ) (x₀ : ℤ) : Bool :=
  f.eval (x₀ : ℚ) != 0 && detQ (taylorM n f x₀ 1 (supGenus n f.natDegree)) != 0

/-- **M2-D3b (new). The run's abscissa:** the first in the fixed order. -/
def x0A (C : Curve) (f : PQ) (hex : ∃ k, nonWeierA C.n f (zOrder k) = true) : ℤ :=
  zOrder (Nat.find hex)

/-- The scaling exponent `e = Σ_{(i, j) ∈ holoIdx} j`. -/
def taylorExp (n d : ℕ) : ℕ := ((holoIdx n d).map Prod.snd).sum

/-- `y` with `yⁿ = a` mod `p` exists (`a = num/den`, `p ∤ den`): K0-P3's predicate, decided. -/
def powResMod (p n : ℕ) (a : ℚ) : Bool :=
  (List.range p).any fun y => decide (((y : ZMod p) ^ n * (a.den : ZMod p)) = (a.num : ZMod p))

/-- `powResMod` by checked witnesses (`RootFast.fastAnyRoot` on `Xⁿ − num/den`; ADR 0058 B4, the
lead 2026-12-01). Not signed text: the compiler uses it in place of `powResMod` through
`powResMod_eq_fast`. -/
def powResFast (p n : ℕ) (a : ℚ) : Bool :=
  if h : p.Prime ∧ 1 ≤ n ∧ (a.den : ZMod p) ≠ 0 then
    haveI : Fact p.Prime := ⟨h.1⟩
    Risch.NumField.RootFast.fastAnyRoot
      (-((a.num : ZMod p) / (a.den : ZMod p)) :: (List.replicate (n - 1) 0 ++ [1]))
  else powResMod p n a

/-- The scan and the fast path agree, so compiled code runs the fast one. -/
@[csimp] theorem powResMod_eq_fast : @powResMod = @powResFast := by
  funext p n a
  unfold powResFast
  split_ifs with h
  · obtain ⟨hp, hn, hd⟩ := h
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Risch.NumField.RootFast.fastAnyRoot_eq, Risch.NumField.RootFast.anyScan, powResMod]
    congr 1
    funext y
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Risch.NumField.RootFast.horner_monomial]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, neg_add_eq_sub, sub_eq_zero,
      eq_div_iff hd]
  · rfl

/-- **M2-D4 (new). A route (a) prime at `x₀`:** `goodRed5`; `a = T(x₀)` a `p`-unit with an `n`-th
root mod `p` (so, with `p ≡ 1 (mod n)`, `Yⁿ − a` splits mod `p` and Hensel gives `y_A ∈ ℤ_pˣ`: a
degree-1 prime of `ℚ(α)`, `αⁿ = a`); and D5's left inverses of the Taylor matrix at `(x₀, 1)`
(equivalently at `(x₀, y_A)`, rows scaled by units, M2-S2). Every condition is computed from the
input, `x₀` and `p` (rule 9c). -/
def primeOKA (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  goodRed5 p n f gw && pUnit p (f.eval (x₀ : ℚ)) && powResMod p n (f.eval (x₀ : ℚ)) &&
  (List.range (supGenus n f.natDegree)).all fun d' =>
    leftInvP p ((taylorInv n f x₀ 1).take (d' + 1)) (taylorM n f x₀ 1 (d' + 1)) (d' + 1)

/-- **M2-D5 (new). The route (a) prime search** (computed): the least `p ∈ (B, B + fuel]` passing
`primeOKA`. -/
def primeOfA (C : Curve) (f : PQ) (gw : GoodW) (x₀ : ℤ) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? (primeOKA C.n f gw x₀)

section Wronskian

variable {L : Type} [Field L] [CharZero L] [Differential L]

/-- **M2-D6′ (new; replaces v1's power-series `wronskianN`).** The Wronskian
`det (h_i^{(j)})_{i, j < g}` over a differential field. -/
def wronskianD {g : ℕ} (h : Fin g → L) : L :=
  (Matrix.of fun i j : Fin g => (fun z : L => z′)^[(j : ℕ)] (h i)).det

/-- The Taylor series of `a` along `′`: `Σ_k a^{(k)}/k! · tᵏ` (the expansion at a generic point,
`d/dx₀` the derivation). -/
noncomputable def taylorPS (a : L) : PowerSeries L :=
  PowerSeries.mk fun k => ((k.factorial : L))⁻¹ * (fun z : L => z′)^[k] a

/-- The holomorphic coefficient functions `xⁱ·y⁻ʲ`, `(i, j) ∈ holoIdx n (deg f)`. -/
def holoFn (n : ℕ) (f : PQ) (x y : L) : Fin (holoIdx n f.natDegree).length → L :=
  fun r => x ^ ((holoIdx n f.natDegree)[r]).1 * (y ^ ((holoIdx n f.natDegree)[r]).2)⁻¹

end Wronskian

open Classical in
/-- **M2-D11 (new; the generic Taylor determinant).** G5's Taylor determinant at `y_A = 1` over
`ℚ(X)`, at the generic abscissa `X` (`taylorMK` over `K = ℚ(X)`). -/
noncomputable def taylorDetR (n : ℕ) (f : PQ) : RatFunc ℚ :=
  Risch.GC.K.detK (Risch.GC.K.taylorMK n (CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) f)
    RatFunc.X 1 (supGenus n f.natDegree))

section OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The left inverse at `y_A` from one at `1`: column `r` (row `(i, j)` of the Taylor matrix)
scaled by `y_Aʲ` (computed from `L`, `y_A` and `holoIdx`). -/
def scaleInvL (n d : ℕ) (yA : K) (L : List (List K)) : List (List K) :=
  L.map fun row => List.zipWith (fun c ij => c * yA ^ ij.2) row (holoIdx n d)

end OverK

section TDSK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `degW` over `K` (`Risch.G5.degW`'s text over `WSuppK`). -/
def degWK (s : Risch.GC.K.WSuppK K W) (D : Mults) : ℤ :=
  Risch.GC.K.degEK s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

end TDSK

end Risch.AlgC.M2
