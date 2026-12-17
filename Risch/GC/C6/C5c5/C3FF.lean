import Risch.GC.C3.Order

/-!
# ADR 0065 C6-7de (C5c-5 over `K`): C3's chain rule in `FF C`, over `K`

A copy over a field `K` (characteristic zero) of the `ℚ`-only parts of C3 that C5c-5's L8 chain uses:
C3/Chain's `section FF` (`eval₂_eq_aeval_map`, `mapCoeffs_map_alg`, `deriv_biv`, `dXL_map`, `eps_yprime`, `eps_deriv`)
and C3/Order's `exists_biv`, `eps_deriv_cleared`, with GCInt/Herm's `deriv_alg`, `deriv_ιA`.

Over `ℚ`, `ℚ(x)` gets `d/dx` from the scoped `instDifferentialRat` (`ℚ`'s zero derivation). Over `K` the same is done
with `zeroDiffK` (the zero derivation of `K`) and `zeroDiffK_fact`, which the proof files make **local** instances
(`attribute [local instance]`), as GI-D6's `Fact Monic` (`factMonicK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Polynomial Risch.GC CompPoly Risch.AlgC.M4
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The zero derivation of `K` (as `ℚ`'s `instDifferentialRat`); a local instance in the proof files. -/
@[instance_reducible] noncomputable def zeroDiffK (K : Type) [Field K] : Differential K := ⟨0⟩

/-- Under `zeroDiffK`, every `c : K` is a constant (`instDifferentialRatFunc`'s hypothesis). -/
theorem zeroDiffK_fact (K : Type) [Field K] : @Fact (∀ c : K, @Differential.deriv K _ (zeroDiffK K) c = 0) :=
  ⟨fun _ => rfl⟩

/-- GI-D6's local instance (ADR 0032), over `K`: `f` is monic. -/
theorem factMonicK (C : Curve K) : Fact C.toPolyK.Monic := ⟨(Risch.GC.K.toPoly_monic C).map _⟩

attribute [local instance] zeroDiffK zeroDiffK_fact factMonicK

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section FF

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "alg" => algebraMap (Polynomial K) (RatFunc K)

/-- `d/dx` on `K(x)` restricted to polynomials (GCInt/Herm's `deriv_alg`). -/
lemma deriv_alg (p : Polynomial K) : (alg p)′ = alg (Polynomial.derivative p) :=
  Risch.ratDeriv_algebraMap p

lemma deriv_ιA (p : Polynomial K) : (ιA p)′ = ιA (Polynomial.derivative p) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C),
    DifferentialAlgebra.deriv_algebraMap, deriv_alg, ← IsScalarTower.algebraMap_apply]

lemma eval₂_eq_aeval_map (Q : K[X][X]) :
    Polynomial.eval₂ ιA (yF C) Q = Polynomial.aeval (yF C) (Q.map alg) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]

lemma mapCoeffs_map_alg (Q : K[X][X]) :
    Differential.mapCoeffs (Q.map alg) = (dXL Q).map alg := by
  ext1 i
  rw [Differential.coeff_mapCoeffs, Polynomial.coeff_map, Polynomial.coeff_map, coeff_dXL', deriv_alg]

/-- `(Q(x, y))′ = Q_x(x, y) + Q_y(x, y)·y′`. -/
lemma deriv_biv (Q : K[X][X]) :
    (Polynomial.eval₂ ιA (yF C) Q)′ =
      Polynomial.eval₂ ιA (yF C) (dXL Q) + Polynomial.eval₂ ιA (yF C) (derivative Q) * (yF C)′ := by
  rw [eval₂_eq_aeval_map, eval₂_eq_aeval_map, eval₂_eq_aeval_map, Differential.deriv_aeval_eq,
    mapCoeffs_map_alg, Polynomial.derivative_map]

lemma dXL_map {L : Type} [Field L] (f : K →+* L) (Q : K[X][X]) :
    dXL (Q.map (mapRingHom f)) = (dXL Q).map (mapRingHom f) := by
  ext1 i
  rw [coeff_dXL', Polynomial.coeff_map, Polynomial.coeff_map, coeff_dXL']
  exact Polynomial.derivative_map _ _

/-- Every element of `FF C` is `Q(x, y)/q(x)`. -/
lemma exists_biv (z : FF C) : ∃ (Q : K[X][X]) (q : K[X]), q ≠ 0 ∧ ιA q * z = Polynomial.eval₂ ιA (yF C) Q := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨b, hb, hspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors K[X]) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  have hmap : (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).map alg =
      Polynomial.C (alg b) * p := by
    rw [hspec, Algebra.smul_def, Polynomial.algebraMap_apply]
  rw [eval₂_eq_aeval_map, hmap, map_mul, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
  congr 1
  exact (AdjoinRoot.aeval_eq p).symm

section Eps

variable {L : Type} [Field L] [Algebra K L]
variable (ε : FF C →+* LaurentSeries L) (Xs Ys : PowerSeries L)
  (hεx : ε (xF C) = ofPS L Xs) (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K L a))
  (hεy : ε (yF C) = ofPS L Ys)
include hεx hεK hεy

local notation "dS" => PowerSeries.derivative (R := L)
local notation "mL" => mapRingHom (algebraMap K L)

/-- `ε(y′)·Xs′ = Ys′`. -/
lemma eps_yprime : ε ((yF C)′) * ofPS L (dS Xs) = ofPS L (dS Ys) := by
  set F := C.toPoly
  have hF0 : Polynomial.eval₂ ιA (yF C) F = 0 := Risch.GC.K.eval₂_curve_yF C
  have hd := deriv_biv (C := C) F
  rw [hF0, Derivation.map_zero] at hd
  have he := congrArg ε hd
  rw [map_zero, map_add, map_mul, Risch.GC.C2.eps_biv ε Xs Ys hεx hεK hεy,
    Risch.GC.C2.eps_biv ε Xs Ys hεx hεK hεy] at he
  have hch := Risch.GC.C3.deriv_evalSerL Xs Ys (F.map mL)
  rw [Risch.GC.C2.evalSer_F_eq_zero ε Xs Ys hεx hεK hεy, Derivation.map_zero, dXL_map,
    Polynomial.derivative_map] at hch
  have hB := Risch.GC.C2.evalSer_Fy_ne_zero ε Xs Ys hεx hεK hεy
  set A := evalSerL ((dXL F).map mL) Xs Ys
  set Bf := evalSerL ((derivative F).map mL) Xs Ys
  have hB' : ofPS L Bf ≠ 0 := fun h => hB (HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]))
  apply mul_left_cancel₀ hB'
  have h1 : ofPS L A * ofPS L (dS Xs) + ofPS L Bf * ofPS L (dS Ys) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, ← hch, map_zero]
  linear_combination (-(ofPS L (dS Xs))) * he - h1

/-- **The chain rule along `ε`** (Trager p. 47): `ε(Q(x, y)′)·Xs′ = d/dt Q(Xs, Ys)`. -/
theorem eps_deriv (Q : K[X][X]) :
    ε ((Polynomial.eval₂ ιA (yF C) Q)′) * ofPS L (dS Xs) = ofPS L (dS (evalSerL (Q.map mL) Xs Ys)) := by
  rw [deriv_biv, map_add, map_mul, Risch.GC.C2.eps_biv ε Xs Ys hεx hεK hεy,
    Risch.GC.C2.eps_biv ε Xs Ys hεx hεK hεy, Risch.GC.C3.deriv_evalSerL, dXL_map, Polynomial.derivative_map,
    map_add, map_mul, map_mul, ← eps_yprime ε Xs Ys hεx hεK hεy]
  ring

variable [CharZero L] (e : ℕ) (hXo : (PowerSeries.derivative (R := L) Xs).order = ((e - 1 : ℕ) : ℕ∞))
  (he : 1 ≤ e)
include hXo he

/-- The cleared form: `ψ(D)²·ε(z′)·ψ(Xs′) = ψ(N′D − ND′)` and `ψ(D)·ε(z) = ψ(N)`, with `N, D ≠ 0` when `z ≠ 0`. -/
lemma eps_deriv_cleared (z : FF C) (hz : z ≠ 0) :
    ∃ N D : PowerSeries L, N ≠ 0 ∧ D ≠ 0 ∧ ofPS L D * ε z = ofPS L N ∧
      ofPS L D ^ 2 * ε (z′) * ofPS L (dS Xs) = ofPS L (dS N * D - N * dS D) := by
  obtain ⟨Q, q, hq, hQ⟩ := exists_biv z
  set N := evalSerL (Q.map mL) Xs Ys
  set D := Polynomial.aeval Xs (q.map (algebraMap K L))
  have hεq : ∀ r : K[X], ε (ιA r) = ofPS L (Polynomial.aeval Xs (r.map (algebraMap K L))) := by
    intro r
    rw [Risch.GC.C2.eps_poly ε Xs hεx hεK, Polynomial.aeval_map_algebraMap]
  have hεN : ε (Polynomial.eval₂ ιA (yF C) Q) = ofPS L N :=
    Risch.GC.C2.eps_biv ε Xs Ys hεx hεK hεy Q
  have hιq : ιA q ≠ 0 := fun h => hq ((map_eq_zero_iff _ (Risch.GC.K.algebraMap_injective C)).1 h)
  have hD0 : ofPS L D ≠ 0 := by rw [← hεq]; exact (map_ne_zero ε).2 hιq
  have hDne : D ≠ 0 := fun h => hD0 (by rw [h, map_zero])
  have hN0 : ofPS L N ≠ 0 := by
    rw [← hεN, ← hQ]; exact (map_ne_zero ε).2 (mul_ne_zero hιq hz)
  have hNne : N ≠ 0 := fun h => hN0 (by rw [h, map_zero])
  have h1 : ofPS L D * ε z = ofPS L N := by rw [← hεq, ← map_mul, hQ, hεN]
  refine ⟨N, D, hNne, hDne, h1, ?_⟩
  -- differentiate `ιA q · z = Q(x, y)`
  have hd := congrArg (fun w : FF C => w′) hQ
  simp only [Derivation.leibniz, smul_eq_mul, deriv_ιA] at hd
  have he2 := congrArg (fun w => ε w * ofPS L (dS Xs)) hd
  rw [eps_deriv ε Xs Ys hεx hεK hεy Q, map_add, map_mul, map_mul, hεq, hεq] at he2
  -- `D′ = q′(Xs)·Xs′`
  have hD' : dS D = Polynomial.aeval Xs ((Polynomial.derivative q).map (algebraMap K L)) * dS Xs := by
    rw [Derivation.map_aeval, Polynomial.derivative_map, smul_eq_mul]
  rw [map_sub, map_mul, map_mul, hD', map_mul, ← h1]
  linear_combination (ofPS L D) * he2

end Eps

end FF

end Risch.GC.C5c.OverK
