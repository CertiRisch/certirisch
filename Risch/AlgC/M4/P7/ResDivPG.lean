import Risch.AlgC.M4.P7.ResDivP

/-!
# ADR 0062 §2.29.26: `resDivP` with `hermP` computed once (`@[csimp]`, compiled code only)

`resDivP` (P7-D2, signed) evaluates `hermP inp.C (gP inp)` in `supportP` (for `V`), in `aListP` (once per finite
place, through `resReadFinP`) and in `rhoListP`. `resDivPG` computes it once and passes `V`, `a(x, y)` and `ρ(Y)` on.
`resDivP_eq_G : @resDivP = @resDivPG` holds by unfolding (`rfl`), so it changes no signed text.
-/

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3
  Risch.AlgC.M4.P4 Risch.AlgC.M4.P6 Risch.GCInt

/-- `supportP` with `hermP`'s `V` given. -/
def supportPV {W : Type} (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (V : PQ)
    (N : ℕ) : Risch.GC.K.WSuppK ℚ W :=
  ⟨(factorQ V).map fun πe => fibreP F S C πe.1 N, fibreQP S C.atInf pX N⟩

lemma supportP_eq_V {W : Type} (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    (N : ℕ) : supportP F S inp N = supportPV F S inp.C (hermP inp.C (gP inp)).r.d N := rfl

/-- `aListP` from a given Hermite output. -/
def aListOf (C : Curve ℚ) (h : HermW) : List PQ := aCoords C.n h.r h.t

/-- `rhoListP` from a given Hermite output, `ρ` computed once. -/
def rhoListOf (C : Curve ℚ) (h : HermW) : List PQ :=
  let ρ := rhoP C h.r
  (List.range (ρ.natDegree + 1)).map fun k => pC (ρ.coeff k)

/-- **`resDivP` with `hermP` shared.** -/
def resDivPG {W : Type} (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) :
    ℕ × WSuppK ℚ W × Mults :=
  let h := hermP inp.C (gP inp)
  let aL := aListOf inp.C h
  let rL := rhoListOf inp.C h
  let s := supportPV F S inp.C h.r.d N
  let qs : List (List ℚ) := s.fins.map fun fw => fw.places.map fun w =>
    (w.e : ℚ) * ((evalPtK aL w.α (lget w.ys 0)).modByMonic w.μ).coeff 0
  let qi : List ℚ := s.inf.places.map fun w => ((evalPtK rL w.α (lget w.ys 0)).modByMonic w.μ).coeff 0
  let m := denLcmL (qs.flatten ++ qi)
  (m, s, ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), qi.map fun q : ℚ => (q * (m : ℚ)).num⟩)

/-- **The `@[csimp]`.** -/
@[csimp] theorem resDivP_eq_G : @resDivP = @resDivPG := by
  funext W F S inp N
  rfl

end Risch.AlgC.M4.P7
