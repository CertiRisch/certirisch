import Risch.P11b.Spec.ExpLevel

/-!
# P11b: the front end of a primitive level (`paramPrimX0`), with named pieces

`paramPrimX0` restated with named pieces (`paramPrimX0_eq_alt`, by `rfl`), and what it returning
`some` means (`paramPrimX0_eq_some`).
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

section Named

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  (η₀ : K) (f : Frac K) {m : ℕ} (g : Fin m → Frac K)

def ppE : Poly K := lcmL fun i => (g i).1.den
def ppH : Poly K :=
  monicP (CPolynomial.divR (CPolynomial.gcdU (ppE g) (CPolynomial.derivative (ppE g)))
    (CPolynomial.gcdU (CPolynomial.gcdU f.1.den (ppE g))
      (CPolynomial.derivative (CPolynomial.gcdU f.1.den (ppE g)))))
def ppA : Poly K := f.1.den * ppH f g
def ppB : Poly K := ppH f g * f.1.num - f.1.den * Poly.polyDM (CPolynomial.C η₀) (ppH f g)
def ppG : Fin m → RatFn K := fun i =>
  ⟨f.1.den * ppH f g ^ 2 * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩
def ppQp : Fin m → Poly K := fun i =>
  CPolynomial.divR ((ppG f g i).num * CPolynomial.divR (lcmL fun i => (ppG f g i).den)
    (ppG f g i).den) (lcmL fun i => (ppG f g i).den)
def ppR1 : K := -(ppB η₀ f g).leadingCoeff / (ppA f g).leadingCoeff

def ppO1 (li : K → K → Option (LIAnswer K × List Q)) : Option (IntLimAns K × List Q) :=
  if ppB η₀ f g ≠ 0 ∧ ((ppB η₀ f g).natDegree : ℤ) = (ppA f g).natDegree - 1 then
    intLimFrom li (ppR1 η₀ f g) η₀ else some (.no, [])

def ppOL (ld : K → Option (LogDerivAns K × List Q)) : Option (LogDerivAns K × List Q) :=
  if ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree then ld (ppR1 η₀ f g)
  else some (.no, [])

def ppAlpha2 (z : K) : K :=
  -(ppA f g * Poly.polyDM (CPolynomial.C η₀) (CPolynomial.C z) +
    ppB η₀ f g * CPolynomial.C z).leadingCoeff / (z * (ppA f g).leadingCoeff)

def ppO2 (li : K → K → Option (LIAnswer K × List Q)) :
    LogDerivAns K → Option (IntLimAns K × List Q)
  | .yes z => if ¬ (z ≠ 0 ∧ ppR1 η₀ f g = z′ / z) then none else
      intLimFrom li (ppAlpha2 η₀ f g z) η₀
  | .no => some (.no, [])

def paramPrimX0Alt (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) :
    Option (ParamRdeAns (Frac K) m × List Q) :=
  if ppH f g = 0 then none else
  match ppO1 η₀ f g li, ppOL η₀ f g ld with
  | some (ans1, q1), some (ansL, qL) =>
    match ppO2 η₀ f g li ansL with
    | some (ans2, q2) =>
      (coreG .prim η₀ below f g ⟨ppA f g, ppB η₀ f g, ppG f g, ppH f g,
        (boundPrimX (ppA f g) (ppB η₀ f g) (maxDeg (ppQp f g)) ans1 ansL ans2).toNat⟩).map
        fun r => (r.1, q1 ++ qL ++ q2 ++ r.2)
    | none => none
  | _, _ => none

theorem paramPrimX0_eq_alt (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) :
    paramPrimX0 η₀ li ld below f g = paramPrimX0Alt η₀ f g li ld below := by
  unfold paramPrimX0 paramPrimX0Alt
  rfl

theorem paramPrimX0_eq_some (li : K → K → Option (LIAnswer K × List Q))
    (ld : K → Option (LogDerivAns K × List Q))
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : paramPrimX0 η₀ li ld below f g = some (a, qs)) :
    ppH f g ≠ 0 ∧ ∃ ans1 q1 ansL qL ans2 q2 r, ppO1 η₀ f g li = some (ans1, q1) ∧
      ppOL η₀ f g ld = some (ansL, qL) ∧ ppO2 η₀ f g li ansL = some (ans2, q2) ∧
      coreG .prim η₀ below f g ⟨ppA f g, ppB η₀ f g, ppG f g, ppH f g,
        (boundPrimX (ppA f g) (ppB η₀ f g) (maxDeg (ppQp f g)) ans1 ansL ans2).toNat⟩ = some r ∧
      a = r.1 ∧ qs = q1 ++ qL ++ q2 ++ r.2 := by
  rw [paramPrimX0_eq_alt] at h
  unfold paramPrimX0Alt at h
  by_cases hh : ppH f g = 0
  · rw [if_pos hh] at h; cases h
  rw [if_neg hh] at h
  refine ⟨hh, ?_⟩
  split at h
  · rename_i ans1 q1 ansL qL h1 hL
    split at h
    · rename_i ans2 q2 h2
      obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hre
      obtain ⟨rfl, rfl⟩ := hre
      exact ⟨ans1, q1, ansL, qL, ans2, q2, r, h1, hL, h2, hr, rfl, rfl⟩
    · cases h
  · cases h

end Named

end Risch.P11b
