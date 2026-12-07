import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M1.RunRes
import Risch.Linear.SolveF
import Risch.AlgC.M2.RB.PrinKDefs

/-!
# ADR 0058 part B, B3: M2-D25 `supportNK`, the support at precision `N′` over `Kᵢ` (body)

**The design (for the lead's sign-off with the stage).** Milestone 1's `supportN` rebuilds each finite
fibre from its `π` with `fibreOfN` at precision `N′`. Over `Kᵢ = NF P` a fibre's `π` is a factor `πⱼ` of
a ℚ fibre polynomial `π₀` (`resDivNF`'s support is part A's base change of milestone 1's), so the
fibre is rebuilt the same way: `π₀ = minPolyQ πⱼ` (the monic ℚ-polynomial of least degree that `πⱼ`
divides, by linear algebra over ℚ: `solveF`), `C₀ = descendC C` (the ℚ curve, coordinate `0` of each
coefficient), milestone 1's `fibreOfN F C₀ π₀ N′`, and its base change at `πⱼ` exactly as in
`resDivNF` (`plK`'s places `bcAtD w μₖ πⱼ`, the separators `sepFK`), with `resDivNF`'s factorization
cache (`FactorSystem.cached`: `π₀` and every place's `μ`, mapped to `Kᵢ`, factored once per fibre;
signed off with the stage's bodies, 2026-11-30). No relative extension; the fibre
at infinity is kept. The witness fields of type `W` are `default` (`supportNK` has no certificate
system; at `W = Unit` they are `()`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Risch.Linear Risch.NumField

section Defs

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- The rational polynomial of coordinate `0` of each coefficient. -/
def descendP (p : Poly (NF P)) : PQ :=
  ((List.range (p.natDegree + 1)).map fun i => pC (crdK P (p.coeff i) 0) * pX ^ i).sum

/-- The ℚ curve under a curve over `NF P` (coordinate `0` of each coefficient). -/
def descendC (C : Curve (NF P)) : Curve := ⟨C.n, C.low.map (descendP P)⟩

/-- The coordinates over ℚ of the remainder of `g` mod `πj` (`deg πj · d` of them). -/
def remCoords (πj : Poly (NF P)) (g : PQ) : List ℚ :=
  (List.range πj.natDegree).flatMap fun i => (List.range P.d).map fun k =>
    crdK P ((nred πj (mapP g)).coeff i) k

/-- The monic `g` of degree `d` with lower coefficients `x`. -/
def monicOf (d : ℕ) (x : ℕ → ℚ) : PQ :=
  pX ^ d + ((List.range d).map fun i => pC (x i) * pX ^ i).sum

/-- The degree-`d` attempt: a monic `g` of degree `d` with `πj ∣ g`, if the linear system is solvable. -/
def minPolyAt (πj : Poly (NF P)) (d : ℕ) : Option PQ :=
  let rows := πj.natDegree * P.d
  let A : Matrix (Fin rows) (Fin d) ℚ := fun r c => (remCoords P πj (pX ^ (c : ℕ))).getD r 0
  let b : Fin rows → ℚ := fun r => -((remCoords P πj (pX ^ d)).getD r 0)
  match solveF rows d A b with
  | .inr _ => none
  | .inl x => some (monicOf d fun i => if h : i < d then x ⟨i, h⟩ else 0)

/-- **The ℚ polynomial under `πj`**: the monic ℚ-polynomial of least degree (`≤ deg πj · [Kᵢ : ℚ]`)
that `πj` divides; `pX` if none is found. The search stops at the first degree that succeeds (`findSome?`; ADR 0060
§11as, signed off 2026-12-06): `minPolyQ_eq_headD` is the signed body (every degree tried, the first answer kept). -/
def minPolyQ (πj : Poly (NF P)) : PQ :=
  ((List.range (πj.natDegree * P.d + 1)).findSome? fun d => minPolyAt P πj (d + 1)).getD pX

/-- `minPolyQ` is M2-D25's signed body. -/
theorem minPolyQ_eq_headD (πj : Poly (NF P)) :
    minPolyQ P πj = ((List.range (πj.natDegree * P.d + 1)).filterMap fun d => minPolyAt P πj (d + 1)).headD pX := by
  rw [minPolyQ, List.headD_eq_head?_getD, List.head?_filterMap]

variable {W : Type} [Inhabited W]

/-- `PlaceWK.bcAt` with the witness fields `default`. -/
def bcAtD {W₀ : Type} (w : Risch.GC.K.PlaceWK ℚ W₀) (μk : Poly (NF P)) : Risch.GC.K.PlaceWK (NF P) W :=
  { πIrr := default, μ := μk, μIrr := default, α := mapP w.α, e := w.e, c := mapP w.c,
    cinv := mapP w.cinv, ys := w.ys.map mapP, M := w.M, z0 := mapP w.z0, dinv := mapP w.dinv,
    unif := w.unif.map mapP, resgen := w.resgen.map mapP }

/-- **A fibre over `NF P` rebuilt at precision `N′`** from the ℚ fibre under it. -/
def rebuildK (F : FactorDeliverable) (C : Curve (NF P)) (fw : Risch.GC.K.FibreWK (NF P) W) (N' : ℕ) :
    Risch.GC.K.FibreWK (NF P) W :=
  let C₀ := descendC P C
  let π₀ := minPolyQ P fw.π
  let fw₀ := Risch.GC.K.FibreW.toK (M1.fibreOfN F C₀ π₀ N')
  let Fs := (F P).cached (mapP π₀ :: fw₀.places.map fun w => mapP w.μ)
  let z := (fw₀, fw₀.places.map fun _ => (0 : ℤ))
  ⟨fw.π, (plK Fs z fw.π).map fun a => bcAtD P (z.1.places.getD a.1 default) a.2,
    sepFK Fs C.n (mcPowK C) z fw.π⟩

/-- **M2-D25 (new; review 2's H-2: `supportN` over `Kᵢ`).** The support with each finite fibre rebuilt
at precision `N′` (`rebuildK`), the fibre at infinity kept. -/
def supportNK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] {W : Type} [Inhabited W] (C : Curve (NF P))
    (s : Risch.GC.K.WSuppK (NF P) W) (N' : ℕ) : Risch.GC.K.WSuppK (NF P) W :=
  ⟨s.fins.map fun fw => rebuildK P F C fw N', s.inf⟩

end Defs

open Risch.AlgC.M1 in
/-- **M2-D25b (new; review 2's H-2: `precN` over `K`).** Milestone 1's `precN` verbatim: it reads only
`n` and the multiplicities, so no `K` version is needed; named for the chain's texts. -/
abbrev precNK (n : ℕ) (m : Mults) : ℕ := precN n m

end Risch.AlgC.M2
