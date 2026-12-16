import Risch.GC.C5.Defs
import Risch.GC.K.SepCert
import Risch.GC.K.DivDefs
import Risch.GC.C5b.Defs

/-!
# ADR 0065 C5c: the reduced curve and the reduction of divisors (definitions; D-C5c-2, D-C5c-3, §19.5–§19.7)

* `redCurve p C`, `redBasis p B`: `C`'s and `B`'s reductions at `p` (C5a's `redC`, `redB`), mapped to `K̄ = 𝔽̄_p` by C1's `CM.mapC`, `CM.mapB`.
* `placeDeg`, `Divisor.deg`: residue degrees and the degree of a divisor on a GC/K curve (class P's `cntP`).
* `genusC δ = Σ_{i≥1} (δᵢ − 1)`, the `δ`-genus (C0's Lemma C2′).
* `redDiv`: the specialization of a divisor (D-C5c-2 (a)). For a place `P` of `C`, the reductions of the elements of
  the `ℤ[x]`-lattice `⊕ ℤ[x]·bᵢ` that vanish at `P` span an ideal of `OC C̄`; its prime factors, with multiplicity,
  are `P`'s reduction in the affine chart. The same with the basis at infinity `Bi` (on `C.atInf`, through `phiInf`)
  gives the part at `C̄`'s places at infinity.
-/

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Classical

/-! ## The reduced curve over `𝔽̄_p` -/

/-- `𝔽̄_p`. -/
abbrev Kbar (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

/-- Equality on `𝔽̄_p` is decided classically (nothing is computed on the reduced curve). -/
noncomputable instance instDecEqKbar (p : ℕ) [Fact p.Prime] : DecidableEq (Kbar p) := Classical.decEq _

/-- **C5c-D1.** The reduced curve over `𝔽̄_p` (`default` when `C` is not `p`-integral). -/
noncomputable def redCurve (p : ℕ) [Fact p.Prime] (C : Curve ℚ) : Curve (Kbar p) :=
  match C5.redC p C with
  | some C' => CM.mapC (algebraMap (ZMod p) (Kbar p)) C'
  | none => default

/-- **C5c-D1.** The reduced basis over `𝔽̄_p` (`default` when `B` is not `p`-integral). -/
noncomputable def redBasis (p : ℕ) [Fact p.Prime] (B : OrderBasis ℚ) : OrderBasis (Kbar p) :=
  match C5.redB p B with
  | some B' => CM.mapB (algebraMap (ZMod p) (Kbar p)) B'
  | none => default

/-! ## Degrees and the genus -/

section Deg

variable {F : Type} [Field F] [DecidableEq F] (C : Curve F) [Fact (Irreducible C.toPolyK)]

/-- **C5c-D2.** The residue degree of a place (class P's `cntP`). -/
noncomputable def placeDeg : K.Place C → ℕ
  | .inl v => Module.finrank F (K.OC C ⧸ v.asIdeal)
  | .inr w => Module.finrank F (K.OC C.atInf ⧸ w.1.asIdeal)

/-- **C5c-D2.** The degree of a divisor. -/
noncomputable def Divisor.deg (D : K.Divisor C) : ℤ := D.sum fun P m => m * (placeDeg C P : ℤ)

end Deg

/-- **C5c-D3.** The `δ`-genus `Σ_{i≥1} (δᵢ − 1)`. -/
def genusC (δ : List ℤ) : ℕ := ((δ.drop 1).map fun d => (d - 1).toNat).sum

/-! ## The reduction of a divisor -/

section Red

variable {T : Type} [Field T] [DecidableEq T] (D : Curve T) [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc T) (FF D)]

/-- The prime factors of an ideal of `K.OC D`, with multiplicity, as a divisor at the finite places. -/
noncomputable def factorsFin (J : Ideal (K.OC D)) : K.Divisor D :=
  ((UniqueFactorizationMonoid.normalizedFactors J).map fun Q =>
    if h : Q.IsPrime ∧ Q ≠ ⊥ then Finsupp.single (Sum.inl (⟨Q, h.1, h.2⟩ : HeightOneSpectrum (K.OC D))) (1 : ℤ)
    else 0).sum

/-- The prime factors of an ideal of `K.OC D.atInf` that lie over `t = 0`, as a divisor at the places at infinity. -/
noncomputable def factorsInf (J : Ideal (K.OC D.atInf)) : K.Divisor D :=
  ((UniqueFactorizationMonoid.normalizedFactors J).map fun Q =>
    if h : Q.IsPrime ∧ Q ≠ ⊥ ∧ algebraMap (Polynomial T) (K.OC D.atInf) Polynomial.X ∈ Q then
      Finsupp.single (Sum.inr (⟨⟨Q, h.1, h.2.1⟩, h.2.2⟩ : K.InfPlace D)) (1 : ℤ)
    else 0).sum

end Red

variable (p : ℕ) [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis ℚ)
  [Fact (Irreducible (redCurve p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C))]

local notation "Cb" => redCurve p C
local notation "ιZ" => Polynomial.mapRingHom (Int.castRingHom ℚ)
local notation "ιK" => Polynomial.mapRingHom (Int.castRingHom (Kbar p))

/-- An element of the `ℤ[x]`-lattice `⊕ ℤ[x]·bᵢ` of `FF C`. -/
noncomputable def latQ (c : Fin C.n → Polynomial ℤ) : FF C :=
  ∑ i, algebraMap (Polynomial ℚ) (FF C) (ιZ (c i)) * B.elemR C i

/-- Its reduction in `FF C̄`, with the reduced basis (`C̄` has `C.n` basis elements: `redC` keeps `n`). -/
noncomputable def latK (c : Fin C.n → Polynomial ℤ) : FF Cb :=
  ∑ i : Fin C.n, if h : (i : ℕ) < (Cb).n then
    algebraMap (Polynomial (Kbar p)) (FF Cb) (ιK (c i)) * (redBasis p B).elemR Cb ⟨i, h⟩ else 0

/-- The same on the curve at infinity, with its basis `Bi`. -/
noncomputable def latQi (c : Fin C.atInf.n → Polynomial ℤ) : FF C.atInf :=
  ∑ i, algebraMap (Polynomial ℚ) (FF C.atInf) (ιZ (c i)) * Bi.elemR C.atInf i

noncomputable def latKi (c : Fin C.atInf.n → Polynomial ℤ) : FF (Cb).atInf :=
  ∑ i : Fin C.atInf.n, if h : (i : ℕ) < (Cb).atInf.n then
    algebraMap (Polynomial (Kbar p)) (FF (Cb).atInf) (ιK (c i)) * (redBasis p Bi).elemR (Cb).atInf ⟨i, h⟩ else 0

/-- **C5c-D4 (affine chart).** The ideal of `K.OC C̄` spanned by the reductions of the lattice elements vanishing at `P`. -/
noncomputable def redIdeal (P : K.Place C) : Ideal (K.OC Cb) :=
  Ideal.span {u | ∃ c, K.Place.val C P (latQ C B c) < 1 ∧ (u : FF Cb) = latK p C B c}

/-- **C5c-D4 (chart at infinity).** The same in `K.OC C̄.atInf`, with `Bi` and `K.phiInf`. -/
noncomputable def redIdealInf (P : K.Place C) : Ideal (K.OC (Cb).atInf) :=
  Ideal.span {u | ∃ c, K.Place.val C P ((K.phiInf C).symm (latQi C Bi c)) < 1 ∧ (u : FF (Cb).atInf) = latKi p C Bi c}

open Classical in
/-- **C5c-D4 (amended, §19.21).** The reduction of a place, read in the charts that contain it: a finite place in the
affine chart, plus its factors over `t = 0` in the chart at infinity unless `x` vanishes there; a place at infinity
in the chart at infinity only. -/
noncomputable def redPlace (P : K.Place C) : K.Divisor Cb :=
  match P with
  | .inl v => factorsFin Cb (redIdeal p C B (.inl v)) +
      if algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X ∈ v.asIdeal then 0
      else factorsInf Cb (redIdealInf p C Bi (.inl v))
  | .inr w => factorsInf Cb (redIdealInf p C Bi (.inr w))

/-- **C5c-D4.** The reduction of a divisor, extended linearly (D-C5c-2 (a)). -/
noncomputable def redDiv (E : K.Divisor C) : K.Divisor Cb := E.sum fun P m => m • redPlace p C B Bi P

end Risch.GC.C5c
