import Risch.GC.C6a.BCDefs
import Risch.GK.BC.B2Gen

/-!
# ADR 0065 GK group 4: ℚ's C6a-3 local facts are the generic ones at `Rat.castHom K`

`CompleteBC`/`DistinctBC` (signed C6a-3-D1/D2, over ℚ's `LiesOver`) and their generic twins along `φ = Rat.castHom K`
(over `Risch.GK.BC.LiesOver`) say the same: the two `LiesOver` agree (`Risch.K0.Wrap.placeVal_eq`). Used by the ℚ
C6a-3 files to re-prove their theorems as instances of the generic ones (lead, 2026-12-22, §28.53 db0e7dc57).
-/

set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.AlgC IsDedekindDomain
open scoped Risch.GK.BC.RatInst

namespace Risch.GK.BC.RatC6a

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] {W₀ : Type} [Inhabited W₀]

/-- The two `LiesOver` agree at `Rat.castHom K` (finite places). -/
theorem liesOver_iff (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))} {P : HeightOneSpectrum (Risch.GC.OC C)} {e : ℕ} :
    Risch.AlgC.M2.LiesOver C K (.inl Q) (.inl P) e ↔ Risch.GK.BC.LiesOver C (Rat.castHom K) (.inl Q) (.inl P) e :=
  ⟨fun h => ⟨h.1, fun z => by rw [Risch.K0.Wrap.placeVal_eq]; exact h.2 z⟩,
    fun h => ⟨h.1, fun z => by have := h.2 z; rw [Risch.K0.Wrap.placeVal_eq] at this; exact this⟩⟩

theorem completeBC_iff (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) :
    Risch.GC.C6a.CompleteBC S₀ S C B ↔ Risch.GK.BC.CompleteBC (Rat.castHom K) S₀ S C B :=
  ⟨fun h π w hw P hP μs hprod πj h1 h2 h3 h4 h5 Q hQ Q' e hlo =>
      h π w hw P hP μs hprod πj h1 h2 h3 h4 h5 Q hQ Q' e ((liesOver_iff C).2 hlo),
    fun h π w hw P hP μs hprod πj h1 h2 h3 h4 h5 Q hQ Q' e hlo =>
      h π w hw P hP μs hprod πj h1 h2 h3 h4 h5 Q hQ Q' e ((liesOver_iff C).1 hlo)⟩

theorem distinctBC_iff (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)] (B : OrderBasis) :
    Risch.GC.C6a.DistinctBC S₀ S C B ↔ Risch.GK.BC.DistinctBC (Rat.castHom K) S₀ S C B :=
  Iff.rfl

/-- `Algebra.IsAlgebraic ℚ K` is the generic hypothesis at `Rat.castHom K` (one `ℚ`-algebra structure). -/
theorem isAlgebraic_rat (hK : Algebra.IsAlgebraic ℚ K) :
    letI := (Rat.castHom K).toAlgebra; Algebra.IsAlgebraic ℚ K := by
  convert hK; exact Subsingleton.elim _ _

end Risch.GK.BC.RatC6a
