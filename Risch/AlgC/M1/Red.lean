import Risch.AlgC.M1.LinIff

/-!
# ADR 0054 amendment A item 4: the reduced input

`red inp` reduces the numerator mod `yⁿ − T` (`yreduce`); it has the same integrand in every
realization (`gVal_red`), so `S10 (red inp) ↔ S10 inp` (`S10_red_iff`). The residue clauses and
`integrateM10` work on `red inp`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5

/-- **Amendment A item 4.** The input with its numerator reduced mod `yⁿ − T`. -/
def red (inp : AlgInput) : AlgInput := { inp with num := yreduce inp.C.n inp.C.low inp.num }

/-- A realization of `inp` is one of `red inp` (same curve). -/
def _root_.Risch.AlgC.AlgReal.toRed {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (R : AlgReal inp Ck L) : AlgReal (red inp) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩

/-- And conversely. -/
def _root_.Risch.AlgC.AlgReal.ofRed {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (R : AlgReal (red inp) Ck L) : AlgReal inp Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩

/-- **`red` keeps the integrand.** -/
theorem gVal_red {inp : AlgInput} (hS : superM1 inp.C = true) {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    R.toRed.gVal = R.gVal := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  have hv : (gin inp).C.low.length = (gin inp).C.n := low_length_of_superM1 hS
  have h1 : ∀ u : List PQ, (∑ i ∈ Finset.range u.length, R.vx (u.getD i 0) * R.y ^ i) = G.vy u := fun u => rfl
  have h2 := congrArg G.toFF (yval_yreduce (C := (gin inp).C) hv inp.num)
  rw [G.toFF_yval, G.toFF_yval] at h2
  show (∑ i ∈ Finset.range (yreduce inp.C.n inp.C.low inp.num).length,
      R.vx ((yreduce inp.C.n inp.C.low inp.num).getD i 0) * R.y ^ i) / R.vx inp.den = _
  rw [AlgReal.gVal, h1, h1]
  exact congrArg (· / R.vx inp.den) h2

lemma ResidueFree_red_iff {inp : AlgInput} (hS : superM1 inp.C = true) :
    ResidueFree (red inp) ↔ ResidueFree inp := by
  constructor
  · intro h Ck L _ _ _ _ _ _ _ R p
    have := h Ck L R.toRed p
    rwa [gVal_red hS] at this
  · intro h Ck L _ _ _ _ _ _ _ R p
    have := h Ck L R.ofRed p
    rwa [← gVal_red hS R.ofRed] at this

/-- **`S10 (red inp) ↔ S10 inp`** (amendment A item 4). -/
theorem S10_red_iff (inp : AlgInput) : S10 (red inp) ↔ S10 inp := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (ResidueFree_red_iff (inp := inp) h1).1 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (ResidueFree_red_iff (inp := inp) h1).2 h3⟩

end Risch.AlgC.M1
