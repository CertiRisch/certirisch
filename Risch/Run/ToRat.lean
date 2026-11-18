import Risch.Tower.Level

/-!
# Reading rational constants (unverified helpers)

`ToRat.toRat?` reads an element as a rational if it is one. It is **unverified**: every use either
checks its output (the log-part producer's roots, `rootOkG`; O3's rational matrix,
`ratWitnessOk`) or is a producer whose output is checked later. Moved here from
`Risch/Run/Run.lean` (P10c, O3) so that the pipeline can use it.
-/

namespace Risch.Run

/-- A constant of `K` read as a rational, if it is one (unverified helper).

**Signed off as a new class (ADR 0005 "P10c status 5").** The class itself assumes nothing about
the reader. Some uses need no correctness: `solveSel_eq` gives the same answer as `solveArr` for
**any** reader (a wrong `toRat?` changes only speed), and `rootOkG`, `ratWitnessOk` (in `reduceX`)
check its output. **Other uses do rely on a lawful reader (sound, and complete on rationals), and
their correctness lemmas assume it explicitly** (`Risch.Exp.OracleSpec.ToRatLawful`, or
`lvlToRat_sound`/`lvlToRat_ratCast` for the level reader): `intLimFrom`'s `none → .no` exit and the
exp oracles' `.no` exits use completeness, and the log part's totality, certificate-completeness and
`unknown` lemmas use soundness (`lvlToRat_sound`) (ADR 0039 §12). -/
class ToRat (K : Type) where
  toRat? : K → Option ℚ

instance : ToRat ℚ := ⟨some⟩

instance {K : Type} [Field K] [DecidableEq K] [ToRat K] : ToRat (Frac K) where
  toRat? f :=
    if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then
      ToRat.toRat? (f.1.num.coeff 0 / f.1.den.coeff 0)
    else none

/-- Reading a rational constant at level `n` (unverified helper). -/
def lvlToRat : (n : ℕ) → Lvl n → Option ℚ
  | 0 => ToRat.toRat? (K := Frac ℚ)
  | n + 1 =>
    letI : ToRat (Lvl n) := ⟨lvlToRat n⟩
    ToRat.toRat? (K := Frac (Lvl n))

instance (n : ℕ) : ToRat (Lvl n) := ⟨lvlToRat n⟩

end Risch.Run
