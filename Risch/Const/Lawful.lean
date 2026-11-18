import Risch.Const.QT
import Risch.Exp.Spec.OracleAB
import Risch.NumField.Field

/-!
# ADR 0039 D4: the lawful constant reader

`ToRat` is unverified (ADR 0005); the integer test in `intLimFrom` and the reading of the
Rothstein–Trager resultant need it lawful on the level's constants. D4 signed off by the lead
(ADR 0039 Part 1, 2026-11-17; Appendix A). S4 (today's level reader is lawful), S5 (the fraction
reader is lawful over a lawful one) and **S12** (`nfToRat_lawful`, proved here, M0).
-/

namespace Risch.S2

open Risch Risch.Run Risch.NumField CompPoly.Extension

/-- **D4.** A lawful reader: complete on rationals and sound. **v2 (review M-3):** a class wrapper
around the existing `Risch.Exp.OracleSpec.ToRatLawful` (a `Prop` def with the same two laws, used
by the exp oracles' proofs), so the run's and the oracles' notions are one (`toRatLawful_iff`).
**Both laws are used:** `ratCast` (completeness) is what `intLimFrom`'s `toRat? c = none → .no`
exit needs, `sound` is what its `some q` exit needs (review M-2). -/
class ToRatLawful (K : Type) [Field K] [CharZero K] [ToRat K] : Prop where
  ratCast : ∀ q : ℚ, ToRat.toRat? (q : K) = some q
  sound : ∀ (a : K) (q : ℚ), ToRat.toRat? a = some q → a = (q : K)

/-- **D4 (v2, M-3).** The wrapper is the existing definition. -/
theorem toRatLawful_iff (K : Type) [Field K] [CharZero K] [ToRat K] :
    ToRatLawful K ↔ Risch.Exp.OracleSpec.ToRatLawful K :=
  ⟨fun h => ⟨h.sound, h.ratCast⟩, fun h => ⟨h.2, h.1⟩⟩

instance : ToRatLawful ℚ where
  ratCast q := by simp [ToRat.toRat?]
  sound a q h := by
    have : a = q := Option.some.inj h
    simp [this]

/-- **S4 (proved; conservativity).** Today's level reader is lawful: v2 (M-3), the existing
`Risch.Exp.OracleSpec.lvlToRat_lawful` through the wrapper. -/
instance toRatLawfulLvl (n : ℕ) : ToRatLawful (Lvl n) :=
  (toRatLawful_iff (Lvl n)).mpr (Risch.Exp.OracleSpec.lvlToRat_lawful n)

instance (k : ℕ) : ToRatLawful (QT k) := toRatLawfulLvl k

/-- **S5 (proved in v2, M-3).** The fraction reader is lawful over a lawful reader: the generic form
of `lvlToRat_ratCast`/`lvlToRat_sound_aux`'s successor step. -/
theorem toRatLawful_frac {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [hK : ToRatLawful K] : ToRatLawful (Frac K) where
  ratCast q := by
    have h := Frac.repr_of_toRF_eq_C (K := K) (q : Frac K) (q : K) (by simp)
    simp only [ToRat.toRat?]
    rw [h.1, h.2]
    simp only [CompPoly.CPolynomial.natDegree_C, CompPoly.CPolynomial.natDegree_one,
      Poly.coeff_C_zero', Poly.coeff_one_zero', div_one, and_self, ite_true]
    exact hK.ratCast q
  sound a q hq := by
    simp only [ToRat.toRat?] at hq
    split_ifs at hq with hdeg
    have h := hK.sound _ q hq
    apply Frac.toRF_injective
    rw [Frac.toRF_of_natDegree_zero (K := K) a hdeg.1 hdeg.2, h]
    rw [Frac.toRF_ratCast, map_ratCast]

/-! ## The reader on `NF P` -/

theorem nf_coord_ofCoord {P : CompPoly.Extension.ExtensionParams ℚ} (c : Fin P.d → ℚ) : NF.coord (Risch.NumField.NF.ofCoord c : Risch.NumField.NF P) = c := by
  funext i; simp only [NF.coord, NF.ofCoord, Ext.coeff_ofFn]

theorem nf_ext_coord {P : CompPoly.Extension.ExtensionParams ℚ} {a b : Risch.NumField.NF P} (h : NF.coord a = NF.coord b) : a = b :=
  Ext.ext fun i => congrFun h i

theorem nf_d_pos {P : CompPoly.Extension.ExtensionParams ℚ} : 0 < P.d := by
  rcases Nat.eq_zero_or_pos P.d with h | h
  · exfalso
    have : (0 : NF P) = 1 := nf_ext_coord (funext fun i => absurd i.2 (by omega))
    exact zero_ne_one this
  · exact h

/-- **D4.** The reader on `NF P`: rational iff every coordinate but the constant one is `0`
(lawful: `nfToRat_lawful`, S12). -/
def nfToRat {P : CompPoly.Extension.ExtensionParams ℚ} (a : Risch.NumField.NF P) : Option ℚ :=
  if h : 0 < P.d then
    if ∀ i : Fin P.d, i.val ≠ 0 → Risch.NumField.NF.coord a i = 0 then
      some (Risch.NumField.NF.coord a ⟨0, h⟩) else none
  else none

/-- **S12 (proved, M0).** The `NF P` reader is lawful. (v2, review L-2: `Fact (Irreducible P.poly)` is
kept because `(q : NF P)` and `NF P`'s coordinates are only meaningful through `NF P`'s `Field`
instance, which needs it; `nfToRat` itself, a coordinate test, does not.) -/
theorem nfToRat_lawful {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
    (a : Risch.NumField.NF P) (q : ℚ) : nfToRat a = some q ↔ a = (q : Risch.NumField.NF P) := by
  have hd := nf_d_pos (P := P)
  rw [ratCast_eq_ofRat]
  unfold nfToRat
  simp only [hd, ↓reduceDIte]
  constructor
  · intro h
    split_ifs at h with hz
    cases h
    apply nf_ext_coord
    rw [NF.ofRat, nf_coord_ofCoord]
    funext i
    split_ifs with hi
    · exact congrArg _ (Fin.ext hi)
    · exact hz i hi
  · rintro rfl
    have hc : NF.coord (NF.ofRat q : NF P) = fun i : Fin P.d => if (i : ℕ) = 0 then q else 0 :=
      nf_coord_ofCoord _
    rw [hc]
    simp only [ne_eq, ite_eq_right_iff, ↓reduceIte]
    have hz : ∀ i : Fin P.d, ¬ (i : ℕ) = 0 → (i : ℕ) = 0 → q = 0 := fun _ hi h => absurd h hi
    exact (ite_eq_left_iff.mpr fun h => absurd hz h)

end Risch.S2
