import Risch.Const.LogK

/-!
# ADR 0039 D6c: the constant reader over `K₀` and the factor producer

D6c signed off by the lead (ADR 0039 Part 2, 2026-11-18; Appendix C): `ToConst` (a reader of
`K₀`-constants; `ToRat` is its `ℚ` instance), `ToConstLawful`, the level reader `lvlToConst` with its
law **`lvlToConst_lawful` (proved here, M1)**, `readMonicK`, and the factor producer
(`FactorProducer`: today's path `ofQ`, dynamic evaluation `dyn`, the base's `dyn0`).
-/

namespace Risch.S2

open Risch Risch.Run

set_option linter.unusedSectionVars false

/-! ## D6c. The constant reader over `K₀`, and the factor producer (review M-5, Q4; v2: M-2) -/

/-- **D6c.** A reader of `K₀`-constants in a field `K` (unverified, as `ToRat`; `ToRat` is its
`ℚ` instance). -/
class ToConst (K₀ K : Type) where
  toConst? : K → Option K₀

instance {K : Type} [ToRat K] : ToConst ℚ K := ⟨ToRat.toRat?⟩

/-- **D6c.** Lawful along `ι : K₀ →+* K` (sound and complete on `K₀`), as D4 for `ℚ`. -/
class ToConstLawful (K₀ K : Type) [Field K₀] [Field K] [ToConst K₀ K] (ι : K₀ →+* K) : Prop where
  sound : ∀ (a : K) (c : K₀), ToConst.toConst? a = some c → a = ι c
  complete : ∀ c : K₀, ToConst.toConst? (ι c) = some c

/-- **(proved)** at `K₀ = ℚ`, `ToConstLawful` along `Rat.castHom` is D4's `ToRatLawful`. -/
theorem toConstLawful_ofQ (K : Type) [Field K] [CharZero K] [ToRat K] :
    ToConstLawful ℚ K (Rat.castHom K) ↔ ToRatLawful K := by
  constructor
  · intro h
    exact ⟨fun q => h.complete q, fun a q hq => h.sound a q hq⟩
  · intro h
    exact ⟨fun a q hq => h.sound a q hq, fun q => h.ratCast q⟩

section Read
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

/-- **D6c (v2, M-2). The reader on fractions** (`ToRat (Frac K)`'s body with `ℚ ↦ K₀`): a fraction
whose numerator and denominator are constants is read through the lower reader `r`. -/
def fracToConst {K : Type} [Field K] [DecidableEq K] (r : K → Option K₀) (f : Frac K) :
    Option K₀ :=
  if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then r (f.1.num.coeff 0 / f.1.den.coeff 0)
  else none

/-- **D6c (v2, M-2). `dyn`'s reader on a level** (`lvlToRat` with `ℚ ↦ K₀`). -/
def lvlToConst [CharZero K₀] : (n : ℕ) → LvlK K₀ n → Option K₀
  | 0 => fracToConst (K := K₀) some
  | n + 1 => fracToConst (K := LvlK K₀ n) (lvlToConst n)

/-- **D6c (v2, M-2). `dyn`'s reader instance** on every level over `K₀`. -/
instance lvlToConstInst [CharZero K₀] (n : ℕ) : ToConst K₀ (LvlK K₀ n) := ⟨lvlToConst n⟩

/-- **The fraction reader is lawful over a lawful one** (the `K₀` form of `lvlToRat`'s successor
step): if `r` is sound and complete along `ι`, `fracToConst r` is along `Frac.C ∘ ι`. -/
theorem fracToConst_lawful {K : Type} [Field K] [DecidableEq K] (r : K → Option K₀) (ι : K₀ →+* K)
    (hs : ∀ a c, r a = some c → a = ι c) (hc : ∀ c, r (ι c) = some c) :
    (∀ (f : Frac K) c, fracToConst r f = some c → f = Frac.C (ι c)) ∧
      ∀ c, fracToConst r (Frac.C (ι c)) = some c := by
  refine ⟨fun f c h => ?_, fun c => ?_⟩
  · unfold fracToConst at h
    split_ifs at h with hdeg
    have hq := hs _ c h
    apply Frac.toRF_injective
    rw [Frac.toRF_of_natDegree_zero f hdeg.1 hdeg.2, hq, Frac.toRF_C]
  · have h := Frac.repr_of_toRF_eq_C (Frac.C (ι c)) (ι c) (Frac.toRF_C _)
    unfold fracToConst
    rw [h.1, h.2]
    simp only [CompPoly.CPolynomial.natDegree_C, CompPoly.CPolynomial.natDegree_one,
      Poly.coeff_C_zero', Poly.coeff_one_zero', div_one, and_self, ↓reduceIte]
    exact hc c

theorem lvlToConst_lawful_aux [CharZero K₀] : (n : ℕ) →
    (∀ (a : LvlK K₀ n) c, lvlToConst (K₀ := K₀) n a = some c → a = LvlK.cst (K := K₀) n c) ∧
      ∀ c : K₀, lvlToConst (K₀ := K₀) n (LvlK.cst (K := K₀) n c) = some c
  | 0 => fracToConst_lawful (K := K₀) some (RingHom.id K₀) (fun _ _ h => Option.some.inj h)
      (fun _ => rfl)
  | n + 1 => fracToConst_lawful (K := LvlK K₀ n) (lvlToConst (K₀ := K₀) n) (LvlK.cst (K := K₀) n)
      (lvlToConst_lawful_aux n).1 (lvlToConst_lawful_aux n).2

/-- **(proved, M1; v2 M-2) `dyn`'s reader law:** sound and complete along `LvlK.cst n` at every level
(the `K₀` form of `lvlToRat_sound`/`lvlToRat_ratCast`). Its consumer is `logStageK_dyn_ok`. -/
theorem lvlToConst_lawful [CharZero K₀] (n : ℕ) : ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n) :=
  ⟨fun a c h => (lvlToConst_lawful_aux n).1 a c h, fun c => (lvlToConst_lawful_aux n).2 c⟩

end Read

/-- **(proved; conservativity)** at `K₀ = ℚ`, `dyn`'s level reader is `lvlToRat`. -/
theorem lvlToConst_ofQ : (n : ℕ) → lvlToConst (K₀ := ℚ) n = lvlToRat n
  | 0 => rfl
  | n + 1 => by
    show fracToConst (lvlToConst n) = _
    rw [lvlToConst_ofQ n]
    rfl

section Read2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [ToConst K₀ K]

/-- **D6c.** The monic part of `R ∈ K[z]` read into `K₀[z]` (`readMonic` with `ℚ ↦ K₀`). -/
def readMonicK (R : Poly K) : Option (Poly K₀) :=
  let cs := (List.range (R.natDegree + 1)).map fun i =>
    (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀)
  if cs.any Option.isNone then none else
    some (CompPoly.CPolynomial.ofArray (cs.map fun c => c.getD 0).toArray)

end Read2

/-- **(proved; conservativity)** at `K₀ = ℚ`, `readMonicK` is `readMonic`. -/
theorem readMonicK_ofQ {K : Type} [Field K] [DecidableEq K] [ToRat K] (R : Poly K) :
    readMonicK (K₀ := ℚ) R = readMonic R := rfl

/-- **D6c, M-5 (v2: M-2's corrections). The factor producer** of the log part, **all unverified**:
- `read`: the monic part of a polynomial over `K` read into `K₀[z]`. It is used **twice** today: on
  the resultant `R` (`logPartB`), and **inside dynamic evaluation**, on a split's monic gcd
  (`unitTest`, `Run.lean:210`); M1's stage uses `read` at both places.
- `sqfree`: the squarefree part `Rq` of the read resultant.
- `roots`: explicit roots in `K₀` of `Rq` (each gives a log term only after its `gcd` is built and
  the certificate is checked).
- `factors`: a factorization of **`rest`** (`Rq` with the explicit roots divided out, `restQ`), not
  of `R` (today: `factorsOf rest (Rs rest)`; a proposed factorization passes `factorWitnessOk`'s
  `K₀` form or is replaced by `[rest]`). -/
structure FactorProducer (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] where
  read : Poly K → Option (Poly K₀)
  sqfree : Poly K₀ → Poly K₀
  roots : Poly K₀ → List K₀
  factors : Poly K₀ → List (Poly K₀)

/-- **D6c. The `ℚ` instance is today's path**: `readMonic` (on `R` and in `unitTest`), `sqfreeQ`,
`fastRationalRoots`, and `logStage`'s factor source `Rs := fun R => [R]`, applied to `rest`. -/
def FactorProducer.ofQ (K : Type) [Field K] [DecidableEq K] [ToRat K] : FactorProducer ℚ K :=
  ⟨readMonic, sqfreeQ, Poly.fastRationalRoots, fun rest => [rest]⟩

/-- **D6c, Q4. Over `K₀`: dynamic evaluation only.** No root finder or factorizer over `K₀`: no
explicit roots, the whole `rest` one root sum (dynamic evaluation splits it on demand, reading each
split with `read`). The squarefree part is `R / gcd(R, R′)` as for `ℚ`. Its reader is the
`ToConst K₀ K` instance (on levels: `lvlToConstInst`, law `lvlToConst_lawful`). -/
def FactorProducer.dyn (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] [ToConst K₀ K] : FactorProducer K₀ K :=
  ⟨readMonicK, fun R => CompPoly.CPolynomial.divR R
      (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R)),
    fun _ => [], fun rest => [rest]⟩

/-- **D6c (v3, re-review L-1). `K₀`'s reader of itself** (`some`), for the base stage's producer.
Not an instance: at `K₀ = ℚ` it would overlap `ToRat ℚ`'s `ToConst ℚ ℚ`. -/
def selfConst (K₀ : Type) : ToConst K₀ K₀ := ⟨some⟩

section Self
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **(proved)** `selfConst` is lawful along `id`. -/
theorem selfConst_lawful : @ToConstLawful K₀ K₀ _ _ (selfConst K₀) (RingHom.id K₀) :=
  @ToConstLawful.mk K₀ K₀ _ _ (selfConst K₀) (RingHom.id K₀)
    (fun _ _ h => Option.some.inj h) (fun _ => rfl)

/-- **D6c (v3, re-review L-1). The base stage's producer over `K₀`:** `dyn` reading `K₀` by
`selfConst`. -/
def FactorProducer.dyn0 (K₀ : Type) [Field K₀] [DecidableEq K₀] : FactorProducer K₀ K₀ :=
  @FactorProducer.dyn K₀ _ _ K₀ _ _ (selfConst K₀)

end Self

end Risch.S2
