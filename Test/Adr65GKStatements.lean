import Risch

/-!
# ADR 0065 field-generic class C, group 1 (GK-1): its statements (§28.49), machine-checked against the repository

Each signed theorem is restated verbatim from its frozen draft (stage 1, signed draft v1, ADR 0065 §28.49:
`~/scratch/adr65/s1/Draft.v1.lean`): S-K0 (`holds_ofK`, `completeOn2_of_K`), S-K0b (`CompleteOn2K.sound_hom`) and S-K5
(`exists_algRealK`); and from D-K1 amendment A (§28.52, signed off 2026-12-22: `~/scratch/adr65/s1/dk1a/Draft.lean`,
namespace `Risch.AlgCK.A` there): S-K6 (`checkPres_sound`), S-K7a (`presComplete_Q`) and S-K7b (`presComplete_NF`).
Each is proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as `Test/Adr65C7bStatements.lean`). The copies live in `Risch.AlgCK.Pin`, so the names
in their texts resolve to the library's definitions; their section variables are the drafts' (`sound_hom` under the
draft's `omit … in`). Every definition named in a pinned statement, transitively within `Risch/GK/Defs.lean`, is
body-pinned (`rfl` against a verbatim copy; definitions by pattern matching by their equations; the data structures,
the answer type and the `Prop` structure `CompleteOn2K` by their constructors' types; `AlgResult2K` also by its case
analysis). From amendment A: `PresW`, `ClassCBase` and the `Prop` class `PresComplete` by their constructors' types;
`presField`, `ιOf`, `backOf`, `checkPres`, `presOf`, `invQ` and the `NF P` producer `presNF` (part of the run's
provenance) by `rfl` against verbatim copies; and `ClassCBase`'s two instances, at `ℚ` and at `NF P`, by their data
fields `fs`, `d`, `coordQ`, `basis`, `pres` (the proof fields are propositions). The runs `integrateMCcK`,
`integrateMCcQ` and the headlines S-K1, S-K2 are not in the library yet (stage 2) and are not pinned here. If a
repository text drifts, this file stops compiling. Negative control: `scripts/test_adr65gk_statements.py` (parts a-d:
`test_adr65gk_`, `test_adr65gkb_`, `test_adr65gkc_`, `test_adr65gkd_statements.py`). Docstrings are not compared.
-/

set_option linter.unusedVariables false
-- the copies are proved uniformly by `apply <repo lemma> <;> assumption`, which leaves no goal for some
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GCInt
open scoped Differential

namespace Risch.AlgCK.Pin

/-! ### Statements S-K0, S-K0b, S-K5 (signed draft v1, §28.49) -/

section Transfer

-- S-K0 (the one non-definitional correspondence)
theorem holds_ofK {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (r : AlgResult2K ℚ (toK inp)) :
    (ofK r).Holds R ↔ r.Holds (toKR R) := by
  apply _root_.Risch.AlgCK.holds_ofK <;> assumption
example : type_of% @holds_ofK.{u} = type_of% @_root_.Risch.AlgCK.holds_ofK.{u} := rfl
#same_binders holds_ofK _root_.Risch.AlgCK.holds_ofK

-- S-K0 (the transfer)
theorem completeOn2_of_K (run : (inp : AlgInput) → AlgResult2 inp)
    (runK : (inp : AlgInputK ℚ) → AlgResult2K ℚ inp) (h : ∀ inp, run inp = ofK (runK (toK inp)))
    (S : AlgInput → Prop) (hc : CompleteOn2K ℚ (fun i => S ⟨i.C, i.num, i.den⟩) runK) : CompleteOn2 S run := by
  apply _root_.Risch.AlgCK.completeOn2_of_K <;> assumption
example : type_of% @completeOn2_of_K =
  type_of% @_root_.Risch.AlgCK.completeOn2_of_K := rfl
#same_binders completeOn2_of_K _root_.Risch.AlgCK.completeOn2_of_K

end Transfer

section SoundHom

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]

-- S-K0b (`sound_hom`; analytic's request)
omit [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] in
theorem CompleteOn2K.sound_hom {S : AlgInputK K₀ → Prop} {run : (inp : AlgInputK K₀) → AlgResult2K K₀ inp}
    (hc : CompleteOn2K K₀ S run) (inp : AlgInputK K₀) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (κ : K₀ →+* Ck) :
    letI : Algebra K₀ Ck := κ.toAlgebra
    letI : Algebra K₀ L := ((algebraMap Ck L).comp κ).toAlgebra
    ∀ R : AlgRealK inp Ck L, (run inp).Holds R := by
  apply _root_.Risch.AlgCK.CompleteOn2K.sound_hom <;> assumption
example : type_of% @CompleteOn2K.sound_hom =
  type_of% @_root_.Risch.AlgCK.CompleteOn2K.sound_hom := rfl
#same_binders CompleteOn2K.sound_hom _root_.Risch.AlgCK.CompleteOn2K.sound_hom

end SoundHom

section NonVacuity

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]

-- S-K5 (non-vacuity, checklist item 10)
theorem exists_algRealK {inp : AlgInputK K₀} (hS : SCK inp) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure K₀) L) (_ : Algebra K₀ L)
      (_ : CharZero L), Nonempty (AlgRealK inp (AlgebraicClosure K₀) L) := by
  apply _root_.Risch.AlgCK.exists_algRealK <;> assumption
example : type_of% @exists_algRealK =
  type_of% @_root_.Risch.AlgCK.exists_algRealK := rfl
#same_binders exists_algRealK _root_.Risch.AlgCK.exists_algRealK

end NonVacuity

/-! ### Definitions D-K0: the class C specification over `K₀` -/

section SpecK

variable {K₀ : Type} [Field K₀]

-- AlgInputK, by its constructor's type
example : type_of% @_root_.Risch.AlgCK.AlgInputK.mk =
  ({K₀ : Type} → [inst : Field K₀] → Curve K₀ → List (Poly K₀) → Poly K₀ → _root_.Risch.AlgCK.AlgInputK K₀) := rfl

-- AlgInputK.Valid
example (inp : AlgInputK K₀) : _root_.Risch.AlgCK.AlgInputK.Valid inp =
  (inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0) := rfl

-- SCK
example (inp : AlgInputK K₀) : _root_.Risch.AlgCK.SCK inp = (inp.Valid ∧ AbsIrr inp.C) := rfl

-- AEltK, AlgAntider2K, by their constructors' types
example : type_of% @_root_.Risch.AlgCK.AEltK.mk =
  ({K₀ : Type} → [inst : Field K₀] → List (List (Poly K₀)) → List (Poly K₀) → _root_.Risch.AlgCK.AEltK K₀) := rfl
example : type_of% @_root_.Risch.AlgCK.AlgAntider2K.mk =
  ({K₀ : Type} → [inst : Field K₀] → AEltK K₀ → List (Poly K₀ × List (Poly K₀ × AEltK K₀)) →
    _root_.Risch.AlgCK.AlgAntider2K K₀) := rfl

-- AlgResult2K, by its constructors' types and its case analysis (no other constructor)
example : type_of% @_root_.Risch.AlgCK.AlgResult2K.integral =
  ({K₀ : Type} → [inst : Field K₀] → {inp : AlgInputK K₀} → AlgAntider2K K₀ →
    _root_.Risch.AlgCK.AlgResult2K K₀ inp) := rfl
example : type_of% @_root_.Risch.AlgCK.AlgResult2K.notElementary =
  ({K₀ : Type} → [inst : Field K₀] → {inp : AlgInputK K₀} → _root_.Risch.AlgCK.AlgResult2K K₀ inp) := rfl
example : type_of% @_root_.Risch.AlgCK.AlgResult2K.refused =
  ({K₀ : Type} → [inst : Field K₀] → {inp : AlgInputK K₀} → AlgRefuse →
    _root_.Risch.AlgCK.AlgResult2K K₀ inp) := rfl
example : type_of% @_root_.Risch.AlgCK.AlgResult2K.casesOn.{u} =
  ({K₀ : Type} → [inst : Field K₀] → {inp : AlgInputK K₀} → {motive : AlgResult2K K₀ inp → Sort u} →
    (t : AlgResult2K K₀ inp) → ((a : AlgAntider2K K₀) → motive (.integral a)) → motive .notElementary →
    ((why : AlgRefuse) → motive (.refused why)) → motive t) := rfl

-- AlgRealK, by its constructor's type
example : type_of% @_root_.Risch.AlgCK.AlgRealK.mk.{u} =
  ({K₀ : Type} → [inst : Field K₀] → {inp : AlgInputK K₀} → {Ck L : Type u} → [inst : Field Ck] →
    [inst : Field L] → [inst : Differential L] → [inst : Algebra K₀ L] → [inst : Algebra Ck L] →
    [inst : CharZero L] → (x y : L) → x′ = 1 →
    inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K₀ L) x) y = 0 →
    (∀ k : Ck, (algebraMap Ck L k)′ = 0) →
    (∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range) →
    IntermediateField.adjoin Ck {x, y} = ⊤ → _root_.Risch.AlgCK.AlgRealK inp Ck L) := rfl

section Meaning
variable {inp : AlgInputK K₀} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K₀ Ck] [Field L]
  [Differential L] [Algebra K₀ L] [Algebra Ck L] [CharZero L]

-- AlgRealK.vx
example (R : AlgRealK inp Ck L) (p : Poly K₀) : _root_.Risch.AlgCK.AlgRealK.vx R p =
  (CPolynomial.toPoly p).eval₂ (algebraMap K₀ L) R.x := rfl

-- AlgRealK.gVal
example (R : AlgRealK inp Ck L) : _root_.Risch.AlgCK.AlgRealK.gVal R =
  (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den := rfl

-- cvalK
example (ρ : Ck) (c : Poly K₀) : _root_.Risch.AlgCK.cvalK ρ c = (CPolynomial.toPoly c).eval₂ (algebraMap K₀ Ck) ρ := rfl

-- AlgRealK.kx
example (R : AlgRealK inp Ck L) (ρ : Ck) (a : List (Poly K₀)) : _root_.Risch.AlgCK.AlgRealK.kx R ρ a =
  ∑ j ∈ Finset.range a.length, algebraMap Ck L (cvalK ρ (a.getD j 0)) * R.x ^ j := rfl

-- AlgRealK.eval
example (R : AlgRealK inp Ck L) (ρ : Ck) (e : AEltK K₀) : _root_.Risch.AlgCK.AlgRealK.eval R ρ e =
  (∑ i ∈ Finset.range e.num.length, R.kx ρ (e.num.getD i []) * R.y ^ i) / R.kx ρ e.den := rfl

-- rootsZK
open Classical in
example (R : Poly K₀) : _root_.Risch.AlgCK.rootsZK Ck R =
  ((CPolynomial.toPoly R).map (algebraMap K₀ Ck)).roots.toFinset := rfl

-- blockValK
example (R : AlgRealK inp Ck L) (b : Poly K₀ × List (Poly K₀ × AEltK K₀)) : _root_.Risch.AlgCK.blockValK R b =
  ∑ ρ ∈ rootsZK Ck b.1,
    (b.2.map fun cu => algebraMap Ck L (cvalK ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum := rfl

-- AlgResult2K.Holds, by its equations
example (R : AlgRealK inp Ck L) (a : AlgAntider2K K₀) :
    _root_.Risch.AlgCK.AlgResult2K.Holds R (.integral a) =
      ((∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      R.kx 0 a.v.den ≠ 0 ∧
      (∀ b ∈ a.blocks, ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockValK R)).sum) := rfl
example (R : AlgRealK inp Ck L) : _root_.Risch.AlgCK.AlgResult2K.Holds R .notElementary =
  ¬ HasElementaryIntegralAnyConstants L R.gVal := rfl
example (R : AlgRealK inp Ck L) (w : AlgRefuse) : _root_.Risch.AlgCK.AlgResult2K.Holds R (.refused w) = True := rfl

end Meaning

-- meaningK, by its equations
example (S : AlgInputK K₀ → Prop) (inp : AlgInputK K₀) :
  _root_.Risch.AlgCK.meaningK S inp .invalidCurve = (inp.C.Valid = false) := rfl
example (S : AlgInputK K₀ → Prop) (inp : AlgInputK K₀) :
  _root_.Risch.AlgCK.meaningK S inp .reducible = ¬ Irreducible inp.C.toPolyK := rfl
example (S : AlgInputK K₀ → Prop) (inp : AlgInputK K₀) :
  _root_.Risch.AlgCK.meaningK S inp .zeroDenominator = (inp.den = 0) := rfl
example (S : AlgInputK K₀ → Prop) (inp : AlgInputK K₀) :
  _root_.Risch.AlgCK.meaningK S inp .outOfScope = ¬ S inp := rfl

-- CompleteOn2K (a `Prop` structure named by the signed statements), by its constructor's type
example : type_of% @_root_.Risch.AlgCK.CompleteOn2K.mk =
  ({K₀ : Type} → [inst : Field K₀] → {S : AlgInputK K₀ → Prop} →
    {run : (inp : AlgInputK K₀) → AlgResult2K K₀ inp} →
    (∀ (inp : AlgInputK K₀) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K₀ Ck] [Field L]
      [Differential L] [Algebra K₀ L] [Algebra Ck L] [IsScalarTower K₀ Ck L] [CharZero L]
      (R : AlgRealK inp Ck L), (run inp).Holds R) →
    (∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why) →
    (∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why) →
    (∀ inp why, run inp = .refused why → meaningK S inp why) →
    _root_.Risch.AlgCK.CompleteOn2K K₀ S run) := rfl

end SpecK

/-! ### Definitions D-K0: the conversions from and to the signed ℚ types -/

-- toK
example (inp : AlgInput) : _root_.Risch.AlgCK.toK inp = ⟨inp.C, inp.num, inp.den⟩ := rfl

-- ofKE
example (e : AEltK ℚ) : _root_.Risch.AlgCK.ofKE e = ⟨e.num, e.den⟩ := rfl

-- ofKA
example (a : AlgAntider2K ℚ) : _root_.Risch.AlgCK.ofKA a =
  ⟨ofKE a.v, a.blocks.map fun b => (b.1, b.2.map fun cu => (cu.1, ofKE cu.2))⟩ := rfl

-- ofK, by its equations
example {inp : AlgInput} (a : AlgAntider2K ℚ) :
  _root_.Risch.AlgCK.ofK (inp := inp) (.integral a) = .integral (ofKA a) := rfl
example {inp : AlgInput} : _root_.Risch.AlgCK.ofK (inp := inp) .notElementary = .notElementary := rfl
example {inp : AlgInput} (w : AlgRefuse) : _root_.Risch.AlgCK.ofK (inp := inp) (.refused w) = .refused w := rfl

-- toKR
example {inp : AlgInput} {Ck L : Type u} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (R : AlgReal inp Ck L) : _root_.Risch.AlgCK.toKR R =
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩ := rfl

/-! ### Statements S-K6, S-K7a, S-K7b (D-K1 amendment A, signed off 2026-12-22, §28.52) -/

section AmendAStmts
open Risch.NumField

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]

-- S-K6 (soundness of the check)
theorem checkPres_sound (π : Poly K₀) (w : PresW) (h : checkPres π w = true) :
    Fact (Irreducible (presField w).poly) ∧
      ∃ ι : K₀ →+* NF (presField w), (∀ x, ι x = ιOf w x) ∧
        ((CPolynomial.toPoly π).map ι).eval (NF.ofCPoly w.θ) = 0 ∧
        (∀ y : NF (presField w), (((backOf π.natDegree w y).zipIdx).map fun p => ι p.1 * (NF.ofCPoly w.θ) ^ p.2).sum = y) ∧
        (∀ c : List K₀, c.length = π.natDegree →
          backOf π.natDegree w ((c.zipIdx.map fun p => ι p.1 * (NF.ofCPoly w.θ) ^ p.2).sum) = c) := by
  apply _root_.Risch.AlgCK.checkPres_sound <;> assumption
example : type_of% @checkPres_sound = type_of% @_root_.Risch.AlgCK.checkPres_sound := rfl
#same_binders checkPres_sound _root_.Risch.AlgCK.checkPres_sound

end AmendAStmts

section AmendAInst
open Risch.NumField

-- S-K7a (the ℚ instance's completeness)
theorem presComplete_Q : PresComplete ℚ := by
  apply _root_.Risch.AlgCK.presComplete_Q <;> assumption
example : type_of% @presComplete_Q = type_of% @_root_.Risch.AlgCK.presComplete_Q := rfl
#same_binders presComplete_Q _root_.Risch.AlgCK.presComplete_Q

-- S-K7b (the `NF P` instance's completeness)
theorem presComplete_NF {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] :
    PresComplete (NF P) := by
  apply _root_.Risch.AlgCK.presComplete_NF <;> assumption
example : type_of% @presComplete_NF = type_of% @_root_.Risch.AlgCK.presComplete_NF := rfl
#same_binders presComplete_NF _root_.Risch.AlgCK.presComplete_NF

end AmendAInst

/-! ### Definitions D-K1 (amendment A): the base-field interface, the presentation check, its producers and instances -/

section AmendADefs
open Risch.NumField

-- PresW, by its constructor's type
example : type_of% @_root_.Risch.AlgCK.PresW.mk =
  (PQ → List PQ → PQ → List (List ℚ) → _root_.Risch.AlgCK.PresW) := rfl

-- ClassCBase, by its constructor's type
example : type_of% @_root_.Risch.AlgCK.ClassCBase.mk =
  ({K₀ : Type} → [inst : Field K₀] → [inst : DecidableEq K₀] → [inst : CharZero K₀] →
    Risch.AlgC.FactorSystem K₀ → (d : ℕ) → (coordQ : K₀ → Fin d → ℚ) → (basis : Fin d → K₀) →
    (∀ a b, coordQ (a + b) = coordQ a + coordQ b) →
    (∀ (q : ℚ) a, coordQ ((q : K₀) * a) = q • coordQ a) →
    (∀ a, coordQ a = 0 → a = 0) →
    (∀ i, coordQ (basis i) = Pi.single i 1) →
    (Poly K₀ → PresW) → _root_.Risch.AlgCK.ClassCBase K₀) := rfl

-- PresComplete (a `Prop` class named by the signed statements S-K7a/b), by its constructor's type
example : type_of% @_root_.Risch.AlgCK.PresComplete.mk =
  (∀ {K₀ : Type} [inst : Field K₀] [inst : DecidableEq K₀] [inst : CharZero K₀] [inst : ClassCBase K₀],
    (∀ π : Poly K₀, π.leadingCoeff = 1 → Irreducible (CPolynomial.toPoly π) →
      2 ≤ π.natDegree * ClassCBase.d K₀ → checkPres π (ClassCBase.pres π) = true) →
    _root_.Risch.AlgCK.PresComplete K₀) := rfl

section
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]

-- presField
example (w : PresW) : _root_.Risch.AlgCK.presField w =
  if h : 2 ≤ w.M.natDegree then nfParams w.M h else nfParams (pX ^ 2 + 1) Risch.AlgC.M2.two_le_natDegree_sq_add_one :=
  rfl

-- ιOf
example (w : PresW) (x : K₀) : _root_.Risch.AlgCK.ιOf w x =
  ((List.finRange (ClassCBase.d K₀)).map fun j =>
    NF.ofRat (ClassCBase.coordQ x j) * NF.ofCPoly (w.ιb.getD j 0)).sum := rfl

-- backOf
example (n : ℕ) (w : PresW) (y : NF (presField w)) : _root_.Risch.AlgCK.backOf (K₀ := K₀) n w y =
  let dM := (presField w).d
  (List.range n).map fun i => ((List.finRange (ClassCBase.d K₀)).map fun j =>
    (((List.finRange dM).map fun l => ((w.back.getD (i * ClassCBase.d K₀ + j.val) []).getD l.val 0) * NF.coord y l).sum : ℚ)
      * ClassCBase.basis (K₀ := K₀) j).sum := rfl

-- checkPres
example (π : Poly K₀) (w : PresW) : _root_.Risch.AlgCK.checkPres π w =
  let n := π.natDegree
  let d := ClassCBase.d K₀
  decide (2 ≤ w.M.natDegree) && w.M.leadingCoeff == 1 && checkIrrZ w.M (Risch.AlgC.zcertOf w.M) &&
    w.M.natDegree == n * d &&
    ιOf w (1 : K₀) == 1 &&
    ((List.finRange d).all fun i => (List.finRange d).all fun j =>
      ιOf w (ClassCBase.basis i * ClassCBase.basis j) == ιOf w (ClassCBase.basis i) * ιOf w (ClassCBase.basis j)) &&
    ((List.range (n + 1)).map fun k => ιOf w (π.coeff k) * (NF.ofCPoly w.θ) ^ k).sum == 0 &&
    ((List.range (presField w).d).all fun k =>
      let y : NF (presField w) := NF.gen ^ k
      (((backOf (K₀ := K₀) n w y).zipIdx).map fun (p : K₀ × ℕ) => ιOf w p.1 * (NF.ofCPoly w.θ) ^ p.2).sum == y) := rfl

-- presOf (the presentation the run uses)
example (π : Poly K₀) : _root_.Risch.AlgCK.presOf π =
  let w := ClassCBase.pres π
  if checkPres π w then some w else none := rfl

end

-- invQ
example (A : Array (Array ℚ)) : _root_.Risch.AlgCK.invQ A = (do
  let N := A.size
  let cols ← (List.range N).mapM fun l =>
    match Risch.Linear.solveArr N N A ((Array.range N).map fun r => if r = l then (1 : ℚ) else 0) with
    | .inl x => some x.toList
    | .inr _ => none
  pure ((List.range N).map fun r => cols.map fun c => c.getD r 0) : Option (List (List ℚ))) := rfl

-- the instance at ℚ, by its fields
example : ClassCBase.fs (K₀ := ℚ) = Risch.AlgC.factorSystemQ := rfl
example : ClassCBase.d ℚ = 1 := rfl
example : ClassCBase.coordQ (K₀ := ℚ) = fun x => fun _ => x := rfl
example : ClassCBase.basis (K₀ := ℚ) = fun _ => 1 := rfl
example : ClassCBase.pres (K₀ := ℚ) = fun π =>
  ⟨π, [1], pX, (List.range π.natDegree).map fun i => (List.range π.natDegree).map fun l => if i = l then 1 else 0⟩ :=
  rfl

section NFInst
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

-- presNF (the `NF P` producer: part of the run's provenance)
example (π : Poly (NF P)) : _root_.Risch.AlgCK.presNF π =
  let f := Risch.GC.C6a.flattenNF π
  let w0 : PresW := ⟨f.M, [], 0, []⟩
  let β : NF (presField w0) := NF.ofCPoly f.β
  let α : NF (presField w0) := NF.ofCPoly f.α
  let n := π.natDegree
  let dM := (presField w0).d
  -- column (i·d + j) is coords(βʲ αⁱ); rows are NF M's coordinates
  let colv (c : ℕ) : NF (presField w0) := β ^ (c % P.d) * α ^ (c / P.d)
  let A : Array (Array ℚ) := (Array.range dM).map fun r => (Array.range (n * P.d)).map fun c =>
    if h : r < dM then NF.coord (colv c) ⟨r, h⟩ else 0
  ⟨f.M, (List.range P.d).map fun j => NF.toCPoly (β ^ j), f.α, (invQ A).getD []⟩ := rfl

-- the instance at `NF P`, by its fields
example : ClassCBase.fs (K₀ := NF P) = Risch.AlgC.F2.factorSystemNF P := rfl
example : ClassCBase.d (NF P) = P.d := rfl
example : ClassCBase.coordQ (K₀ := NF P) = NF.coord := rfl
example : ClassCBase.basis (K₀ := NF P) = fun i => NF.ofCoord (Pi.single i 1) := rfl
example : ClassCBase.pres (K₀ := NF P) = presNF := rfl

end NFInst

end AmendADefs

end Risch.AlgCK.Pin
