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
fields `fs`, `d`, `coordQ`, `basis`, `pres` (the proof fields are propositions). The D-K2 package (§28.54, signed
off 2026-12-22) is pinned in `Risch.AlgCK.PinDK2` at the end: S-K1, S-K2 and the `NF P` headline, the runs' binders
(amendment B), D-K2's and D-K3's bodies and the stage bodies D-K2 unfolds to. If a repository text drifts, this file
stops compiling. Negative control: `scripts/test_adr65gk_statements.py` (parts a-e: `test_adr65gk_`, `test_adr65gkb_`,
`test_adr65gkc_`, `test_adr65gkd_`, `test_adr65gke_statements.py`). Docstrings are not compared.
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

/-! # The D-K2 package (ADR 0065 §28.54, signed off 2026-12-22). Statements S-K1, S-K2 (amendment B), the `NF P` headline `completeOn_MCcNF`, restated verbatim and proved by
the library lemma of the same name with `type_of%` `rfl` and `#same_binders`; the binders amendment B fixed, pinned by
the runs' types (`integrateMCcK` with `[PresComplete K₀]`; `integrateMCcQ` with no class binder); D-K2's bodies
(`genusMCK`, `integrateMC0K`, `integrateMC1K`, `integrateMCcK`) and D-K3's by `rfl` against verbatim copies; and the
stage bodies D-K2 unfolds to (the ports of C6c-1+2's and C6c-5's signed bodies, in `Risch/GK/C6c/{Tail,RatK,RBK,MixedK}`
and `Risch/GK/C6c5/{RatK1,BaseSearchK,RBK1}`, including item 17's `useFallbackK`), by `rfl` against verbatim copies. -/

namespace Risch.AlgCK.PinDK2

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GCInt
open scoped Differential

/-! ### S-K1, S-K2, the `NF P` headline -/

section SK1
variable {K₀ : Type} [Field K₀]
variable [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] [PresComplete K₀]

-- S-K1 (signed draft v1; amendment A: `[PresComplete K₀]`)
theorem completeOn_MCcK : CompleteOn2K K₀ SCK (integrateMCcK (K₀ := K₀)) := by
  apply _root_.Risch.AlgCK.completeOn_MCcK <;> assumption
example : type_of% @completeOn_MCcK = type_of% @_root_.Risch.AlgCK.completeOn_MCcK := rfl
#same_binders completeOn_MCcK _root_.Risch.AlgCK.completeOn_MCcK

end SK1

-- S-K2 (amendment B: no class binder)
theorem completeOn_MCcQ : CompleteOn2 Risch.GC.C6c.SC integrateMCcQ := by
  apply _root_.Risch.AlgCK.completeOn_MCcQ <;> assumption
example : type_of% @completeOn_MCcQ = type_of% @_root_.Risch.AlgCK.completeOn_MCcQ := rfl
#same_binders completeOn_MCcQ _root_.Risch.AlgCK.completeOn_MCcQ

-- the `NF P` headline (amendment B: the `Fact` its only binder)
theorem completeOn_MCcNF {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] :
    CompleteOn2K (Risch.NumField.NF P) SCK integrateMCcK := by
  apply _root_.Risch.AlgCK.completeOn_MCcNF <;> assumption
example : type_of% @completeOn_MCcNF = type_of% @_root_.Risch.AlgCK.completeOn_MCcNF := rfl
#same_binders completeOn_MCcNF _root_.Risch.AlgCK.completeOn_MCcNF

/-! ### The runs' binders (amendment B) -/

-- D-K2: `[PresComplete K₀]` on the run
example : type_of% @_root_.Risch.AlgCK.integrateMCcK =
  ({K₀ : Type} → [inst : Field K₀] → [DecidableEq K₀] → [CharZero K₀] → [ClassCBase K₀] → [PresComplete K₀] →
    (inp : AlgInputK K₀) → AlgResult2K K₀ inp) := rfl

-- D-K3: no class binder
example : type_of% @_root_.Risch.AlgCK.integrateMCcQ = ((inp : AlgInput) → AlgResult2 inp) := rfl

/-! ### D-K2's and D-K3's bodies -/

section DK2Body
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] [PresComplete K₀]

-- D-K2
example (inp : AlgInputK K₀) : _root_.Risch.AlgCK.integrateMCcK inp =
  (if Risch.GK.C6c.genusMCK inp = 0 then Risch.GK.C6c.integrateMC0K inp else Risch.GK.C6c.integrateMC1K inp :
    AlgResult2K K₀ inp) := rfl

end DK2Body

-- D-K3
example (inp : AlgInput) : _root_.Risch.AlgCK.integrateMCcQ inp = (ofK (integrateMCcK (toK inp)) : AlgResult2 inp) := rfl

end Risch.AlgCK.PinDK2

namespace Risch.GK.C6c.PinDK2

section DK2Stages
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgCK Risch.GK.GCInt
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

-- D-K2a genusMCK
example (inp : AlgInputK K) : _root_.Risch.GK.C6c.genusMCK inp =
  (match R2.absIrrDecide inp.C with
  | .accept _ _ _ _ δ => C5c.genusC δ
  | _ => 0 : ℕ) := rfl

-- D-K2b integrateMC0K
example (inp : AlgInputK K) : _root_.Risch.GK.C6c.integrateMC0K inp =
  (if inp.C.Valid = false then .refused .invalidCurve else
  if inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0 then
      if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0K inp B mc Bi δ
      else rbBranchC0K inp B mc Bi δ
    else .refused .outOfScope
  | _ => .refused .outOfScope : AlgResult2K K inp) := rfl

variable [PresComplete K]

-- D-K2c integrateMC1K
example (inp : AlgInputK K) : _root_.Risch.GK.C6c.integrateMC1K inp =
  (if hv : inp.C.Valid = false then .refused .invalidCurve else
  if hd : inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      if hn : 2 ≤ inp.C.n then
        if hl : inp.C.low.length = inp.C.n then
          if C5c.genusC δ != 0 then
            if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
            else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1Ks inp B mc Bi mci δ hA hn hl
            else rbBranchC1K inp B mc Bi mci δ hA hn hl hd
          else .refused .outOfScope
        else .refused .outOfScope
      else .refused .outOfScope
    else .refused .outOfScope
  | _ => .refused .outOfScope : AlgResult2K K inp) := rfl

end DK2Stages

/-! ### The stage bodies (generated verbatim from the library by `stmt/gen_pins.py`) -/

/-! #### Risch/GK/C6c/Tail.lean -/
section
open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

-- yCoordsC (Risch/GK/C6c/Tail.lean)
example (n : ℕ) (B : OrderBasis K) :
    _root_.Risch.GK.C6c.yCoordsC n B =
  (
    let e1 : List (Poly K) := (List.range n).map fun l => if l = 1 then 1 else 0
    (List.range n).map fun k =>
      lget B.den k * mdet (Risch.GK.M4.P3.colReplV (Risch.GK.C3.nmT B n) n k e1) n / mdet (Risch.GK.C3.nmT B n) n
    : List (Poly K)) := rfl

-- gC (Risch/GK/C6c/Tail.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) :
    _root_.Risch.GK.C6c.gC inp B mc =
  (
    ⟨Risch.GC.C2.toB inp.C.n mc (yCoordsC inp.C.n B) (yreduce inp.C.n inp.C.low inp.num), inp.den⟩
    : BElt K) := rfl

-- remC (Risch/GK/C6c/Tail.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) :
    _root_.Risch.GK.C6c.remC inp B mc =
  (
    (Risch.GK.C3.hermC inp.C B (gC inp B mc)).r
    : BElt K) := rfl

-- antiCoordsC (Risch/GK/C6c/Tail.lean)
example (n : ℕ) (h : BElt K) (us : List (ℕ × ℕ)) (cs : List K) :
    _root_.Risch.GK.C6c.antiCoordsC n h us cs =
  (
    ⟨(List.range n).map fun k => lget h.c k + h.d * ((List.range us.length).map fun t =>
        if (us.getD t (0, 0)).2 = k then pCK (cs.getD t 0) * pXK ^ (us.getD t (0, 0)).1 else 0).sum, h.d⟩
    : BElt K) := rfl

-- aeltOfB (Risch/GK/C6c/Tail.lean)
example (n : ℕ) (B : OrderBasis K) (e : BElt K) :
    _root_.Risch.GK.C6c.aeltOfB n B e =
  (
    Risch.GK.M1.bAElt n ⟨numPolyL B n e.c, e.d * denExcept B n n⟩
    : AEltK K) := rfl

-- residueFreeC (Risch/GK/C6c/Tail.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) :
    _root_.Risch.GK.C6c.residueFreeC inp B mc δ =
  (
    let hw := Risch.GK.C3.hermC inp.C B (gC inp B mc)
    match Risch.GK.C4b.sysC inp.C.n (Risch.GK.C3.derivC inp.C B) hw.r δ with
    | (.sol cs, us) => .integral ⟨aeltOfB inp.C.n B (antiCoordsC inp.C.n hw.h us cs), []⟩
    | (.incons _, _) => .notElementary
    : AlgResult2K K inp) := rfl

end

/-! #### Risch/GK/C6c/RatK.lean -/
section
open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

-- multsZero (Risch/GK/C6c/RatK.lean)
example (m : Mults) :
    _root_.Risch.GK.C6c.multsZero m =
  (m.fin.all (·.all (· == 0)) && m.inf.all (· == 0) : Bool) := rfl

-- coordDivs (Risch/GK/C6c/RatK.lean)
example (Δs : List Mults) :
    _root_.Risch.GK.C6c.coordDivs Δs =
  (
    ((List.finRange (ClassCBase.d K)).zip Δs).filterMap fun jΔ =>
      if multsZero jΔ.2 then none
      else some (jΔ.1, Risch.AlgC.M2.scaleOf jΔ.2, Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf jΔ.2) jΔ.2)
    : List (Fin (ClassCBase.d K) × ℕ × Mults)) := rfl

-- coeffK (Risch/GK/C6c/RatK.lean)
example (j : Fin (ClassCBase.d K)) (c : ℚ) :
    _root_.Risch.GK.C6c.coeffK j c =
  (pCK (ClassCBase.basis j * (c : K)) : Poly K) := rfl

-- finishC (Risch/GK/C6c/RatK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ)
    (bs : List (Poly K × List (Poly K × AEltK K))) :
    _root_.Risch.GK.C6c.finishC inp B mc δ bs =
  (
    match residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))) B mc δ with
    | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
    | .notElementary => .notElementary
    | .refused why => .refused why
    : AlgResult2K K inp) := rfl

-- ratBranchC0K (Risch/GK/C6c/RatK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) :
    _root_.Risch.GK.C6c.ratBranchC0K inp B mc Bi δ =
  (
    match Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) with
    | none => .refused .outOfScope
    | some (m, s, Δs) =>
      let ds := coordDivs (K := K) Δs
      if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2.2 != 0) then .notElementary
      else
        let s' := liftSuppC inp.C s ((ds.map fun gd => precNC inp.C B Bi δ s gd.2.2).foldl max 0)
        let us := ds.map fun gd => prinOfC inp.C B mc Bi δ s' gd.2.2
        if us.all Option.isSome then
          let bs : List (Poly K × List (Poly K × AEltK K)) :=
            [(pXK, (ds.zip us).map fun gu =>
              (coeffK gu.1.1 ((gu.1.2.1 : ℚ) / (m : ℚ)),
                aeltOfB inp.C.n B ⟨(gu.2.getD default).u,
                  piPow (s'.fins.map (·.π)) (gu.2.getD default).aexp⟩))]
          finishC inp B mc δ bs
        else .notElementary
    : AlgResult2K K inp) := rfl

end

/-! #### Risch/GK/C6c/RBK.lean -/
section
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
local instance instInhabitedAEltK : Inhabited (AEltK K) := ⟨⟨[], []⟩⟩

-- aeltOfBKK (Risch/GK/C6c/RBK.lean)
example (m : ℕ) (w : PresW) [Fact (Irreducible (presField w).poly)] (n : ℕ) (B : OrderBasis (NF (presField w)))
    (u : List (Poly (NF (presField w)))) (δ : Poly (NF (presField w))) :
    _root_.Risch.GK.C6c.aeltOfBKK m w n B u δ =
  (
    Risch.GK.M2.aeltOfK m w (numPolyL B n u) (δ * denExcept B n n)
    : AEltK K) := rfl

-- rbFactorC0K (Risch/GK/C6c/RBK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)
    (R : BElt K) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc R).getD i 0) w = true) :
    _root_.Risch.GK.C6c.rbFactorC0K inp B mc Bi δ R i w h =
  (
    haveI := Risch.GK.M2.fact_presField _ w h
    let ι := Risch.GK.M2.presHom _ w h
    let dR := ((Risch.GK.C6a.resFactorsC inp.C B mc R).getD i 0).natDegree
    let CK := CM.mapC ι inp.C
    let BK : OrderBasis (NF (presField w)) := CM.mapB ι B
    let mcK : MaxCert (NF (presField w)) := CM.mapMC ι mc
    let BiK : OrderBasis (NF (presField w)) := CM.mapB ι Bi
    match Risch.GK.C6a.resDivCK inp.C B mc R i w h with
    | none => .noOrder
    | some (m, s, mDs) =>
      let ds : List (ℕ × Mults) := mDs.map fun Δ => (Risch.AlgC.M2.scaleOf Δ, Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf Δ) Δ)
      if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2 != 0) then .notPrin
      else
        let s' := liftSuppC CK s ((ds.map fun gd => precNC CK BK BiK δ s gd.2).foldl max 0)
        let us := ds.map fun gd => (prinOfC CK BK mcK BiK δ s' gd.2).map fun pc =>
          aeltOfBKK dR w inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
        if us.all Option.isSome then .ok m 1 (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
    : Risch.GK.M2.RBOut K) := rfl

-- rbAtC0K (Risch/GK/C6c/RBK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) (R : BElt K)
    (i : ℕ) :
    _root_.Risch.GK.C6c.rbAtC0K inp B mc Bi δ R i =
  (
    let Rs := Risch.GK.C6a.resFactorsC inp.C B mc R
    if hc : Risch.GK.C6a.resOkC inp.C B mc R i then rbFactorC0K inp B mc Bi δ R i _ hc.2
    else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder
    : Risch.GK.M2.RBOut K) := rfl

-- logEntriesK (Risch/GK/C6c/RBK.lean)
example (d : ℕ) (c : List (Poly K)) (m N : ℕ) (g : List ℕ) (u : List (AEltK K)) :
    _root_.Risch.GK.C6c.logEntriesK d c m N g u =
  (
    (List.range d).flatMap fun k => (List.finRange (ClassCBase.d K)).map fun j =>
      (pCK (ClassCBase.basis j * (((g.getD (Risch.GK.C6a.crdIdx k j) 1 : ℚ) / ((m : ℚ) * (N : ℚ)) : ℚ) : K)) *
          c.getD k 0, u.getD (Risch.GK.C6a.crdIdx k j) default)
    : List (Poly K × AEltK K)) := rfl

-- logBlocksC0K (Risch/GK/C6c/RBK.lean)
example (Rs : List (Poly K)) (cs : List (List (Poly K))) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List (AEltK K))) :
    _root_.Risch.GK.C6c.logBlocksC0K Rs cs ms Ns gs us =
  (
    (List.range Rs.length).filterMap fun i =>
      if 2 ≤ (Rs.getD i 0).natDegree then
        some (Rs.getD i 0, logEntriesK (Rs.getD i 0).natDegree (cs.getD i []) (ms.getD i 1) (Ns.getD i 1)
          (gs.getD i []) (us.getD i []))
      else none
    : List (Poly K × List (Poly K × AEltK K))) := rfl

-- rbCoreC0K (Risch/GK/C6c/RBK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ)
    (R : BElt K) :
    _root_.Risch.GK.C6c.rbCoreC0K inp B mc Bi δ R =
  (
    let Rs := Risch.GK.C6a.resFactorsC inp.C B mc R
    match Risch.GK.M2.psiOf Rs with
    | none => .refused
    | some cs =>
      let outs := (List.range Rs.length).map (rbAtC0K inp B mc Bi δ R)
      if outs.any Risch.GK.M2.RBOut.isNoOrder then .refused
      else if outs.any Risch.GK.M2.RBOut.isNotPrin then .notElem
      else .blocks (logBlocksC0K Rs cs (outs.map Risch.GK.M2.RBOut.mOf) (outs.map Risch.GK.M2.RBOut.NOf)
        (outs.map Risch.GK.M2.RBOut.gsOf) (outs.map Risch.GK.M2.RBOut.usOf))
    : RBCoreOut K) := rfl

end

/-! #### Risch/GK/C6c/MixedK.lean -/
section
open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

-- rbBranchC0K (Risch/GK/C6c/MixedK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) :
    _root_.Risch.GK.C6c.rbBranchC0K inp B mc Bi δ =
  (
    match rbCoreC0K inp B mc Bi δ (remC inp B mc) with
    | .refused => .refused .outOfScope
    | .notElem => .notElementary
    | .blocks lb => finishC inp B mc δ lb
    : AlgResult2K K inp) := rfl

-- logBranchC0K (Risch/GK/C6c/MixedK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) :
    _root_.Risch.GK.C6c.logBranchC0K inp B mc Bi δ =
  (
    if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
    else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0K inp B mc Bi δ
    else rbBranchC0K inp B mc Bi δ
    : AlgResult2K K inp) := rfl

end

/-! #### Risch/GK/C6c5/RatK1.lean -/
section
open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
open Risch.GC.K (DegOnePrimeSystem)
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

-- ratBranchC1K (Risch/GK/C6c5/RatK1.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) {K' : Type} [Field K'] [DecidableEq K']
    [CharZero K'] (D' : DegOnePrimeSystem K') (ι : K →+* K') (xA yA : K') :
    _root_.Risch.GK.C6c.ratBranchC1K inp B mc Bi mci δ hA D' ι xA yA =
  (
    haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
    haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
    match Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) with
    | none => .refused .outOfScope
    | some sh =>
      let m := Risch.GK.C4.resDenK sh
      let s := sh.s
      let ds := coordDivs (K := K) ((List.finRange (ClassCBase.d K)).map (Risch.GK.C4.resCoordK sh m))
      if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2.2 != 0) then .notElementary
      else
        if hcs : Risch.GC.K.checkSuppK (Risch.GK.C4.Sk K) inp.C B mc sh.Bs sh.mcs s = true then
          let a := Risch.GC.C6c.Srch.aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA
          if hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true then
            let Nks := ds.map fun gd =>
              Risch.GC.C6c.D5.ordAtC D' ι (Risch.GK.C4.Sk K) inp.C hA s (Risch.GC.K.checkSupp_facts inp.C hcs)
                xA yA a hbase gd.2.2
            if Nks.all Option.isSome then
              let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
              let s' := liftSuppC inp.C s
                ((ds.map fun gd => precNC inp.C B Bi δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2)).foldl max 0)
              let us := ds.map fun gd => prinOfC inp.C B mc Bi δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2)
              if us.all Option.isSome then
                let bs : List (Poly K × List (Poly K × AEltK K)) :=
                  [(pXK, (ds.zip us).map fun gu =>
                    (coeffK gu.1.1 ((gu.1.2.1 : ℚ) / ((m : ℚ) * N)),
                      aeltOfB inp.C.n B ⟨(gu.2.getD default).u,
                        piPow (s'.fins.map (·.π)) (gu.2.getD default).aexp⟩))]
                finishC inp B mc δ bs
              else .notElementary
            else .refused .outOfScope
          else .refused .outOfScope
        else .refused .outOfScope
    : AlgResult2K K inp) := rfl

end

/-! #### Risch/GK/C6c5/BaseSearchK.lean -/
section
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Polynomial Risch.NumField
open Risch.GC.C6c.Srch (baseCheckC aOfY)
open Risch.GC.K (DegOnePrimeSystem)
local notation "tp" => CPolynomial.toPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

-- qiK (Risch/GK/C6c5/BaseSearchK.lean)
example  :
    _root_.Risch.GK.C6c.qiK =
  (CPolynomial.X ^ 2 + 1 : Poly K) := rfl

-- useFallbackK (Risch/GK/C6c5/BaseSearchK.lean)
example (π : Poly K) :
    _root_.Risch.GK.C6c.useFallbackK π =
  (decide (π.natDegree * ClassCBase.d K < 2) : Bool) := rfl

-- presPolyK (Risch/GK/C6c5/BaseSearchK.lean)
example (π : Poly K) :
    _root_.Risch.GK.C6c.presPolyK π =
  (if useFallbackK π then qiK else π : Poly K) := rfl

-- yAOfK (Risch/GK/C6c5/BaseSearchK.lean)
example (π : Poly K) (w : PresW) :
    _root_.Risch.GK.C6c.yAOfK π w =
  (
    if useFallbackK π then ιOf w (-(π.coeff 0)) else NF.ofCPoly w.θ
    : NF (presField w)) := rfl

-- baseOKK (Risch/GK/C6c5/BaseSearchK.lean)
example (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) (x : ℕ) :
    _root_.Risch.GK.C6c.baseOKK C B mc δ x =
  (
    let π := fibFacK C (x : K)
    let ρ := presPolyK π
    if h : checkPres ρ (ClassCBase.pres ρ) = true then
      haveI := (checkPres_sound ρ _ h).1
      let ι := Risch.GK.M2.presHom ρ _ h
      let yA := yAOfK π (ClassCBase.pres ρ)
      baseCheckC (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) δ (x : NF _) yA
        (aOfY (CM.mapC ι C) (CM.mapB ι B) (x : NF _) yA)
    else
      -- `presOf ρ = none`: this `x` is refused (as the ℚ code's `checkFlat` guard), never the fallback.
      -- Unreachable under `PresComplete` (`checkPres_presPolyK`).
      false
    : Bool) := rfl

variable [PresComplete K]

-- xASearchK (Risch/GK/C6c5/BaseSearchK.lean)
example (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    _root_.Risch.GK.C6c.xASearchK C hn hl hA =
  (
    Nat.find (exists_baseOKK C hn hl hA)
    : ℕ) := rfl

-- baseSearchK (Risch/GK/C6c5/BaseSearchK.lean)
example (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    _root_.Risch.GK.C6c.baseSearchK C hn hl hA =
  (
    basePtOfK C (xASearchK C hn hl hA) (xASearchK_spec C hn hl hA).2.1
    : BasePtK K) := rfl

-- ratBranchC1Ks (Risch/GK/C6c5/BaseSearchK.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) :
    _root_.Risch.GK.C6c.ratBranchC1Ks inp B mc Bi mci δ hA hn hl =
  (
    haveI := (baseSearchK inp.C hn hl hA).hw
    ratBranchC1K inp B mc Bi mci δ hA (Risch.GC.K.degOnePrimeNF (presField (baseSearchK inp.C hn hl hA).w))
      (baseSearchK inp.C hn hl hA).ι (baseSearchK inp.C hn hl hA).xA (baseSearchK inp.C hn hl hA).yA
    : AlgResult2K K inp) := rfl

end

/-! #### Risch/GK/C6c5/RBK1.lean -/
section
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
open Risch.GC.K (DegOnePrimeSystem)
open Risch.GC.C6c.Srch (aOfY baseCheckC)
open scoped Differential
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
local instance instInhabitedAEltK1 : Inhabited (AEltK K) := ⟨⟨[], []⟩⟩

-- rbFactorC1K (Risch/GK/C6c5/RBK1.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) (w : PresW)
    (h : checkPres ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0) w = true) :
    _root_.Risch.GK.C6c.rbFactorC1K inp B mc Bi mci δ hA hn hl hd i w h =
  (
    haveI := Risch.GK.M2.fact_presField _ w h
    haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
    let ι := Risch.GK.M2.presHom _ w h
    haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
    let dR := ((Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)).getD i 0).natDegree
    let CK := CM.mapC ι inp.C
    let BK : OrderBasis (NF (presField w)) := CM.mapB ι B
    let mcK : MaxCert (NF (presField w)) := CM.mapMC ι mc
    let BiK : OrderBasis (NF (presField w)) := CM.mapB ι Bi
    match hr : Risch.GK.C6a.resDivCK inp.C B mc (remC inp B mc) i w h with
    | none => .noOrder
    | some (m, s, mDs) =>
      let ds : List (ℕ × Mults) :=
        mDs.map fun Δ => (Risch.AlgC.M2.scaleOf Δ, Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf Δ) Δ)
      if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2 != 0) then .notPrin
      else
        match hf : R2.finite inp.C.atInf with
        | none => .noOrder
        | some (Bs, mcs) =>
          let hAK := checkAccept_runK ι hA
          let bp := baseSearchK CK (mapC_shape ι hn hl).1 (mapC_shape ι hn hl).2 hAK
          haveI := bp.hw
          haveI : Fact (Irreducible (CM.mapC bp.ι CK).toPolyK) := ⟨irr_mapC_of_acceptK bp.ι hAK⟩
          let Nks := ds.map fun gd =>
            Risch.GC.C6c.D5.ordAtC (Risch.GC.K.degOnePrimeNF (presField bp.w)) bp.ι
              (Risch.GK.C4.FDk (presField w)).toIrrCert CK hAK s (suppFacts_runK hA hn hl hd i w h hr hf)
              bp.xA bp.yA (aOfY (CM.mapC bp.ι CK) (CM.mapB bp.ι BK) bp.xA bp.yA)
              (baseSearchK_spec CK (mapC_shape ι hn hl).1 (mapC_shape ι hn hl).2 hAK).1 gd.2
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let s' := liftSuppC CK s
              ((ds.map fun gd => precNC CK BK BiK δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).foldl max 0)
            let us := ds.map fun gd => (prinOfC CK BK mcK BiK δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2)).map
              fun pc => aeltOfBKK dR w inp.C.n BK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
            if us.all Option.isSome then .ok m N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
          else .noOrder
    : Risch.GK.M2.RBOut K) := rfl

-- rbAtC1K (Risch/GK/C6c5/RBK1.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) (i : ℕ) :
    _root_.Risch.GK.C6c.rbAtC1K inp B mc Bi mci δ hA hn hl hd i =
  (
    let Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)
    if hc : Risch.GK.C6a.resOkC inp.C B mc (remC inp B mc) i then
      rbFactorC1K inp B mc Bi mci δ hA hn hl hd i _ hc.2
    else if (Rs.getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder
    : Risch.GK.M2.RBOut K) := rfl

-- rbCoreC1K (Risch/GK/C6c5/RBK1.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) :
    _root_.Risch.GK.C6c.rbCoreC1K inp B mc Bi mci δ hA hn hl hd =
  (
    let Rs := Risch.GK.C6a.resFactorsC inp.C B mc (remC inp B mc)
    match Risch.GK.M2.psiOf Rs with
    | none => .refused
    | some cs =>
      let outs := (List.range Rs.length).map (rbAtC1K inp B mc Bi mci δ hA hn hl hd)
      if outs.any Risch.GK.M2.RBOut.isNoOrder then .refused
      else if outs.any Risch.GK.M2.RBOut.isNotPrin then .notElem
      else .blocks (logBlocksC0K Rs cs (outs.map Risch.GK.M2.RBOut.mOf) (outs.map Risch.GK.M2.RBOut.NOf)
        (outs.map Risch.GK.M2.RBOut.gsOf) (outs.map Risch.GK.M2.RBOut.usOf))
    : RBCoreOut K) := rfl

-- rbBranchC1K (Risch/GK/C6c5/RBK1.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) :
    _root_.Risch.GK.C6c.rbBranchC1K inp B mc Bi mci δ hA hn hl hd =
  (
    match rbCoreC1K inp B mc Bi mci δ hA hn hl hd with
    | .refused => .refused .outOfScope
    | .notElem => .notElementary
    | .blocks lb => finishC inp B mc δ lb
    : AlgResult2K K inp) := rfl

-- logBranchC1K (Risch/GK/C6c5/RBK1.lean)
example (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) :
    _root_.Risch.GK.C6c.logBranchC1K inp B mc Bi mci δ hA hn hl hd =
  (
    if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
    else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1Ks inp B mc Bi mci δ hA hn hl
    else rbBranchC1K inp B mc Bi mci δ hA hn hl hd
    : AlgResult2K K inp) := rfl

end

end Risch.GK.C6c.PinDK2


/-! ## ADR 0065 §28.59: the generic run's base-point search, pinned (the lead, 2026-12-23)

`baseSearchK_spec` (`Risch/GK/C6c5/BaseSearchK.lean`), restated verbatim and proved by the repository lemma, with
`type_of%` `rfl` and `#same_binders`: the successor of C6c-5's S13–S14 (`hbase_runK`, `hbase_runQ`), which were removed
with the old ℚ run (lemma map RISCH-0065-91). -/

namespace Risch.GK.C6c.PinBase
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgCK Polynomial Risch.NumField
open Risch.GC.C6c.Srch (baseCheckC aOfY)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

theorem baseSearchK_spec (C : Curve K) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) :
    haveI := (baseSearchK C hn hl hA).hw
    baseCheckC (CM.mapC (baseSearchK C hn hl hA).ι C) (CM.mapB (baseSearchK C hn hl hA).ι B)
      (CM.mapMC (baseSearchK C hn hl hA).ι mc) δ (baseSearchK C hn hl hA).xA (baseSearchK C hn hl hA).yA
      (aOfY (CM.mapC (baseSearchK C hn hl hA).ι C) (CM.mapB (baseSearchK C hn hl hA).ι B)
        (baseSearchK C hn hl hA).xA (baseSearchK C hn hl hA).yA) = true ∧
      FiniteDimensional ℚ (NF (presField (baseSearchK C hn hl hA).w)) := by
  apply _root_.Risch.GK.C6c.baseSearchK_spec <;> assumption

example : type_of% @baseSearchK_spec = type_of% @_root_.Risch.GK.C6c.baseSearchK_spec := rfl
#same_binders baseSearchK_spec _root_.Risch.GK.C6c.baseSearchK_spec

end Risch.GK.C6c.PinBase
