import Risch.AlgC.M2.RB.Sanity

/-!
# ADR 0058 part B, stage B1: the signed statements, machine-checked

Stage B1's texts of ADR 0058 part B v3's Appendix A (signed off 2026-11-30), as signed: B.1–B.2 (the
scope `S2`, A-D2′, `toR2`, M2-S0, M2-S0b, the L-5 texts), B.3 (H-1: `ratPart2` and its helpers, M2-S15,
M2-S15b) and B.8's `addBlocks`, `solveRest2`. Each theorem copy is proved by the repository lemma of
the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as
`Test/Adr58AS3Statements.lean`); each definition copy is `rfl`-equal to the repository's. The
structures (`AlgAntider2`, `AlgResult2`, `CompleteOn2`) are pinned by their constructors' and fields'
types, and the definitions by pattern matching (`AlgResult2.Holds`, `toR2`, `addBlocks`) by one
equation per constructor, each `rfl`/`Iff.rfl`. Docstrings are not compared. Negative control:
`scripts/test_adr58bb1_statements.py`.
-/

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


set_option linter.unusedVariables false
set_option autoImplicit false

universe u

namespace Adr58BB1Statements

open Risch CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField
open scoped Differential

def c_S2 (inp : AlgInput) : Prop :=
  superM1 inp.C = true ∧ inp.den ≠ 0
example : @c_S2 = @Risch.AlgC.M2.S2 := rfl

section S_blockVal
variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
noncomputable def c_blockVal (R : AlgReal inp Ck L) (b : PQ × List (PQ × AElt)) : L :=
  ∑ ρ ∈ rootsZ Ck b.1,
    (b.2.map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum
example : @c_blockVal.{u} = @Risch.AlgC.M2.blockVal.{u} := rfl
end S_blockVal

def c_inpSqrt2  : AlgInput :=
  ⟨⟨2, [-(pX ^ 3 + 1), 0]⟩, [1], pX ^ 2 - pC 2⟩
example : @c_inpSqrt2 = @Risch.AlgC.M2.inpSqrt2 := rfl

def c_ansSqrt2  : AlgAntider2 :=
  ⟨⟨[], [1]⟩, [(pX ^ 2 - pC 2, [(pC (1 / 4) * pX, ⟨[[-pX, 1]], [1]⟩)])]⟩
example : @c_ansSqrt2 = @Risch.AlgC.M2.ansSqrt2 := rfl

def c_g0Lvl (J : AlgInput) : Lvl 0 :=
  if h : J.den = 0 then 0 else Frac.mk (g0Fn J h)
example : @c_g0Lvl = @Risch.AlgC.M2.g0Lvl := rfl

def c_lvl0Pair (a : Lvl 0) : PQ × PQ :=
  ((show Frac ℚ from a).1.num, (show Frac ℚ from a).1.den)
example : @c_lvl0Pair = @Risch.AlgC.M2.lvl0Pair := rfl

def c_zPolyAElt (S : Poly (Lvl 0)) : AElt :=
  let cs := (List.range (S.natDegree + 1)).map fun j => lvl0Pair (S.coeff j)
  let d : PQ := (cs.map (·.2)).prod
  let nj : List PQ := (List.range cs.length).map fun j =>
    (cs.getD j (0, 1)).1 * ((cs.eraseIdx j).map (·.2)).prod
  let maxX := (nj.map (·.natDegree)).foldl max 0
  ⟨[(List.range (maxX + 1)).map fun k =>
      ((List.range nj.length).map fun j => pC ((nj.getD j 0).coeff k) * pX ^ j).sum],
    (List.range (d.natDegree + 1)).map fun k => pC (d.coeff k)⟩
example : @c_zPolyAElt = @Risch.AlgC.M2.zPolyAElt := rfl

def c_ratPart2 (J : AlgInput) : (PQ × PQ) × List (PQ × List (PQ × AElt)) :=
  let ic := Risch.Hyp.EvenPart.baseInt (g0Lvl J)
  (lvl0Pair ic.v,
    (pX, ic.logs.map fun cu => (pC cu.1, zPolyAElt (CPolynomial.C cu.2))) ::
      ic.roots.flatMap fun rs =>
        (factorQ rs.R).map fun fe =>
          (CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1, [(pX, zPolyAElt rs.S)]))
example : @c_ratPart2 = @Risch.AlgC.M2.ratPart2 := rfl

def c_ratV2 (J : AlgInput) : AElt :=
  let v0 := (ratPart2 J).1
  ⟨[(List.range (v0.1.natDegree + 1)).map fun k => pC (v0.1.coeff k)],
    (List.range (v0.2.natDegree + 1)).map fun k => pC (v0.2.coeff k)⟩
example : @c_ratV2 = @Risch.AlgC.M2.ratV2 := rfl

def c_ratLd2 (J : AlgInput) : PQ × PQ :=
  let ic := Risch.Hyp.EvenPart.baseInt (g0Lvl J)
  lvl0Pair (g0Lvl J - Tower.base.D ic.v)
example : @c_ratLd2 = @Risch.AlgC.M2.ratLd2 := rfl

def c_solveRest2 (inp : AlgInput) (J : AlgInput) (extra : List (PQ × List (PQ × AElt))) : AlgResult2 inp :=
  match ratCert J with
  | some _ => addBlocks (toR2 (solveRest inp J [])) extra
  | none =>
    match (gcertOf J).lin with
    | .sol cs => .integral ⟨addAnti (gcertOf J).B.num.length (antiNs (gcertOf J) cs)
        (antiDd (gcertOf J)) (ratPart2 J).1.1 (ratPart2 J).1.2, (ratPart2 J).2 ++ extra⟩
    | .incons _ => .notElementary
example : @c_solveRest2 = @Risch.AlgC.M2.solveRest2 := rfl

section S_holds2_integral_explicit
variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
theorem holds2_integral_explicit (R : AlgReal inp Ck L) (a : AlgAntider2) (h : (AlgResult2.integral a : AlgResult2 inp).Holds R) : ∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1) :=
  _root_.Risch.AlgC.M2.holds2_integral_explicit R a h
example : type_of% @Adr58BB1Statements.holds2_integral_explicit.{u} = type_of% @_root_.Risch.AlgC.M2.holds2_integral_explicit.{u} := rfl
#same_binders Adr58BB1Statements.holds2_integral_explicit Risch.AlgC.M2.holds2_integral_explicit
end S_holds2_integral_explicit

theorem toR2_holds {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (r : AlgResult inp) (hμ : ∀ a, r = .integral a → a.μ = pX) : (toR2 r).Holds R ↔ r.Holds R :=
  _root_.Risch.AlgC.M2.toR2_holds R r hμ
example : type_of% @Adr58BB1Statements.toR2_holds.{u} = type_of% @_root_.Risch.AlgC.M2.toR2_holds.{u} := rfl
#same_binders Adr58BB1Statements.toR2_holds Risch.AlgC.M2.toR2_holds

theorem completeOn2_of_completeOn (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run) (hμ : ∀ inp a, run inp = .integral a → a.μ = pX) : CompleteOn2 S (fun inp => toR2 (run inp)) :=
  _root_.Risch.AlgC.M2.completeOn2_of_completeOn S run h hμ
example : type_of% @Adr58BB1Statements.completeOn2_of_completeOn = type_of% @_root_.Risch.AlgC.M2.completeOn2_of_completeOn := rfl
#same_binders Adr58BB1Statements.completeOn2_of_completeOn Risch.AlgC.M2.completeOn2_of_completeOn

theorem holds2_sqrt2 {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inpSqrt2 Ck L) : (AlgResult2.integral ansSqrt2 : AlgResult2 inpSqrt2).Holds R :=
  _root_.Risch.AlgC.M2.holds2_sqrt2 R
example : type_of% @Adr58BB1Statements.holds2_sqrt2.{u} = type_of% @_root_.Risch.AlgC.M2.holds2_sqrt2.{u} := rfl
#same_binders Adr58BB1Statements.holds2_sqrt2 Risch.AlgC.M2.holds2_sqrt2

theorem exists_algReal (inp : AlgInput) (hS : superM1 inp.C = true) : ∃ (Ck L : Type) (_ : Field Ck) (_ : IsAlgClosed Ck) (_ : CharZero Ck) (_ : Field L) (_ : Differential L) (_ : Algebra Ck L) (_ : CharZero L), Nonempty (AlgReal inp Ck L) :=
  _root_.Risch.AlgC.M2.exists_algReal inp hS
example : type_of% @Adr58BB1Statements.exists_algReal = type_of% @_root_.Risch.AlgC.M2.exists_algReal := rfl
#same_binders Adr58BB1Statements.exists_algReal Risch.AlgC.M2.exists_algReal

theorem ratPart2_sound {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) : (∀ b ∈ (ratPart2 J).2, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧ R.kx 0 (ratV2 J).den ≠ 0 ∧ (∀ b ∈ (ratPart2 J).2, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧ g0Val R = (R.eval 0 (ratV2 J))′ + ((ratPart2 J).2.map (blockVal R)).sum :=
  _root_.Risch.AlgC.M2.ratPart2_sound hS hd R
example : type_of% @Adr58BB1Statements.ratPart2_sound = type_of% @_root_.Risch.AlgC.M2.ratPart2_sound := rfl
#same_binders Adr58BB1Statements.ratPart2_sound Risch.AlgC.M2.ratPart2_sound

theorem ratLd2_val {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L) : R.vx (ratLd2 J).2 ≠ 0 ∧ R.vx (ratLd2 J).1 / R.vx (ratLd2 J).2 = g0Val R - (R.eval 0 (ratV2 J))′ :=
  _root_.Risch.AlgC.M2.ratLd2_val hS hd R
example : type_of% @Adr58BB1Statements.ratLd2_val = type_of% @_root_.Risch.AlgC.M2.ratLd2_val := rfl
#same_binders Adr58BB1Statements.ratLd2_val Risch.AlgC.M2.ratLd2_val

/-! ## Structures and pattern-matching definitions (A-D2′, A-D3′, A-D5′, A-D6′, `toR2`, `addBlocks`) -/

-- A-D2′ `AlgAntider2 := { v : AElt, blocks : List (PQ × List (PQ × AElt)) }`
example : type_of% @AlgAntider2.mk = (AElt → List (PQ × List (PQ × AElt)) → AlgAntider2) := rfl
example : type_of% @AlgAntider2.v = (AlgAntider2 → AElt) := rfl
example : type_of% @AlgAntider2.blocks = (AlgAntider2 → List (PQ × List (PQ × AElt))) := rfl
-- A-D3′: three constructors
example : type_of% @AlgResult2.integral = ({inp : AlgInput} → AlgAntider2 → AlgResult2 inp) := rfl
example : type_of% @AlgResult2.notElementary = ({inp : AlgInput} → AlgResult2 inp) := rfl
example : type_of% @AlgResult2.refused = ({inp : AlgInput} → AlgRefuse → AlgResult2 inp) := rfl
example : (inferInstance : Inhabited AlgAntider2).default = ⟨default, default⟩ := rfl

section Meaning
variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

-- A-D5′, one equation per constructor
example (R : AlgReal inp Ck L) (a : AlgAntider2) : (AlgResult2.integral a : AlgResult2 inp).Holds R ↔
    ((∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      R.kx 0 a.v.den ≠ 0 ∧
      (∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockVal R)).sum) := Iff.rfl
example (R : AlgReal inp Ck L) : (AlgResult2.notElementary : AlgResult2 inp).Holds R ↔
    ¬ HasElementaryIntegralAnyConstants L R.gVal := Iff.rfl
example (R : AlgReal inp Ck L) (w : AlgRefuse) : (AlgResult2.refused w : AlgResult2 inp).Holds R ↔ True :=
  Iff.rfl
end Meaning

-- A-D6′: one constructor, four fields
example : type_of% @CompleteOn2.mk = ∀ {S : AlgInput → Prop} {run : (inp : AlgInput) → AlgResult2 inp},
    (∀ (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
      [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (run inp).Holds R) →
    (∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why) →
    (∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why) →
    (∀ inp why, run inp = .refused why → why.Meaning S inp) → CompleteOn2 S run := rfl

-- `toR2`, one equation per constructor
example {inp : AlgInput} (a : AlgAntider) : toR2 (AlgResult.integral a : AlgResult inp) =
    .integral ⟨a.v, [(a.μ, a.logs)]⟩ := rfl
example {inp : AlgInput} : toR2 (AlgResult.notElementary : AlgResult inp) = .notElementary := rfl
example {inp : AlgInput} (w : AlgRefuse) : toR2 (AlgResult.refused w : AlgResult inp) = .refused w := rfl

-- `addBlocks`, one equation per constructor
example {inp : AlgInput} (a : AlgAntider2) (bs : List (PQ × List (PQ × AElt))) :
    addBlocks (.integral a : AlgResult2 inp) bs = .integral ⟨a.v, a.blocks ++ bs⟩ := rfl
example {inp : AlgInput} (bs : List (PQ × List (PQ × AElt))) :
    addBlocks (.notElementary : AlgResult2 inp) bs = .notElementary := rfl
example {inp : AlgInput} (w : AlgRefuse) (bs : List (PQ × List (PQ × AElt))) :
    addBlocks (.refused w : AlgResult2 inp) bs = .refused w := rfl

end Adr58BB1Statements
