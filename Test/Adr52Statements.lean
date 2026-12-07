import Risch.Fac.Instances

/-!
# ADR 0052's signed-off statements and definitions, machine-checked against the repository

ADR 0052 (the complete algebraic integrator: the target specification, the service interfaces,
F1 = computable factorization over `ℚ` with completeness; signed off by the lead 2026-11-21 as
draft v3, Appendix A). Each theorem copy is the signed-off text, proved by the repository theorem of
the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`. The
definitions are pinned by copies of their bodies equal to the repository's (`rfl`), the recursive
ones (`findNat`, `henselAll`) by their defining equations, the structures and inductive types by
their constructors' types, the instance by its value. A-S1–A-S3 are W8's (proved with the
headline), not F1's: they are not in the repository yet and are not checked here. If a repository
statement or definition drifts from its signed-off text, this file stops compiling. Negative
control: `scripts/test_adr52_statements.py`. Docstrings are not compared.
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

universe u

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Theorems -/

namespace Adr52Check.TA
open Risch CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential
variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

-- holds_integral_explicit: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem holds_integral_explicit (R : AlgReal inp Ck L) (a : AlgAntider)
    (h : (AlgResult.integral a : AlgResult inp).Holds R) :
    (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) := by
  exact _root_.Risch.AlgC.holds_integral_explicit R a h
example : type_of% @Adr52Check.TA.holds_integral_explicit.{u} = type_of% @_root_.Risch.AlgC.holds_integral_explicit.{u} := rfl
#same_binders Adr52Check.TA.holds_integral_explicit _root_.Risch.AlgC.holds_integral_explicit

end Adr52Check.TA

namespace Adr52Check.TB
open Risch CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential

-- irrCert_of_factorSystem: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem irrCert_of_factorSystem {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq (Poly K)]
    (F : FactorSystem K) :
    ∃ S : IrrCertSystem K Unit, ∀ g w, S.check g w = decide (g ≠ 0 ∧ F.factor g = [(g, 1)]) := by
  first | (apply _root_.Risch.AlgC.irrCert_of_factorSystem <;> assumption) | exact _root_.Risch.AlgC.irrCert_of_factorSystem
example : type_of% @Adr52Check.TB.irrCert_of_factorSystem = type_of% @_root_.Risch.AlgC.irrCert_of_factorSystem := rfl
#same_binders Adr52Check.TB.irrCert_of_factorSystem _root_.Risch.AlgC.irrCert_of_factorSystem

-- berlekamp_spec: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem berlekamp_spec (p : ℕ) [Fact p.Prime] (f : Poly (ZMod p)) (hf : f.leadingCoeff = 1)
    (hdeg : 1 ≤ f.natDegree) (hsq : Squarefree (CPolynomial.toPoly f)) :
    (berlekamp p f).prod = f ∧ (berlekamp p f).Nodup ∧
      ∀ g ∈ berlekamp p f, g.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly g) := by
  first | (apply _root_.Risch.AlgC.berlekamp_spec <;> assumption) | exact _root_.Risch.AlgC.berlekamp_spec
example : type_of% @Adr52Check.TB.berlekamp_spec = type_of% @_root_.Risch.AlgC.berlekamp_spec := rfl
#same_binders Adr52Check.TB.berlekamp_spec _root_.Risch.AlgC.berlekamp_spec

-- rabinWit_complete: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem rabinWit_complete (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly g)) :
    rabinCheck p g g.natDegree (rabinWit p g) = true := by
  first | (apply _root_.Risch.AlgC.rabinWit_complete <;> assumption) | exact _root_.Risch.AlgC.rabinWit_complete
example : type_of% @Adr52Check.TB.rabinWit_complete = type_of% @_root_.Risch.AlgC.rabinWit_complete := rfl
#same_binders Adr52Check.TB.rabinWit_complete _root_.Risch.AlgC.rabinWit_complete

-- henselAll_spec: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem henselAll_spec (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (fz : List ℤ)
    (hmon : fz.getLast? = some 1) (gs : List (Poly (ZMod p)))
    (hprod : gs.prod = toFp p fz) (hmonic : ∀ g ∈ gs, g.leadingCoeff = 1)
    (hcop : gs.Pairwise fun a b => IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    [Fact (1 < p ^ k)] :
    let ls := henselAll p k gs.length fz gs
    ls.length = gs.length ∧ (ls.map (polyZ (p ^ k))).prod = polyZ (p ^ k) fz ∧
      (ls.zip gs).all (fun lg => polyZ p lg.1 == lg.2) = true ∧
      (ls.map (polyZ (p ^ k))).all (·.leadingCoeff == 1) = true := by
  first | (apply _root_.Risch.AlgC.henselAll_spec <;> assumption) | exact _root_.Risch.AlgC.henselAll_spec
example : type_of% @Adr52Check.TB.henselAll_spec = type_of% @_root_.Risch.AlgC.henselAll_spec := rfl
#same_binders Adr52Check.TB.henselAll_spec _root_.Risch.AlgC.henselAll_spec

-- zcertOf_complete: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem zcertOf_complete (m : PQ) (hm : m.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly m)) : checkIrrZ m (zcertOf m) = true := by
  first | (apply _root_.Risch.AlgC.zcertOf_complete <;> assumption) | exact _root_.Risch.AlgC.zcertOf_complete
example : type_of% @Adr52Check.TB.zcertOf_complete = type_of% @_root_.Risch.AlgC.zcertOf_complete := rfl
#same_binders Adr52Check.TB.zcertOf_complete _root_.Risch.AlgC.zcertOf_complete

-- factorQ_spec: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem factorQ_spec (g : PQ) (hg : g ≠ 0) :
    expandF g.leadingCoeff (factorQ g) = g ∧ ((factorQ g).map (·.1)).Nodup ∧
      ∀ qe ∈ factorQ g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1) ∧ 1 ≤ qe.2 := by
  first | (apply _root_.Risch.AlgC.factorQ_spec <;> assumption) | exact _root_.Risch.AlgC.factorQ_spec
example : type_of% @Adr52Check.TB.factorQ_spec = type_of% @_root_.Risch.AlgC.factorQ_spec := rfl
#same_binders Adr52Check.TB.factorQ_spec _root_.Risch.AlgC.factorQ_spec

-- factorQ_certified: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem factorQ_certified (g : PQ) (hg : g ≠ 0) :
    ∀ qe ∈ factorQ g, checkIrrZ qe.1 (zcertOf qe.1) = true := by
  first | (apply _root_.Risch.AlgC.factorQ_certified <;> assumption) | exact _root_.Risch.AlgC.factorQ_certified
example : type_of% @Adr52Check.TB.factorQ_certified = type_of% @_root_.Risch.AlgC.factorQ_certified := rfl
#same_binders Adr52Check.TB.factorQ_certified _root_.Risch.AlgC.factorQ_certified

-- irrCertSystem_rat: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem irrCertSystem_rat :
    ∃ S : IrrCertSystem ℚ ZCert, S.check = checkIrrZ ∧ S.produce = zcertOf := by
  first | (apply _root_.Risch.AlgC.irrCertSystem_rat <;> assumption) | exact _root_.Risch.AlgC.irrCertSystem_rat
example : type_of% @Adr52Check.TB.irrCertSystem_rat = type_of% @_root_.Risch.AlgC.irrCertSystem_rat := rfl
#same_binders Adr52Check.TB.irrCertSystem_rat _root_.Risch.AlgC.irrCertSystem_rat

-- factorSystem_rat: text of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
theorem factorSystem_rat : ∃ F : FactorSystem ℚ, F.factor = factorQ := by
  first | (apply _root_.Risch.AlgC.factorSystem_rat <;> assumption) | exact _root_.Risch.AlgC.factorSystem_rat
example : type_of% @Adr52Check.TB.factorSystem_rat = type_of% @_root_.Risch.AlgC.factorSystem_rat := rfl
#same_binders Adr52Check.TB.factorSystem_rat _root_.Risch.AlgC.factorSystem_rat

end Adr52Check.TB

/-! ## Definitions -/

namespace Adr52Check.DA
open Risch CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential

-- AlgInput.Valid: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def AlgInput.Valid_C (inp : AlgInput) : Prop :=
  inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0
example : @AlgInput.Valid_C = @_root_.Risch.AlgC.AlgInput.Valid := rfl

-- AlgRefuse.Meaning: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def AlgRefuse.Meaning_C (S : AlgInput → Prop) (inp : AlgInput) : AlgRefuse → Prop
  | .invalidCurve => inp.C.Valid = false
  | .reducible => ¬ Irreducible inp.C.toPolyK
  | .zeroDenominator => inp.den = 0
  | .outOfScope => ¬ S inp
example : @AlgRefuse.Meaning_C = @_root_.Risch.AlgC.AlgRefuse.Meaning := rfl

variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

-- AlgReal.vx: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
noncomputable def AlgReal.vx_C (R : AlgReal inp Ck L) (p : PQ) : L :=
  (CPolynomial.toPoly p).eval₂ (algebraMap ℚ L) R.x
example : @AlgReal.vx_C = @_root_.Risch.AlgC.AlgReal.vx := rfl

-- AlgReal.gVal: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
noncomputable def AlgReal.gVal_C (R : AlgReal inp Ck L) : L :=
  (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den
example : @AlgReal.gVal_C = @_root_.Risch.AlgC.AlgReal.gVal := rfl

-- cval: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
noncomputable def cval_C (ρ : Ck) (c : PQ) : Ck := (CPolynomial.toPoly c).eval₂ (algebraMap ℚ Ck) ρ
example : @cval_C = @_root_.Risch.AlgC.cval := rfl

-- AlgReal.kx: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
noncomputable def AlgReal.kx_C (R : AlgReal inp Ck L) (ρ : Ck) (a : List PQ) : L :=
  ∑ j ∈ Finset.range a.length, algebraMap Ck L (cval ρ (a.getD j 0)) * R.x ^ j
example : @AlgReal.kx_C = @_root_.Risch.AlgC.AlgReal.kx := rfl

-- AlgReal.eval: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
noncomputable def AlgReal.eval_C (R : AlgReal inp Ck L) (ρ : Ck) (e : AElt) : L :=
  (∑ i ∈ Finset.range e.num.length, R.kx ρ (e.num.getD i []) * R.y ^ i) / R.kx ρ e.den
example : @AlgReal.eval_C = @_root_.Risch.AlgC.AlgReal.eval := rfl

-- AlgResult.Holds: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def AlgResult.Holds_C (R : AlgReal inp Ck L) : AlgResult inp → Prop
  | .integral a => (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) ∧
      ∃ ρ : Ck, cval ρ a.μ = 0 ∧
      R.kx ρ a.v.den ≠ 0 ∧ (∀ cu ∈ a.logs, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval ρ a.v)′ +
        (a.logs.map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True
example : @AlgResult.Holds_C = @_root_.Risch.AlgC.AlgResult.Holds := rfl

end Adr52Check.DA

namespace Adr52Check.DB
open Risch CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential

-- FactorSystem.toIrrCert: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def FactorSystem.toIrrCert_C {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq (Poly K)]
    (F : FactorSystem K) : IrrCertSystem K Unit where
  check g _ := decide (g ≠ 0 ∧ F.factor g = [(g, 1)])
  produce _ := ()
  sound g _ h := by
    obtain ⟨hg, hf⟩ := of_decide_eq_true h
    have := ((F.spec g hg).2.2 (g, 1) (by rw [hf]; exact List.mem_singleton_self _)).2.1
    exact this
  complete g hlc hi := by
    have hg : g ≠ 0 := by
      rintro rfl; simp [CPolynomial.toPoly_zero] at hi
    refine decide_eq_true ⟨hg, ?_⟩
    obtain ⟨hprod, -, hfac⟩ := F.spec g hg
    have hp := congrArg CPolynomial.toPoly hprod
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hlc, Polynomial.C_1, one_mul] at hp
    have hprodT : ∀ l : List (Poly K × ℕ),
        CPolynomial.toPoly ((l.map fun qe => qe.1 ^ qe.2).prod) =
          (l.map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod := by
      intro l; induction l with
      | nil => simp [CPolynomial.toPoly_one]
      | cons a l ih => simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, ih]
    rw [hprodT] at hp
    have hnu : ∀ qe ∈ F.factor g, ¬ IsUnit (CPolynomial.toPoly qe.1 ^ qe.2) := fun qe hq hu' =>
      (hfac qe hq).2.1.not_isUnit ((isUnit_pow_iff (by have := (hfac qe hq).2.2; omega)).1 hu')
    have hi' : Irreducible (((F.factor g).map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod) := by
      rwa [← hp] at hi
    match hl : F.factor g, hi', hnu, hfac, hp with
    | [], hi', _, _, _ => exact absurd hi' (by simp)
    | (q, e) :: rest, hi', hnu, hfac, hp =>
      have hrest : rest = [] := by
        rcases rest with _ | ⟨qe', rest'⟩
        · rfl
        · rw [List.map_cons, List.prod_cons] at hi'
          rcases hi'.isUnit_or_isUnit rfl with h1 | h1
          · exact absurd h1 (hnu _ (List.mem_cons_self ..))
          · rw [List.map_cons, List.prod_cons] at h1
            exact absurd (isUnit_of_mul_isUnit_left h1)
              (hnu _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      subst hrest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hi' hp
      have he : e = 1 := by
        obtain ⟨-, hq, he1⟩ := hfac (q, e) (List.mem_cons_self ..)
        rcases Nat.exists_eq_add_of_le he1 with ⟨k, rfl⟩
        rcases k with _ | k
        · rfl
        · rw [show 1 + (k + 1) = (k + 1) + 1 by omega, pow_succ] at hi'
          rcases hi'.isUnit_or_isUnit rfl with h1 | h1
          · exact absurd ((isUnit_pow_iff (by omega)).1 h1) hq.not_isUnit
          · exact absurd h1 hq.not_isUnit
      subst he
      have hq : q = g := CPolynomial.toPoly_injective (by rw [← hp, pow_one])
      rw [hq]
example : @FactorSystem.toIrrCert_C = @_root_.Risch.AlgC.FactorSystem.toIrrCert := rfl

-- FactorDeliverable: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
abbrev FactorDeliverable_C : Type :=
  (P : CompPoly.Extension.ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → FactorSystem (NF P)
example : @FactorDeliverable_C = @_root_.Risch.AlgC.FactorDeliverable := rfl

-- IrrCertDeliverable: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
abbrev IrrCertDeliverable_C (W : CompPoly.Extension.ExtensionParams ℚ → Type) : Type :=
  (P : CompPoly.Extension.ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → IrrCertSystem (NF P) (W P)
example : @IrrCertDeliverable_C = @_root_.Risch.AlgC.IrrCertDeliverable := rfl

end Adr52Check.DB

namespace Adr52Check.DC
open Risch CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential

-- ztrim: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def ztrim_C (f : List ℤ) : List ℤ := (f.reverse.dropWhile (· == 0)).reverse
example : @ztrim_C = @_root_.Risch.AlgC.ztrim := rfl

-- zadd: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zadd_C (f g : List ℤ) : List ℤ :=
  ztrim ((List.range (max f.length g.length)).map fun i => f.getD i 0 + g.getD i 0)
example : @zadd_C = @_root_.Risch.AlgC.zadd := rfl

-- zneg: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zneg_C (f : List ℤ) : List ℤ := f.map (- ·)
example : @zneg_C = @_root_.Risch.AlgC.zneg := rfl

-- zsub: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zsub_C (f g : List ℤ) : List ℤ := zadd f (zneg g)
example : @zsub_C = @_root_.Risch.AlgC.zsub := rfl

-- zmul: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zmul_C (f g : List ℤ) : List ℤ :=
  if f.isEmpty || g.isEmpty then [] else
  ztrim ((List.range (f.length + g.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => f.getD i 0 * g.getD (k - i) 0).sum)
example : @zmul_C = @_root_.Risch.AlgC.zmul := rfl

-- zscale: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zscale_C (c : ℤ) (f : List ℤ) : List ℤ := ztrim (f.map (c * ·))
example : @zscale_C = @_root_.Risch.AlgC.zscale := rfl

-- zdivN: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zdivN_C (N : ℤ) (f : List ℤ) : List ℤ := ztrim (f.map (· / N))
example : @zdivN_C = @_root_.Risch.AlgC.zdivN := rfl

-- zquotMonic: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zquotMonic_C (f g : List ℤ) : List ℤ :=
  let dg := g.length - 1
  let steps := f.length - dg
  let (q, _) := (List.range steps).foldl (fun (qr : List ℤ × List ℤ) _ =>
      let (q, r) := qr
      let d := r.length - 1
      if d < dg then (q, r) else
      let c := r.getD d 0
      let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
      (zadd q (List.replicate (d - dg) 0 ++ [c]),
       ztrim ((List.range d).map fun i => r.getD i 0 - sh.getD i 0))) ([], f)
  q
example : @zquotMonic_C = @_root_.Risch.AlgC.zquotMonic := rfl

section ModP
variable (p : ℕ) [Fact p.Prime]

-- toFp: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def toFp_C (f : List ℤ) : Poly (ZMod p) := polyZ p f
example : @toFp_C = @_root_.Risch.AlgC.toFp := rfl

-- ofFp: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def ofFp_C (g : Poly (ZMod p)) : List ℤ :=
  ztrim ((List.range (g.natDegree + 1)).map fun i => ((g.coeff i).val : ℤ))
example : @ofFp_C = @_root_.Risch.AlgC.ofFp := rfl

-- fmonic: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def fmonic_C (g : Poly (ZMod p)) : Poly (ZMod p) := CPolynomial.C (g.leadingCoeff)⁻¹ * g
example : @fmonic_C = @_root_.Risch.AlgC.fmonic := rfl

-- fgcd: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def fgcd_C (a b : Poly (ZMod p)) : Poly (ZMod p) := (CPolynomial.normXgcd a b).1
example : @fgcd_C = @_root_.Risch.AlgC.fgcd := rfl

-- rref: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def rref_C (A : List (List (ZMod p))) (ncols : ℕ) : List (List (ZMod p)) × List ℕ :=
  (List.range ncols).foldl (fun (st : List (List (ZMod p)) × List ℕ) c =>
    let (M, piv) := st
    let r := piv.length
    match ((List.range M.length).filter (r ≤ ·)).find? (fun i => (M.getD i []).getD c 0 != 0) with
    | none => (M, piv)
    | some i =>
      let rowI := M.getD i []
      let inv := (rowI.getD c 0)⁻¹
      let rowN := rowI.map (inv * ·)
      let M1 := (M.set i (M.getD r [])).set r rowN
      let M2 := (List.range M1.length).map fun j =>
        if j = r then rowN else
          let rj := M1.getD j []
          let f := rj.getD c 0
          (List.range ncols).map fun k => rj.getD k 0 - f * rowN.getD k 0
      (M2, piv ++ [c])) (A, [])
example : @rref_C = @_root_.Risch.AlgC.rref := rfl

-- nullspace: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def nullspace_C (A : List (List (ZMod p))) (ncols : ℕ) : List (List (ZMod p)) :=
  let (M, piv) := rref p A ncols
  ((List.range ncols).filter (fun j => !piv.contains j)).map fun j =>
    (List.range ncols).map fun k =>
      if k = j then 1 else
      match piv.idxOf? k with
      | some i => -((M.getD i []).getD j 0)
      | none => 0
example : @nullspace_C = @_root_.Risch.AlgC.nullspace := rfl

-- berlekampAt: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def berlekampAt_C (f : Poly (ZMod p)) : List (List (ZMod p)) :=
  let n := f.natDegree
  let xp := powMod p f CPolynomial.X p
  let rows := (List.range n).map fun i =>
    let q := (List.range i).foldl (fun acc _ => (acc * xp) % f) (1 % f)
    (List.range n).map fun j => q.coeff j - (if i = j then 1 else 0)
  (List.range n).map fun j => (List.range n).map fun i => (rows.getD i []).getD j 0
example : @berlekampAt_C = @_root_.Risch.AlgC.berlekampAt := rfl

-- berlekamp: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def berlekamp_C (f : Poly (ZMod p)) : List (Poly (ZMod p)) :=
  let n := f.natDegree
  if n ≤ 1 then [fmonic p f] else
  let basis := (nullspace p (berlekampAt p f) n).map fun v =>
    ((List.range n).map fun i => CPolynomial.C (v.getD i 0) * CPolynomial.X ^ i).sum
  let r := basis.length
  basis.foldl (fun facs v =>
    (List.range p).foldl (fun facs s =>
      if r ≤ facs.length then facs else
      facs.flatMap fun g =>
        if g.natDegree ≤ 1 then [g] else
        let h := fgcd p g (v - CPolynomial.C (s : ZMod p))
        if 0 < h.natDegree && h.natDegree < g.natDegree then [h, fmonic p (g / h)] else [g])
      facs) [fmonic p f]
example : @berlekamp_C = @_root_.Risch.AlgC.berlekamp := rfl

-- rabinWit: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def rabinWit_C (g : Poly (ZMod p)) : List (List ℤ × List ℤ) :=
  let d := g.natDegree
  d.primeFactorsList.dedup.map fun r =>
    let w := frob p g (d / r) - CPolynomial.X % g
    let (_, s, t) := CPolynomial.normXgcd w g
    (ofFp p s, ofFp p t)
example : @rabinWit_C = @_root_.Risch.AlgC.rabinWit := rfl

-- modFacOf: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def modFacOf_C (f : List ℤ) : ModFac :=
  let gs := berlekamp p (toFp p f)
  ⟨p, gs.map (ofFp p), gs.map (rabinWit p)⟩
example : @modFacOf_C = @_root_.Risch.AlgC.modFacOf := rfl

-- henselStep: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def henselStep_C (j : ℕ) (f g h : List ℤ) (s t : Poly (ZMod p)) : List ℤ × List ℤ :=
  let pj : ℤ := (p : ℤ) ^ j
  let e := toFp p (zdivN pj (zsub f (zmul g h)))
  let gb := toFp p g
  let hb := toFp p h
  let es := e * s
  let σ := es % gb
  let q := es / gb
  let τ := e * t + q * hb
  (zadd g (zscale pj (ofFp p σ)), zadd h (zscale pj (ofFp p τ)))
example : @henselStep_C = @_root_.Risch.AlgC.henselStep := rfl

-- hensel2: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def hensel2_C (k : ℕ) (f : List ℤ) (g h : Poly (ZMod p)) : List ℤ × List ℤ :=
  let (_, s, t) := CPolynomial.normXgcd h g
  (List.range k).foldl (fun gh j => if j = 0 then gh else henselStep p j f gh.1 gh.2 s t)
    (ofFp p g, ofFp p h)
example : @hensel2_C = @_root_.Risch.AlgC.hensel2 := rfl

end ModP

-- precision: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def precision_C (p n : ℕ) (fz : List ℤ) : ℕ :=
  let c := Nat.choose (n / 2) (n / 4)
  let normSq : ℕ := (fz.map fun a => a.natAbs ^ 2).sum
  (findNat (fun k => 4 * c ^ 2 * normSq < (p ^ k) ^ 2) (4 * c ^ 2 * normSq + 2) 1).getD 1
example : @precision_C = @_root_.Risch.AlgC.precision := rfl

-- goodPrime: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def goodPrime_C (fz : List ℤ) : ℕ :=
  let fq : PQ := ((List.range fz.length).map fun i =>
    CPolynomial.C ((fz.getD i 0 : ℤ) : ℚ) * CPolynomial.X ^ i).sum
  let B := (Risch.Poly.resultant fq (CPolynomial.derivative fq)).num.natAbs
  (findNat (fun q =>
    if h : q.Prime then
      haveI : Fact q.Prime := ⟨h⟩
      let fb := toFp q fz
      fb.natDegree == fz.length - 1 && (fgcd q fb (CPolynomial.derivative fb)).natDegree == 0
    else false) (2 * B + 4) 0).getD 2
example : @goodPrime_C = @_root_.Risch.AlgC.goodPrime := rfl

-- scaleD: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def scaleD_C (m : PQ) : ℕ :=
  (List.range (m.natDegree + 1)).foldl (fun a i => Nat.lcm a (m.coeff i).den) 1
example : @scaleD_C = @_root_.Risch.AlgC.scaleD := rfl

-- zcertAt: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zcertAt_C (m : PQ) (p : ℕ) [Fact p.Prime] : ZCert :=
  let fz := (scaled m (scaleD m)).map (·.num)
  let mf := modFacOf p fz
  let k := precision p m.natDegree fz
  let gs := mf.facs.map (toFp p)
  let ls := henselAll p k gs.length fz gs
  ⟨scaleD m, [⟨p, ls, mf.rabin⟩], k, ls⟩
example : @zcertAt_C = @_root_.Risch.AlgC.zcertAt := rfl

-- zcertOf: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def zcertOf_C (m : PQ) : ZCert :=
  if h : (goodPrime ((scaled m (scaleD m)).map (·.num))).Prime then
    haveI := Fact.mk h
    zcertAt m (goodPrime ((scaled m (scaleD m)).map (·.num)))
  else ⟨scaleD m, [], 1, []⟩
example : @zcertOf_C = @_root_.Risch.AlgC.zcertOf := rfl

-- recombine: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def recombine_C (N : ℕ) [Fact (1 < N)] (fz : List ℤ) (lifts : List (List ℤ)) : List (List ℤ) :=
  let ls := lifts.map (polyZ N)
  let idx := List.range lifts.length
  let step (st : List ℤ × List ℕ × List (List ℤ)) : List ℤ × List ℕ × List (List ℤ) :=
    let (f, rem, out) := st
    let df := f.length - 1
    let cands := (rem.sublists.filter fun S => !S.isEmpty && S.length < rem.length).filter fun S =>
      2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ df
    let sorted := cands.mergeSort fun a b => a.length ≤ b.length
    match sorted.find? (fun S => (remMonic f (candidate N ls S)).all (· == 0)) with
    | none => (f, rem, out)
    | some S =>
      let G := candidate N ls S
      (zquotMonic f G, rem.filter (fun j => !S.contains j), out ++ [G])
  let (f, _, out) := (List.range lifts.length).foldl (fun st _ => step st) (fz, idx, [])
  out ++ [f]
example : @recombine_C = @_root_.Risch.AlgC.recombine := rfl

-- unscale: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def unscale_C (D : ℕ) (G : List ℤ) : PQ :=
  let d := G.length - 1
  ((List.range (d + 1)).map fun i =>
    CPolynomial.C (((G.getD i 0 : ℤ) : ℚ) * (D : ℚ) ^ i / (D : ℚ) ^ d) * CPolynomial.X ^ i).sum
example : @unscale_C = @_root_.Risch.AlgC.unscale := rfl

-- factorAt: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def factorAt_C (m : PQ) (p : ℕ) [Fact p.Prime] (k : ℕ) [Fact (1 < p ^ k)] : List PQ :=
  let fz := (scaled m (scaleD m)).map (·.num)
  let gs := berlekamp p (toFp p fz)
  (recombine (p ^ k) fz (henselAll p k gs.length fz gs)).map (unscale (scaleD m))
-- ADR 0060 §11as (2026-12-06): `factorAt` runs `recombineL`, proved equal to the signed `recombine`
-- (`recombineL_eq`); the signed body is pinned through that equality instead of `rfl`.
example : @factorAt_C = @_root_.Risch.AlgC.factorAt := by
  funext m p _ k _
  simp only [factorAt_C, _root_.Risch.AlgC.factorAt, _root_.Risch.AlgC.recombineL_eq]

-- factorSqf: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def factorSqf_C (m : PQ) : List PQ :=
  if m.natDegree ≤ 1 then [m] else
  let fz := (scaled m (scaleD m)).map (·.num)
  if h : (goodPrime fz).Prime then
    haveI := Fact.mk h
    if hN : 1 < goodPrime fz ^ precision (goodPrime fz) m.natDegree fz then
      haveI := Fact.mk hN
      factorAt m (goodPrime fz) (precision (goodPrime fz) m.natDegree fz)
    else [m]
  else [m]
example : @factorSqf_C = @_root_.Risch.AlgC.factorSqf := rfl

-- factorQ: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def factorQ_C (g : PQ) : List (PQ × ℕ) :=
  if g = 0 then [] else
  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>
    if ae.1.natDegree = 0 then [] else (factorSqf ae.1).map fun q => (q, ae.2)
example : @factorQ_C = @_root_.Risch.AlgC.factorQ := rfl

-- expandF: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def expandF_C (c : ℚ) (l : List (PQ × ℕ)) : PQ := CPolynomial.C c * (l.map fun qe => qe.1 ^ qe.2).prod
example : @expandF_C = @_root_.Risch.AlgC.expandF := rfl

-- irrCertSystemQ: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def irrCertSystemQ_C : IrrCertSystem ℚ ZCert where
  check := checkIrrZ
  produce := zcertOf
  sound := irreducible_of_checkIrrZ
  complete := zcertOf_complete
example : @irrCertSystemQ_C = @_root_.Risch.AlgC.irrCertSystemQ := rfl

-- factorSystemQ: body of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
def factorSystemQ_C : FactorSystem ℚ where
  factor := factorQ
  spec := factorQ_spec
example : @factorSystemQ_C = @_root_.Risch.AlgC.factorSystemQ := rfl

end Adr52Check.DC

namespace Adr52Check.DRec
open Risch CompPoly Risch.GC Risch.NumField Risch.AlgC

-- findNat: defining equations of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
example (P : ℕ → Bool) (n : ℕ) : findNat P 0 n = none := rfl
example (P : ℕ → Bool) (fuel n : ℕ) :
    findNat P (fuel + 1) n = if P n then some n else findNat P fuel (n + 1) := rfl

-- henselAll: defining equations of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
example (p : ℕ) [Fact p.Prime] (k : ℕ) (f : List ℤ) (gs : List (Poly (ZMod p))) :
    henselAll p k 0 f gs = [] := by cases gs <;> rfl
example (p : ℕ) [Fact p.Prime] (k fuel : ℕ) (f : List ℤ) :
    henselAll p k (fuel + 1) f [] = [] := rfl
example (p : ℕ) [Fact p.Prime] (k fuel : ℕ) (f : List ℤ) (g : Poly (ZMod p)) :
    henselAll p k (fuel + 1) f [g] = [f] := rfl
example (p : ℕ) [Fact p.Prime] (k fuel : ℕ) (f : List ℤ) (g1 g2 : Poly (ZMod p))
    (rest : List (Poly (ZMod p))) :
    henselAll p k (fuel + 1) f (g1 :: g2 :: rest) =
      (let gs := g1 :: g2 :: rest
       let m := gs.length / 2
       let (F1, F2) := hensel2 p k f (gs.take m).prod (gs.drop m).prod
       henselAll p k fuel F1 (gs.take m) ++ henselAll p k fuel F2 (gs.drop m)) := rfl

end Adr52Check.DRec

namespace Adr52Check.DStruct
open Risch CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential

-- the structures: constructors' types of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
example : type_of% @AlgInput.mk = (Curve → List PQ → PQ → AlgInput) := rfl
example : type_of% @AElt.mk = (List (List PQ) → List PQ → AElt) := rfl
example : type_of% @AlgAntider.mk = (PQ → AElt → List (PQ × AElt) → AlgAntider) := rfl
example : type_of% @AlgReal.mk = (∀ {inp : AlgInput} {Ck L : Type u} [inst : Field Ck]
    [inst_1 : Field L] [inst_2 : Differential L] [inst_3 : Algebra Ck L] [inst_4 : CharZero L]
    (x y : L), x′ = 1 →
      inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y = 0 →
      (∀ k : Ck, (algebraMap Ck L k)′ = 0) →
      (∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range) →
      IntermediateField.adjoin Ck {x, y} = ⊤ → AlgReal inp Ck L) := rfl
example : type_of% @CompleteOn.mk = (∀ {S : AlgInput → Prop}
    {run : (inp : AlgInput) → AlgResult inp},
    (∀ (inp : AlgInput) (Ck L : Type) [inst : Field Ck] [inst_1 : IsAlgClosed Ck]
      [inst_2 : CharZero Ck] [inst_3 : Field L] [inst_4 : Differential L] [inst_5 : Algebra Ck L]
      [inst_6 : CharZero L] (R : AlgReal inp Ck L), (run inp).Holds R) →
    (∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why) →
    (∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why) →
    (∀ inp why, run inp = .refused why → why.Meaning S inp) → CompleteOn S run) := rfl
example : type_of% @IrrCertSystem.mk = (∀ {K : Type} [inst : Field K] [inst_1 : BEq K]
    [inst_2 : LawfulBEq K] {W : Type} (check : Poly K → W → Bool) (produce : Poly K → W),
    (∀ g w, check g w = true → Irreducible (CPolynomial.toPoly g)) →
    (∀ g : Poly K, g.leadingCoeff = 1 → Irreducible (CPolynomial.toPoly g) →
      check g (produce g) = true) → IrrCertSystem K W) := rfl
example : type_of% @FactorSystem.mk = (∀ {K : Type} [inst : Field K] [inst_1 : BEq K]
    [inst_2 : LawfulBEq K] (factor : Poly K → List (Poly K × ℕ)),
    (∀ g : Poly K, g ≠ 0 →
      CPolynomial.C g.leadingCoeff * ((factor g).map fun qe => qe.1 ^ qe.2).prod = g ∧
        ((factor g).map (·.1)).Nodup ∧
        ∀ qe ∈ factor g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1) ∧
          1 ≤ qe.2) → FactorSystem K) := rfl

-- the inductive types: constructors and exhaustiveness of ADR 0052 Appendix A (draft v3)
example : [AlgRefuse.invalidCurve, .reducible, .zeroDenominator, .outOfScope].length = 4 := rfl
example (r : AlgRefuse) :
    r = .invalidCurve ∨ r = .reducible ∨ r = .zeroDenominator ∨ r = .outOfScope := by
  cases r <;> simp
example : type_of% @AlgResult.integral = (∀ {inp : AlgInput}, AlgAntider → AlgResult inp) := rfl
example : type_of% @AlgResult.notElementary = (∀ {inp : AlgInput}, AlgResult inp) := rfl
example : type_of% @AlgResult.refused = (∀ {inp : AlgInput}, AlgRefuse → AlgResult inp) := rfl
example {inp : AlgInput} (r : AlgResult inp) :
    (∃ a, r = .integral a) ∨ r = .notElementary ∨ ∃ why, r = .refused why := by
  cases r <;> simp

-- the instance: value of ADR 0052 Appendix A (signed off 2026-11-21, draft v3)
example (p : ℕ) [h : Fact p.Prime] :
    @instFactLtNatOfNat_risch p h = ⟨(Fact.out : p.Prime).one_lt⟩ := rfl

end Adr52Check.DStruct
