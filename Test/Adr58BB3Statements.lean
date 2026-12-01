import Risch.AlgC.M2.RB.TorsionK
import Risch.AlgC.M2.RB.SupportNKPrec
import Risch.AlgC.M2.RB.PrinKSpec
import Risch.AlgC.M2.RB.OrdKComplete
import Risch.AlgC.M2.RB.OrdKThm
import Risch.AlgC.M2.RB.PrimeRB
import Risch.AlgC.M2.RB.BoundNF

/-!
# ADR 0058 part B, stage B3: the signed statements, machine-checked

Stage B3's texts of ADR 0058 part B v3's Appendix A (signed off 2026-11-30), as signed, with **M2-S21′**
(§11h, signed off 2026-11-30) in place of Appendix A's M2-S21: M2-D9a `resField`, M2-D19 `embRK`, M2-D20
`DOverK`, M2-D9 `resDivNF`, M2-S19K, M2-S21′, M2-S9, M2-S25K, M2-S16, `piProdK`, M2-D21 `HintK`, M2-D22
`SepRedK`, `clearExpK`, M2-D23 `precPK`, M2-D24 `boundNF`, M2-S23, M2-D13 `ordRedK`, M2-S10sK, M2-S10K,
`prinOfK`, M2-S11K, M2-D25 `supportNK`, M2-D25b `precNK`, M2-S11Ka, M2-S11Kb, M2-D15/15b/15c, M2-S22,
M2-S22b. Each theorem copy is proved by the repository lemma of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`. Each definition copy with a signed
body is `rfl`-equal to the repository's; the proof obligations the ADR leaves open in `resField`'s and
`embRK`'s bodies are filled with the build's proofs (Props). **`resDivNF`, `ordRedK`, `prinOfK`,
`supportNK`**: the ADR leaves the body open ("S5's"), for sign-off with the stage; their headers are pinned
(`type_of%` `rfl`,
`#same_binders`). Docstrings are not compared. Negative control: `scripts/test_adr58bb3_statements.py`.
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

namespace Adr58BB3Statements

open Risch CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField
open scoped Differential

def c_resField (inp : AlgInput) (i : ℕ) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ ((resFactors inp).getD i 0).natDegree then nfParams ((resFactors inp).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one
example : @c_resField = @Risch.AlgC.M2.resField := rfl

section S_embRK
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
noncomputable def c_embRK (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)] (R : AlgReal inp Ck L) (τ : K →+* Ck) : FF (inp.C.baseChange K) →+* L :=
  AdjoinRoot.lift
    (RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
      (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zero K R τ (nonZeroDivisors.ne_zero hp))))
    R.y (by
      rw [Curve.toPolyK, Polynomial.eval₂_map]
      have hc : (RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
          (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zero K R τ
            (nonZeroDivisors.ne_zero hp)))).comp (algebraMap (Polynomial K) (RatFunc K)) =
            Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x := by
        refine RingHom.ext fun q => ?_
        have := RatFunc.liftRingHom_apply_div (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
          (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zero K R τ
            (nonZeroDivisors.ne_zero hp))) q 1
        rw [map_one, div_one, map_one, div_one] at this
        exact this
      rw [hc]
      exact eval₂_y_baseChange K R τ)
example : @c_embRK = @Risch.AlgC.M2.embRK := rfl
end S_embRK

section S_DOverK
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
def c_DOverK (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)] (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : FF (inp.C.baseChange K)) (j : ℤ), a ≠ 0 →
    Risch.GC.K.Place.val (inp.C.baseChange K) Q a = WithZero.exp (-j) →
    (p.φ (embRK K R τ a)).order = (e : ℤ) * j
example : @c_DOverK = @Risch.AlgC.M2.DOverK := rfl
end S_DOverK

def c_piProdK {K : Type} [Field K] [DecidableEq K] {W : Type} (s : Risch.GC.K.WSuppK K W) : Poly K :=
  (s.fins.map (·.π)).prod
example : @c_piProdK = @Risch.AlgC.M2.piProdK := rfl

def c_HintK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} (R : Risch.GC.K.DegOnePrime K) (s : Risch.GC.K.WSuppK K W) : Prop :=
  ∀ fw ∈ s.fins, ∀ w ∈ fw.places, Risch.GC.K.polyIntK R w.μ = true ∧
    Risch.GC.K.polyIntK R w.α = true ∧ Risch.GC.K.polyIntK R (lget w.ys 0) = true
example : @c_HintK = @Risch.AlgC.M2.HintK := rfl

def c_SepRedK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (s : Risch.GC.K.WSuppK K W) (f : Poly K) : Prop :=
  (∀ fw ∈ s.fins, Risch.GC.K.polyIntK R fw.π = true) ∧
  (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (piProdK s))).Separable ∧
  ∀ fw ∈ s.fins, CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f ∨
    IsCoprime (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly fw.π))
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
example : @c_SepRedK = @Risch.AlgC.M2.SepRedK := rfl

def c_clearExpK {K : Type} [Zero K] {W : Type} (fw : Risch.GC.K.FibreWK K W) (ds : List ℤ) : ℕ :=
  ((fw.places.zip ds).map fun wd => (((wd.1.e : ℤ) - 1 - wd.2) / (wd.1.e : ℤ)).toNat).foldl max 0
example : @c_clearExpK = @Risch.AlgC.M2.clearExpK := rfl

def c_precPK {K : Type} [Field K] [DecidableEq K] {W : Type} (C : Curve K) (s : Risch.GC.K.WSuppK K W) (mD : Mults) : Bool :=
  ((s.fins.zip mD.fin).all fun fd =>
    (fd.1.places.zip fd.2).all fun wd =>
      decide (((clearExpK fd.1 fd.2 * wd.1.e : ℕ) : ℤ) + wd.2 < (wd.1.ys.length : ℤ) ∧
        clearExpK fd.1 fd.2 * wd.1.e + wd.1.e ≤ wd.1.ys.length)) &&
  s.inf.places.all fun w => decide (w.e * C.infExp * (C.n - 1) < w.ys.length)
example : @c_precPK = @Risch.AlgC.M2.precPK := rfl

def c_boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P)) : ℕ :=
  let crds : NF P → List ℚ := fun x => (List.range P.d).map fun k =>
    if h : k < P.d then x.coord ⟨k, h⟩ else 0
  let Pp := piProdK s
  let bz := CPolynomial.normXgcd Pp (CPolynomial.derivative Pp) 0
  let polys : List (Poly (NF P)) := [Pp, bz.2.1, bz.2.2] ++ (s.fins.flatMap fun fw =>
    let bz' := CPolynomial.normXgcd fw.π f 0
    [fw.π, bz'.2.1, bz'.2.2] ++ fw.places.flatMap fun w => [w.μ, w.α, lget w.ys 0])
  ratBound ((List.range P.d).map (fun k => P.lowerCoeffNat k) ++
    polys.flatMap fun a => (List.range (a.natDegree + 1)).flatMap fun k => crds (a.coeff k))
example : @c_boundNF = @Risch.AlgC.M2.boundNF := rfl

abbrev c_precNK (n : ℕ) (m : Mults) : ℕ :=
  precN n m
example : @c_precNK = @Risch.AlgC.M2.precNK := rfl

def c_primeOKRB (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ) (gw : GoodW) (x₀ y₀ : ℚ) (p : ℕ) : Bool :=
  primeOKB n f gw x₀ y₀ p && Risch.GC.K.isDegOnePrime P 1 p
example : @c_primeOKRB = @Risch.AlgC.M2.primeOKRB := rfl

def c_primeOKRBA (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) : Bool :=
  primeOKA n f gw x₀ p && Risch.GC.K.isDegOnePrime P 1 p
example : @c_primeOKRBA = @Risch.AlgC.M2.primeOKRBA := rfl

def c_primeOfRB (ok : ℕ → Bool) (B fuel : ℕ) : Option ℕ :=
  ((List.range fuel).map fun i => B + 1 + i).find? ok
example : @c_primeOfRB = @Risch.AlgC.M2.primeOfRB := rfl

noncomputable def c_resDivNF (F : FactorDeliverable) (W : Type) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)] : ℕ × Risch.GC.K.WSuppK (NF (resField inp i)) W × List Mults :=
  Risch.AlgC.M2.resDivNF F W inp i
example : type_of% @Adr58BB3Statements.c_resDivNF = type_of% @Risch.AlgC.M2.resDivNF := rfl
#same_binders Adr58BB3Statements.c_resDivNF Risch.AlgC.M2.resDivNF

noncomputable def c_ordRedK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (fuel : ℕ) : Option ℕ :=
  Risch.AlgC.M2.ordRedK R C s m fuel
example : type_of% @Adr58BB3Statements.c_ordRedK = type_of% @Risch.AlgC.M2.ordRedK := rfl
#same_binders Adr58BB3Statements.c_ordRedK Risch.AlgC.M2.ordRedK

noncomputable def c_prinOfK {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (Risch.GC.PCert K) :=
  Risch.AlgC.M2.prinOfK C s m
example : type_of% @Adr58BB3Statements.c_prinOfK = type_of% @Risch.AlgC.M2.prinOfK := rfl
#same_binders Adr58BB3Statements.c_prinOfK Risch.AlgC.M2.prinOfK

noncomputable def c_supportNK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} [Inhabited W] (C : Curve (NF P)) (s : Risch.GC.K.WSuppK (NF P) W) (N' : ℕ) : Risch.GC.K.WSuppK (NF P) W :=
  Risch.AlgC.M2.supportNK F P C s N'
example : type_of% @Adr58BB3Statements.c_supportNK = type_of% @Risch.AlgC.M2.supportNK := rfl
#same_binders Adr58BB3Statements.c_supportNK Risch.AlgC.M2.supportNK

theorem res_root {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) : ∃ (e : ℕ) (z : Ck), 1 ≤ e ∧ p.res (R.gVal - g0Val R) = (e : Ck) * z ∧
      (z = 0 ∨ cval z (resPoly (upper (red inp))) = 0) :=
  _root_.Risch.AlgC.M2.res_root hS hlen R p
example : type_of% @Adr58BB3Statements.res_root = type_of% @_root_.Risch.AlgC.M2.res_root := rfl
#same_binders Adr58BB3Statements.res_root Risch.AlgC.M2.res_root

theorem trager_span {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) (lam : Ck →ₗ[ℚ] ℚ) : ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : ℚ) = (m : ℚ) * lam (p.res (R.gVal - g0Val R)) :=
  _root_.Risch.AlgC.M2.trager_span hS hlen L R hel lam
example : type_of% @Adr58BB3Statements.trager_span = type_of% @_root_.Risch.AlgC.M2.trager_span := rfl
#same_binders Adr58BB3Statements.trager_span Risch.AlgC.M2.trager_span

theorem resDivNF_spec (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length) (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree) [Fact (Irreducible (resField inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)] (S : IrrCertSystem (NF (resField inp i)) Unit) : ∃ (B : Risch.GC.OrderBasis (NF (resField inp i))) (mc : Risch.GC.MaxCert (NF (resField inp i)))
      (Bi : Risch.GC.OrderBasis (NF (resField inp i))) (mci : Risch.GC.MaxCert (NF (resField inp i))),
    1 ≤ (resDivNF F Unit inp i).1 ∧
    Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) B mc Bi mci
      (resDivNF F Unit inp i).2.1 ∧
    (resDivNF F Unit inp i).2.2.length = ((resFactors inp).getD i 0).natDegree ∧
    ∀ k < ((resFactors inp).getD i 0).natDegree,
      Risch.GC.K.checkMults (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) = true ∧
      degWK (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) = 0 ∧
      ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resField inp i) →+* Ck)
        (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField inp i)))) (e : ℕ),
        DOverK (NF (resField inp i)) R τ p Q e →
        ∃ a : NF (resField inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
          ((resDivNF F Unit inp i).1 : ℚ) *
              (if hk : k < (resField inp i).d then a.coord ⟨k, hk⟩ else 0) =
            (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i)))
              (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default) Q : ℚ) :=
  _root_.Risch.AlgC.M2.resDivNF_spec F inp hS hlen i hi h2 S
example : type_of% @Adr58BB3Statements.resDivNF_spec = type_of% @_root_.Risch.AlgC.M2.resDivNF_spec := rfl
#same_binders Adr58BB3Statements.resDivNF_spec Risch.AlgC.M2.resDivNF_spec

theorem principal_descentK {inp : AlgInput} (hS : superM1 inp.C = true) (K : Type) [Field K] [DecidableEq K] [CharZero K] (hK : Algebra.IsAlgebraic ℚ K) [Fact (Irreducible (inp.C.baseChange K).toPolyK)] {W : Type} [Inhabited W] (S : IrrCertSystem K W) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S (inp.C.baseChange K) B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : K →+* Ck) (D : Risch.GC.K.Divisor (inp.C.baseChange K)) (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange K) s m) (u : L) (hu : u ≠ 0) (hord : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ), DOverK K R τ q Q e → (q.φ u).order = (e : ℤ) * D Q) (hunseen : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange K), a ≠ 0 → (q.φ (embRK K R τ a)).order = 0) → (q.φ u).order = 0) : ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange K) D 0 a :=
  _root_.Risch.AlgC.M2.principal_descentK hS K hK S B mc Bi mci s hs m hm hdeg Ck L R τ D hD u hu hord hunseen
example : type_of% @Adr58BB3Statements.principal_descentK = type_of% @_root_.Risch.AlgC.M2.principal_descentK := rfl
#same_binders Adr58BB3Statements.principal_descentK Risch.AlgC.M2.principal_descentK

theorem torsion_of_elementary (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length) (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree) [Fact (Irreducible (resField inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree) (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (resField inp i)))) (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default)) : ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resField inp i))) (N • D) 0 a :=
  _root_.Risch.AlgC.M2.torsion_of_elementary F inp hS hlen i hi h2 R hel k hk D hD
example : type_of% @Adr58BB3Statements.torsion_of_elementary = type_of% @_root_.Risch.AlgC.M2.torsion_of_elementary := rfl
#same_binders Adr58BB3Statements.torsion_of_elementary Risch.AlgC.M2.torsion_of_elementary

theorem hint_sepRed_of_boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W) (C : Curve (NF P)) [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange (NF P)) (f : Poly (NF P)) (hf : Risch.GC.K.superF C = some f) (gw : Risch.GC.K.GoodWK (NF P)) (B : Risch.GC.OrderBasis (NF P)) (mc : Risch.GC.MaxCert (NF P)) (Bi : Risch.GC.OrderBasis (NF P)) (mci : Risch.GC.MaxCert (NF P)) (s : Risch.GC.K.WSuppK (NF P) W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hp : boundNF P s f < R.p) : HintK R s ∧ SepRedK R σ s f :=
  _root_.Risch.AlgC.M2.hint_sepRed_of_boundNF P S C C₀ hS hC f hf gw B mc Bi mci s hs R σ hR hp5 hp
example : type_of% @Adr58BB3Statements.hint_sepRed_of_boundNF = type_of% @_root_.Risch.AlgC.M2.hint_sepRed_of_boundNF := rfl
#same_binders Adr58BB3Statements.hint_sepRed_of_boundNF Risch.AlgC.M2.hint_sepRed_of_boundNF

theorem ordRedK_sound {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange K) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hint : HintK R s) (hsep : SepRedK R σ s f) (fuel N : ℕ) (hN : ordRedK R C s m fuel = some N) (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) : 1 ≤ N ∧ LinEqK C.n (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly f))
      (N • Risch.G5.K.redDivσ σ C f D) 0 :=
  _root_.Risch.AlgC.M2.ordRedK_sound hK S C C₀ hS hC f hf gw R σ hR hp5 B mc Bi mci s hs m hm hdeg hint hsep fuel N hN D hD
example : type_of% @Adr58BB3Statements.ordRedK_sound = type_of% @_root_.Risch.AlgC.M2.ordRedK_sound := rfl
#same_binders Adr58BB3Statements.ordRedK_sound Risch.AlgC.M2.ordRedK_sound

theorem ordRedK_complete {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange K) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (gw : Risch.GC.K.GoodWK K) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0) (hint : HintK R s) (hsep : SepRedK R σ s f) (fuel : ℕ) (hfuel : ordFuel R.p C.n f.natDegree ≤ fuel) : ∃ N, ordRedK R C s m fuel = some N :=
  _root_.Risch.AlgC.M2.ordRedK_complete hK S C C₀ hS hC f hf gw R σ hR hp5 B mc Bi mci s hs m hm hdeg hint hsep fuel hfuel
example : type_of% @Adr58BB3Statements.ordRedK_complete = type_of% @_root_.Risch.AlgC.M2.ordRedK_complete := rfl
#same_binders Adr58BB3Statements.ordRedK_complete Risch.AlgC.M2.ordRedK_complete

theorem prinOfK_spec {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange K) (f : Poly K) (hf : Risch.GC.K.superF C = some f) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K) (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true) (hp : precPK C s m = true) : (∀ pc, prinOfK C s m = some pc → ∃ a : FF C, a ≠ 0 ∧
      ∀ Q, Risch.GC.K.Place.val C Q a = WithZero.exp (-(Risch.GC.K.wdivFun C s m Q))) ∧
    ((∃ (E : Risch.GC.K.Divisor C) (a : FF C), ⇑E = Risch.GC.K.wdivFun C s m ∧
        Risch.GC.K.PrincipalRel C E 0 a) → (prinOfK C s m).isSome) :=
  _root_.Risch.AlgC.M2.prinOfK_spec hK S C C₀ hS hC f hf B mc Bi mci s hs m hm hp
example : type_of% @Adr58BB3Statements.prinOfK_spec = type_of% @_root_.Risch.AlgC.M2.prinOfK_spec := rfl
#same_binders Adr58BB3Statements.prinOfK_spec Risch.AlgC.M2.prinOfK_spec

theorem precPK_supportNK (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length) (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree) [Fact (Irreducible (resField inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)] (m : Mults) : precPK (inp.C.baseChange (NF (resField inp i)))
      (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1
        (precNK (inp.C.baseChange (NF (resField inp i))).n m)) m = true :=
  _root_.Risch.AlgC.M2.precPK_supportNK F inp hS hlen i hi h2 m
example : type_of% @Adr58BB3Statements.precPK_supportNK = type_of% @_root_.Risch.AlgC.M2.precPK_supportNK := rfl
#same_binders Adr58BB3Statements.precPK_supportNK Risch.AlgC.M2.precPK_supportNK

theorem wdivFunK_fibreOfNK (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length) (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree) [Fact (Irreducible (resField inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)] (S : IrrCertSystem (NF (resField inp i)) Unit) (N' : ℕ) (hN : 2 ≤ N') (m : Mults) : (∃ (B : Risch.GC.OrderBasis (NF (resField inp i))) (mc : Risch.GC.MaxCert (NF (resField inp i)))
      (Bi : Risch.GC.OrderBasis (NF (resField inp i))) (mci : Risch.GC.MaxCert (NF (resField inp i))),
      Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) B mc Bi mci (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 N')) ∧
    Risch.GC.K.checkMults (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 N') m = Risch.GC.K.checkMults (resDivNF F Unit inp i).2.1 m ∧
    Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 N') m = Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 m :=
  _root_.Risch.AlgC.M2.wdivFunK_fibreOfNK F inp hS hlen i hi h2 S N' hN m
example : type_of% @Adr58BB3Statements.wdivFunK_fibreOfNK = type_of% @_root_.Risch.AlgC.M2.wdivFunK_fibreOfNK := rfl
#same_binders Adr58BB3Statements.wdivFunK_fibreOfNK Risch.AlgC.M2.wdivFunK_fibreOfNK

theorem exists_primeOKRB (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ) (hA : basePt C = some (x₀, y₀)) (B : ℕ) : ∃ p, B < p ∧ primeOKRB P C.n f gw x₀ y₀ p = true :=
  _root_.Risch.AlgC.M2.exists_primeOKRB P C h f hf gw hgw x₀ y₀ hA B
example : type_of% @Adr58BB3Statements.exists_primeOKRB = type_of% @_root_.Risch.AlgC.M2.exists_primeOKRB := rfl
#same_binders Adr58BB3Statements.exists_primeOKRB Risch.AlgC.M2.exists_primeOKRB

theorem primeOfRB_spec (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ y₀ : ℚ) (hA : basePt C = some (x₀, y₀)) (B fuel p : ℕ) (hp : primeOfRB (primeOKRB P C.n f gw x₀ y₀) B fuel = some p) : B < p ∧ p.Prime ∧ primeOKB C.n f gw x₀ y₀ p = true ∧ Risch.GC.K.isDegOnePrime P 1 p = true ∧
    ∀ [hpr : Fact p.Prime],
      letI : Fact (Risch.GC.K.nfAt P p).p.Prime := hpr
      ∃ σ : NF P →+* ℚ_[(Risch.GC.K.nfAt P p).p], (Risch.GC.K.nfAt P p).Realizes σ ∧
        Risch.GC.K.goodRed5K (Risch.GC.K.nfAt P p) C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f)
          ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P)) gw.t)⟩ = true ∧
        Risch.GC.K.pIntK (Risch.GC.K.nfAt P p) (x₀ : NF P) = true ∧
        Risch.GC.K.pUnitK (Risch.GC.K.nfAt P p) (y₀ : NF P) = true ∧
        ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
          ∃ L, Risch.GC.K.leftInvPK (Risch.GC.K.nfAt P p) L
            (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P)) f) (x₀ : NF P) (y₀ : NF P) d) d = true :=
  _root_.Risch.AlgC.M2.primeOfRB_spec P C h f hf gw hgw x₀ y₀ hA B fuel p hp
example : type_of% @Adr58BB3Statements.primeOfRB_spec = type_of% @_root_.Risch.AlgC.M2.primeOfRB_spec := rfl
#same_binders Adr58BB3Statements.primeOfRB_spec Risch.AlgC.M2.primeOfRB_spec

end Adr58BB3Statements
