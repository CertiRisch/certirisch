import Risch.AlgC.M2.RB.Run2Total

/-!
# ADR 0058 part B, stage B5: the signed statements, machine-checked

Stage B5's texts of ADR 0058 part B v3's Appendix A (signed off 2026-11-30), D1: M2-S22a
`exists_primeOKRBA`, M2-S20 `exists_compositum`, M2-D26 `degOneOfσ` (body by `rfl`), M2-S20b
`tdsHyps_compositum`, M2-D12 `divBCK` (header; its body is pinned by M2-S7Kc), **M2-S7K as amended in
§11k** (`[FiniteDimensional ℚ K']`; for sign-off with B5), M2-S7Ke, S7Kc, S7Kd, S7Kb; and B4's
headline M2-S1 `completeOn_M2`, proved at B5. For sign-off with the package: the one-line lemma
`zetaBeta_of_primeOKA` (its text), and **§11l's `rbBranch2` body** (reads `J`; by `rfl`). Each theorem
copy is proved by the repository lemma of the same name, with `type_of% copy = type_of% repo := rfl`
and `#same_binders copy repo`. Texts are read from the ADR (Appendix A; §11k's block). Docstrings and
the `noncomputable` modifier are not compared. Negative control: `scripts/test_adr58bb5_statements.py`.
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

namespace Adr58BB5Statements

open Risch CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField
open scoped Differential

-- M2-S22a (Appendix A, B.6)
theorem exists_primeOKRBA (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ)
    (hx : nonWeierA C.n f x₀ = true) (B : ℕ) :
    ∃ p, B < p ∧ primeOKRBA P C.n f gw x₀ p = true :=
  _root_.Risch.AlgC.M2.exists_primeOKRBA P C h f hf gw hgw x₀ hx B
example : type_of% @Adr58BB5Statements.exists_primeOKRBA = type_of% @_root_.Risch.AlgC.M2.exists_primeOKRBA := rfl
#same_binders Adr58BB5Statements.exists_primeOKRBA Risch.AlgC.M2.exists_primeOKRBA

-- M2-S20 (B.7)
theorem exists_compositum (P G : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible G.poly)] (n : ℕ) (hn : 1 ≤ n) (a : ℚ)
    (hG : G.poly ∣ Polynomial.X ^ n - Polynomial.C a) :
    ∃ (P' : CompPoly.Extension.ExtensionParams ℚ) (_ : Fact (Irreducible P'.poly))
      (ι₁ : NF P →+* NF P') (ι₂ : NF G →+* NF P'),
      ∀ (p : ℕ) [Fact p.Prime] (σ : NF P →+* ℚ_[p]),
        (∃ ζ β : ℚ_[p], IsPrimitiveRoot ζ n ∧ β ^ n = (a : ℚ_[p])) →
        ∃ σ' : NF P' →+* ℚ_[p], σ'.comp ι₁ = σ ∧ σ' (ι₂ NF.gen) ^ n = (a : ℚ_[p]) :=
  _root_.Risch.AlgC.M2.exists_compositum P G n hn a hG
example : type_of% @Adr58BB5Statements.exists_compositum = type_of% @_root_.Risch.AlgC.M2.exists_compositum := rfl
#same_binders Adr58BB5Statements.exists_compositum Risch.AlgC.M2.exists_compositum

-- M2-D26 (B.7): the body
noncomputable def c_degOneOfσ {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (σ : K →+* ℚ_[p]) :
    Risch.GC.K.DegOnePrime K := by
  classical
  exact ⟨p, fun a => decide (‖σ a‖ ≤ 1), fun a => if h : ‖σ a‖ ≤ 1 then PadicInt.toZMod ⟨σ a, h⟩ else 0⟩
example : @c_degOneOfσ = @Risch.AlgC.M2.degOneOfσ := rfl

-- M2-S20b (B.7)
theorem tdsHyps_compositum (P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P'.poly)]
    (C : Curve) (h : superM1 C = true) (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (x₀ : ℤ) (hx : nonWeierA C.n f x₀ = true)
    (p : ℕ) [hpr : Fact p.Prime] (hp : primeOKA C.n f gw x₀ p = true)
    (αK : NF P') (hα : αK ^ C.n = ((f.eval (x₀ : ℚ) : ℚ) : NF P')) (σ' : NF P' →+* ℚ_[p]) :
    letI : Fact (degOneOfσ p σ').p.Prime := hpr
    (degOneOfσ p σ').Realizes σ' ∧
    Risch.GC.K.goodRed5K (degOneOfσ p σ') C.n (CPolynomial.mapRingHom (Rat.castHom (NF P')) f)
      ⟨(CPolynomial.mapRingHom (Rat.castHom (NF P')) gw.s), (CPolynomial.mapRingHom (Rat.castHom (NF P')) gw.t)⟩ = true ∧
    Risch.GC.K.pIntK (degOneOfσ p σ') ((x₀ : ℚ) : NF P') = true ∧
    Risch.GC.K.pUnitK (degOneOfσ p σ') αK = true ∧
    ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
      ∃ L, Risch.GC.K.leftInvPK (degOneOfσ p σ') L
        (Risch.GC.K.taylorMK C.n (CPolynomial.mapRingHom (Rat.castHom (NF P')) f) ((x₀ : ℚ) : NF P') αK d) d = true :=
  _root_.Risch.AlgC.M2.tdsHyps_compositum P' C h f hf gw hgw x₀ hx p hp αK hα σ'
example : type_of% @Adr58BB5Statements.tdsHyps_compositum = type_of% @_root_.Risch.AlgC.M2.tdsHyps_compositum := rfl
#same_binders Adr58BB5Statements.tdsHyps_compositum Risch.AlgC.M2.tdsHyps_compositum

-- M2-D12 (B.7): the header (body S5c's, pinned by M2-S7Kc)
noncomputable def c_divBCK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (D : Risch.GC.K.Divisor C) :
    Risch.GC.K.Divisor C' :=
  Risch.AlgC.M2.divBCK ι C C' D
example : type_of% @Adr58BB5Statements.c_divBCK = type_of% @Risch.AlgC.M2.divBCK := rfl
#same_binders Adr58BB5Statements.c_divBCK Risch.AlgC.M2.divBCK

-- M2-S7K as amended in §11k (`[FiniteDimensional ℚ K']`)
theorem principal_of_baseChangeK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K']
    (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K')
    [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) (h : ∃ a, Risch.GC.K.PrincipalRel C' (divBCK ι C C' D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C D 0 a :=
  _root_.Risch.AlgC.M2.principal_of_baseChangeK hK ι C C' hC D h
example : type_of% @Adr58BB5Statements.principal_of_baseChangeK = type_of% @_root_.Risch.AlgC.M2.principal_of_baseChangeK := rfl
#same_binders Adr58BB5Statements.principal_of_baseChangeK Risch.AlgC.M2.principal_of_baseChangeK

-- M2-S7Ke (B.7)
theorem exists_bcMapK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι)) :
    ∃ ιF : FF C →+* FF C', ιF (xF C) = xF C' ∧ ιF (yF C) = yF C' ∧
      ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF C') (ι c) :=
  _root_.Risch.AlgC.M2.exists_bcMapK ι C C' hC
example : type_of% @Adr58BB5Statements.exists_bcMapK = type_of% @_root_.Risch.AlgC.M2.exists_bcMapK := rfl
#same_binders Adr58BB5Statements.exists_bcMapK Risch.AlgC.M2.exists_bcMapK

-- M2-S7Kc (B.7)
theorem divBCK_spec {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (ιF : FF C →+* FF C') (hx : ιF (xF C) = xF C') (hy : ιF (yF C) = yF C')
    (hc : ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF C') (ι c))
    (D : Risch.GC.K.Divisor C) (Q' : Risch.GC.K.Place C') (Q : Risch.GC.K.Place C) (e : ℕ) (he : 1 ≤ e)
    (hQ : ∀ z : FF C, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z ^ e) :
    divBCK ι C C' D Q' = (e : ℤ) * D Q :=
  _root_.Risch.AlgC.M2.divBCK_spec ι C C' hC ιF hx hy hc D Q' Q e he hQ
example : type_of% @Adr58BB5Statements.divBCK_spec = type_of% @_root_.Risch.AlgC.M2.divBCK_spec := rfl
#same_binders Adr58BB5Statements.divBCK_spec Risch.AlgC.M2.divBCK_spec

-- M2-S7Kd (B.7)
theorem exists_place_overK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (hK' : Algebra.IsAlgebraic ℚ K') (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (ιF : FF C →+* FF C') (hx : ιF (xF C) = xF C') (hy : ιF (yF C) = yF C')
    (hc : ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF C') (ι c))
    (Q' : Risch.GC.K.Place C') :
    ∃ (Q : Risch.GC.K.Place C) (e : ℕ), 1 ≤ e ∧
      ∀ z : FF C, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z ^ e :=
  _root_.Risch.AlgC.M2.exists_place_overK hK' ι C C' hC ιF hx hy hc Q'
example : type_of% @Adr58BB5Statements.exists_place_overK = type_of% @_root_.Risch.AlgC.M2.exists_place_overK := rfl
#same_binders Adr58BB5Statements.exists_place_overK Risch.AlgC.M2.exists_place_overK

-- M2-S7Kb (B.7)
theorem redEq_baseChangeK (P P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible P'.poly)] (ι : NF P →+* NF P') (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : superM1 C = true) [Fact (Irreducible (C.baseChange (NF P)).toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P')).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : NF P →+* ℚ_[p]) (σ' : NF P' →+* ℚ_[p]) (hσ : σ'.comp ι = σ)
    (D : Risch.GC.K.Divisor (C.baseChange (NF P))) (N : ℕ)
    (hred : LinEqK (C.baseChange (NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ (C.baseChange (NF P)) (CPolynomial.mapRingHom (Rat.castHom _) f) D) 0) :
    LinEqK (C.baseChange (NF P')).n
      (Risch.G5.K.redPolyσ σ' (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.G5.K.redDivσ σ' (C.baseChange (NF P')) (CPolynomial.mapRingHom (Rat.castHom _) f)
        (divBCK ι (C.baseChange (NF P)) (C.baseChange (NF P')) D)) 0 :=
  _root_.Risch.AlgC.M2.redEq_baseChangeK P P' ι C h f hf σ σ' hσ D N hred
example : type_of% @Adr58BB5Statements.redEq_baseChangeK = type_of% @_root_.Risch.AlgC.M2.redEq_baseChangeK := rfl
#same_binders Adr58BB5Statements.redEq_baseChangeK Risch.AlgC.M2.redEq_baseChangeK

-- M2-S1, the headline (B.8)
theorem completeOn_M2 : CompleteOn2 S2 integrateM2 :=
  _root_.Risch.AlgC.M2.completeOn_M2
example : type_of% @Adr58BB5Statements.completeOn_M2 = type_of% @_root_.Risch.AlgC.M2.completeOn_M2 := rfl
#same_binders Adr58BB5Statements.completeOn_M2 Risch.AlgC.M2.completeOn_M2

-- the one-line lemma `primeOKA` → `(ζ, β)` (M2-S20's hypothesis; the confirmation's nit): its text, for sign-off
theorem zetaBeta_of_primeOKA (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) [hp : Fact p.Prime]
    (h : primeOKA n f gw x₀ p = true) :
    ∃ ζ β : ℚ_[p], IsPrimitiveRoot ζ n ∧ β ^ n = ((f.eval (x₀ : ℚ) : ℚ) : ℚ_[p]) :=
  _root_.Risch.AlgC.M2.zetaBeta_of_primeOKA n f gw x₀ p h
example : type_of% @Adr58BB5Statements.zetaBeta_of_primeOKA = type_of% @_root_.Risch.AlgC.M2.zetaBeta_of_primeOKA := rfl
#same_binders Adr58BB5Statements.zetaBeta_of_primeOKA Risch.AlgC.M2.zetaBeta_of_primeOKA

-- §11l: `rbBranch2`'s fixed body (reads `J` for every R-B piece), for sign-off with the package
def c_rbBranch2 (inp : AlgInput) (J : AlgInput) : AlgResult2 inp :=
  if h : superM1 J.C = true then
    match hf : superF J.C with
    | none => .refused .outOfScope
    | some f =>
      match psiOf F2 (resFactors J) with
      | none => .refused .outOfScope
      | some cs =>
        let outs := (List.range (resFactors J).length).map (rbAt J h f hf)
        if outs.any RBOut.isNoOrder then .refused .outOfScope
        else if outs.any RBOut.isNotPrin then .notElementary
        else
          let lb := logBlocks J cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
            (outs.map RBOut.usOf)
          solveRest2 inp (remIn J (bReduce (remBlocks J lb))) ((ratPart2 J).2 ++ lb)
  else .refused .outOfScope
example : @c_rbBranch2 = @Risch.AlgC.M2.rbBranch2 := rfl

end Adr58BB5Statements
