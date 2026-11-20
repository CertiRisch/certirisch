import Risch.GC.Div.G4c
import Risch.GC.Places.PlaceInv

/-!
# ADR 0029's signed-off statements, machine-checked against the repository

The statements of ADR 0029 (accepted 2026-11-14, Appendix A) proved so far: D-S0 (`phiInf_unique`),
D-S1 (`wdiv_exists`), D-S2 (`val_bridge`) and D-S3 (`val_bridge_inf`), stage G3a; D-S4 (`L_basis`)
and D-S5 (`L_eq_bot`), stage G3b; D-S6 (`prin_sound`), stage G4a; D-S7 (`reduced_of_check`), D-S8
(`reduced_unique`) and D-S9 (`reduced_principal`), stage G4b; Amendment 1's D-S10
(`constField_eq_rat`), D-S11 (`constField_of_checkFibre`) and D-S12 (`constField_of_checkFibre_inf`),
stage G4c. Each copy is the signed-off text,
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR
0023's and ADR 0025's checks). If a repository statement drifts from its signed-off text, this file
stops compiling. The file grows with each stage (G4a: D-S6, D-S7; G4b: D-S8, D-S9). Negative
control: `scripts/test_adr29_statements.py`. Docstrings are not compared.
-/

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


namespace Adr29Check

open Risch.GC CompPoly IsDedekindDomain

section G3

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- phiInf_unique (D-S0): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem phiInf_unique (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹) ↔
      φ = phiInf C := by
  exact _root_.Risch.GC.phiInf_unique C φ

example : type_of% @phiInf_unique = type_of% @_root_.Risch.GC.phiInf_unique := rfl
#same_binders phiInf_unique _root_.Risch.GC.phiInf_unique

-- wdiv_exists (D-S1): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem wdiv_exists (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m := by
  exact _root_.Risch.GC.wdiv_exists C B mc Bi mci s m hs hm

example : type_of% @wdiv_exists = type_of% @_root_.Risch.GC.wdiv_exists := rfl
#same_binders wdiv_exists _root_.Risch.GC.wdiv_exists

-- val_bridge (D-S2): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem val_bridge (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (fw : FibreW)
    (h : checkFibre C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  exact _root_.Risch.GC.val_bridge C B mc hB fw h i

example : type_of% @val_bridge = type_of% @_root_.Risch.GC.val_bridge := rfl
#same_binders val_bridge _root_.Risch.GC.val_bridge

-- val_bridge_inf (D-S3): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem val_bridge_inf (Bi : OrderBasis) (mci : MaxCert) (hBi : checkMaxAt C.atInf Bi mci = true)
    (fw : FibreW) (hπ : fw.π = pX) (h : checkFibre C.atInf Bi fw = true)
    (i : Fin fw.places.length) :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε w.1.asIdeal ∧
      (∀ w' : InfPlace C, PlaceIs C.atInf (fw.places.get i) w'.1.asIdeal ↔ w' = w) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  exact _root_.Risch.GC.val_bridge_inf C Bi mci hBi fw hπ h i

example : type_of% @val_bridge_inf = type_of% @_root_.Risch.GC.val_bridge_inf := rfl
#same_binders val_bridge_inf _root_.Risch.GC.val_bridge_inf

-- L_basis (D-S4): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem L_basis (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) ∧
      LinearIndependent ℚ (basisL C B s lc) := by
  exact _root_.Risch.GC.L_basis C B mc Bi mci s m lc h

example : type_of% @L_basis = type_of% @_root_.Risch.GC.L_basis := rfl
#same_binders L_basis _root_.Risch.GC.L_basis

-- L_eq_bot (D-S5): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem L_eq_bot (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) (hd : ∀ j < C.n, lc.d.getD j 0 < 0) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧ LSpace C D = {0} := by
  exact _root_.Risch.GC.L_eq_bot C B mc Bi mci s m lc h hd

example : type_of% @L_eq_bot = type_of% @_root_.Risch.GC.L_eq_bot := rfl
#same_binders L_eq_bot _root_.Risch.GC.L_eq_bot

end G3

section G4

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- prin_sound (D-S6): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem prin_sound (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (mD mE : Mults) (pc : PCert) (h : checkPrin C B mc Bi mci s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  exact _root_.Risch.GC.prin_sound C B mc Bi mci s mD mE pc h

example : type_of% @prin_sound = type_of% @_root_.Risch.GC.prin_sound := rfl
#same_binders prin_sound _root_.Risch.GC.prin_sound

-- reduced_of_check (D-S7): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem reduced_of_check (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert)
    (h : checkRed C B mc Bi mci s m A lc = true) :
    ∃ (D : Divisor C) (p : Place C), ⇑D = wdivFun C s m ∧
      (if A.1 then ∃ w : InfPlace C, p = .inr w ∧ PlaceIs C.atInf (s.placeAt A) w.1.asIdeal
       else ∃ v, p = .inl v ∧ PlaceIs C (s.placeAt A) v.asIdeal) ∧
      Place.IsRational C p ∧ IsReducedAlong C p D := by
  exact _root_.Risch.GC.reduced_of_check C B mc Bi mci s m A lc h

example : type_of% @reduced_of_check = type_of% @_root_.Risch.GC.reduced_of_check := rfl
#same_binders reduced_of_check _root_.Risch.GC.reduced_of_check

-- reduced_unique (D-S8): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem reduced_unique (A : Place C) (hA : Place.IsRational C A) (D₁ D₂ : Divisor C)
    (h₁ : IsReducedAlong C A D₁) (h₂ : IsReducedAlong C A D₂) (r₁ r₂ : ℤ) (a : FF C)
    (ha : PrincipalRel C (D₁ + r₁ • Finsupp.single A 1) (D₂ + r₂ • Finsupp.single A 1) a) :
    D₁ = D₂ ∧ r₁ = r₂ := by
  exact _root_.Risch.GC.reduced_unique C A hA D₁ D₂ h₁ h₂ r₁ r₂ a ha

example : type_of% @reduced_unique = type_of% @_root_.Risch.GC.reduced_unique := rfl
#same_binders reduced_unique _root_.Risch.GC.reduced_unique

-- reduced_principal (D-S9): text of ADR 0029 Appendix A (accepted 2026-11-14)
theorem reduced_principal (A : Place C) (hA : Place.IsRational C A) (D : Divisor C)
    (hD : IsReducedAlong C A D) (r : ℤ) (a : FF C)
    (ha : PrincipalRel C (D + r • Finsupp.single A 1) 0 a) : D = 0 ∧ r = 0 := by
  exact _root_.Risch.GC.reduced_principal C A hA D hD r a ha

example : type_of% @reduced_principal = type_of% @_root_.Risch.GC.reduced_principal := rfl
#same_binders reduced_principal _root_.Risch.GC.reduced_principal

end G4

section G4c

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- constField_eq_rat (D-S10): text of ADR 0029 Amendment 1 (signed off 2026-11-15)
theorem constField_eq_rat (A : Place C) (hA : Place.IsRational C A) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  exact _root_.Risch.GC.constField_eq_rat C A hA z hz

example : type_of% @constField_eq_rat = type_of% @_root_.Risch.GC.constField_eq_rat := rfl
#same_binders constField_eq_rat _root_.Risch.GC.constField_eq_rat

-- constField_of_checkFibre (D-S11): text of ADR 0029 Amendment 1 (signed off 2026-11-15)
theorem constField_of_checkFibre (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  exact _root_.Risch.GC.constField_of_checkFibre C B mc hB fw h i hdeg z hz

example : type_of% @constField_of_checkFibre = type_of% @_root_.Risch.GC.constField_of_checkFibre := rfl
#same_binders constField_of_checkFibre _root_.Risch.GC.constField_of_checkFibre

-- constField_of_checkFibre_inf (D-S12): text of ADR 0029 Amendment 1 (signed off 2026-11-15)
theorem constField_of_checkFibre_inf (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMaxAt C.atInf Bi mci = true) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf Bi fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  exact _root_.Risch.GC.constField_of_checkFibre_inf C Bi mci hBi fw hπ h i hdeg z hz

example : type_of% @constField_of_checkFibre_inf = type_of% @_root_.Risch.GC.constField_of_checkFibre_inf := rfl
#same_binders constField_of_checkFibre_inf _root_.Risch.GC.constField_of_checkFibre_inf

end G4c

end Adr29Check
