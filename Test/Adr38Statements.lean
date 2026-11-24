import Risch.G5.Sound
import Risch.G5.PrinComplete
import Risch.G5.RedDeg
import Risch.G5.RiemReduced
import Risch.G5.RiemTorsRed
import Risch.G5.CompFS2
import Risch.G5.WFinal

/-!
# ADR 0038's signed-off statements, machine-checked against the repository

The statements of ADR 0038 (G5 on superelliptic curves; signed off by the lead as draft v3,
2026-11-17), Appendix A: G5-S1–S7 and S10, P3a–P3e and P4, and the meaning G5-D8 (each case of
`G5Result.Holds`, by `rfl`; review M-2). Each copy is the signed-off text, proved by the repository
lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(as ADR 0035's check). If a repository statement drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr38_statements.py`. Docstrings are not compared.

Amendment C (milestone 1, signed off 2026-11-18, draft v3): G5-S1 and P4 at their amended text;
C0-S1 `rep_placeIs`, C0-S2 `wdivFun_repS`, C0-S3 `exists_rep`, C4-S1 `checkPrin_complete` and
C4-S2 `checkTor5_complete`. C5-S1 (G5c's target) is amendment G's G-S6, below.

Amendment D (milestone 2, C2; signed off 2026-11-18, v2c): D-S1 `specialization`; D-S2
`ordK_bridge`, `overPl_unique`, `ordK_transc`; D-S3 `redDiv_add`, `overPl_card`, `redDiv_deg`,
`redDiv_single`, `red_principal`.

Amendment E (milestone 3, C1 + C3; signed off 2026-11-19, v2): E-S1 `riemann_core`, E-S2
`exists_reduced`, E-S3 `ordK_map`, E-S4 `redDiv_frob`, E-S5 `redDiv_torsion`.

Amendment F (milestone 4, C4 + C5; signed off 2026-11-19, v2): the definitions F-D1 `enumProd`,
F-D2 `degW`, F-D3 `ptBar`, `WitnessExt` (copies, compared by `rfl`), and the statements F-S1
`eq_dA_of_linEq`, F-S2 `rischG5_total_enum_of_W`, F-S3 `exists_surj_dec`.

Amendment G (milestone W; signed off 2026-11-19, v2): G-S1 `checkIrrZ_complete`, G-S2 `exists_placeW`,
G-S3 `exists_fibreW`, G-S3b `checkFibre_rep`, G-S4 `exists_placeW_disc`, G-S5 `witnessExt_holds`, and
G-S6 `rischG5_total_enum`, which is C5-S1 (amendment C's target) with the Bézout pair.

G5-S8 and G5-S9 (`checkK5_nonvacuous`, `checkTor5_nonvacuous`) are proved by `decide +kernel` in
`Test/Kernel/G5NonVacK.lean` and `Test/Kernel/G5NonVacTor.lean` (the kernel phase; the lead,
2026-11-18), with the signed-off text there; `Test/` files are not importable, so they are not
restated here.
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


namespace Adr38Check

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly


section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

-- kprime5 (G5-S1): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3), as amended by
-- amendment C (signed off 2026-11-18): `extS inp.s c.ext` becomes `extS (repS inp.s c.rep) c.ext`
theorem kprime5 (c : KCert5) (h : discRank5 inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
        (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P) ∧ PrincipalRel inp.C Y 0 a := by
  exact _root_.Risch.G5.kprime5 (inp := inp) (c := c) (h := h) (N := N) (hN := hN)

example : type_of% @kprime5 = type_of% @_root_.Risch.G5.kprime5 := rfl
#same_binders kprime5 _root_.Risch.G5.kprime5

-- checkK5_discRank (G5-S2): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem checkK5_discRank (c : KCert5) (h : checkK5 inp c = true) : discRank5 inp c = true := by
  exact _root_.Risch.G5.checkK5_discRank (inp := inp) (c := c) (h := h)

example : type_of% @checkK5_discRank = type_of% @_root_.Risch.G5.checkK5_discRank := rfl
#same_binders checkK5_discRank _root_.Risch.G5.checkK5_discRank

-- checkK5_sound (G5-S3): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem checkK5_sound (c : KCert5) (h : checkK5 inp c = true) : PessTorsion inp.C inp.s inp.D := by
  exact _root_.Risch.G5.checkK5_sound (inp := inp) (c := c) (h := h)

example : type_of% @checkK5_sound = type_of% @_root_.Risch.G5.checkK5_sound := rfl
#same_binders checkK5_sound _root_.Risch.G5.checkK5_sound

-- checkTor5_sound (G5-S4): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem checkTor5_sound (c : TCert5) (h : checkTor5 inp c = true) :
    ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by
  exact _root_.Risch.G5.checkTor5_sound (inp := inp) (c := c) (h := h)

example : type_of% @checkTor5_sound = type_of% @_root_.Risch.G5.checkTor5_sound := rfl
#same_binders checkTor5_sound _root_.Risch.G5.checkTor5_sound

-- checkK5_checkTor5 (G5-S5): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem checkK5_checkTor5 (c : KCert5) (t : TCert5) :
    ¬ (checkK5 inp c = true ∧ checkTor5 inp t = true) := by
  exact _root_.Risch.G5.checkK5_checkTor5 (inp := inp) (c := c) (t := t)

example : type_of% @checkK5_checkTor5 = type_of% @_root_.Risch.G5.checkK5_checkTor5 := rfl
#same_binders checkK5_checkTor5 _root_.Risch.G5.checkK5_checkTor5

-- rischG5_sound (G5-S6): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem rischG5_sound (prod : Prod5) (b : Bounds5) : (rischG5 prod inp b).Holds inp := by
  exact _root_.Risch.G5.rischG5_sound (inp := inp) (prod := prod) (b := b)

example : type_of% @rischG5_sound = type_of% @_root_.Risch.G5.rischG5_sound := rfl
#same_binders rischG5_sound _root_.Risch.G5.rischG5_sound

-- rischG5_src (G5-S7): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem rischG5_src (prod : Prod5) (b : Bounds5) :
    (∀ c, rischG5 prod inp b = .nonTorsion c →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5 inp c = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (∀ t, rischG5 prod inp b = .torsion t →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5 inp t = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧
    (rischG5 prod inp b = .refused (.noCertificate b) ↔
      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by
  exact _root_.Risch.G5.rischG5_src (inp := inp) (prod := prod) (b := b)

example : type_of% @rischG5_src = type_of% @_root_.Risch.G5.rischG5_src := rfl
#same_binders rischG5_src _root_.Risch.G5.rischG5_src

end Statements

section Internal

open IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

-- inR_of_regular (P3a): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem inR_of_regular (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (z : FF C) (hz : ∀ v : HeightOneSpectrum (OC C), Place.val C (.inl v) z ≤ 1) :
    ∃ b : Fin C.n → Polynomial ℚ, InR C z b := by
  exact _root_.Risch.G5.inR_of_regular (C := C) (f := f) (hf := hf) (gw := gw) (hgw := hgw) (z := z) (hz := hz)

example : type_of% @inR_of_regular = type_of% @_root_.Risch.G5.inR_of_regular := rfl
#same_binders inR_of_regular _root_.Risch.G5.inR_of_regular

-- order_on_branch (P3b): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem order_on_branch (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (v : HeightOneSpectrum (OC C)) (w : PlaceW)
    (hw : PlaceIs C w v.asIdeal) (he : w.e = 1) (xA : ℚ) (η z₀ : ℚ_[p]) (hη : ‖η‖ = 1)
    (hμ : (qpPoly p w.μ).eval z₀ = 0) (hα : (qpPoly p w.α).eval z₀ = (xA : ℚ_[p]))
    (hys : (qpPoly p (lget w.ys 0)).eval z₀ = η)
    (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQp p f xA) (hY0 : PowerSeries.constantCoeff Y = η)
    (b : Fin C.n → Polynomial ℚ) (z : FF C) (hz : InR C z b) (k : ℕ) :
    Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) ↔
      ∀ i < k, PowerSeries.coeff i (sheetExp xA Y b) = 0 := by
  exact _root_.Risch.G5.order_on_branch (C := C) (f := f) (hf := hf) (v := v) (w := w) (hw := hw) (he := he) (xA := xA) (η := η) (z₀ := z₀) (hη := hη) (hμ := hμ) (hα := hα) (hys := hys) (Y := Y) (hY := hY) (hY0 := hY0) (b := b) (z := z) (hz := hz) (k := k)

example : type_of% @order_on_branch = type_of% @_root_.Risch.G5.order_on_branch := rfl
#same_binders order_on_branch _root_.Risch.G5.order_on_branch

-- div_on_sheet0 (P3c): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem div_on_sheet0 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true)
    (v : HeightOneSpectrum (OC C)) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW) (hwf : w ∈ fw.places)
    (hw : PlaceIs C w v.asIdeal) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdisc : inDisc p xA yA w = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (k : ℕ) (hk : Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = (PowerSeries.C ((fw.π.coeff fw.π.natDegree : ℚ_[p])⁻¹) * shiftQp p fw.π xA) ^
        (k * (w.μ.natDegree / fw.π.natDegree)) * q := by
  exact _root_.Risch.G5.div_on_sheet0 (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (hsupp := hsupp) (v := v) (fw := fw) (hfw := hfw) (w := w) (hwf := hwf) (hw := hw) (xA := xA) (yA := yA) (hyA := hyA) (hdisc := hdisc) (Y₀ := Y₀) (hY := hY) (hY0 := hY0) (b := b) (hb := hb) (z := z) (hz := hz) (k := k) (hk := hk)

example : type_of% @div_on_sheet0 = type_of% @_root_.Risch.G5.div_on_sheet0 := rfl
#same_binders div_on_sheet0 _root_.Risch.G5.div_on_sheet0

-- norm_of_wdiv (P3d): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem norm_of_wdiv (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (m : Mults) (hm : checkMults s m = true)
    (Y : Divisor C) (hY : ∀ v : HeightOneSpectrum (OC C), Y (.inl v) = wdivFun C s m (.inl v))
    (φ : FF C) (hφ : PrincipalRel C Y 0 φ) :
    ∃ c : ℚ, c ≠ 0 ∧ Algebra.norm (RatFunc ℚ) φ = RatFunc.C c *
      ((s.fins.zip m.fin).map fun fm => ((fm.1.places.zip fm.2).map fun wk =>
        piHat fm.1.π ^ (wk.2 * ((wk.1.μ.natDegree / fm.1.π.natDegree : ℕ) : ℤ))).prod).prod := by
  exact _root_.Risch.G5.norm_of_wdiv (C := C) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (hsupp := hsupp) (m := m) (hm := hm) (Y := Y) (hY := hY) (φ := φ) (hφ := hφ)

example : type_of% @norm_of_wdiv = type_of% @_root_.Risch.G5.norm_of_wdiv := rfl
#same_binders norm_of_wdiv _root_.Risch.G5.norm_of_wdiv

-- val_piHat (P3e): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem val_piHat (C : Curve) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins)
    (w : PlaceW) (hwf : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hw : PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (RatFunc ℚ) (FF C) (piHat fw.π)) =
      WithZero.exp (-(w.e : ℤ)) := by
  exact _root_.Risch.G5.val_piHat (C := C) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (hsupp := hsupp) (fw := fw) (hfw := hfw) (w := w) (hwf := hwf) (v := v) (hw := hw)

example : type_of% @val_piHat = type_of% @_root_.Risch.G5.val_piHat := rfl
#same_binders val_piHat _root_.Risch.G5.val_piHat

-- lemmaS5 (P4): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3), as amended by
-- amendment C (signed off 2026-11-18): `extS inp.s c.ext` becomes `extS (repS inp.s c.rep) c.ext`
theorem lemmaS5 (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (f : PQ)
    (hf : superF inp.C = some f)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true)
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1) (hp : goodRed5 c.p inp.C.n f c.gw = true)
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAll c.p (ratPt (baseW inp c)).1 (ratPt (baseW inp c)).2 (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin inp.C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InR inp.C ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pInt c.p ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZero c.p ((b j -
        (Polynomial.X - Polynomial.C (ratPt (baseW inp c)).1) ^
          (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by
  exact _root_.Risch.G5.lemmaS5 (inp := inp) (c := c) (f := f) (hf := hf) (hsupp := hsupp) (hgcd := hgcd) (hp := hp) (hA := hA) (hE := hE) (hdisc := hdisc) (hd := hd) (hDA := hDA) (N := N) (hN := hN) (Y := Y) (φ := φ) (hY := hY) (hφ := hφ)

example : type_of% @lemmaS5 = type_of% @_root_.Risch.G5.lemmaS5 := rfl
#same_binders lemmaS5 _root_.Risch.G5.lemmaS5

end Internal

-- exists_good_prime5 (G5-S10): text of ADR 0038 Appendix A (signed off 2026-11-17, draft v3)
theorem exists_good_prime5 (C : Curve) (f : PQ) (hf : superF C = some f)
    (hs : inScope5 C = true) (xA yA : ℚ) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5 C.n f xA yA = true) (B : ℕ) :
    ∃ p, B < p ∧ goodRed5 p C.n f gw = true ∧ pInt p xA = true ∧ pUnit p yA = true ∧
      ∀ d, 1 ≤ d → d ≤ supGenus C.n f.natDegree →
        ∃ L, leftInvP p L (taylorM C.n f xA yA d) d = true := by
  exact _root_.Risch.G5.exists_good_prime5 (C := C) (f := f) (hf := hf) (hs := hs) (xA := xA) (yA := yA) (hA := hA) (hy := hy) (gw := gw) (hgw := hgw) (hW := hW) (B := B)

example : type_of% @exists_good_prime5 = type_of% @_root_.Risch.G5.exists_good_prime5 := rfl
#same_binders exists_good_prime5 _root_.Risch.G5.exists_good_prime5


-- ADR 0038 amendment C, milestone 1 (signed off 2026-11-18, draft v3 with the `mc.one` hypothesis)

-- rep_placeIs (C0-S1): text of ADR 0038 amendment C, Appendix A (draft v3)
theorem rep_placeIs {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMaxAt C B mc = true) (fw : FibreW) (ps : List PlaceW)
    (h₁ : checkFibre C B fw = true) (h₂ : checkFibre C B (repFibre fw (some ps)) = true) :
    ∃ hlen : ps.length = fw.places.length, ∀ (k : Fin ps.length) (P : Ideal (OC C)),
      PlaceIs C (ps.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P := by
  exact _root_.Risch.G5.rep_placeIs B mc hB fw ps h₁ h₂

example : type_of% @rep_placeIs = type_of% @_root_.Risch.G5.rep_placeIs := rfl
#same_binders rep_placeIs _root_.Risch.G5.rep_placeIs

-- wdivFun_repS (C0-S2): text of ADR 0038 amendment C, Appendix A (draft v3)
theorem wdivFun_repS {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (r : SRep) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hr : checkSupp C B mc Bi mci (repS s r) = true) :
    wdivFun C (repS s r) m = wdivFun C s m := by
  exact _root_.Risch.G5.wdivFun_repS B mc Bi mci s r m hs hr

example : type_of% @wdivFun_repS = type_of% @_root_.Risch.G5.wdivFun_repS := rfl
#same_binders wdivFun_repS _root_.Risch.G5.wdivFun_repS

-- exists_rep (C0-S3): text of ADR 0038 amendment C, Appendix A (draft v3)
theorem exists_rep {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (hs : checkSupp C B mc Bi mci s = true) (N₀ : ℕ) :
    ∃ r : SRep, checkSupp C B mc Bi mci (repS s r) = true ∧ precAtLeast (repS s r) N₀ = true := by
  exact _root_.Risch.G5.exists_rep B mc Bi mci s hs N₀

example : type_of% @exists_rep = type_of% @_root_.Risch.G5.exists_rep := rfl
#same_binders exists_rep _root_.Risch.G5.exists_rep

-- checkPrin_complete (C4-S1): text of ADR 0038 amendment C, Appendix A (draft v3)
theorem checkPrin_complete {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis)
    (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n) (mD mE : Mults)
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ N₀ : ℕ, ∀ r : SRep, checkSupp C B mc Bi mci (repS s r) = true →
      precAtLeast (repS s r) N₀ = true → ∃ pc : PCert, checkPrin C B mc Bi mci (repS s r) mD mE pc = true := by
  exact _root_.Risch.G5.checkPrin_complete B mc Bi mci s hs hone mD mE hmD hmE D E hD hE a ha

example : type_of% @checkPrin_complete = type_of% @_root_.Risch.G5.checkPrin_complete := rfl
#same_binders checkPrin_complete _root_.Risch.G5.checkPrin_complete

-- checkTor5_complete (C4-S2): text of ADR 0038 amendment C, Appendix A (draft v3)
theorem checkTor5_complete (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (m : ℕ) (hm : 1 ≤ m) (E : Divisor inp.C) (a : FF inp.C)
    (hE : ⇑E = fun P => (m : ℤ) * wdivFun inp.C inp.s inp.D P) (ha : PrincipalRel inp.C E 0 a) :
    ∃ t : TCert5, t.m = m ∧ checkTor5 inp t = true := by
  exact _root_.Risch.G5.checkTor5_complete inp hs hone hD m hm E a hE ha

example : type_of% @checkTor5_complete = type_of% @_root_.Risch.G5.checkTor5_complete := rfl
#same_binders checkTor5_complete _root_.Risch.G5.checkTor5_complete

section AmendD

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Valued

-- specialization (D-S1): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem specialization (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ k i, pInt p ((b k).coeff i) = true)
    (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true)
    (Pb : PtK 𝓀[𝕂]) (hPb : onCurveK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) Pb) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) Pb =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P ∧ redPt P = Pb),
        ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P := by
  exact _root_.Risch.G5.specialization C f hf gw hp hgcd b hb hb0 Pb hPb

example : type_of% @specialization = type_of% @_root_.Risch.G5.specialization := rfl
#same_binders specialization _root_.Risch.G5.specialization

-- ordK_bridge (D-S2): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem ordK_bridge (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v : Place C) (P : PtK 𝕂) (hP : OverPl (p := p) C f v P)
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hz0 : z ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
      ((-(WithZero.log (Risch.GC.Place.val C v z)) : ℤ) : WithTop ℤ) := by
  exact _root_.Risch.G5.ordK_bridge C f hf gw hgw hgcd v P hP z b hz hz0

example : type_of% @ordK_bridge = type_of% @_root_.Risch.G5.ordK_bridge := rfl
#same_binders ordK_bridge _root_.Risch.G5.ordK_bridge

-- overPl_unique (D-S2): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem overPl_unique (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (P : PtK 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P)
    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0)
    (h0 : ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P ≠ 0) :
    ∃! v : Place C, OverPl (p := p) C f v P := by
  exact _root_.Risch.G5.overPl_unique C f hf gw hgw hgcd P hP b hb h0

example : type_of% @overPl_unique = type_of% @_root_.Risch.G5.overPl_unique := rfl
#same_binders overPl_unique _root_.Risch.G5.overPl_unique

-- ordK_transc (D-S2): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem ordK_transc (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (ξ η : 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (some (ξ, η)))
    (hξ : Transcendental ℚ ξ) (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k))
      (some (ξ, η)) = 0 := by
  exact _root_.Risch.G5.ordK_transc C f hf ξ η hP hξ b hb

example : type_of% @ordK_transc = type_of% @_root_.Risch.G5.ordK_transc := rfl
#same_binders ordK_transc _root_.Risch.G5.ordK_transc

-- redDiv_add (D-S3a): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem redDiv_add (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D E : Divisor C) :
    redDiv (p := p) C f (D + E) = redDiv (p := p) C f D + redDiv (p := p) C f E := by
  exact _root_.Risch.G5.redDiv_add C f D E

example : type_of% @redDiv_add = type_of% @_root_.Risch.G5.redDiv_add := rfl
#same_binders redDiv_add _root_.Risch.G5.redDiv_add

-- overPl_card (D-S3b): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem overPl_card (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) :
    {P | OverPl (p := p) C f (.inl v) P}.Finite ∧
      {P | OverPl (p := p) C f (.inl v) P}.ncard = w.μ.natDegree := by
  exact _root_.Risch.G5.overPl_card C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv

example : type_of% @overPl_card = type_of% @_root_.Risch.G5.overPl_card := rfl
#same_binders overPl_card _root_.Risch.G5.overPl_card

-- redDiv_deg (D-S3c): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem redDiv_deg (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    degK (redDiv (p := p) C f D) =
      degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
  exact _root_.Risch.G5.redDiv_deg C f hf gw hgw hgcd B mc Bi mci s m hs hm D hD

example : type_of% @redDiv_deg = type_of% @_root_.Risch.G5.redDiv_deg := rfl
#same_binders redDiv_deg _root_.Risch.G5.redDiv_deg

-- redDiv_single (D-S3d): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem redDiv_single (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (A : Place C) (xA yA : ℚ)
    (hA : OverPl (p := p) C f A (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)))
    (hx : pInt p xA = true) :
    redDiv (p := p) C f (Finsupp.single A 1) =
      Finsupp.single (some (Risch.JacK.rd (algebraMap ℚ 𝕂 xA), Risch.JacK.rd (algebraMap ℚ 𝕂 yA))) 1 := by
  exact _root_.Risch.G5.redDiv_single C f hf gw hgw A xA yA hA hx

example : type_of% @redDiv_single = type_of% @_root_.Risch.G5.redDiv_single := rfl
#same_binders redDiv_single _root_.Risch.G5.redDiv_single

-- red_principal (D-S3e): text of ADR 0038 amendment D, Appendix A (v2c; signed off 2026-11-18)
theorem red_principal (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D E : Divisor C) (a : FF C) (hDE : PrincipalRel C D E a)
    (b : Fin C.n → Polynomial ℚ) (q : Polynomial ℚ) (hq : q ≠ 0)
    (hz : InR C (a * algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)) b)
    (Pb : PtK 𝓀[𝕂]) (hPb : onCurveK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) Pb) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (redFn (p := p) b q).1 Pb =
      ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
          (fun k => if (k : ℕ) = 0 then (redFn (p := p) b q).2 else 0) Pb +
        ((redDiv (p := p) C f D Pb - redDiv (p := p) C f E Pb : ℤ) : WithTop ℤ) := by
  exact _root_.Risch.G5.red_principal C f hf gw hp hgcd D E a hDE b q hq hz Pb hPb

example : type_of% @red_principal = type_of% @_root_.Risch.G5.red_principal := rfl
#same_binders red_principal _root_.Risch.G5.red_principal

end AmendD

section AmendE

open Polynomial

universe u v

-- riemann_core (E-S1): text of ADR 0038 amendment E, Appendix A (v2; signed off 2026-11-19)
theorem riemann_core {K k : Type*} [Field K] [IsAlgClosed K] [Field k] [PerfectField k] [Algebra k K]
    (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : k[X]) (hF : (F.map (algebraMap k K)).Separable)
    (hgcd : Nat.gcd n F.natDegree = 1)
    (D : PtK K →₀ ℤ) (hD : RatK k D) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap k K)) P)
    (q₀ : k[X]) (hq₀ : q₀ ≠ 0)
    (hpole : ∀ ξ η : K, onCurveK n (F.map (algebraMap k K)) (some (ξ, η)) →
      ((D (some (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordK n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) (some (ξ, η))) :
    ∃ (r : ℕ) (v : Fin r → (Fin n → k[X])), LinearIndependent k v ∧
      (∀ j, v j ∈ LKq (K := K) k n F q₀ D) ∧
      degK D - (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ) + 1 ≤ (r : ℤ) := by
  exact _root_.Risch.G5.riemann_core n hn hnK F hF hgcd D hD hDc q₀ hq₀ hpole

example : type_of% @riemann_core.{u, v} = type_of% @_root_.Risch.G5.riemann_core.{u, v} := rfl
#same_binders riemann_core _root_.Risch.G5.riemann_core

-- exists_reduced (E-S2): text of ADR 0038 amendment E, Appendix A (v2; signed off 2026-11-19)
theorem exists_reduced (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Place C) (D : Divisor C) :
    ∃ (E : Divisor C) (r : ℤ) (a : FF C),
      IsReducedAlong C A E ∧ PrincipalRel C D (E + r • Finsupp.single A 1) a := by
  exact _root_.Risch.G5.exists_reduced C f hf gw hgw hgcd A D

example : type_of% @exists_reduced = type_of% @_root_.Risch.G5.exists_reduced := rfl
#same_binders exists_reduced _root_.Risch.G5.exists_reduced

-- ordK_map (E-S3): text of ADR 0038 amendment E, Appendix A (v2; signed off 2026-11-19)
theorem ordK_map {K L : Type*} [Field K] [Field L] (σ : K →+* L) (n : ℕ) (hnK : (n : K) ≠ 0)
    (F : K[X]) (b : Fin n → K[X]) (P : PtK K) :
    ordK n (F.map σ) (fun i => (b i).map σ) (P.map (Prod.map σ σ)) = ordK n F b P := by
  exact _root_.Risch.G5.ordK_map σ n hnK F b P

example : type_of% @ordK_map.{u, v} = type_of% @_root_.Risch.G5.ordK_map.{u, v} := rfl
#same_binders ordK_map _root_.Risch.G5.ordK_map

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Valued

-- redDiv_frob (E-S4): text of ADR 0038 amendment E, Appendix A (v2; signed off 2026-11-19)
theorem redDiv_frob (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (P : PtK 𝓀[𝕂]) :
    redDiv (p := p) C f D (frobPt p P) = redDiv (p := p) C f D P := by
  exact _root_.Risch.G5.redDiv_frob C f hf gw hp hgcd B mc Bi mci s m hs hm hint D hD P

example : type_of% @redDiv_frob = type_of% @_root_.Risch.G5.redDiv_frob := rfl
#same_binders redDiv_frob _root_.Risch.G5.redDiv_frob

-- redDiv_torsion (E-S5): text of ADR 0038 amendment E, Appendix A (v2; signed off 2026-11-19)
theorem redDiv_torsion (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (hdeg : degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    ∃ N : ℕ, 1 ≤ N ∧
      LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0 := by
  exact _root_.Risch.G5.redDiv_torsion C f hf gw hp hgcd B mc Bi mci s m hs hm hint hdeg D hD

example : type_of% @redDiv_torsion = type_of% @_root_.Risch.G5.redDiv_torsion := rfl
#same_binders redDiv_torsion _root_.Risch.G5.redDiv_torsion

end Reduction

end AmendE

section AmendF

open Polynomial IsDedekindDomain

-- The definitions' copies live in `DefsF`, so the statements' copies below read the repository's
-- definitions.
namespace DefsF

-- enumProd (F-D1): text of ADR 0038 amendment F, Appendix A (v2; signed off 2026-11-19)
def enumProd (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) : Prod5 := fun inp p =>
  (List.range K).findSome? fun k =>
    match dec k with
    | some (.inl c) => if c.p == p && checkK5 inp c then some (.inl c) else none
    | some (.inr t) => if checkTor5 inp t then some (.inr t) else none
    | none => none

example : @Adr38Check.DefsF.enumProd = @_root_.Risch.G5.enumProd := rfl

-- degW (F-D2): text of ADR 0038 amendment F, Appendix A (v2; signed off 2026-11-19)
def degW (s : WSupp) (D : Mults) : ℤ :=
  degE s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

example : @Adr38Check.DefsF.degW = @_root_.Risch.G5.degW := rfl

section W

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Valued

-- ptBar, WitnessExt (F-D3): text of ADR 0038 amendment F, Appendix A (v2; signed off 2026-11-19)
noncomputable def ptBar (xA yA : ℚ) : PtK 𝓀[𝕂] :=
  some (Risch.JacK.rd (algebraMap ℚ 𝕂 xA), Risch.JacK.rd (algebraMap ℚ 𝕂 yA))

example : @Adr38Check.DefsF.ptBar = @_root_.Risch.G5.ptBar := rfl

def WitnessExt (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (xA yA : ℚ) : Prop :=
  ∀ s : WSupp, checkSupp C B mc Bi mci s = true →
  ∀ V : Finset (HeightOneSpectrum (OC C)),
    (∀ v ∈ V, ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA) →
  ∃ (r : SRep) (ext : List FibreW),
    checkSupp C B mc Bi mci (extS (repS s r) ext) = true ∧
    (∀ v ∈ V, ∃ i j,
      PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
      inDisc p xA yA (((extS (repS s r) ext).fins.getD i default).places.getD j default) = true) ∧
    (∀ v ∈ V, OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) →
      ∃ i j, i < (extS (repS s r) ext).fins.length ∧
        j < (((extS (repS s r) ext).fins.getD i default).places).length ∧
        PlaceIs C (((extS (repS s r) ext).fins.getD i default).places.getD j default) v.asIdeal ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).μ.natDegree = 1 ∧
        (((extS (repS s r) ext).fins.getD i default).places.getD j default).e = 1 ∧
        ratPt (((extS (repS s r) ext).fins.getD i default).places.getD j default) = (xA, yA))

example : @Adr38Check.DefsF.WitnessExt = @_root_.Risch.G5.WitnessExt := rfl

end W

end DefsF

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Valued

-- eq_dA_of_linEq (F-S1): text of ADR 0038 amendment F, Appendix A (v2; signed off 2026-11-19)
theorem eq_dA_of_linEq (n : ℕ) (f : PQ) (gw : GoodW) (hp : goodRed5 p n f gw = true)
    (hgcd : Nat.gcd n f.natDegree = 1) (xA yA : ℚ)
    (hA : yA ^ n = (CompPoly.CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List ℚ))
    (hL : leftInvP p L (taylorM n f xA yA d) d = true) (E : PtK 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : LinEqK n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) E
      ((d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1)) :
    E = (d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1 := by
  exact _root_.Risch.G5.eq_dA_of_linEq n f gw hp hgcd xA yA hA hx hy d hd L hL E hE0 hlin

example : type_of% @eq_dA_of_linEq = type_of% @_root_.Risch.G5.eq_dA_of_linEq := rfl
#same_binders eq_dA_of_linEq _root_.Risch.G5.eq_dA_of_linEq

end Reduction

-- rischG5_total_enum_of_W (F-S2): text of ADR 0038 amendment F, Appendix A (v2; signed off 2026-11-19)
theorem rischG5_total_enum_of_W (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5)
    [Fact (Irreducible inp.C.toPolyK)] (f : PQ) (hf : superF inp.C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hscope : inScope5 inp.C = true)
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true)
    (hdeg : degW inp.s inp.D = 0)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CompPoly.CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5 inp.C.n f xA yA = true)
    (hWit : ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p inp.C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExt (p := p) inp.C f inp.B inp.mc inp.Bi inp.mci xA yA) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  exact _root_.Risch.G5.rischG5_total_enum_of_W dec hdec inp f hf gw hgw hscope hs hone hD hdeg xA yA
    hyA hon hW hWit

example : type_of% @rischG5_total_enum_of_W = type_of% @_root_.Risch.G5.rischG5_total_enum_of_W := rfl
#same_binders rischG5_total_enum_of_W _root_.Risch.G5.rischG5_total_enum_of_W

-- exists_surj_dec (F-S3): text of ADR 0038 amendment F, Appendix A (v2; signed off 2026-11-19)
theorem exists_surj_dec : ∃ dec : ℕ → Option (KCert5 ⊕ TCert5), ∀ c, ∃ k, dec k = some c := by
  exact _root_.Risch.G5.exists_surj_dec

example : type_of% @exists_surj_dec = type_of% @_root_.Risch.G5.exists_surj_dec := rfl
#same_binders exists_surj_dec _root_.Risch.G5.exists_surj_dec

end AmendF

section AmendG

open Polynomial IsDedekindDomain

-- checkIrrZ_complete (G-S1): text of ADR 0038 amendment G, Appendix A (v2; signed off 2026-11-19)
theorem checkIrrZ_complete (m : PQ) (hm : (CPolynomial.toPoly m).Monic)
    (hirr : Irreducible (CPolynomial.toPoly m)) :
    ∃ c : Risch.NumField.ZCert, Risch.NumField.checkIrrZ m c = true := by
  exact _root_.Risch.G5.checkIrrZ_complete m hm hirr

example : type_of% @checkIrrZ_complete = type_of% @_root_.Risch.G5.checkIrrZ_complete := rfl
#same_binders checkIrrZ_complete _root_.Risch.G5.checkIrrZ_complete

section Witnesses

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)

include hf gw hgw hB in
-- exists_placeW (G-S2): text of ADR 0038 amendment G, Appendix A (v2; signed off 2026-11-19)
theorem exists_placeW (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f))
    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length := by
  exact _root_.Risch.G5.exists_placeW C f hf gw hgw B mc hB π hπm hπ hπf v hv N₀

example : type_of% @exists_placeW = type_of% @_root_.Risch.G5.exists_placeW := rfl
#same_binders exists_placeW _root_.Risch.G5.exists_placeW

include hf gw hgw hB in
-- exists_fibreW (G-S3): text of ADR 0038 amendment G, Appendix A (v2; signed off 2026-11-19)
theorem exists_fibreW (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) (ws : List PlaceW)
    (hws : ∀ w ∈ ws, checkPlace C B π w = true)
    (hpl : ∀ v : HeightOneSpectrum (OC C), v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}) →
        ∃! i : Fin ws.length, PlaceIs C (ws.get i) v.asIdeal) :
    ∃ sep : List (List PQ), checkFibre C B ⟨π, ws, sep⟩ = true := by
  exact _root_.Risch.G5.exists_fibreW C f hf gw hgw B mc hB π hπm hπ hπf ws hws hpl

example : type_of% @exists_fibreW = type_of% @_root_.Risch.G5.exists_fibreW := rfl
#same_binders exists_fibreW _root_.Risch.G5.exists_fibreW

include hf gw hgw hB in
-- checkFibre_rep (G-S3b): text of ADR 0038 amendment G, Appendix A (v2; signed off 2026-11-19)
theorem checkFibre_rep (fw : FibreW) (hfw : checkFibre C B fw = true) (ws : List PlaceW)
    (hlen : ws.length = fw.places.length)
    (hws : ∀ (i : ℕ) (h : i < ws.length), checkPlace C B fw.π ws[i] = true ∧
      ∀ Q : Ideal (OC C), PlaceIs C (fw.places[i]'(by omega)) Q → PlaceIs C ws[i] Q) :
    checkFibre C B ⟨fw.π, ws, fw.sep⟩ = true := by
  exact _root_.Risch.G5.checkFibre_rep C f hf gw hgw B mc hB fw hfw ws hlen hws

example : type_of% @checkFibre_rep = type_of% @_root_.Risch.G5.checkFibre_rep := rfl
#same_binders checkFibre_rep _root_.Risch.G5.checkFibre_rep

section Disc

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Valued

include hf hgw hB in
-- exists_placeW_disc (G-S4): text of ADR 0038 amendment G, Appendix A (v2; signed off 2026-11-19)
theorem exists_placeW_disc (hp5 : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (xA yA : ℚ) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPl (p := p) C f (.inl v) P → redPt P = ptBar (p := p) xA yA)
    (π : PQ) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ inDisc p xA yA w = true ∧
      (OverPl (p := p) C f (.inl v) (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)) →
        w.μ.natDegree = 1 ∧ ratPt w = (xA, yA)) := by
  exact _root_.Risch.G5.exists_placeW_disc C f hf gw hgw B mc hB hp5 hgcd xA yA hA hx hy v hV π hπm hπ hv N₀

example : type_of% @exists_placeW_disc = type_of% @_root_.Risch.G5.exists_placeW_disc := rfl
#same_binders exists_placeW_disc _root_.Risch.G5.exists_placeW_disc

end Disc

include hf gw hgw in
-- witnessExt_holds (G-S5): text of ADR 0038 amendment G, Appendix A (v2; signed off 2026-11-19)
theorem witnessExt_holds (hgcd : Nat.gcd C.n f.natDegree = 1) (Bi : OrderBasis) (mci : MaxCert)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∀ (p : ℕ) [Fact p.Prime], ∀ gw' : GoodW, goodRed5 p C.n f gw' = true →
      pInt p xA = true → pUnit p yA = true →
      WitnessExt (p := p) C f B mc Bi mci xA yA := by
  exact _root_.Risch.G5.witnessExt_holds C f hf gw hgw B mc hgcd Bi mci xA yA hyA hA

example : type_of% @witnessExt_holds = type_of% @_root_.Risch.G5.witnessExt_holds := rfl
#same_binders witnessExt_holds _root_.Risch.G5.witnessExt_holds

end Witnesses

-- rischG5_total_enum (G-S6 = C5-S1): text of ADR 0038 amendment G, Appendix A (v2; signed off 2026-11-19)
theorem rischG5_total_enum (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5)
    [Fact (Irreducible inp.C.toPolyK)] (f : PQ) (hf : superF inp.C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hscope : inScope5 inp.C = true)
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (hdeg : degW inp.s inp.D = 0)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5 inp.C.n f xA yA = true) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  exact _root_.Risch.G5.rischG5_total_enum dec hdec inp f hf gw hgw hscope hs hone hD hdeg xA yA hyA hon hW

example : type_of% @rischG5_total_enum = type_of% @_root_.Risch.G5.rischG5_total_enum := rfl
#same_binders rischG5_total_enum _root_.Risch.G5.rischG5_total_enum

end AmendG

section Meaning

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

-- G5-D8 (the meaning), each case by `rfl` (review M-2)
example (c : KCert5) : (G5Result.nonTorsion c).Holds inp = PessTorsion inp.C inp.s inp.D := rfl
example (c : TCert5) : (G5Result.torsion c).Holds inp = (∃ (E : Divisor inp.C) (a : FF inp.C),
    ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a) := rfl
example (r : G5Refuse) : (G5Result.refused r).Holds inp = True := rfl

end Meaning

namespace DefsH

-- inScope5 (G5-D1): body of ADR 0038 amendment H (signed off 2026-11-23; review L-2: the genus
-- bound dropped; G5-S7's `outOfScope ↔ inScope5 = false` and ADR 0054's `S1b` depend on it)
def inScope5 (C : Curve) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree
  | none => false

example : @Adr38Check.DefsH.inScope5 = @_root_.Risch.G5.inScope5 := rfl

end DefsH

end Adr38Check
