import Risch.G5.Sound
import Risch.G5.PrinComplete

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
C4-S2 `checkTor5_complete`. C5-S1 (G5c's target) is not in `Risch/` until it is proved.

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

section Meaning

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

-- G5-D8 (the meaning), each case by `rfl` (review M-2)
example (c : KCert5) : (G5Result.nonTorsion c).Holds inp = PessTorsion inp.C inp.s inp.D := rfl
example (c : TCert5) : (G5Result.torsion c).Holds inp = (∃ (E : Divisor inp.C) (a : FF inp.C),
    ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a) := rfl
example (r : G5Refuse) : (G5Result.refused r).Holds inp = True := rfl

end Meaning

end Adr38Check
