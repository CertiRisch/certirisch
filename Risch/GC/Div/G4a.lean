import Risch.K0.DivToK
import Risch.GC.Div.G3b

/-!
# ADR 0029 stage G4a: principal divisors (D-S6)

A passing `checkPrin` certificate proves `D = E + (a)` for `a = δₐ⁻¹ Σ uₖ bₖ`:

* `a · a⁻¹ = 1` from the structure constants (`prodCoords` is G1's `cmul`), so `a ≠ 0` and `a` is a
  unit at every place no witness names;
* at a listed finite place, an exact `ordFin` is the true order (the denominator's order is exact,
  and so is the numerator's below the precision: `order_eq_of_sord`);
* at an infinite place (all are listed), an exact `ordInf` is the true order, through `phiInf`.
-/

namespace Risch.GC

open Polynomial CompPoly IsDedekindDomain

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-! ## Generic facts -/

section Generic

/-- A valuation pinned by the bridge at every level is `exp (−t)`. -/
lemma val_eq_of_bridge {x : WithZero (Multiplicative ℤ)} {t : ℤ}
    (h : ∀ k : ℤ, x ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ (t : WithTop ℤ)) :
    x = WithZero.exp (-t) := by
  k0wrap Risch.GC.K.val_eq_of_bridge

end Generic

/-! ## `a · a⁻¹ = 1` -/

section Unit

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma vecL_lscale (a : PQ) (u : List PQ) :
    vecL B C (lscale a u) = ιA (CPolynomial.toPoly a) * vecL B C u := by
  k0wrap Risch.GC.K.vecL_lscale

/-- `vecL u · vecL u' = δ δ'` from the structure-constant check. -/
lemma vecL_mul_of_leqN {mc : MaxCert} (hmax : BasisFacts C B mc) {u u' : List PQ} {δ δ' : PQ}
    (h : leqN C.n (prodCoords C.n mc u u') (lscale (δ * δ') mc.one) = true) :
    vecL B C u * vecL B C u' = ιA (CPolynomial.toPoly δ) * ιA (CPolynomial.toPoly δ') := by
  exact Risch.GC.K.vecL_mul_of_leqN (Risch.K0.Wrap.basisFacts_toK hmax) h

end Unit

/-! ## Exact orders at a finite place -/

section Fin

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
  (hmax : BasisFacts C B mc) {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

include hmax hμm hε in
/-- An exact `ordFin` is the true order. -/
lemma ord_of_ordFin {δ : PQ} (hδ : CPolynomial.toPoly δ ≠ 0) {u : List PQ} {t : ℤ}
    (h : ordFin C B δ w u = some t) :
    (ε (vecL B C u / ιA (CPolynomial.toPoly δ))).orderTop = (t : WithTop ℤ) := by
  have h' : Risch.GC.K.ordFin C B δ (Risch.GC.K.PlaceW.toK w) u = some t := h
  have key := Risch.GC.K.ord_of_ordFin (hmax := Risch.K0.Wrap.basisFacts_toK hmax) (hμm := hμm)
    (hε := Risch.K0.Wrap.isExp_toK hε) hδ h'
  exact key

end Fin

/-! ## Exact orders at an infinite place -/

section Inf

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck C.atInf Bi pX w)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

include hμm pc hε in
/-- The exact order at an infinite place, through the identity `φ(b)·t^S·Q̃ = vecL powB a`. -/
lemma ord_inf_exact (b : FF C) (S : ℤ) (a : List PQ) (Qt : ℚ[X]) (hQ0 : Qt.coeff 0 ≠ 0)
    (hid : phiInf C b * xF C.atInf ^ S * ιI Qt = vecL (powB C.atInf.n) C.atInf a)
    (hk : sord w.μ w.ys.length (w.elemSeries C.atInf (powB C.n) (max (w.M + 1) (w.ys.length + 1)) a).1 <
      w.ys.length) :
    (ε (phiInf C b)).orderTop = ((((sord w.μ w.ys.length
      (w.elemSeries C.atInf (powB C.n) (max (w.M + 1) (w.ys.length + 1)) a).1 : ℕ) : ℤ) - w.e * S : ℤ) :
        WithTop ℤ) := by
  rw [← Risch.K0.Wrap.phiInf_eq] at hid ⊢
  have key := Risch.GC.K.ord_inf_exact (hμm := hμm) (pc := Risch.K0.Wrap.placeCheck_toK pc)
    (hε := Risch.K0.Wrap.isExp_toK hε) b S a Qt hQ0 hid hk
  exact key

end Inf

/-! ## Assembly -/

section Assembly

lemma mem_zip3 {α β γ : Type*} (l1 : List α) (l2 : List β) (l3 : List γ) (k : ℕ) (hk : k < l1.length)
    (h2 : l2.length = l1.length) (h3 : l3.length = l1.length) (d2 : β) (d3 : γ) :
    ((l1[k], l2.getD k d2), l3.getD k d3) ∈ (l1.zip l2).zip l3 := by
  k0wrap Risch.GC.K.mem_zip3

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

/-- The coordinates `u` as a one-column matrix: its column is `u`. -/
lemma vecL_colN_single (B : OrderBasis) (u : List PQ) :
    vecL B C (colN (u.map fun c => [c]) C.n 0) = vecL B C u := by
  k0wrap Risch.GC.K.vecL_colN_single

/-- `checkPrin`'s checks after the support check (a proof helper: ADR 0054's closed-form entry
point `checkPrinP` has the same checks). -/
def checkPrinRest (C : Curve) (B : OrderBasis) (mc : MaxCert) (s : WSupp) (mD mE : Mults)
    (pc : PCert) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

omit [Fact (Irreducible C.toPolyK)] in
lemma checkPrin_eq (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (mD mE : Mults) (pc : PCert) :
    checkPrin C B mc Bi mci s mD mE pc =
      (checkSupp C B mc Bi mci s && checkPrinRest C B mc s mD mE pc) := by
  simp only [checkPrin, checkPrinRest, Bool.and_assoc]

omit [Fact (Irreducible C.toPolyK)] in
/-- ℚ's `checkPrinRest` is the generic one at `toK s` (debt 21 S2; as `checkPrin_toK`). -/
lemma checkPrinRest_toK (B : OrderBasis) (mc : MaxCert) (s : WSupp) (mD mE : Mults) (pc : PCert) :
    checkPrinRest C B mc s mD mE pc = Risch.GC.K.checkPrinRest C B mc (Risch.GC.K.WSupp.toK s) mD mE pc := by
  have hfins : (Risch.GC.K.WSupp.toK s).fins = s.fins.map Risch.GC.K.FibreW.toK := rfl
  have hinfp : (Risch.GC.K.WSupp.toK s).inf = Risch.GC.K.FibreW.toK s.inf := rfl
  have hpl : ∀ fw : FibreW, (Risch.GC.K.FibreW.toK fw).places = fw.places.map Risch.GC.K.PlaceW.toK :=
    fun _ => rfl
  have hπ : ∀ fw : FibreW, (Risch.GC.K.FibreW.toK fw).π = fw.π := fun _ => rfl
  have hof : ∀ δ w u, Risch.GC.K.ordFin C B δ (Risch.GC.K.PlaceW.toK w) u = ordFin C B δ w u :=
    fun _ _ _ => rfl
  have hoi : ∀ δ w u, Risch.GC.K.ordInf C B δ (Risch.GC.K.PlaceW.toK w) u = ordInf C B δ w u :=
    fun _ _ _ => rfl
  simp only [checkPrinRest, Risch.GC.K.checkPrinRest, Risch.GC.K.checkMults_toK]
  simp only [hfins, hinfp, hpl, hπ, List.map_map, Function.comp_def, List.length_map, List.zip_map_left,
    List.all_map, Prod.map_fst, Prod.map_snd, id_eq, hof, hoi]

/-- D-S6 from `SuppFacts` and `checkPrin`'s checks after the support check (ADR 0054). -/
theorem prin_sound_of (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (mD mE : Mults) (pc : PCert) (hs : SuppFacts C B mc Bi mci s)
    (h : checkPrinRest C B mc s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  rw [checkPrinRest_toK] at h
  obtain ⟨D, E, hD, hE, hP⟩ :=
    Risch.GC.K.prin_sound_of C B mc Bi mci _ mD mE pc (suppFacts_toK C hs) h
  refine ⟨D, E, hD.trans (Risch.K0.Wrap.wdivFun_eq C s mD), hE.trans (Risch.K0.Wrap.wdivFun_eq C s mE), ?_⟩
  rw [← Risch.K0.Wrap.aElem_eq]
  exact (Risch.K0.Wrap.PrincipalRel_iff C D E _).1 hP

/-- **D-S6 (G4a).** A passing principal-divisor certificate proves `D = E + (a)`. -/
theorem prin_sound (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (mD mE : Mults) (pc : PCert) (h : checkPrin C B mc Bi mci s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  rw [Risch.GC.K.checkPrin_toK] at h
  obtain ⟨D, E, hD, hE, hP⟩ := Risch.GC.K.prin_sound Risch.GC.K.irrQZ C B mc Bi mci _ mD mE pc h
  refine ⟨D, E, hD.trans (Risch.K0.Wrap.wdivFun_eq C s mD), hE.trans (Risch.K0.Wrap.wdivFun_eq C s mE), ?_⟩
  rw [← Risch.K0.Wrap.aElem_eq]
  exact (Risch.K0.Wrap.PrincipalRel_iff C D E _).1 hP

end Assembly

end Risch.GC
