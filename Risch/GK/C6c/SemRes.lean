import Risch.GK.C6c.SemResSpec
import Risch.GK.GCInt5.ResRead
import Risch.GK.GCInt.Witnessed
import Risch.GK.C4.ReadRes
import Risch.Algebraic.Generic.GC.C6c.SemRes2

/-!
# ADR 0065 GK group 5 (over a constant field `K`): C6-4, residues at a `DPlace`, and S1 by coordinates

Ported from `Risch/GC/C6c/SemRes2.lean` (`res_fin_core`, `res_fin_unlisted`, `res_inf_core`) and
`Risch/GC/C6c/SemRes3.lean` (`res_gVal`, S1 `resDivC_res`), over `K` (ADR 0065 §28.49–§28.52, route R): a reading
`q ∈ K` (in place of `q ∈ ℚ`) is matched against the constant `q` of `FF C` (`coeff0_match`, generic). Same proofs with
GK's GI pieces (`GReal.exists_witnessedPlace(Inf)`, `GReal.res_fin_read`, `GReal.res_inf_read`, C4's `placeCheck_ofK`,
`readFinC_eq`, `readInfC_eq`, `placeCheck_liftInfC`). Internal, unsigned. The ℚ files are unchanged.

* `DOverK` (C6c-6-D1 over `K`, through `phiK`);
* `resK_fin_core`, `resK_fin_unlisted`, `resK_inf_core`: `res_p(r) = e·q` at a listed place with reading `q`, `0` at
  an unlisted finite place;
* **`resDivK_res`** (S1 by coordinates, decision 1): at a `DPlace` over a place `Q` with index `e`, `res_p(g) = e·q`
  for some `q ∈ K` with `wdivFun(Δⱼ)(Q) = m·coordQ(q)ⱼ` for every coordinate `j` (`q = 0` off the support).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain Risch.Hyp.Laurent
open Risch.GC.C6c (RelV coeff0_match res_red relV_through phi_ne res_mul_of_ot ot_ld_of_ot)
open Risch.GCInt (DPlace lmap)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSRes (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- The basis at infinity of the run: `checkMax` on `C.atInf`. -/
lemma checkMax_atInfK {C : Curve K} [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {Bi : OrderBasis K} {mci : MaxCert K} (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci)) :
    checkMax C.atInf Bi mci = true := by
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  have : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi', mci', hfin', hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBB
  exact hBi

section Semantic

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **C6c-6-D1 over `K` (`DOverK`).** `p` lies over the place `P` of `C` with index `e` (through `phiK`). -/
def DOverK (hC : CHypK inp.C) (p : DPlace Ck L) (P : Risch.GC.K.Place inp.C) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Risch.GC.K.Place.val inp.C P a = WithZero.exp (-j) →
    (p.φ (phiK R hC a)).order = (e : ℤ) * j

lemma phiK_K (hC : CHypK inp.C) (q : K) :
    phiK R hC (algebraMap K (FF inp.C) q) = algebraMap Ck L (algebraMap K Ck q) := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (FF inp.C), Polynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, phiK_const]

lemma relV_of_DOverK (hC : CHypK inp.C) {p : DPlace Ck L} {Q : Risch.GC.K.Place inp.C} {e : ℕ}
    (h : DOverK R hC p Q e) {V : Valuation (FF inp.C) (WithZero (Multiplicative ℤ))}
    (hV : ∀ a, V a = Risch.GC.K.Place.val inp.C Q a) : RelV (phiK R hC) V p e :=
  ⟨h.1, fun a j ha hv => h.2 a j ha (by rw [← hV]; exact hv)⟩

/-- **The matching over `K`.** If `res_p = e·b_p(0)`, `res_{p₂} = b_{p₂}(0)` and `res_{p₂} = q ∈ K`, then
`res_p = e·q`. -/
lemma res_of_matchK (hC : CHypK inp.C) {V : Valuation (FF inp.C) (WithZero (Multiplicative ℤ))}
    {p p₂ : DPlace Ck L} {e : ℕ} (h : RelV (phiK R hC) V p e) (h₂ : RelV (phiK R hC) V p₂ 1) {b : FF inp.C}
    (hb : V b ≤ 1) {g : FF inp.C} (hres : p.res (phiK R hC g) = (e : Ck) * (p.φ (phiK R hC b)).coeff 0)
    (hres₂ : p₂.res (phiK R hC g) = (1 : ℕ) * (p₂.φ (phiK R hC b)).coeff 0) (q : K)
    (hq : p₂.res (phiK R hC g) = algebraMap K Ck q) : p.res (phiK R hC g) = (e : Ck) * algebraMap K Ck q := by
  have hqv : V (algebraMap K (FF inp.C) q) ≤ 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, map_zero, map_zero]; exact zero_le
    refine h.val_le_one ((_root_.map_ne_zero _).2 hq0) ?_
    rw [phiK_K, p.φ_C, HahnSeries.order_C]; have := h.1; omega
  have hc : (p₂.φ (phiK R hC b)).coeff 0 = (p₂.φ (phiK R hC (algebraMap K (FF inp.C) q))).coeff 0 := by
    rw [phiK_K, p₂.φ_C, HahnSeries.C_apply, HahnSeries.coeff_single_same, ← hq, hres₂, Nat.cast_one, one_mul]
  have := coeff0_match h h₂ hb hqv hc
  rw [hres, this, phiK_K, p.φ_C, HahnSeries.C_apply, HahnSeries.coeff_single_same]

variable {B : OrderBasis K} {mc : MaxCert K}

open Risch.GK.C4 (Fk Sk FDk) in
/-- **At a listed finite place** (over `K`). -/
theorem resK_fin_core (hC : CHypK inp.C) (hB : checkMax inp.C B mc = true) (r : BElt K)
    (hR : IsCoprime (tp r.d) (Polynomial.derivative (tp r.d))) {π : Poly K} (hπ : π ∈ ((Fk K).factor r.d).map (·.1))
    {w : Risch.GC.K.PlaceWK K Unit} (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C B mc π).places)
    (v : HeightOneSpectrum (Risch.GC.K.OC inp.C)) (hPl : Risch.GC.K.PlaceIs inp.C w v.asIdeal) (q : K)
    (hq : Risch.GK.C4.readFinC inp.C B r w = some (pCK q)) (p : DPlace Ck L) (e : ℕ)
    (hpQ : DOverK R hC p (.inl v) e) :
    p.res (phiK R hC (BElt.val inp.C B r)) = (e : Ck) * algebraMap K Ck q := by
  classical
  have hd : r.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := ((Fk K).spec _ hd).2.2 qe hqe
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB
    (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
    (Risch.GC.K.span_eq_integralClosure inp.C B mc hB) qe.1 hlc hirr
  have pc := Risch.GK.C4.placeCheck_ofK hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) inp.C B mc qe.1) hw
  have : Fact (Irreducible (tp w.μ)) := ⟨(Sk K).sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hval⟩ := hPl
  have hε' : Risch.GC.K.IsExpansion inp.C w (RingEquiv.refl _) ε := hε
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  have hc1 : Risch.GC.K.ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (Risch.GC.K.ev w.μ) pc.c_unit
    rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap K Ck) (tp w.μ)
    (Polynomial.degree_pos_of_irreducible (Fact.out : Irreducible (tp w.μ))).ne'
  obtain ⟨p₂, hp₂⟩ := GReal.exists_witnessedPlace (toGK R hC) (w := w) ε hε' hc1 pc.e_pos θ hθ
  obtain ⟨q', hq'⟩ := Risch.GK.C4.readFinC_eq inp.C B r w
  rw [hq'] at hq
  have hres₂ := GReal.res_fin_read (toGK R hC) (Risch.GC.K.checkMaxAt_of_checkMax hB) hd pc hε' hq θ hθ p₂ hp₂
  rw [← GReal.toFF_val] at hres₂
  change p₂.res (phiK R hC (BElt.val inp.C B r)) = _ at hres₂
  rw [Risch.GK.C4.tp_pC, Polynomial.eval₂_C] at hres₂
  set V := v.valuation (FF inp.C)
  have h : RelV (phiK R hC) V p e := relV_of_DOverK R hC hpQ (fun a => rfl)
  have h₂ : RelV (phiK R hC) V p₂ 1 :=
    relV_through (fun a ha => Risch.GC.K.orderTop_eq_log hε v hval a ha) _ hp₂
  obtain ⟨z, hz⟩ := v.valuation_exists_uniformizer (FF inp.C)
  obtain ⟨b, hb, hres⟩ := res_red (D := fun a => a′) (fun a => phiK_deriv R hC a) hz h (BElt.val inp.C B r)
  exact res_of_matchK R hC h h₂ hb (hres p e h) (hres p₂ 1 h₂) q hres₂

/-- `p.w = ld (p.φ x)` in a realization. -/
lemma DPlace_w_eqK (p : DPlace Ck L) : p.w = ld (p.φ R.x) := by
  have := p.deriv R.x; rw [R.x_deriv, map_one, one_mul] at this; exact this.symm

/-- **At a finite place not containing `r.d`** (over `K`): `res_p(r) = 0`. -/
theorem resK_fin_unlisted (hC : CHypK inp.C) (hB : checkMax inp.C B mc = true) (r : BElt K)
    (v : HeightOneSpectrum (Risch.GC.K.OC inp.C))
    (hv : algebraMap (Polynomial K) (Risch.GC.K.OC inp.C) (tp r.d) ∉ v.asIdeal) (p : DPlace Ck L) (e : ℕ)
    (hpQ : DOverK R hC p (.inl v) e) : p.res (phiK R hC (BElt.val inp.C B r)) = 0 := by
  have hmax : Risch.GC.K.BasisFacts inp.C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  set V := v.valuation (FF inp.C)
  have h : RelV (phiK R hC) V p e := relV_of_DOverK R hC hpQ (fun a => rfl)
  have hO : ∀ a : Risch.GC.K.OC inp.C, V (algebraMap _ (FF inp.C) a) ≤ 1 := fun a =>
    HeightOneSpectrum.valuation_le_one (K := FF inp.C) v a
  have hι : ∀ q : Polynomial K, algebraMap (Polynomial K) (FF inp.C) q = algebraMap (Risch.GC.K.OC inp.C) (FF inp.C)
      (algebraMap (Polynomial K) (Risch.GC.K.OC inp.C) q) := fun q =>
    IsScalarTower.algebraMap_apply _ _ _ q
  have hd1 : V (algebraMap (Polynomial K) (FF inp.C) (tp r.d)) = 1 := by
    rw [hι]
    refine le_antisymm (hO _) (not_lt.1 fun hlt => hv ?_)
    exact (v.valuation_lt_one_iff_mem (K := FF inp.C) _).1 hlt
  have hg : V (BElt.val inp.C B r) ≤ 1 := by
    rw [val_eq_vecLK, Valuation.map_mul, Valuation.map_inv, hd1, inv_one, mul_one]
    exact hO (Risch.GC.K.zOC hmax r.c)
  have hx : V (xF inp.C) ≤ 1 := by
    rw [Risch.GC.K.xF_eq_algebraMap, hι]; exact hO _
  have hpx : p.φ R.x = p.φ (phiK R hC (xF inp.C)) := by
    rw [Risch.GC.K.xF_eq_algebraMap, phiK_alg, aeval_X]
  rw [DPlace.res, DPlace_w_eqK R p, hpx]
  exact res_mul_of_ot (h.ot_nonneg hg) (ot_ld_of_ot (h.ot_nonneg hx))

open Risch.GK.C4 (Fk Sk FDk) in
/-- **At a place at infinity** (over `K`; every one is listed). -/
theorem resK_inf_core (hC : CHypK inp.C) (hB : checkMax inp.C B mc = true) {Bi : OrderBasis K} {mci : MaxCert K}
    (hBi : checkMax inp.C.atInf Bi mci = true) (r : BElt K) (hd : r.d ≠ 0) {w : Risch.GC.K.PlaceWK K Unit}
    (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C.atInf Bi mci pXK).places)
    (w' : Risch.GC.K.InfPlace inp.C) (hPl : Risch.GC.K.PlaceIs inp.C.atInf w w'.1.asIdeal) (q : K)
    (hq : Risch.GK.C4.readInfC inp.C B r w = some (pCK q)) (p : DPlace Ck L) (e : ℕ)
    (hpQ : DOverK R hC p (.inr w') e) :
    p.res (phiK R hC (BElt.val inp.C B r)) = (e : Ck) * algebraMap K Ck q := by
  classical
  have : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf inp.C hC.hl (Fact.out)⟩
  have hmaxI : Risch.GC.K.BasisFacts inp.C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hBi hmaxI hspanI pXK (by simp [pXK])
    (by rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
        exact Polynomial.irreducible_X)
  have pc := Risch.GK.C4.placeCheck_ofK hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) inp.C.atInf Bi mci pXK) hw
  have : Fact (Irreducible (tp w.μ)) := ⟨(Sk K).sound _ _ pc.μIrr⟩
  obtain ⟨ε, hε, hval⟩ := hPl
  have hcw := Risch.GK.C4.checkPlaceK_of_fibre hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) inp.C.atInf Bi mci pXK) hw
  have pc1 := Risch.GK.C4.placeCheck_liftInfC (B := B) (R := r) hcw
  have : Fact (Irreducible (tp (Risch.GK.C4.liftInfC inp.C B r w).μ)) := ‹Fact (Irreducible (tp w.μ))›
  have hε' : Risch.GC.K.IsExpansion inp.C.atInf (Risch.GK.C4.liftInfC inp.C B r w) (RingEquiv.refl _) ε :=
    Risch.GK.C4.isExpansion_liftInfC hcw hε
  obtain ⟨q', hq'⟩ := Risch.GK.C4.readInfC_eq inp.C B r w
  rw [hq'] at hq
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  have hc1 : Risch.GC.K.ev w.μ w.c ≠ 0 := by
    intro h0
    have := congrArg (Risch.GC.K.ev w.μ) pc.c_unit
    rw [Risch.GC.K.ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap K Ck) (tp w.μ)
    (Polynomial.degree_pos_of_irreducible (Fact.out : Irreducible (tp w.μ))).ne'
  obtain ⟨p₂, hp₂⟩ := GReal.exists_witnessedPlaceInf (toGK R hC) (w := Risch.GK.C4.liftInfC inp.C B r w) ε hε' hc1
    pc1.e_pos θ hθ
  have hres₂ := GReal.res_inf_read (toGK R hC) (Risch.GC.K.checkMaxAt_of_checkMax hB)
    (show 0 < inp.C.n by have := hC.hn; omega) hd pc1 hε' (q := q') (v := pCK q) hq θ hθ p₂ hp₂
  rw [← GReal.toFF_val] at hres₂
  change p₂.res (phiK R hC (BElt.val inp.C B r)) = _ at hres₂
  rw [Risch.GK.C4.tp_pC, Polynomial.eval₂_C] at hres₂
  set V := (w'.1.valuation (FF inp.C.atInf)).comap (Risch.GC.K.phiInf inp.C).toRingHom
  have hV : ∀ a, V a = Risch.GC.K.Place.val inp.C (.inr w') a := fun a => rfl
  have h : RelV (phiK R hC) V p e := relV_of_DOverK R hC hpQ hV
  have hp₂' : p₂.φ.comp (phiK R hC) = (lmap (AdjoinRoot.lift (algebraMap K Ck) θ hθ)).comp
      (ε.comp (Risch.GC.K.phiInf inp.C).toRingHom) := hp₂
  have h₂ : RelV (phiK R hC) V p₂ 1 := relV_through (fun a ha => by
      rw [RingHom.comp_apply]
      exact Risch.GC.K.orderTop_eq_log hε w'.1 hval _ ((_root_.map_ne_zero _).2 ha)) _ hp₂'
  obtain ⟨z', hz'⟩ := w'.1.valuation_exists_uniformizer (FF inp.C.atInf)
  have hz : V ((Risch.GC.K.phiInf inp.C).symm z') = WithZero.exp (-1) := by
    rw [hV]; show w'.1.valuation (FF inp.C.atInf) _ = _; rw [RingEquiv.apply_symm_apply, hz']
  obtain ⟨b, hb, hres⟩ := res_red (D := fun a => a′) (fun a => phiK_deriv R hC a) hz h (BElt.val inp.C B r)
  exact res_of_matchK R hC h h₂ hb (hres p e h) (hres p₂ 1 h₂) q hres₂

/-- `res_p(g) = res_p(r)`, `r` the Hermite remainder. -/
lemma res_gValK (hC : CHypK inp.C) (hB : checkMax inp.C B mc = true) (hd : inp.den ≠ 0) (p : DPlace Ck L) :
    p.res R.gVal = p.res (phiK R hC (BElt.val inp.C B (remC inp B mc))) := by
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hval, -⟩ := herm_sound (Risch.GK.C3.checkHerm_hermC hB (gC inp B mc) hg)
  rw [← phiK_gF R hC, ← gC_valK inp hB, hval, map_add, phiK_deriv, DPlace.res_add, DPlace.res_deriv, zero_add]
  rfl

/-- **S1 by coordinates (`resDivK_res`).** Under `resRatC`, with `resSharedK = sh` and `m = resDenK sh`: at a `DPlace`
over a place `Q` of `C` with index `e`, `res_p(g) = e·q` for some `q ∈ K` whose coordinates give every coordinate
divisor's entry, `wdivFun(Δⱼ)(Q) = m·coordQ(q)ⱼ`. -/
theorem resDivK_res (hC : CHypK inp.C) {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hd : inp.den ≠ 0)
    (hrat : Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) = true) {sh : Risch.GK.C4.ResShared K}
    (hsh : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh)
    (p : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ) (hpQ : DOverK R hC p Q e) :
    ∃ q : K, p.res R.gVal = (e : Ck) * algebraMap K Ck q ∧
      ∀ j, (Risch.GC.K.wdivFun inp.C sh.s (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j) Q : ℚ) =
        Risch.GK.C4.resDenK sh * ClassCBase.coordQ q j := by
  classical
  have hB := checkMax_of_acceptK hA
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hVm, hR⟩ := Risch.GK.C4.hermC_V hB (gC inp B mc) hg
  obtain ⟨sh', Bi', mci', hres, hfin, -, -, hsf, hsi, hsupp, hmults, hfinR, hinfR, hlist⟩ :=
    Risch.GK.C4.resSharedK_spec hB hC.hn hC.hl (remC inp B mc) hR hVm hrat
  have hres' : Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) = some sh' := hres
  rw [hsh, Option.some.injEq] at hres'
  subst hres'
  have hrd : (remC inp B mc).d ≠ 0 := by
    intro h0
    change (Risch.GK.C3.hermC inp.C B (gC inp B mc)).r.d = 0 at h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  rw [res_gValK R hC hB hd p]
  rcases Q with v | w'
  · by_cases hl : ∃ k, ∃ hk : k < sh.s.fins.length, ∃ i, ∃ hi : i < sh.s.fins[k].places.length,
        Risch.GC.K.PlaceIs inp.C sh.s.fins[k].places[i] v.asIdeal
    · obtain ⟨k, hk, i, hi, hP⟩ := hl
      obtain ⟨q, hq, -, hwd⟩ := hfinR k hk i hi v hP
      have hfw : ∀ fw ∈ sh.s.fins, ∃ π ∈ ((Risch.GK.C4.Fk K).factor (remC inp B mc).d).map (·.1),
          fw = Risch.GK.C2.fibreC2 (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) inp.C B mc π := by
        rw [hsf]; intro fw hfw
        obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hfw
        exact ⟨qe.1, List.mem_map.2 ⟨qe, hqe, rfl⟩, rfl⟩
      obtain ⟨π, hπ, hfeq⟩ := hfw _ (List.getElem_mem hk)
      have hw : sh.s.fins[k].places[i] ∈
          (Risch.GK.C2.fibreC2 (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) inp.C B mc π).places := by
        rw [← hfeq]; exact List.getElem_mem hi
      exact ⟨q, resK_fin_core R hC hB (remC inp B mc) hR hπ hw v hP q hq p e hpQ, hwd⟩
    · push Not at hl
      have hz : ∀ j, Risch.GC.K.wdivFun inp.C sh.s
          (Risch.GK.C4.resCoordK sh (Risch.GK.C4.resDenK sh) j) (.inl v) = 0 := fun j => by
        refine Risch.GC.K.wdivFun_inl_zero inp.C v fun fw hfw x hx hPx => ?_
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
        exact hl a ha b hb hPx
      have hv : algebraMap (Polynomial K) (Risch.GC.K.OC inp.C) (tp (remC inp B mc).d) ∉ v.asIdeal := by
        intro hv
        obtain ⟨k, hk, i, hi, hP⟩ := hlist v hv
        exact hl k hk i hi hP
      refine ⟨0, by rw [resK_fin_unlisted R hC hB (remC inp B mc) v hv p e hpQ]; simp, fun j => ?_⟩
      rw [hz j, Risch.GK.C4.coordQ_zero]; simp
  · have hBi := checkMax_atInfK hC.hn hC.hl hfin
    obtain ⟨i, hi, hP⟩ := Risch.GC.K.inf_listed_of inp.C (Risch.GC.K.checkSupp_facts inp.C hsupp) w'
    obtain ⟨q, hq, -, hwd⟩ := hinfR i hi w' hP
    have hw : sh.s.inf.places[i] ∈
        (Risch.GK.C2.fibreC2 (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) inp.C.atInf Bi' mci' pXK).places := by
      rw [← hsi]; exact List.getElem_mem hi
    exact ⟨q, resK_inf_core R hC hB hBi (remC inp B mc) hrd hw w' hP q hq p e hpQ, hwd⟩

end Semantic

end Risch.GK.C6c
