import Risch.GC.C4.NormPoly

/-!
# ADR 0065 C4-S4/S5: the halves at infinity, and S4/S5

* `resInfC_eq`: `R_∞` is `normPoly` of the readings' list;
* `resInf_mono_iff`, `resInf_lin_iff`: `R_∞` exists and is a monomial (resp. splits over `ℚ`) iff every reading at
  infinity is `0` (resp. rational);
* **`resZeroC_iff`** (C4-S4 v3) and **`resRatC_iff`** (C4-S5 v3): with `V` monic (v2) and the valid-curve hypotheses
  `2 ≤ n`, `low.length = n` (v3: they give the basis at infinity and its fibre's checks).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure ℚ

lemma mapM_mem {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      (∀ a ∈ l, ∃ b ∈ r, f a = some b) ∧ (∀ b ∈ r, ∃ a ∈ l, f a = some b)
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_mem f l bs hbs
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨y, hy, hfy⟩ := h1 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, hfx⟩ := h2 y hy; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

lemma mapM_some_of {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    obtain ⟨r, hr⟩ := mapM_some_of f l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

/-- D3's reading map. -/
def infEntry (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : Option (PQ × PQ) :=
  (readInfC C B R w).map fun v => (w.μ, nred w.μ (pC (1 / (w.e : ℚ)) * v))

lemma resInfC_eq {C : Curve} (B : OrderBasis) (R : BElt) {Bi : OrderBasis} {mci : MaxCert}
    (h : Risch.GC.R2.finite C.atInf = some (Bi, mci)) :
    resInfC C B R = (((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R)).map normPoly := by
  unfold resInfC
  rw [h]
  change (((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R) >>= fun zs => pure (normPoly zs)) = _
  cases ((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R) <;> rfl

/-- An `ℚ`-embedding of a field detects rational values. -/
lemma emb_eq_iff {L : Type} [Field L] [Algebra ℚ L] (σ : L →ₐ[ℚ] Qb) (x : L) (r : ℚ) :
    σ x = algebraMap ℚ Qb r ↔ x = algebraMap ℚ L r := by
  rw [← σ.commutes r]; exact σ.toRingHom.injective.eq_iff

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- The setting at infinity, from the valid-curve hypotheses. -/
lemma inf_setting (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :
    ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      ∀ a ∈ (fibreC2 F S C.atInf Bi mci pX).places.map ofK,
        (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e := by
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi, mci, hfin, hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  refine ⟨Bi, mci, hfin, fun a ha => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  have hfw := checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have pc := placeCheck_ofK hfw (fibreC2_π F S C.atInf Bi mci pX) hw
  exact ⟨monic_of_checkIrrQZ pc.μIrr, Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.μIrr, pc.e_pos⟩

/-- **§28.21 (ii) on C2's fibre at infinity:** every reading at a place of the fibre succeeds. -/
theorem readInfC_isSome_fibre (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax C B mc = true) {R : BElt} (hd : R.d ≠ 0) {Bi : OrderBasis} {mci : MaxCert}
    (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci))
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hw : w ∈ (fibreC2 F S C.atInf Bi mci pX).places) : ∃ v, readInfC C B R (ofK w) = some v := by
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi', mci', hf', hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  rw [hfin] at hf'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf')
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  have hfw := checkFibre_fibreC2 F S hBi hmaxI hspanI pX (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  exact readInfC_isSome hmax hd (checkPlaceK_of_fibre hfw (fibreC2_π F S C.atInf Bi mci pX) hw)

/-- **§28.21 (ii): the residue polynomial at infinity always exists** on a valid curve with a checked basis
(`resInfC = some`), so `resZeroC`/`resRatC` never fail on a missing reading at infinity. -/
theorem resInfC_isSome (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax C B mc = true) {R : BElt} (hd : R.d ≠ 0) : ∃ p, resInfC C B R = some p := by
  obtain ⟨Bi, mci, hfin, -⟩ := inf_setting hn hl
  rw [resInfC_eq B R hfin]
  obtain ⟨zs, hzs⟩ := mapM_some_of (infEntry C B R) ((fibreC2 F S C.atInf Bi mci pX).places.map ofK) (fun a ha => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    obtain ⟨v, hv⟩ := readInfC_isSome_fibre hn hl hB hd hfin hw
    simp [infEntry, hv])
  exact ⟨_, by rw [hzs]; rfl⟩

/-- The entries' `μ` are monic. -/
lemma entries_monic {Bi : OrderBasis} {mci : MaxCert} (B : OrderBasis) (R : BElt)
    (hfac : ∀ a ∈ (fibreC2 F S C.atInf Bi mci pX).places.map ofK,
      (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e) {zs : List (PQ × PQ)}
    (hzs : ((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R) = some zs) :
    ∀ p ∈ zs, (tp p.1).Monic := fun p hp => by
  obtain ⟨a, ha, hfa⟩ := (mapM_mem _ _ _ hzs).2 p hp
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hfa
  exact (hfac a ha).1

/-- **Readings → roots of `R_∞`:** each reading `v` gives a root `y` with `y = r ↔ v = e·r`. -/
lemma inf_reading_root {Bi : OrderBasis} {mci : MaxCert} (B : OrderBasis) (R : BElt)
    (hfac : ∀ a ∈ (fibreC2 F S C.atInf Bi mci pX).places.map ofK,
      (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e) {zs : List (PQ × PQ)}
    (hzs : ((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R) = some zs)
    (a : PlaceW) (ha : a ∈ (fibreC2 F S C.atInf Bi mci pX).places.map ofK) :
    ∃ v, readInfC C B R a = some v ∧ ∃ y : Qb, Polynomial.aeval y (tp (normPoly zs)) = 0 ∧
      ∀ r : ℚ, (y = algebraMap ℚ Qb r ↔ v = pC (a.e * r)) := by
  obtain ⟨hμm, hirr, he⟩ := hfac a ha
  haveI : Fact (Irreducible (tp a.μ)) := ⟨hirr⟩
  obtain ⟨b, hb, hfb⟩ := (mapM_mem _ _ _ hzs).1 a ha
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hfb
  obtain ⟨σ⟩ := exists_emb hirr
  refine ⟨v, hv, σ (Risch.GC.K.ev a.μ (nred a.μ (pC (1 / (a.e : ℚ)) * v))), ?_, fun r => ?_⟩
  · refine (normPoly_root_iff zs (entries_monic B R hfac hzs) _).2
      ⟨_, hb, σ (AdjoinRoot.root (tp a.μ)), ?_, ?_⟩
    · change Polynomial.aeval (σ (AdjoinRoot.root (tp a.μ))) (tp a.μ) = 0
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
      erw [AdjoinRoot.eval₂_root]
      rw [map_zero]
    · change _ = Polynomial.aeval (σ (AdjoinRoot.root (tp a.μ))) (tp (nred a.μ (pC (1 / (a.e : ℚ)) * v)))
      rw [Polynomial.aeval_algHom_apply]
      erw [AdjoinRoot.aeval_eq]
      rfl
  · rw [emb_eq_iff σ, ev_u_iff hμm hirr.natDegree_pos (readInfC_red hv) (by omega : a.e ≠ 0) r]

/-- **Roots of `R_∞` → readings:** every root is `σ(u)` for some entry. -/
lemma inf_root_reading {Bi : OrderBasis} {mci : MaxCert} (B : OrderBasis) (R : BElt)
    (hfac : ∀ a ∈ (fibreC2 F S C.atInf Bi mci pX).places.map ofK,
      (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e) {zs : List (PQ × PQ)}
    (hzs : ((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R) = some zs)
    (z : Qb) (hz : Polynomial.aeval z (tp (normPoly zs)) = 0) :
    ∃ a ∈ (fibreC2 F S C.atInf Bi mci pX).places.map ofK, ∃ v, readInfC C B R a = some v ∧
      ∃ σ : AdjoinRoot (tp a.μ) →ₐ[ℚ] Qb, σ (Risch.GC.K.ev a.μ (nred a.μ (pC (1 / (a.e : ℚ)) * v))) = z := by
  obtain ⟨p, hp, θ, hθ, rfl⟩ := (normPoly_root_iff zs (entries_monic B R hfac hzs) z).1 hz
  obtain ⟨a, ha, hfa⟩ := (mapM_mem _ _ _ hzs).2 p hp
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hfa
  dsimp only at hθ ⊢
  refine ⟨a, ha, v, hv, AdjoinRoot.liftAlgHom (tp a.μ) (Algebra.ofId ℚ Qb) θ
    (by rw [Polynomial.aeval_def] at hθ; exact hθ), ?_⟩
  rw [Risch.GC.K.ev_apply]
  erw [AdjoinRoot.liftAlgHom_mk]

/-- **S4, the half at infinity.** -/
theorem resInf_mono_iff (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (B : OrderBasis) (R : BElt) :
    (match resInfC C B R with | some p => Risch.AlgC.M1.isMonoZ p | none => false) = true ↔
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by
  obtain ⟨Bi, mci, hfin, hfac⟩ := inf_setting hn hl
  rw [resInfC_eq B R hfin]
  constructor
  · intro h
    refine ⟨Bi, mci, hfin, fun w hw => ?_⟩
    have ha := List.mem_map_of_mem (f := ofK) hw
    cases hzs : ((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R) with
    | none => rw [hzs] at h; exact absurd h (by simp)
    | some zs =>
      rw [hzs] at h
      simp only [Option.map_some] at h
      have hm := normPoly_monic zs (entries_monic B R hfac hzs)
      obtain ⟨v, hv, y, hy, hiff⟩ := inf_reading_root B R hfac hzs _ ha
      have := (hiff 0).1 (by rw [(isMonoZ_iff_roots hm).1 h y hy, map_zero])
      rw [hv, this, mul_zero, pC_zero]
  · rintro ⟨Bi', mci', hfin', h⟩
    have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
    obtain ⟨hB1, hB2⟩ := Prod.mk.inj hBB
    subst hB1 hB2
    obtain ⟨zs, hzs⟩ := mapM_some_of (infEntry C B R) ((fibreC2 F S C.atInf Bi mci pX).places.map ofK) fun a ha => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
      simp [infEntry, h w hw]
    rw [hzs]
    simp only [Option.map_some]
    refine (isMonoZ_iff_roots (normPoly_monic zs (entries_monic B R hfac hzs))).2 fun z hz => ?_
    obtain ⟨a, ha, v, hv, σ, rfl⟩ := inf_root_reading B R hfac hzs z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    have hv0 : v = 0 := Option.some.inj (hv.symm.trans (h w hw))
    rw [hv0, ev_u (hfac _ ha).1, map_zero, mul_zero, map_zero]

/-- **S5, the half at infinity.** -/
theorem resInf_lin_iff (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (B : OrderBasis) (R : BElt) :
    (match resInfC C B R with
      | some p => (Risch.AlgC.factorQ p).all fun fe => fe.1.natDegree == 1 | none => false) = true ↔
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by
  obtain ⟨Bi, mci, hfin, hfac⟩ := inf_setting hn hl
  rw [resInfC_eq B R hfin]
  have h0 : ∀ zs : List (PQ × PQ), (∀ p ∈ zs, (tp p.1).Monic) → normPoly zs ≠ 0 := fun zs hm h => by
    have := normPoly_monic zs hm
    rw [h, CPolynomial.toPoly_zero] at this; exact not_monic_zero this
  constructor
  · intro h
    refine ⟨Bi, mci, hfin, fun w hw => ?_⟩
    have ha := List.mem_map_of_mem (f := ofK) hw
    cases hzs : ((fibreC2 F S C.atInf Bi mci pX).places.map ofK).mapM (infEntry C B R) with
    | none => rw [hzs] at h; exact absurd h (by simp)
    | some zs =>
      rw [hzs] at h
      simp only [Option.map_some] at h
      obtain ⟨v, hv, y, hy, hiff⟩ := inf_reading_root B R hfac hzs _ ha
      obtain ⟨r, hr⟩ := (allLinear_iff_roots (h0 zs (entries_monic B R hfac hzs))).1 h y hy
      exact ⟨(ofK w).e * r, by rw [hv, (hiff r).1 hr]⟩
  · rintro ⟨Bi', mci', hfin', h⟩
    have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
    obtain ⟨hB1, hB2⟩ := Prod.mk.inj hBB
    subst hB1 hB2
    obtain ⟨zs, hzs⟩ := mapM_some_of (infEntry C B R) ((fibreC2 F S C.atInf Bi mci pX).places.map ofK) fun a ha => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq⟩ := h w hw
      simp [infEntry, hq]
    rw [hzs]
    simp only [Option.map_some]
    refine (allLinear_iff_roots (h0 zs (entries_monic B R hfac hzs))).2 fun z hz => ?_
    obtain ⟨a, ha, v, hv, σ, rfl⟩ := inf_root_reading B R hfac hzs z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq⟩ := h w hw
    have hvq : v = pC q := Option.some.inj (hv.symm.trans hq)
    refine ⟨1 / (ofK w).e * q, ?_⟩
    rw [hvq, ev_u (hfac _ ha).1, Risch.GC.K.ev_apply, tp_pC, AdjoinRoot.mk_C]
    change σ (algebraMap ℚ _ _ * algebraMap ℚ _ q) = _
    rw [← map_mul, σ.commutes]

variable {B : OrderBasis} {mc : MaxCert}

/-- **C4-S4 v3.** `resZeroC` holds iff every reading, finite and at infinity, is zero. -/
theorem resZeroC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resZeroC C B mc R = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        readFinC C B R (ofK w) = some 0) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B R (ofK w) = some 0 := by
  rw [resZeroC, Bool.and_eq_true]
  exact and_congr (resFin_mono_iff hB R hR hVm) (resInf_mono_iff hn hl B R)

/-- **C4-S5 v3.** `resRatC` holds iff every reading, finite and at infinity, is rational. -/
theorem resRatC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resRatC C B mc R = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        ∃ q : ℚ, readFinC C B R (ofK w) = some (pC q)) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, ∃ q : ℚ, readInfC C B R (ofK w) = some (pC q) := by
  rw [resRatC, Bool.and_eq_true]
  exact and_congr (resFin_lin_iff hB R hR hVm) (resInf_lin_iff hn hl B R)

/-- **C4-S4 on `hermC`'s remainder** (no hypothesis on `V` left). -/
theorem resZeroC_iff_hermC (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (g : BElt)
    (hg : g.d ≠ 0) :
    resZeroC C B mc (Risch.GC.C3.hermC C B g).r = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ (Risch.GC.C3.hermC C B g).r.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        readFinC C B (Risch.GC.C3.hermC C B g).r (ofK w) = some 0) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places, readInfC C B (Risch.GC.C3.hermC C B g).r (ofK w) = some 0 :=
  resZeroC_iff hB hn hl _ (hermC_V hB g hg).2 (hermC_V hB g hg).1

/-- **C4-S5 on `hermC`'s remainder** (no hypothesis on `V` left). -/
theorem resRatC_iff_hermC (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (g : BElt)
    (hg : g.d ≠ 0) :
    resRatC C B mc (Risch.GC.C3.hermC C B g).r = true ↔
      (∀ π ∈ (Risch.AlgC.factorQ (Risch.GC.C3.hermC C B g).r.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        ∃ q : ℚ, readFinC C B (Risch.GC.C3.hermC C B g).r (ofK w) = some (pC q)) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (fibreC2 F S C.atInf Bi mci pX).places,
          ∃ q : ℚ, readInfC C B (Risch.GC.C3.hermC C B g).r (ofK w) = some (pC q) :=
  resRatC_iff hB hn hl _ (hermC_V hB g hg).2 (hermC_V hB g hg).1

end Risch.GC.C4
