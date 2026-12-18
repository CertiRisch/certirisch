import Risch.GC.C4.Mono

/-!
# ADR 0065 C4-S4/S5, the finite halves

* `readFinC_red`: a reading is reduced (`0` or some `nred μ x`);
* `resFinC_monic`: `R_fin` is monic (`V` monic and squarefree);
* `fin_reading_root`: at each finite place, the reading `v` exists and some root `y ∈ ℚ̄` of `R_fin` has
  `y = r ↔ v = e·r` (S1 pushed through an embedding `ℚ(θ_w) → ℚ̄`);
* **`resFin_mono_iff`**, **`resFin_lin_iff`**: `R_fin` is a monomial (resp. splits into linear factors over `ℚ`) iff every
  finite reading is `0` (resp. rational).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure ℚ

/-- A finite reading is reduced. -/
lemma readFinC_red {C : Curve} {B : OrderBasis} {R : BElt} {w : PlaceW} {v : PQ}
    (h : readFinC C B R w = some v) : v = 0 ∨ ∃ x, v = nred w.μ x := by
  unfold readFinC resFinAt at h
  simp only at h
  split_ifs at h
  all_goals first
    | exact Option.noConfusion h
    | exact Or.inl (Option.some.inj h).symm
    | exact Or.inr ⟨_, (Option.some.inj h).symm⟩

/-- A reading at infinity is reduced. -/
lemma readInfC_red {C : Curve} {B : OrderBasis} {R : BElt} {w : PlaceW} {v : PQ}
    (h : readInfC C B R w = some v) : v = 0 ∨ ∃ x, v = nred w.μ x := by
  obtain ⟨q, hq⟩ := readInfC_eq C B R w
  rw [hq] at h
  unfold resInfAt at h
  simp only at h
  split_ifs at h
  all_goals first
    | exact Option.noConfusion h
    | exact Or.inl (Option.some.inj h).symm
    | exact Or.inr ⟨_, (Option.some.inj h).symm⟩

/-- `R_fin` is monic (`V` monic and squarefree). -/
theorem resFinC_monic (n : ℕ) (c : MaxCert) (r : BElt) (hVs : (tp r.d).Separable) (hVm : (tp r.d).Monic) :
    (tp (resFinC n c r)).Monic := by
  have h := resFinC_map (Ck := Qb) n c r hVs hVm
  have hl := congrArg Polynomial.leadingCoeff h
  rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ Qb).injective, leadingCoeff_mul, leadingCoeff_C,
    inv_mul_cancel₀ (PC_deg (Ck := Qb) n c r hVs hVm).2] at hl
  exact (algebraMap ℚ Qb).injective (by rw [hl, map_one])

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- At a place of C2's fibre over a factor of `V`: `μ` monic and irreducible, `e ≥ 1`. -/
lemma fibre_mu (hB : checkMax C B mc = true) {g : PQ} (hd : g ≠ 0) {π : PQ}
    (hπ : π ∈ (Risch.AlgC.factorQ g).map (·.1))
    {w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (hw : w ∈ (fibreC2 F S C B mc π).places) :
    (tp w.μ).Monic ∧ Irreducible (tp w.μ) ∧ 1 ≤ w.e := by
  have hmaxK : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hd).2.2 qe hqe
  have hfw := checkFibre_fibreC2 F S hB hmaxK hspan qe.1 hlc hirr
  have pc := placeCheck_ofK hfw (fibreC2_π F S C B mc qe.1) hw
  exact ⟨monic_of_checkIrrQZ pc.μIrr, Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.μIrr, pc.e_pos⟩

/-- An embedding of `ℚ(θ)` into `ℚ̄` (`μ` irreducible). -/
lemma exists_emb {μ : PQ} (hirr : Irreducible (tp μ)) : Nonempty (AdjoinRoot (tp μ) →ₐ[ℚ] Qb) := by
  have hdeg : ((tp μ).map (algebraMap ℚ Qb)).degree ≠ 0 := by
    rw [degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root _ hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hθ
  exact ⟨AdjoinRoot.liftAlgHom (tp μ) (Algebra.ofId ℚ Qb) θ hθ⟩

/-- **S1 through an embedding.** -/
theorem fin_reading_root (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) (π : PQ) (hπ : π ∈ (Risch.AlgC.factorQ R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert))
    (hw : w ∈ (fibreC2 F S C B mc π).places) :
    ∃ v, readFinC C B R (ofK w) = some v ∧ ∃ y : Qb, Polynomial.aeval y (tp (resFinC C.n mc R)) = 0 ∧
      ∀ r : ℚ, (y = algebraMap ℚ Qb r ↔ v = pC (w.e * r)) := by
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨hμm, hirr, he⟩ := fibre_mu hB hd hπ hw
  have : Fact (Irreducible (tp w.μ)) := ⟨hirr⟩
  obtain ⟨v, hv, hev⟩ := readFin_root C B mc hB R hR hVm π hπ w hw
  obtain ⟨σ⟩ := exists_emb hirr
  set u := nred w.μ (pC (1 / (w.e : ℚ)) * v)
  have hroot : Polynomial.aeval (Risch.GC.K.ev w.μ u) (tp (resFinC C.n mc R)) = 0 := by
    have := congrArg (Risch.GC.K.ev w.μ) hev
    rwa [ev_evalMod hμm, map_zero] at this
  refine ⟨v, hv, σ (Risch.GC.K.ev w.μ u), ?_, fun r => ?_⟩
  · rw [Polynomial.aeval_algHom_apply, hroot, map_zero]
  · have hred : v = 0 ∨ ∃ x, v = nred (ofK w).μ x := readFinC_red (C := C) (B := B) (R := R) (w := ofK w) hv
    have key := ev_u_iff hμm hirr.natDegree_pos hred (by omega : w.e ≠ 0) r
    rw [← key, ← σ.commutes r]
    exact σ.toRingHom.injective.eq_iff

/-- `σ(u)` for a constant reading. -/
lemma sigma_u_pC {μ : PQ} (hμm : (tp μ).Monic) (σ : AdjoinRoot (tp μ) →+* Qb) (e : ℕ) (q : ℚ) :
    σ (AdjoinRoot.mk _ (tp (nred μ (pC (1 / (e : ℚ)) * pC q)))) = algebraMap ℚ Qb (1 / e * q) := by
  have h := ev_u hμm (1 / (e : ℚ)) (pC q)
  rw [Risch.GC.K.ev_apply, Risch.GC.K.ev_apply, tp_pC, AdjoinRoot.mk_C] at h
  change σ (AdjoinRoot.mk _ (tp (nred μ (pC (1 / (e : ℚ)) * pC q)))) = _
  rw [h]
  change σ (algebraMap ℚ _ (1 / (e : ℚ)) * algebraMap ℚ _ q) = _
  rw [← map_mul]
  exact congrArg (· (1 / (e : ℚ) * q)) (RingHom.ext_rat (σ.comp (algebraMap ℚ _)) (algebraMap ℚ Qb))

/-- **S4, the finite half.** -/
theorem resFin_mono_iff (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) :
    Risch.AlgC.M1.isMonoZ (resFinC C.n mc R) = true ↔
      ∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        readFinC C B R (ofK w) = some 0 := by
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  rw [isMonoZ_iff_roots (resFinC_monic C.n mc R hR hVm)]
  constructor
  · intro h π hπ w hw
    obtain ⟨v, hv, y, hy, hiff⟩ := fin_reading_root hB R hR hVm π hπ w hw
    have := (hiff 0).1 (by rw [h y hy, map_zero])
    rw [hv, this, mul_zero, pC_zero]
  · intro h z hz
    obtain ⟨π, hπ, w, hw, v, hv, σ, hσ⟩ := root_readFin C B mc hB R hR hVm z hz
    obtain ⟨hμm, -, -⟩ := fibre_mu hB hd hπ hw
    have hv0 : v = pC 0 := by rw [pC_zero]; exact Option.some.inj (hv.symm.trans (h π hπ w hw))
    rw [← hσ, hv0, sigma_u_pC hμm, mul_zero, map_zero]

/-- **S5, the finite half.** -/
theorem resFin_lin_iff (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) :
    ((Risch.AlgC.factorQ (resFinC C.n mc R)).all fun fe => fe.1.natDegree == 1) = true ↔
      ∀ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∀ w ∈ (fibreC2 F S C B mc π).places,
        ∃ q : ℚ, readFinC C B R (ofK w) = some (pC q) := by
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  have hm := resFinC_monic C.n mc R hR hVm
  have h0 : resFinC C.n mc R ≠ 0 := fun h => by
    rw [h, CPolynomial.toPoly_zero] at hm; exact not_monic_zero hm
  rw [allLinear_iff_roots h0]
  constructor
  · intro h π hπ w hw
    obtain ⟨v, hv, y, hy, hiff⟩ := fin_reading_root hB R hR hVm π hπ w hw
    obtain ⟨r, hr⟩ := h y hy
    exact ⟨w.e * r, by rw [hv, (hiff r).1 hr]⟩
  · intro h z hz
    obtain ⟨π, hπ, w, hw, v, hv, σ, hσ⟩ := root_readFin C B mc hB R hR hVm z hz
    obtain ⟨hμm, -, -⟩ := fibre_mu hB hd hπ hw
    obtain ⟨q, hq⟩ := h π hπ w hw
    have hvq : v = pC q := Option.some.inj (hv.symm.trans hq)
    exact ⟨1 / w.e * q, by rw [← hσ, hvq, sigma_u_pC hμm]⟩

end Risch.GC.C4
