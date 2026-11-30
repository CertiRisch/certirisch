import Risch.GCInt5b.Canon
import Risch.GCInt5.Char

/-!
# GI5b-S6, S7 (ADR 0043): the refusals' characterizations

`logPartUnproved A v` (GI5b-S6): `v` is the run's own reading on GI5a's `residuesIrrational` path, so
GI5a's residue lemmas (`GReal.res_gVal_through`, `GReal.res_gVal_off`, `GReal.listedEmb`) apply
to it. `remainder r` (GI5b-S7): `remZero` gives the remainder certificate's Hermite check and a
reading that is `0` modulo every `μ`, so the remainder has no residue at places through listed
witnesses (`GReal.res_r_through` on the remainder certificate, whose curve fields are the base's),
nor off the listed fibres (`GReal.res_r_off`, GI5a's argument from the reading's `supported`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- GI5a's `GReal.res_gVal_off` after its first step (the Hermite decomposition), copied for the
remainder (whose source check is not available on a refusal): a Hermite remainder with a supported
denominator has no residue off the listed fibres. -/
lemma GReal.res_r_off (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) (hsup : supported c.s c.hw.r.d = true)
    (p : DPlace Ck L) (hx : NN (p.φ R.x)) (hπ : ∀ fw ∈ c.s.fins, (p.φ (R.vx fw.π)).order = 0) :
    p.res (R.eVal c.B c.hw.r) = 0 := by
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  obtain ⟨-, -, hfibs, -⟩ := checkSupp_spec inp.C (checkCurveG_supp hc)
  have hπ0 : ∀ fw ∈ c.s.fins, fw.π ≠ 0 := by
    intro fw hfw h0
    have hfib := hfibs fw hfw
    have hsum := (checkFibre_spec hfib).2.1
    have hn := checkCurveG_n_pos hc
    obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
      by_contra hne
      push Not at hne
      rw [List.eq_nil_iff_forall_not_mem.2 hne] at hsum
      simp at hsum; omega
    have pc := placeCheck_of ((checkFibre_spec hfib).1 w hw)
    have hirr := irreducible_of_checkIrrQZ _ _ _ pc.πIrr
    rw [h0, CPolynomial.toPoly_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨hd, e', he'⟩ := supported_spec hsup
  obtain ⟨hP0, hPo⟩ := R.order_piPow_one p c.s.fins hπ0 hπ
  rw [R.vx_eq_aeval, he', map_mul, map_mul, DPlace.φ_aeval_x, DPlace.φ_aeval_x] at hP0 hPo
  have hA0 := left_ne_zero_of_mul hP0
  have hB0 := right_ne_zero_of_mul hP0
  rw [HahnSeries.order_mul hA0 hB0] at hPo
  have hAn := (NN_aeval hx (tp c.hw.r.d)).resolve_left hA0
  have hBn := (NN_aeval hx e').resolve_left hB0
  have hAo : (aeval (p.φ R.x) (tp c.hw.r.d)).order = 0 := by omega
  -- `p.φ(r)` is `NN`
  have hvd : p.φ (R.vx c.hw.r.d) = aeval (p.φ R.x) (tp c.hw.r.d) := by
    rw [R.vx_eq_aeval, DPlace.φ_aeval_x]
  have hinv : NN (p.φ (R.vx c.hw.r.d))⁻¹ := by
    refine Or.inr (le_of_eq ?_)
    have h1 : p.φ (R.vx c.hw.r.d) * (p.φ (R.vx c.hw.r.d))⁻¹ = 1 := mul_inv_cancel₀ (by rwa [hvd])
    have hAo' : (p.φ (R.vx c.hw.r.d)).order = 0 := by rw [hvd]; exact hAo
    have h2 := congrArg HahnSeries.order h1
    rw [HahnSeries.order_mul (by rwa [hvd]) (inv_ne_zero (by rwa [hvd])), hAo', zero_add,
      HahnSeries.order_one] at h2
    exact h2.symm
  have hr : p.φ (R.eVal c.B c.hw.r) =
      p.φ (R.toFF (vecL c.B inp.C c.hw.r.c)) * (p.φ (R.vx c.hw.r.d))⁻¹ := by
    rw [← R.toFF_val, val_eq_vecL, map_mul, map_inv₀, R.toFF_ιA, map_mul, map_inv₀]
  have hw : NN p.w := by
    rw [DPlace.w_eq R p]
    by_cases h0 : ld (p.φ R.x) = 0
    · exact Or.inl h0
    · exact Or.inr (order_ld_nonneg hx h0)
  rw [DPlace.res, hr]
  exact res_eq_zero_of_NN (NN_mul (NN_mul (DPlace.NN_toFF R p hx (isIntegral_vecL hmax _)) hinv) hw)


lemma checkCurveG_withRem (c : GCert) (g : BElt) (w : RemW) :
    checkCurveG inp (c.withRem g w) = checkCurveG inp c := rfl

/-- The Hermite check in a realization, without the source check: `g = h′ + r` for the certificate's
own `g` (ADR 0032's `herm_sound` in `FF C`, through `R.toFF`). -/
lemma GReal.eVal_herm (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {w : DerivW} {g : BElt} {hw : HermW} (h : checkHerm inp.C B w g hw = true) :
    R.eVal B g = (R.eVal B hw.h)′ + R.eVal B hw.r := by
  have := congrArg R.toFF (Risch.GCInt.herm_sound h).1
  rwa [map_add, R.toFF_deriv, R.toFF_val, R.toFF_val, R.toFF_val] at this

/-- A value `≡ 0` modulo a monic `μ` vanishes at every root of `μ`. -/
lemma eval_root_of_nred_zero {μ a : PQ} (hμ : (tp μ).Monic) (h0 : nred μ a = 0) (θ : Ck)
    (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) : (tp a).eval₂ (algebraMap ℚ Ck) θ = 0 := by
  have e : tp (nred μ a) = tp a %ₘ tp μ := by
    rw [nred, toPoly_mod_monic hμ, Polynomial.mod_def, hμ.leadingCoeff, inv_one, Polynomial.C_1,
      mul_one]
  have hmod : tp a %ₘ tp μ = 0 := by rw [← e, h0, CPolynomial.toPoly_zero]
  have hsplit := modByMonic_add_div (tp a) (tp μ)
  rw [hmod, zero_add] at hsplit
  rw [← hsplit, eval₂_mul, hθ, zero_mul]

/-- **GI5b-S6. The cited residues** of `logPartUnproved A v`: `v` is the run's reading, `A` a listed
place where it is irrational, and in every realization `v` gives `g`'s residues at every place
through every listed witness, none over an unlisted fibre (cf. GI5-S6, GI5-S7 (ii′), (ii″e)). -/
theorem rischGC5b_unproved (prod : GInput → GCert5b) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (A : Bool × ℕ × ℕ) (v : RVals PQ)
    (h : rischGC5b prod inp = .refused (.logPartUnproved A v)) (R : GReal inp Ck L) :
    let c := (prod inp).c5.base
    let s := c.s
    readRes inp.C c (prod inp).c5.rw = some v ∧ A ∈ s.idx ∧
      isRat (s.placeAt A).μ (v.at A) = false ∧
      (∀ A' ∈ s.idx, ∀ (θ : Ck)
        (hθ : (CPolynomial.toPoly (s.placeAt A').μ).eval₂ (algebraMap ℚ Ck) θ = 0)
        (p : DPlace Ck L), R.ThroughAt s A' θ hθ p →
          p.res R.gVal = (CPolynomial.toPoly (v.at A')).eval₂ (algebraMap ℚ Ck) θ) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s := by
  intro c s
  have hiff := rischGC5b_iff prod inp
  simp only at hiff
  obtain ⟨hirr5, hv, -⟩ := (hiff.2.2.2.2 A v).1 h
  have h5 := rischGC5_iff (fun _ => (prod inp).c5) inp
  simp only at h5
  obtain ⟨hres, vs, hvs, hA⟩ := (h5.2.2.1 A).1 hirr5
  rw [hv, Option.some.injEq] at hvs
  subst hvs
  obtain ⟨hc, hs, hh⟩ := rischGC_resid hres
  have hAidx : A ∈ s.idx := List.mem_of_find?_eq_some hA
  have hirr : isRat (s.placeAt A).μ (v.at A) = false := by
    have := List.find?_some hA
    simpa using this
  exact ⟨hv, hAidx, hirr, fun A' hA' θ hθ p hp => R.res_gVal_through _ hc hs hh hv hA' θ hθ p hp,
    fun p hx hπ => R.res_gVal_off _ hc hs hh (readRes_guard hv).1 p hx hπ, R.listedEmb _ hc⟩

/-- **GI5b-S7. A `remainder r` refusal has a complete log part** (Q2(c)): every `u ≠ 0` and
`u(α) ≠ 0`; the remainder is `g` minus the log part; it has no residue at any place through a
listed witness, nor over an unlisted fibre (cf. GI5-S7b). -/
theorem rischGC5b_remainder (prod : GInput → GCert5b) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (r : GRefuse)
    (h : rischGC5b prod inp = .refused (.remainder r)) (R : GReal inp Ck L) :
    let cb := prod inp
    let c := cb.c5.base
    let s := c.s
    let g₁ := remGB inp.C.n c cb.c5.logs cb.rts
    (∀ t ∈ cb.c5.logs, R.uVal c.B s t.pc ≠ 0) ∧
      (∀ rt ∈ cb.rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B s rt α ≠ 0) ∧
      R.eVal c.B g₁ = R.gVal - R.logPart c (cb.c5.logs.map LogTerm.out) -
        (cb.rts.map (R.rootPart c)).sum ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p → p.res (R.eVal c.B g₁) = 0) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res (R.eVal c.B g₁) = 0) ∧
      R.ListedEmb s := by
  intro cb c s g₁
  have hiff := rischGC5b_iff prod inp
  simp only at hiff
  obtain ⟨⟨A, v, hirr5, -⟩, hok, -, hz⟩ := (hiff.2.2.2.1 r).1 h
  obtain ⟨hc, hs, hh⟩ := rischGC5_irr_base hirr5
  rw [Bool.and_eq_true] at hok
  obtain ⟨hu, huz, hrem⟩ := R.eVal_remGB c hc hs hh cb.c5.logs cb.rts hok.1 hok.2
  -- `remZero`: the remainder certificate's Hermite check and its zero reading
  set c₁ := c.withRem g₁ cb.rem with hc₁def
  unfold remZero at hz
  rw [Bool.and_eq_true] at hz
  obtain ⟨hh₁, hz⟩ := hz
  rcases hv₁ : readRes inp.C c₁ cb.rw2 with _ | v₁
  · rw [hv₁] at hz; exact absurd hz (by simp)
  rw [hv₁] at hz
  simp only [List.all_eq_true, beq_iff_eq] at hz
  have hc₁ : checkCurveG inp c₁ = true := hc
  have hg : R.eVal c.B g₁ = (R.eVal c.B c₁.hw.h)′ + R.eVal c.B c₁.hw.r := R.eVal_herm hh₁
  refine ⟨hu, huz, hrem, fun A' hA' p hp => ?_, fun p hx hπ => ?_, R.listedEmb c hc⟩
  · obtain ⟨θ, hθ, hpt⟩ := hp
    rw [hg, p.res_add, p.res_deriv, zero_add]
    show p.res (R.eVal c₁.B c₁.hw.r) = 0
    rw [R.res_r_through c₁ hc₁ (checkHerm_rd hh₁) hv₁ hA' θ hθ p hpt]
    exact eval_root_of_nred_zero (monic_placeAt hc₁ hA') (hz A' hA') θ hθ
  · rw [hg, p.res_add, p.res_deriv, zero_add]
    exact R.res_r_off c₁ hc₁ (readRes_guard hv₁).1 p hx hπ

end Risch.GCInt
