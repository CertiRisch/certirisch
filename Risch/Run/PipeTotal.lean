import Risch.Run.NdWitSpec

/-!
# The pipeline's checks pass on honest data (ADR 0005 P10c, row 1; toward `paramAns_isSome`)

* `pipeData_linCons`: the LinearConstraints check passes on `pipeData`'s own data (exact division
  by the common denominator).
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K]

/-- The remainder `p − d·(p / d)` has degree below `deg d` (or is zero). -/
theorem sub_mul_divR_natDegree (p d : Poly K) (hd : d ≠ 0) :
    p - d * CompPoly.CPolynomial.divR p d = 0 ∨
      (p - d * CompPoly.CPolynomial.divR p d).natDegree < d.natDegree := by
  have hd' : d.toPoly ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff d).not.mpr hd
  have hP : (p - d * CompPoly.CPolynomial.divR p d).toPoly = p.toPoly % d.toPoly := by
    rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul, toPoly_divR,
      EuclideanDomain.mod_eq_sub_mul_div]
  by_cases h0 : p - d * CompPoly.CPolynomial.divR p d = 0
  · exact Or.inl h0
  · right
    have h0' : (p - d * CompPoly.CPolynomial.divR p d).toPoly ≠ 0 :=
      (CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr h0
    rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.natDegree_toPoly d]
    rw [hP] at h0' ⊢
    exact natDegree_lt_natDegree h0' (Polynomial.degree_mod_lt _ hd')

/-- **LinearConstraints passes on `pipeData`'s own data.** -/
theorem pipeData_linCons [Differential K] (η₀ : K) {m : ℕ} (gr : Fin m → RatFn K) :
    linConsCheckX (pipeData η₀ gr).d ((pipeData η₀ gr).nx η₀ gr).2.2 (pipeData η₀ gr).qd
      (pipeData η₀ gr).q (pipeData η₀ gr).r = true := by
  set g₁ := ((pipeData η₀ gr).nx η₀ gr).2.2
  obtain ⟨hd, hdvd⟩ := foldr_lcmX_spec g₁ (List.finRange m)
  simp only [linConsCheckX, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, Bool.or_eq_true, true_implies]
  refine ⟨hd, fun i => ⟨⟨eq_mul_divR_of_dvd (hdvd i (List.mem_finRange i)), ?_⟩, ?_⟩⟩
  · exact (add_sub_cancel _ _).symm
  · exact (sub_mul_divR_natDegree _ _ hd).imp id decide_eq_true

/-- **The Liouvillian rounds succeed** when the oracle always answers, with answers that pass
`ansCheckX`. -/
theorem liouRunX_isSome [Differential K] (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M))
    (horacle : ∀ M (y : Fin M → K), ∃ a, oracle M y = some a ∧ ansCheckX 0 y a = true) {m : ℕ} :
    ∀ (fuel : ℕ) (S : LStateX K m), (liouRunX η₀ oracle fuel S).isSome
  | 0, S => rfl
  | j + 1, S => by
    obtain ⟨a, ha, hc⟩ := horacle S.M (fun l => (S.Q l).coeff j)
    simp only [liouRunX, ha, hc, ite_true]
    exact liouRunX_isSome η₀ oracle horacle j _

section Steps

variable [CharZero K] [Differential K]

local notation "𝒟" η => Differential.implicitDeriv η

/-- `pm` along the identity; it carries `polyDM` to `implicitDeriv`. -/
local notation "P" => pm (RingHom.id K)

theorem P_polyDM (η x : Poly K) : P (Poly.polyDM η x) = (𝒟 (P η)) (P x) :=
  pm_polyDM (RingHom.id K) (fun _ => rfl) η x

theorem P_monic_iff (x : Poly K) : (P x).Monic ↔ x.leadingCoeff = 1 := by
  rw [Polynomial.Monic, leadingCoeff_pm]; rfl

/-- **The divide/SPDE chain succeeds** on the limited-integration path: from `(a, b)` with `a`
monic and a monic homogeneous solution `p` (`a·Dp + b·p = 0`), with fuel above
`deg a + deg p`, every step passes its check, the chain ends at `a = 1`, `b = 0`, and the SPDE
drops sum to at most `deg p` (so `nB ≥ 0`). -/
theorem stepsWit_spec (η₀ : K) {m : ℕ} :
    ∀ (fuel : ℕ) (a b : Poly K) (q : Fin m → Poly K) (p : K[X]), (P a).Monic → p.Monic →
      P a * (𝒟 (C η₀)) p + P b * p = 0 → a.natDegree + p.natDegree < fuel →
      let St := stepsWit (CompPoly.CPolynomial.C η₀) fuel a b q
      stepsOkX (CompPoly.CPolynomial.C η₀) St a b q = true ∧
        (stepsEndX (CompPoly.CPolynomial.C η₀) St a b q).1 = 1 ∧
        (stepsEndX (CompPoly.CPolynomial.C η₀) St a b q).2.1 = 0 ∧
        stepsDropX St a ≤ p.natDegree
  | 0, _, _, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, a, b, q, p, ha, hp, hinv, hf => by
    have hPη : P (CompPoly.CPolynomial.C η₀) = C η₀ := by simp [pm_C]
    by_cases ha1 : a = 1
    · subst ha1
      have hb : b = 0 := by
        have h1 := invariant_final η₀ (P b) p hp (by simpa [pm_one] using hinv)
        exact (pm_eq_zero_iff (RingHom.id K) b).mp h1
      subst hb
      simp only [stepsWit, ite_true, stepsOkX, stepsEndX, stepsDropX]
      exact ⟨trivial, trivial, trivial, Nat.zero_le _⟩
    · have hPa0 : P a ≠ 0 := ha.ne_zero
      have ha0 : a ≠ 0 := fun h => hPa0 (by rw [h]; exact pm_zero _)
      obtain ⟨hGc, -⟩ := gcdWit_check a b
      have hGm : (gcdWit a b).g.leadingCoeff = 1 := gcdWit_monic a b (Or.inl ha0)
      have hGmod := GcdEvX.check_map (RingHom.id K) a b (gcdWit a b) hGc
      by_cases hdeg : 0 < (gcdWit a b).g.natDegree
      · -- divide by `g`
        set G := gcdWit a b with hG
        set sq : Fin m → Poly K := fun i => CompPoly.CPolynomial.divR (q i) G.g
        have hsw : stepsWit (CompPoly.CPolynomial.C η₀) (fuel + 1) a b q =
            .div G sq (fun i => q i - G.g * sq i) ::
              stepsWit (CompPoly.CPolynomial.C η₀) fuel G.qa G.qb sq := by
          rw [stepsWit]; simp only [ha1, ite_false, ← hG, hdeg, ite_true]; rfl
        obtain ⟨hinv', hmon⟩ := invariant_divGcd (C η₀) (P a) (P b) (G.toModel (RingHom.id K))
          hGmod.1 hPa0 p hinv
        have hqam : (P G.qa).Monic := hmon ha (hGmod.2 hGm)
        have hg0 : G.g ≠ 0 := fun h => by
          rw [h, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
            Polynomial.leadingCoeff_zero] at hGm
          exact zero_ne_one hGm
        have hPg0 : P G.g ≠ 0 := fun h => hg0 ((pm_eq_zero_iff _ _).mp h)
        have hdega : a.natDegree = G.g.natDegree + G.qa.natDegree := by
          have := congrArg natDegree hGmod.1.1
          change (P a).natDegree = (P G.g * P G.qa).natDegree at this
          rw [natDegree_mul hPg0 hqam.ne_zero] at this
          simpa only [natDegree_pm] using this
        obtain ⟨ih1, ih2, ih3, ih4⟩ := stepsWit_spec η₀ fuel G.qa G.qb sq p hqam hp hinv'
          (by omega)
        rw [hsw]
        simp only [stepsOkX, stepsEndX, stepsDropX, LIStepX.validX, divQCheckX, Bool.and_eq_true,
          bne_iff_ne, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies,
          Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨hGc, hGm⟩, ha0⟩, ha0, fun i => ⟨(add_sub_cancel _ _).symm, ?_⟩⟩, ih1⟩,
          ih2, ih3, ih4⟩
        exact (sub_mul_divR_natDegree _ _ hg0).imp id decide_eq_true
      · -- SPDE
        set G := gcdWit a b with hG
        have hP_inj : ∀ x y : Poly K, P x = P y → x = y := fun x y h =>
          sub_eq_zero.mp ((pm_eq_zero_iff (RingHom.id K) _).mp (by rw [pm_sub]; exact sub_eq_zero.mpr h))
        have hg1 : G.g = 1 := hP_inj _ _ (by
          rw [Polynomial.eq_one_of_monic_natDegree_zero (hGmod.2 hGm)
            (by simpa [natDegree_pm] using hdeg), pm_one])
        have hGc' := hGc
        simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hGc'
        have hst : G.s * a + G.t * b = 1 := hg1 ▸ hGc'.2
        have hadeg : 0 < a.natDegree := by
          by_contra h0
          exact ha1 (hP_inj _ _ (by
            rw [Polynomial.eq_one_of_monic_natDegree_zero ha (by simpa [natDegree_pm] using h0),
              pm_one]))
        set r : Fin m → Poly K := fun i => G.t * q i - a * CompPoly.CPolynomial.divR (G.t * q i) a
        set z : Fin m → Poly K := fun i => CompPoly.CPolynomial.divR (q i - b * r i) a
        have hsw : stepsWit (CompPoly.CPolynomial.C η₀) (fuel + 1) a b q =
            .spde G.s G.t r z :: stepsWit (CompPoly.CPolynomial.C η₀) fuel a
              (b + Poly.polyDM (CompPoly.CPolynomial.C η₀) a)
              (fun i => z i - Poly.polyDM (CompPoly.CPolynomial.C η₀) (r i)) := by
          rw [stepsWit]; simp only [ha1, ite_false, ← hG, hdeg, ite_false]; rfl
        have hst' : P G.s * P a + P G.t * P b = 1 := by
          rw [← pm_mul, ← pm_mul, ← pm_add, hst, pm_one]
        obtain ⟨p', rfl, hinv', hmon⟩ := invariant_spde (C η₀) (P a) (P b) hPa0 (P G.s) (P G.t)
          hst' p hinv
        have hp'm : p'.Monic := hmon ha hp
        have hinv'' : P a * (𝒟 (C η₀)) p' + P (b + Poly.polyDM (CompPoly.CPolynomial.C η₀) a) * p' =
            0 := by
          rw [pm_add, P_polyDM, hPη]; exact hinv'
        have hdegp : (P a * p').natDegree = a.natDegree + p'.natDegree := by
          rw [natDegree_mul hPa0 hp'm.ne_zero, natDegree_pm]
        obtain ⟨ih1, ih2, ih3, ih4⟩ := stepsWit_spec η₀ fuel a _ _ p' ha hp'm hinv''
          (by rw [hdegp] at hf; omega)
        -- the SPDE quotient is exact: `a ∣ q − b·r`
        have hz : ∀ i, q i = a * z i + b * r i := fun i => by
          have hdiv : q i - b * r i =
              a * (G.s * q i + b * CompPoly.CPolynomial.divR (G.t * q i) a) := by
            simp only [r]; linear_combination (-(q i)) * hst
          have := eq_mul_divR_of_dvd (a := a) (b := q i - b * r i)
            ⟨_, by rw [hdiv, CompPoly.CPolynomial.toPoly_mul]⟩
          simp only [z]; linear_combination this
        rw [hsw]
        simp only [stepsOkX, stepsEndX, stepsDropX, LIStepX.validX, spdeQCheckX, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
          Bool.or_eq_true]
        refine ⟨⟨⟨⟨hst, hadeg⟩, hadeg, fun i => ⟨hz i, ?_⟩⟩, ih1⟩, ih2, ih3, ?_⟩
        · exact (sub_mul_divR_natDegree _ _ ha0).imp id id
        · rw [hdegp]; omega

/-- **All of the pipeline's checks before `ansCheckX` pass on `pipeData`** (primitive case,
model without new constants). -/
theorem pipeData_checks {k : Type*} [Field k] [CharZero k] [Differential k] (φ : K →+* k)
    (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (hnc : ModelNoNewConstants (C (φ η₀))) {m : ℕ}
    (gr : Fin m → RatFn K) :
    pipeChecks η₀ gr (pipeData η₀ gr).nd (pipeData η₀ gr).d (pipeData η₀ gr).qd
      (pipeData η₀ gr).q (pipeData η₀ gr).r (pipeData η₀ gr).steps (pipeData η₀ gr).μ
      (pipeData η₀ gr).nB = true := by
  have hLI := ndWit_checkLI φ hD η₀ hnc gr
  set nd := ndWit (CompPoly.CPolynomial.C η₀) gr with hnd
  have hh : nd.h.leadingCoeff = 1 := by
    have := hLI
    simp only [ParamNormalDenomEvX.checkLI, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hPh : (P nd.h).Monic := (P_monic_iff _).mpr hh
  -- the chain starts at `(1·h, −(1·Dh))` with homogeneous solution `h`
  have hsd : nd.sd.dn = 1 := rfl
  set nx := ndNextX (CompPoly.CPolynomial.C η₀) nd gr
  have ha : (P nx.1).Monic := by
    show (P (nd.sd.dn * nd.h)).Monic; rw [hsd, one_mul]; exact hPh
  have hinv : P nx.1 * (𝒟 (C η₀)) (P nd.h) + P nx.2.1 * P nd.h = 0 := by
    show P (nd.sd.dn * nd.h) * _ + P (-(nd.sd.dn * Poly.polyDM (CompPoly.CPolynomial.C η₀) nd.h)) *
      _ = 0
    rw [hsd, pm_neg, pm_mul, pm_mul, P_polyDM, pm_one, pm_C, RingHom.id_apply]; ring
  have hdeg : nx.1.natDegree = nd.h.natDegree := by
    show (nd.sd.dn * nd.h).natDegree = _; rw [hsd, one_mul]
  obtain ⟨hok, hend1, hend2, hdrop⟩ := stepsWit_spec η₀ (2 * nx.1.natDegree + 2) nx.1 nx.2.1
    (pipeData η₀ gr).q (P nd.h) ha hPh hinv (by rw [natDegree_pm, hdeg]; omega)
  rw [natDegree_pm] at hdrop
  have hsteps : (pipeData η₀ gr).steps =
      stepsWit (CompPoly.CPolynomial.C η₀) (2 * nx.1.natDegree + 2) nx.1 nx.2.1
        (pipeData η₀ gr).q := rfl
  rw [← hsteps] at hdrop hok hend1 hend2
  simp only [pipeChecks, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hLI, pipeData_linCons η₀ gr⟩, rfl⟩, ?_⟩, hok⟩, hend1⟩, hend2⟩
  show ((((nd.h.natDegree : ℤ) + max 0 (1 - (pipeData η₀ gr).μ) -
    stepsDropX (pipeData η₀ gr).steps nx.1).toNat : ℕ) : ℤ) = _
  rw [Int.toNat_of_nonneg (by have := le_max_left (0 : ℤ) (1 - (pipeData η₀ gr).μ); omega)]
  rfl

end Steps

end Risch.Run
