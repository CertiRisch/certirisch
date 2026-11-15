import Risch.GCInt.Embed

/-!
# ADR 0032 stage GI3: the family's embeddings at a witnessed fibre (bad fibres and `∞`)

For a fibre check `checkFibre D Bd fw` (`D = C` at a listed finite fibre, `D = C.atInf` at S9's fibre
at infinity, related by `Φ : FF C ≃ FF D`) and a witnessed place `i` of it, a root `θ` of `μᵢ` and an
`eᵢ`-th root of unity `ζ`: the embedding `σ = lsub(λζ, k) ∘ φ_{i,θ}` of `L`, where
`φ_{i,θ} ∘ toFF = ρ_θ ∘ εᵢ ∘ Φ`. This file: the values of such embeddings on the integral elements
of `FF D` (coefficients `0` and `k`), and the count of roots of unity.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

/-- In characteristic `0`, an algebraically closed field has `e` distinct `e`-th roots of unity. -/
lemma card_nthRootsFinset_one {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {e : ℕ} (he : 0 < e) :
    (nthRootsFinset e (1 : K)).card = e := by
  classical
  have hsep : (X ^ e - C (1 : K)).Separable :=
    separable_X_pow_sub_C (1 : K) (by exact_mod_cast he.ne') one_ne_zero
  rw [nthRootsFinset, Multiset.toFinset_card_of_nodup (by
      rw [nthRoots]; exact nodup_roots hsep), nthRoots, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_X_pow_sub_C]

section Values

variable {Ck : Type*} [Field Ck] [CharZero Ck] {D : Curve} [Fact (Irreducible D.toPolyK)] {w : PlaceW}
  [Fact (Irreducible (tp w.μ))] {ε : FF D →+* LaurentSeries (Kμ w.μ)}
  (hε : IsExpansion D w (RingEquiv.refl _) ε)

/-- `lsub(l, k) ∘ ρ ∘ ε` on an integral element: coefficient `0`. -/
lemma val_coeff_zero (ρ : Kμ w.μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (z : OC D) :
    (lsub l hl k hk (lmap ρ (ε z.1))).coeff 0 = ρ (PowerSeries.constantCoeff (sigmaW hε z)) := by
  have hz : ε z.1 = HahnSeries.ofPowerSeries ℤ _ (sigmaW hε z) := (ofPS_sigma _ _ _ z).symm
  rw [hz, show (0 : ℤ) = (k : ℤ) * 0 by ring, lsub_coeff_mul, zpow_zero, one_mul, lmap_coeff,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Coefficient `k` (the image of `t`'s coefficient). -/
lemma val_coeff_k (ρ : Kμ w.μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (z : OC D) :
    (lsub l hl k hk (lmap ρ (ε z.1))).coeff k = l * ρ (PowerSeries.coeff 1 (sigmaW hε z)) := by
  have hz : ε z.1 = HahnSeries.ofPowerSeries ℤ _ (sigmaW hε z) := (ofPS_sigma _ _ _ z).symm
  rw [hz, show ((k : ℕ) : ℤ) = (k : ℤ) * 1 by ring, lsub_coeff_mul, zpow_one, lmap_coeff,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]

variable {Bd : OrderBasis} {mcd : MaxCert} (hmaxd : checkMaxAt D Bd mcd = true) {π : PQ}
  (pc : PlaceCheck D Bd π w)

include pc hε in
/-- **The residue generator:** coefficient `0` at `z_resgen` is `θ`. -/
lemma val_resgen (θ : Ck) (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0) (l : Ck) (hl : l ≠ 0) (k : ℕ)
    (hk : 0 < k) :
    (lsub l hl k hk (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ) (ε (zOC hmaxd w.resgen).1))).coeff 0 = θ := by
  rw [val_coeff_zero hε, resgen_value hε hmaxd (monic_of_checkIrrQ pc.μIrr) (by omega) _ pc.resgen.1.1
    pc.resgen.2, AdjoinRoot.lift_root]

include pc hε in
/-- **The uniformizer:** coefficient `0` at `z_unif` is `0`, coefficient `k` is `l·a` with `a ≠ 0`. -/
lemma val_unif (ρ : Kμ w.μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) :
    (lsub l hl k hk (lmap ρ (ε (zOC hmaxd w.unif).1))).coeff 0 = 0 ∧
    ∃ a : Ck, a ≠ 0 ∧ (lsub l hl k hk (lmap ρ (ε (zOC hmaxd w.unif).1))).coeff k = l * a := by
  obtain ⟨h1, h2⟩ := uniformizer_order hε hmaxd (monic_of_checkIrrQ pc.μIrr) (by omega) _ pc.unif.1 pc.unif.2
  refine ⟨?_, ρ (PowerSeries.coeff 1 (sigmaW hε (zOC hmaxd w.unif))), ?_, val_coeff_k hε ρ l hl k hk _⟩
  · rw [val_coeff_zero hε, PowerSeries.X_dvd_iff.1 h1, map_zero]
  · rw [Ne, map_eq_zero_iff ρ ρ.injective]
    intro h0
    apply h2
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.X_dvd_iff.1 h1
    · exact h0

end Values

section Fibre

variable {Ck : Type*} [Field Ck] [CharZero Ck] {D : Curve} [Fact (Irreducible D.toPolyK)]
  {Bd : OrderBasis} {mcd : MaxCert} (hmaxd : checkMaxAt D Bd mcd = true) {fw : FibreW}
  (hfib : checkFibre D Bd fw = true)

include hfib in
lemma placeCheck_get (i : Fin fw.places.length) : PlaceCheck D Bd fw.π (fw.places.get i) :=
  placeCheck_of ((checkFibre_spec hfib).1 _ (List.get_mem _ _))

include hfib in
lemma fact_irr_get (i : Fin fw.places.length) : Fact (Irreducible (tp (fw.places.get i).μ)) :=
  ⟨irreducible_of_checkIrrQ _ _ (placeCheck_get hfib i).μIrr⟩

include hfib in
/-- **The separators:** for places `i < j` of the fibre, an element with value `0` at `t = 0` under
every embedding of place `i`, and nonzero under every embedding of place `j`. -/
lemma val_sep (i j : Fin fw.places.length) (hij : i.1 < j.1) :
    ∃ u : List PQ,
      (∀ [Fact (Irreducible (tp (fw.places.get i).μ))]
        (ε : FF D →+* LaurentSeries (Kμ (fw.places.get i).μ)),
        IsExpansion D (fw.places.get i) (RingEquiv.refl _) ε →
        ∀ (ρ : Kμ (fw.places.get i).μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k),
          (lsub l hl k hk (lmap ρ (ε (zOC hmaxd u).1))).coeff 0 = 0) ∧
      (∀ [Fact (Irreducible (tp (fw.places.get j).μ))]
        (ε : FF D →+* LaurentSeries (Kμ (fw.places.get j).μ)),
        IsExpansion D (fw.places.get j) (RingEquiv.refl _) ε →
        ∀ (ρ : Kμ (fw.places.get j).μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k),
          (lsub l hl k hk (lmap ρ (ε (zOC hmaxd u).1))).coeff 0 ≠ 0) := by
  obtain ⟨-, -, h3, h4⟩ := checkFibre_spec hfib
  obtain ⟨u, hu⟩ := exists_sep h3 hij j.2
  have := h4 _ hu
  have hgetD : ∀ i : Fin fw.places.length, fw.places.getD i default = fw.places.get i := fun i => by
    simp [List.getD_eq_getElem?_getD]
  simp only [hgetD] at this
  obtain ⟨⟨⟨hi1, hi2⟩, hj1⟩, hj2⟩ := this
  refine ⟨u, fun ε hε ρ l hl k hk => ?_, fun ε hε ρ l hl k hk => ?_⟩
  · have hm := sep_mem hε hmaxd (monic_of_checkIrrQ (placeCheck_get hfib i).μIrr) (by omega) u hi1 hi2
    rw [mem_placeIdeal_iff] at hm
    rw [val_coeff_zero hε, hm, map_zero]
  · have hm := sep_not_mem hε hmaxd (monic_of_checkIrrQ (placeCheck_get hfib j).μIrr) (by omega) u hj1 hj2
    rw [mem_placeIdeal_iff] at hm
    rw [val_coeff_zero hε, Ne, map_eq_zero_iff ρ ρ.injective]
    exact hm

/-! ### The fibre's data -/

/-- G2's expansion at place `i` (chosen). -/
noncomputable def fibEps (i : Fin fw.places.length) :
    FF D →+* LaurentSeries (AdjoinRoot (tp (fw.places.get i).μ)) :=
  Classical.choose (exists_expansion D Bd fw.π (fw.places.get i) ((checkFibre_spec hfib).1 _ (List.get_mem _ _)))

lemma fibEps_spec (i : Fin fw.places.length) :
    IsExpansion D (fw.places.get i) (RingEquiv.refl _) (fibEps hfib i) :=
  Classical.choose_spec (exists_expansion D Bd fw.π (fw.places.get i) ((checkFibre_spec hfib).1 _ (List.get_mem _ _)))

variable [IsAlgClosed Ck]

open Classical in
/-- The roots of `μᵢ` in `Ck`. -/
noncomputable def rootsμ (Ck : Type*) [Field Ck] [CharZero Ck] (fw : FibreW) (i : Fin fw.places.length) : Finset Ck :=
  (((tp (fw.places.get i).μ).map (algebraMap ℚ Ck)).roots).toFinset

include hfib in
lemma mem_rootsμ {i : Fin fw.places.length} {θ : Ck} (h : θ ∈ rootsμ Ck fw i) :
    (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0 := by
  classical
  have hm := monic_of_checkIrrQ (placeCheck_get hfib i).μIrr
  rw [rootsμ, Multiset.mem_toFinset, mem_roots ((hm.map _).ne_zero), IsRoot, eval_map] at h
  exact h

/-- `ρ_θ : ℚ(θ) → Ck`. -/
noncomputable def ρθ (i : Fin fw.places.length) (θ : rootsμ Ck fw i) :
    AdjoinRoot (tp (fw.places.get i).μ) →+* Ck :=
  AdjoinRoot.lift (algebraMap ℚ Ck) θ.1 (mem_rootsμ hfib θ.2)

/-- `ρ_θ(c)`, nonzero. -/
noncomputable def cval (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : Ck :=
  ρθ hfib i θ (ev (fw.places.get i).μ (fw.places.get i).c)

lemma cval_ne (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : cval hfib i θ ≠ 0 := by
  have := fact_irr_get hfib i
  have pc := placeCheck_get hfib i
  rw [cval, Ne, map_eq_zero_iff _ (ρθ hfib i θ).injective]
  intro h0
  have := congrArg (ev (fw.places.get i).μ) pc.c_unit
  rw [ev_nred (monic_of_checkIrrQ pc.μIrr), map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

/-- `λ` with `λ^{eᵢ} = ρ_θ(c)⁻¹`. -/
noncomputable def lam (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : Ck :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (cval hfib i θ)⁻¹ (placeCheck_get hfib i).e_pos)

lemma lam_pow (i : Fin fw.places.length) (θ : rootsμ Ck fw i) :
    lam hfib i θ ^ (fw.places.get i).e = (cval hfib i θ)⁻¹ :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (cval hfib i θ)⁻¹ (placeCheck_get hfib i).e_pos)

lemma lam_ne (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : lam hfib i θ ≠ 0 := by
  intro h0
  have h := lam_pow hfib i θ
  rw [h0, zero_pow (by have := (placeCheck_get hfib i).e_pos; omega)] at h
  exact inv_ne_zero (cval_ne hfib i θ) h.symm

open Classical in
/-- The index set over `α₀`: places `i`, roots `θ` of `μᵢ` with `αᵢ(θ) = α₀`, and `eᵢ`-th roots of 1. -/
abbrev FIdx (fw : FibreW) (α₀ : Ck) : Type _ :=
  (i : Fin fw.places.length) ×
    ((rootsμ Ck fw i).filter fun θ => (tp (fw.places.get i).α).eval₂ (algebraMap ℚ Ck) θ = α₀) ×
    (nthRootsFinset (fw.places.get i).e (1 : Ck))

end Fibre

end Risch.GCInt
