import Risch.GK.GCInt.Embed
import Risch.Algebraic.Generic.GCInt.Complete
import Risch.Algebraic.Generic.GCInt.EmbedFib
import Risch.Algebraic.Generic.GCInt.Family

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI3: the family's embeddings at a witnessed fibre (bad fibres and `∞`)

Ported from `Risch/GCInt/EmbedFib.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

For a fibre check `checkFibreK S D Bd fw` (`D = C` at a listed finite fibre, `D = C.atInf` at S9's fibre
at infinity, related by `Φ : FF C ≃ FF D`) and a witnessed place `i` of it, a root `θ` of `μᵢ` and an
`eᵢ`-th root of unity `ζ`: the embedding `σ = lsub(λζ, k) ∘ φ_{i,θ}` of `L`, where
`φ_{i,θ} ∘ toFF = ρ_θ ∘ εᵢ ∘ Φ`. This file: the values of such embeddings on the integral elements
of `FF D` (coefficients `0` and `k`), and the count of roots of unity.
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly Module
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (DPlace NN NN_lsub_iff all_eq_of_sum card_nthRootsFinset_one lmap lmap_coeff lsub lsub_coeff_mul
  zeta_ne)

open Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.Hyp
open Risch.GC hiding BasisFacts IsExpansion Kμ OC PlaceCheck checkFibre_spec ev ev2 ev2_pi ev_apply ev_nred
  exists_expansion exists_sep hk mem_placeIdeal_iff ofPS_sigma placeCheck_of resgen_value sep_mem sep_not_mem sigmaW
  uniformizer_order zOC

local notation "tp" => CPolynomial.toPoly

section Values

variable {Ck : Type*} [Field Ck] [CharZero Ck] [Algebra K Ck] {D : Curve K} [Fact (Irreducible D.toPolyK)] {w : (PlaceWK K W)}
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

variable {Bd : OrderBasis K} {mcd : MaxCert K} (hmaxd : BasisFacts D Bd mcd) {π : (Poly K)}
  (pc : PlaceCheck S D Bd π w)

include pc hε in
/-- **The residue generator:** coefficient `0` at `z_resgen` is `θ`. -/
lemma val_resgen (θ : Ck) (hθ : (tp w.μ).eval₂ (algebraMap K Ck) θ = 0) (l : Ck) (hl : l ≠ 0) (k : ℕ)
    (hk : 0 < k) :
    (lsub l hl k hk (lmap (AdjoinRoot.lift (algebraMap K Ck) θ hθ) (ε (zOC hmaxd w.resgen).1))).coeff 0 = θ := by
  rw [val_coeff_zero hε, resgen_value hε hmaxd (monic_of_lc pc.μlc) (by omega) _ pc.resgen.1.1
    pc.resgen.2, AdjoinRoot.lift_root]

include pc hε in
/-- **The uniformizer:** coefficient `0` at `z_unif` is `0`, coefficient `k` is `l·a` with `a ≠ 0`. -/
lemma val_unif (ρ : Kμ w.μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) :
    (lsub l hl k hk (lmap ρ (ε (zOC hmaxd w.unif).1))).coeff 0 = 0 ∧
    ∃ a : Ck, a ≠ 0 ∧ (lsub l hl k hk (lmap ρ (ε (zOC hmaxd w.unif).1))).coeff k = l * a := by
  obtain ⟨h1, h2⟩ := uniformizer_order hε hmaxd (monic_of_lc pc.μlc) (by omega) _ pc.unif.1 pc.unif.2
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

variable {Ck : Type*} [Field Ck] [CharZero Ck] [Algebra K Ck] {D : Curve K} [Fact (Irreducible D.toPolyK)]
  {Bd : OrderBasis K} {mcd : MaxCert K} (hmaxd : BasisFacts D Bd mcd) {fw : (FibreWK K W)}
  (hfib : checkFibreK S D Bd fw = true)

omit hmaxd in
include hfib in
lemma placeCheck_get (i : Fin fw.places.length) : PlaceCheck S D Bd fw.π (fw.places.get i) :=
  placeCheck_of ((checkFibre_spec hfib).1 _ (List.get_mem _ _))

omit hmaxd in
include hfib in
lemma fact_irr_get (i : Fin fw.places.length) : Fact (Irreducible (tp (fw.places.get i).μ)) :=
  ⟨S.sound _ _ (placeCheck_get hfib i).μIrr⟩

include hfib in
/-- **The separators:** for places `i < j` of the fibre, an element with value `0` at `t = 0` under
every embedding of place `i`, and nonzero under every embedding of place `j`. -/
lemma val_sep (i j : Fin fw.places.length) (hij : i.1 < j.1) :
    ∃ u : List (Poly K),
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
  · have hm := sep_mem hε hmaxd (monic_of_lc (placeCheck_get hfib i).μlc) (by omega) u hi1 hi2
    rw [mem_placeIdeal_iff] at hm
    rw [val_coeff_zero hε, hm, map_zero]
  · have hm := sep_not_mem hε hmaxd (monic_of_lc (placeCheck_get hfib j).μlc) (by omega) u hj1 hj2
    rw [mem_placeIdeal_iff] at hm
    rw [val_coeff_zero hε, Ne, map_eq_zero_iff ρ ρ.injective]
    exact hm

/-! ### The fibre's data -/

/-- G2's expansion at place `i` (chosen). -/
noncomputable def fibEps (i : Fin fw.places.length) :
    FF D →+* LaurentSeries (AdjoinRoot (tp (fw.places.get i).μ)) :=
  Classical.choose (exists_expansion S D Bd fw.π (fw.places.get i) ((checkFibre_spec hfib).1 _ (List.get_mem _ _)))

omit hmaxd in
lemma fibEps_spec (i : Fin fw.places.length) :
    IsExpansion D (fw.places.get i) (RingEquiv.refl _) (fibEps hfib i) :=
  Classical.choose_spec (exists_expansion S D Bd fw.π (fw.places.get i) ((checkFibre_spec hfib).1 _ (List.get_mem _ _)))

variable [IsAlgClosed Ck]

open Classical in
/-- The roots of `μᵢ` in `Ck`. -/
noncomputable def rootsμ (Ck : Type*) [Field Ck] [CharZero Ck] [Algebra K Ck] (fw : (FibreWK K W)) (i : Fin fw.places.length) : Finset Ck :=
  (((tp (fw.places.get i).μ).map (algebraMap K Ck)).roots).toFinset

omit hmaxd in
include hfib in
lemma mem_rootsμ {i : Fin fw.places.length} {θ : Ck} (h : θ ∈ rootsμ Ck fw i) :
    (tp (fw.places.get i).μ).eval₂ (algebraMap K Ck) θ = 0 := by
  classical
  have hm := monic_of_lc (placeCheck_get hfib i).μlc
  rw [rootsμ, Multiset.mem_toFinset, mem_roots ((hm.map _).ne_zero), IsRoot, eval_map] at h
  exact h

/-- `ρ_θ : K(θ) → Ck`. -/
noncomputable def ρθ (i : Fin fw.places.length) (θ : rootsμ Ck fw i) :
    AdjoinRoot (tp (fw.places.get i).μ) →+* Ck :=
  AdjoinRoot.lift (algebraMap K Ck) θ.1 (mem_rootsμ hfib θ.2)

/-- `ρ_θ(c)`, nonzero. -/
noncomputable def cval (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : Ck :=
  ρθ hfib i θ (ev (fw.places.get i).μ (fw.places.get i).c)

omit hmaxd in
lemma cval_ne (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : cval hfib i θ ≠ 0 := by
  have := fact_irr_get hfib i
  have pc := placeCheck_get hfib i
  rw [cval, Ne, map_eq_zero_iff _ (ρθ hfib i θ).injective]
  intro h0
  have := congrArg (ev (fw.places.get i).μ) pc.c_unit
  rw [ev_nred (monic_of_lc pc.μlc), map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

/-- `λ` with `λ^{eᵢ} = ρ_θ(c)⁻¹`. -/
noncomputable def lam (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : Ck :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (cval hfib i θ)⁻¹ (placeCheck_get hfib i).e_pos)

omit hmaxd in
lemma lam_pow (i : Fin fw.places.length) (θ : rootsμ Ck fw i) :
    lam hfib i θ ^ (fw.places.get i).e = (cval hfib i θ)⁻¹ :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (cval hfib i θ)⁻¹ (placeCheck_get hfib i).e_pos)

omit hmaxd in
lemma lam_ne (i : Fin fw.places.length) (θ : rootsμ Ck fw i) : lam hfib i θ ≠ 0 := by
  intro h0
  have h := lam_pow hfib i θ
  rw [h0, zero_pow (by have := (placeCheck_get hfib i).e_pos; omega)] at h
  exact inv_ne_zero (cval_ne hfib i θ) h.symm

open Classical in
/-- The index set over `α₀`: places `i`, roots `θ` of `μᵢ` with `αᵢ(θ) = α₀`, and `eᵢ`-th roots of 1. -/
abbrev FIdx (fw : (FibreWK K W)) (α₀ : Ck) : Type _ :=
  (i : Fin fw.places.length) ×
    ((rootsμ Ck fw i).filter fun θ => (tp (fw.places.get i).α).eval₂ (algebraMap K Ck) θ = α₀) ×
    (nthRootsFinset (fw.places.get i).e (1 : Ck))

end Fibre

/-! ### The embeddings and their injectivity -/

section Emb

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]
  {D : Curve K} [Fact (Irreducible D.toPolyK)] {Bd : OrderBasis K} {mcd : MaxCert K}
  (hmaxd : BasisFacts D Bd mcd) {fw : (FibreWK K W)} (hfib : checkFibreK S D Bd fw = true)
  (Φ : FF inp.C ≃+* FF D) (P : ∀ i (θ : rootsμ Ck fw i), DPlace Ck L)
  (hP : ∀ i θ, (P i θ).φ.comp R.toFF = ((lmap (ρθ hfib i θ)).comp (fibEps hfib i)).comp Φ.toRingHom)
  {E : ℕ} (hE : ∀ i : Fin fw.places.length, (fw.places.get i).e ∣ E) (hE0 : 0 < E)

omit hmaxd hP in
include hfib hE hE0 in
lemma kpos (i : Fin fw.places.length) : 0 < E / (fw.places.get i).e :=
  Nat.div_pos (Nat.le_of_dvd hE0 (hE i)) (placeCheck_get hfib i).e_pos

open Classical in
/-- The root `θ` of an index, as an element of `rootsμ`. -/
def FIdx.θ {α₀ : Ck} (a : FIdx fw α₀) : rootsμ Ck fw a.1 :=
  ⟨a.2.1.1, (Finset.mem_filter.1 a.2.1.2).1⟩

/-- **The embedding of an index:** `lsub(λζ, E/e) ∘ φ_{i,θ}`. -/
noncomputable def fσ {α₀ : Ck} (a : FIdx fw α₀) : L →+* LaurentSeries Ck :=
  (lsub (lam hfib a.1 a.θ * a.2.2.1)
    (mul_ne_zero (lam_ne hfib _ _) (zeta_ne a.2.2.2 (placeCheck_get hfib a.1).e_pos))
    (E / (fw.places.get a.1).e) (kpos hfib hE hE0 a.1)).comp (P a.1 a.θ).φ

omit hmaxd in
include hP in
lemma fσ_val {α₀ : Ck} (a : FIdx fw α₀) (z : FF D) :
    fσ hfib P hE hE0 a (R.toFF (Φ.symm z)) =
      lsub (lam hfib a.1 a.θ * a.2.2.1)
        (mul_ne_zero (lam_ne hfib _ _) (zeta_ne a.2.2.2 (placeCheck_get hfib a.1).e_pos))
        (E / (fw.places.get a.1).e) (kpos hfib hE hE0 a.1) (lmap (ρθ hfib a.1 a.θ) (fibEps hfib a.1 z)) := by
  rw [fσ, RingHom.comp_apply, ← RingHom.comp_apply (P a.1 a.θ).φ, hP]
  simp

include hP hmaxd in
/-- **The embeddings over `α₀` are distinct.** -/
theorem fσ_injective (α₀ : Ck) : Function.Injective (fσ hfib P hE hE0 (α₀ := α₀)) := by
  rintro ⟨i, θ, ζ⟩ ⟨j, θ', ζ'⟩ hab
  have hv : ∀ z : FF D, fσ hfib P hE hE0 ⟨i, θ, ζ⟩ (R.toFF (Φ.symm z)) =
      fσ hfib P hE hE0 ⟨j, θ', ζ'⟩ (R.toFF (Φ.symm z)) := fun z => by rw [hab]
  -- different places: a separator
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · obtain ⟨u, h1, h2⟩ := val_sep (Ck := Ck) hmaxd hfib i j hlt
      have := hv (zOC hmaxd u).1
      rw [fσ_val R hfib Φ P hP hE hE0, fσ_val R hfib Φ P hP hE hE0] at this
      have hc := congrArg (fun z : LaurentSeries Ck => z.coeff 0) this
      have := fact_irr_get hfib i; have := fact_irr_get hfib j
      simp only at hc
      rw [h1 _ (fibEps_spec hfib i)] at hc
      exact h2 _ (fibEps_spec hfib j) _ _ _ _ _ hc.symm
    · obtain ⟨u, h1, h2⟩ := val_sep (Ck := Ck) hmaxd hfib j i hlt
      have := hv (zOC hmaxd u).1
      rw [fσ_val R hfib Φ P hP hE hE0, fσ_val R hfib Φ P hP hE hE0] at this
      have hc := congrArg (fun z : LaurentSeries Ck => z.coeff 0) this
      have := fact_irr_get hfib i; have := fact_irr_get hfib j
      simp only at hc
      rw [h1 _ (fibEps_spec hfib j)] at hc
      exact h2 _ (fibEps_spec hfib i) _ _ _ _ _ hc
  subst hij
  have := fact_irr_get hfib i
  have pc := placeCheck_get hfib i
  -- the same place: the residue generator separates the roots
  have hθ : θ = θ' := by
    have h := hv (zOC hmaxd (fw.places.get i).resgen).1
    rw [fσ_val R hfib Φ P hP hE hE0, fσ_val R hfib Φ P hP hE hE0] at h
    have hc := congrArg (fun z : LaurentSeries Ck => z.coeff 0) h
    simp only at hc
    rw [ρθ, ρθ, val_resgen (fibEps_spec hfib i) hmaxd pc, val_resgen (fibEps_spec hfib i) hmaxd pc] at hc
    exact Subtype.ext hc
  subst hθ
  -- the same place and root: the uniformizer separates the roots of unity
  have hζ : ζ = ζ' := by
    have h := hv (zOC hmaxd (fw.places.get i).unif).1
    rw [fσ_val R hfib Φ P hP hE hE0, fσ_val R hfib Φ P hP hE hE0] at h
    have hc := congrArg (fun z : LaurentSeries Ck => z.coeff ((E / (fw.places.get i).e : ℕ) : ℤ)) h
    simp only at hc
    set A := ρθ hfib i (FIdx.θ (⟨i, θ, ζ⟩ : FIdx fw α₀))
      (PowerSeries.coeff 1 (sigmaW (fibEps_spec hfib i) (zOC hmaxd (fw.places.get i).unif)))
    have hcA : (lam hfib i (FIdx.θ (⟨i, θ, ζ⟩ : FIdx fw α₀)) * ζ.1) * A =
        (lam hfib i (FIdx.θ (⟨i, θ, ζ⟩ : FIdx fw α₀)) * ζ'.1) * A := by
      rw [val_coeff_k (fibEps_spec hfib i), val_coeff_k (fibEps_spec hfib i)] at hc
      exact hc
    obtain ⟨-, a, ha, ha'⟩ := val_unif (fibEps_spec hfib i) hmaxd pc (ρθ hfib i (FIdx.θ ⟨i, θ, ζ⟩))
      (lam hfib i (FIdx.θ ⟨i, θ, ζ⟩) * ζ.1)
      (mul_ne_zero (lam_ne hfib _ _) (zeta_ne ζ.2 pc.e_pos)) _ (kpos hfib hE hE0 i)
    rw [val_coeff_k (fibEps_spec hfib i)] at ha'
    have hA : A ≠ 0 := by
      have hAa : A = a := mul_left_cancel₀ (mul_ne_zero (lam_ne hfib _ _) (zeta_ne ζ.2 pc.e_pos)) ha'
      rw [hAa]; exact ha
    have := mul_right_cancel₀ hA hcA
    exact Subtype.ext (mul_left_cancel₀ (lam_ne hfib _ _) this)
  subst hζ
  rfl

include hP hmaxd in
/-- **At most `n` embeddings over a common `τ`.** -/
theorem card_FIdx_le (α₀ : Ck) (τ : R.Kx →+* LaurentSeries Ck)
    (hτ : ∀ a : FIdx fw α₀, (fσ hfib P hE hE0 a).comp (algebraMap R.Kx L) = τ) :
    Fintype.card (FIdx fw α₀) ≤ inp.C.n := by
  letI : Algebra R.Kx (LaurentSeries Ck) := τ.toAlgebra
  have hfd : FiniteDimensional R.Kx L := by
    refine Module.finite_of_finrank_pos ?_
    rw [R.deg]; exact Nat.pos_of_ne_zero fun h0 => by
      have := R.minpoly_y; have h1 := R.fK_natDegree
      rw [h0] at h1
      have h2 := minpoly.natDegree_pos R.y_isIntegral
      rw [this, h1] at h2; omega
  let g : FIdx fw α₀ → (L →ₐ[R.Kx] LaurentSeries Ck) := fun a =>
    { fσ hfib P hE hE0 a with commutes' := fun x => RingHom.congr_fun (hτ a) x }
  have hg : Function.Injective g := fun a b h =>
    fσ_injective R hmaxd hfib Φ P hP hE hE0 α₀ (RingHom.ext fun z => AlgHom.congr_fun h z)
  have : Finite (L →ₐ[R.Kx] LaurentSeries Ck) := Finite.algHom R.Kx L _
  rw [← Nat.card_eq_fintype_card, ← R.deg]
  exact (Nat.card_le_card_of_injective g hg).trans (card_algHom_le_finrank R.Kx L _)

end Emb

/-! ### Counting -/

section Count

variable {Ck : Type*} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] {D : Curve K} [Fact (Irreducible D.toPolyK)]
  {Bd : OrderBasis K} {fw : (FibreWK K W)} (hfib : checkFibreK S D Bd fw = true)

omit hfib in
lemma card_roots_irr {g : (Poly K)} {c : W} (h : S.check g c = true) :
    ((tp g).map (algebraMap K Ck)).roots.Nodup ∧
      ((tp g).map (algebraMap K Ck)).roots.card = g.natDegree := by
  have hirr := S.sound _ _ h
  have hsep : ((tp g).map (algebraMap K Ck)).Separable := (hirr.separable).map
  refine ⟨nodup_roots hsep, ?_⟩
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, CPolynomial.natDegree_toPoly]

include hfib in
lemma card_rootsμ (i : Fin fw.places.length) : (rootsμ Ck fw i).card = (fw.places.get i).μ.natDegree := by
  classical
  obtain ⟨hnd, hc⟩ := card_roots_irr (Ck := Ck) (placeCheck_get hfib i).μIrr
  rw [rootsμ, ← hc]
  convert Multiset.toFinset_card_of_nodup hnd

include hfib in
/-- `ρ_θ(α) = αᵢ(θ)`. -/
lemma ρθ_ev_α (i : Fin fw.places.length) (θ : rootsμ Ck fw i) :
    ρθ hfib i θ (ev (fw.places.get i).μ (fw.places.get i).α) =
      (tp (fw.places.get i).α).eval₂ (algebraMap K Ck) θ.1 := by
  rw [ρθ, ev_apply, AdjoinRoot.lift_mk]

include hfib in
/-- `αᵢ(θ)` is a root of `π`. -/
lemma π_α_root (i : Fin fw.places.length) (θ : rootsμ Ck fw i) :
    (tp fw.π).eval₂ (algebraMap K Ck) ((tp (fw.places.get i).α).eval₂ (algebraMap K Ck) θ.1) = 0 := by
  have := fact_irr_get hfib i
  have pc := placeCheck_get hfib i
  have h := congrArg (ρθ hfib i θ) (ev2_pi (monic_of_lc pc.μlc) pc.α_root)
  rw [map_zero, ev2, hom_eval₂, ρθ_ev_α] at h
  rw [← h]
  congr 1
  exact (RingHom.ext fun a => by rw [RingHom.comp_apply, ρθ, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]).symm

open Classical in
/-- The roots of `π` in `Ck`. -/
noncomputable def rootsπ (Ck : Type*) [Field Ck] [CharZero Ck] [Algebra K Ck] (fw : (FibreWK K W)) : Finset Ck :=
  (((tp fw.π).map (algebraMap K Ck)).roots).toFinset

include hfib in
lemma α_mem_rootsπ (i : Fin fw.places.length) (θ : rootsμ Ck fw i) :
    (tp (fw.places.get i).α).eval₂ (algebraMap K Ck) θ.1 ∈ rootsπ Ck fw := by
  classical
  have pc := placeCheck_get hfib i
  have hm : (tp fw.π).map (algebraMap K Ck) ≠ 0 :=
    ((monic_of_lc pc.πlc).map _).ne_zero
  rw [rootsπ, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map]
  exact π_α_root hfib i θ

include hfib in
lemma card_rootsπ (hr : 0 < fw.places.length) : (rootsπ Ck fw).card = fw.π.natDegree := by
  classical
  obtain ⟨hnd, hc⟩ := card_roots_irr (Ck := Ck) (placeCheck_get hfib ⟨0, hr⟩).πIrr
  rw [rootsπ, ← hc]
  convert Multiset.toFinset_card_of_nodup hnd

include hfib in
/-- **The fibre sum:** `Σᵢ eᵢ · deg μᵢ = n · deg π`. -/
lemma fibre_sum : ∑ i : Fin fw.places.length, (fw.places.get i).e * (fw.places.get i).μ.natDegree =
    D.n * fw.π.natDegree := by
  have h2 := (checkFibre_spec hfib).2.1
  have hdvd : ∀ w ∈ fw.places, fw.π.natDegree ∣ w.μ.natDegree := by
    intro w hw
    simp only [checkFibreK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hfib
    exact Nat.dvd_of_mod_eq_zero (hfib.1.1.1 w hw).2
  rw [← h2, ← Fin.sum_univ_fun_getElem fw.places (fun w : (PlaceWK K W) => w.e * (w.μ.natDegree / fw.π.natDegree)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Nat.div_mul_cancel (hdvd _ (List.getElem_mem _))]; rfl

open Classical in
include hfib in
lemma card_FIdx (α₀ : Ck) : Fintype.card (FIdx fw α₀) =
    ∑ i : Fin fw.places.length,
      ((rootsμ Ck fw i).filter fun θ => (tp (fw.places.get i).α).eval₂ (algebraMap K Ck) θ = α₀).card *
        (fw.places.get i).e := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    card_nthRootsFinset_one (placeCheck_get hfib i).e_pos]

open Classical in
include hfib in
lemma sum_card_FIdx :
    ∑ α₀ ∈ rootsπ Ck fw, Fintype.card (FIdx fw α₀) = D.n * fw.π.natDegree := by
  simp_rw [card_FIdx hfib]
  rw [Finset.sum_comm, ← fibre_sum hfib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.card_eq_sum_card_fiberwise
    (f := fun θ => (tp (fw.places.get i).α).eval₂ (algebraMap K Ck) θ) (t := rootsπ Ck fw)
    (fun θ hθ => α_mem_rootsπ hfib i ⟨θ, hθ⟩), card_rootsμ hfib i, mul_comm]

end Count

/-! ### The fibre's `EmbOver` -/

section Main

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]
  {D : Curve K} [Fact (Irreducible D.toPolyK)] {Bd : OrderBasis K} {mcd : MaxCert K}
  (hmaxd : BasisFacts D Bd mcd) {fw : (FibreWK K W)} (hfib : checkFibreK S D Bd fw = true)
  (Φ : FF inp.C ≃+* FF D) (P : ∀ i (θ : rootsμ Ck fw i), DPlace Ck L)
  (hP : ∀ i θ, (P i θ).φ.comp R.toFF = ((lmap (ρθ hfib i θ)).comp (fibEps hfib i)).comp Φ.toRingHom)
  {E : ℕ} (hE : ∀ i : Fin fw.places.length, (fw.places.get i).e ∣ E) (hE0 : 0 < E)

include hP hmaxd in
/-- **A witnessed fibre gives `n` distinct embeddings over each root of `π`.** Given a common `τ α₀`
for the embeddings over `α₀` and pole-freeness of `w` at the places, `w` has `EmbOver (τ α₀)`. -/
theorem embOver_fibre (hDn : D.n = inp.C.n) (hn : 0 < inp.C.n) (w : L)
    (hNN : ∀ i θ, NN ((P i θ).φ w)) (τ : Ck → (R.Kx →+* LaurentSeries Ck))
    (hτ : ∀ α₀ ∈ rootsπ Ck fw, ∀ a : FIdx fw α₀, (fσ hfib P hE hE0 a).comp (algebraMap R.Kx L) = τ α₀) :
    ∀ α₀ ∈ rootsπ Ck fw, R.EmbOver (τ α₀) w := by
  classical
  have hr : 0 < fw.places.length := by
    by_contra h0
    have h2 := (checkFibre_spec hfib).2.1
    have hnil : fw.places = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hnil] at h2
    simp at h2; omega
  have hle : ∀ α₀ ∈ rootsπ Ck fw, Fintype.card (FIdx fw α₀) ≤ inp.C.n := fun α₀ hα =>
    card_FIdx_le R hmaxd hfib Φ P hP hE hE0 α₀ (τ α₀) (hτ α₀ hα)
  have hsum := sum_card_FIdx (Ck := Ck) hfib
  rw [hDn, ← card_rootsπ (Ck := Ck) hfib hr, mul_comm] at hsum
  have heq := all_eq_of_sum _ _ _ hle hsum
  intro α₀ hα
  let e := Fintype.equivFinOfCardEq (heq α₀ hα)
  refine ⟨fun i => fσ hfib P hE hE0 (e.symm i), ?_, fun i => hτ α₀ hα _, fun i => ?_⟩
  · exact (fσ_injective R hmaxd hfib Φ P hP hE hE0 α₀).comp e.symm.injective
  · show NN ((lsub _ _ _ _).comp (P _ _).φ w)
    rw [RingHom.comp_apply, NN_lsub_iff]; exact hNN _ _

end Main

end Risch.GK.GCInt
