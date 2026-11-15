import Risch.JacK.MumZero
import Risch.JacK.ResAlgClosed

/-!
# ADR 0027 K6 (F7, F8): specialization of zero multisets

For `Q ∈ ℤ_p[X]` with `Q̄ ≠ 0`, the multiplicity of `ξ` in `Q̄` (over `𝓀[ℚ̄_p]`) is the number of
integral roots of `Q` in `ℚ̄_p` reducing to `ξ` (`rootMult_red_eq`, from `newton_poly`).
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- `Q̄` over the residue field of `ℚ̄_p`. -/
noncomputable abbrev redK (Q : ℤ_[p][X]) : 𝓀[𝕂][X] := (Q.map red).map zmodK

open Classical in
/-- **Multiplicities of the reduction are counts of integral roots.** -/
theorem rootMult_red_eq {Q : ℤ_[p][X]} (hQ : Q.map red ≠ 0) (ξ : 𝓀[𝕂]) :
    rootMultiplicity ξ (redK Q) =
      ((Q.map ψ).roots.filter fun γ => ‖γ‖ ≤ 1 ∧ rd γ = ξ).card := by
  classical
  have hQ0 : Q ≠ 0 := fun h => hQ (by rw [h, Polynomial.map_zero])
  have hQψ : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff psi_injective).2 hQ0
  set κ := (Q.map ψ).leadingCoeff
  have hκ : κ ≠ 0 := leadingCoeff_ne_zero.2 hQψ
  set U := C κ⁻¹ * Q.map ψ
  have hU : U.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hκ)
  have hcoef : ∀ j, κ * U.coeff j = ψ (Q.coeff j) := fun j => by
    rw [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul, coeff_map]
  set j0 := (Q.map red).natDegree
  have hj0 : ‖κ * U.coeff j0‖ = 1 := by
    rw [hcoef, norm_algebraMap_zp]
    refine PadicInt.isUnit_iff.1 (isUnit_iff_red.2 ?_)
    have := leadingCoeff_ne_zero.2 hQ
    rwa [leadingCoeff, coeff_map] at this
  have habove : ∀ j, j0 < j → ‖κ * U.coeff j‖ < 1 := fun j hj => by
    rw [hcoef, norm_algebraMap_zp, norm_lt_one_iff_red]
    have := coeff_eq_zero_of_natDegree_lt hj
    rwa [coeff_map] at this
  obtain ⟨-, μ, hμ, hrd⟩ := newton_poly hU (fun j => by rw [hcoef]; exact Unram.norm_psi_le _) hj0 habove
  have hred : redK Q = C μ * finRed U := by
    ext j
    rw [coeff_C_mul, ← hrd j, hcoef, coeff_map, coeff_map, Unram.rd_psi]
  have hroots : U.roots = (Q.map ψ).roots := by rw [roots_C_mul _ (inv_ne_zero hκ)]
  rw [← count_roots, hred, roots_C_mul _ hμ, finRed_roots, Multiset.count_map, finRoots, hroots,
    Multiset.filter_filter]
  congr 1
  exact Multiset.filter_congr fun γ _ => ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

open Classical in
/-- How many points of `Z` (over `ℚ̄_p`) specialize to `(ξ, η)`. -/
noncomputable def specCount (Z : Multiset (𝕂 × 𝕂)) (ξ η : 𝓀[𝕂]) : ℕ :=
  (Z.filter fun s => ‖s.1‖ ≤ 1 ∧ rd s.1 = ξ ∧ rd s.2 = η).card

lemma rd_sq_of_curve {f : ℤ_[p][X]} {γ s : 𝕂} (hγ : ‖γ‖ ≤ 1) (hs : s ^ 2 = (f.map ψ).eval γ) :
    ‖s‖ ≤ 1 ∧ rd s ^ 2 = (redK f).eval (rd γ) := by
  have hint := Unram.intPoly_map_psi f
  have hfγ : ‖(f.map ψ).eval γ‖ ≤ 1 := norm_eval_le_one hint hγ
  have hs1 : ‖s‖ ≤ 1 := by
    by_contra h; push Not at h
    have : ‖s ^ 2‖ > 1 := by rw [norm_pow]; nlinarith
    rw [hs] at this; linarith
  refine ⟨hs1, ?_⟩
  rw [← rd_pow hs1, hs, rd_eval hint hγ, Unram.redP_map_psi]

lemma sum_map_ite_pred {α : Type*} (s : Multiset α) (q : α → Prop) [DecidablePred q] (c : ℕ) :
    (s.map fun γ => if q γ then c else 0).sum = c * (s.filter q).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    split_ifs <;> simp; ring

open Classical in
/-- **Specialization of the zeros of `h(x)`.** -/
theorem spec_x (hp2 : p ≠ 2) {f h : ℤ_[p][X]} (hh : h.map red ≠ 0) {ξ η : 𝓀[𝕂]}
    (hξη : η ^ 2 = (redK f).eval ξ) :
    Mum.ordAt (redK f) (redK h) 0 ξ η = specCount (Mum.zeroMSx (f.map ψ) (h.map ψ)) ξ η := by
  classical
  have h2 : (2 : 𝓀[𝕂]) ≠ 0 := Unram.two_ne_zero_res hp2
  have hh0 : h ≠ 0 := fun h0 => hh (by rw [h0, Polynomial.map_zero])
  have hhk : redK h ≠ 0 := (Polynomial.map_ne_zero_iff zmodK.injective).2 hh
  set c : ℕ := if η = 0 then 2 else 1
  -- each root contributes `c` or `0`
  have hloc : ∀ γ ∈ (h.map ψ).roots,
      (((γ, Mum.sqrtP (f.map ψ) γ) ::ₘ {(γ, -Mum.sqrtP (f.map ψ) γ)}).filter
        fun s => ‖s.1‖ ≤ 1 ∧ rd s.1 = ξ ∧ rd s.2 = η).card =
        if ‖γ‖ ≤ 1 ∧ rd γ = ξ then c else 0 := by
    intro γ _
    set t := Mum.sqrtP (f.map ψ) γ
    rw [Multiset.filter_cons, Multiset.filter_singleton]
    by_cases hγ : ‖γ‖ ≤ 1 ∧ rd γ = ξ
    · obtain ⟨ht1, htsq⟩ := rd_sq_of_curve (f := f) hγ.1 (Mum.sqrtP_sq _ γ)
      rw [hγ.2, ← hξη] at htsq
      have hnt : rd (-t) = -rd t := rd_neg ht1
      rw [if_pos hγ]
      by_cases hη : η = 0
      · have ht0 : rd t = 0 := by
          rw [hη] at htsq; exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [htsq]; ring)
        simp [hγ, hη, ht0, hnt, c]
      · have hne : η ≠ -η := fun h' => hη (by
          have h4 : (2 : 𝓀[𝕂]) * η = 0 := by linear_combination h'
          exact (mul_eq_zero.1 h4).resolve_left h2)
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 htsq with h' | h'
        · have : ¬ (-rd t = η) := fun h'' => hne (calc η = -rd t := h''.symm
            _ = -η := by rw [h'])
          simp [hγ, hnt, c, hη, this]
          rw [if_pos (show rd t = η from h')]; rfl
        · have : ¬ (rd t = η) := fun h'' => hne (calc η = rd t := h''.symm
            _ = -η := h')
          simp [hγ, hnt, c, hη, this]
          rw [if_pos (show -rd t = η by rw [show rd t = -η from h', neg_neg])]; rfl
    · rw [if_neg hγ, if_neg (fun h' => hγ ⟨h'.1, h'.2.1⟩),
        if_neg (fun h' => hγ ⟨h'.1, h'.2.1⟩)]; rfl
  rw [specCount, Mum.zeroMSx, Multiset.filter_bind, Multiset.card_bind,
    Multiset.map_congr rfl (fun γ hγ => by simp only [Function.comp_apply]; exact hloc γ hγ),
    sum_map_ite_pred _ (fun γ => ‖γ‖ ≤ 1 ∧ rd γ = ξ),
    ← rootMult_red_eq hh ξ]
  unfold Mum.ordAt
  by_cases hη : η = 0
  · rw [if_pos hη, Mum.nrm, zero_pow two_ne_zero, zero_mul, sub_zero,
      Mum.order_sh_eq _ (pow_ne_zero 2 hhk) ξ, pow_two, rootMultiplicity_mul (mul_ne_zero hhk hhk)]
    simp only [c, if_pos hη]; push_cast; ring
  · rw [if_neg hη]
    simp only [Mum.sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
    rw [← Mum.sh, Mum.order_sh_eq _ hhk ξ]
    simp [c, hη]

lemma redK_nrm (f A B : ℤ_[p][X]) : redK (A ^ 2 - B ^ 2 * f) = Mum.nrm (redK f) (redK A) (redK B) := by
  simp [redK, Mum.nrm, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

lemma map_psi_nrm (f A B : ℤ_[p][X]) :
    (A ^ 2 - B ^ 2 * f).map ψ = Mum.nrm (f.map ψ) (A.map ψ) (B.map ψ) := by
  simp [Mum.nrm, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

open Classical in
/-- **Specialization of the zeros of a coprime pair** (F7 assembled). -/
theorem spec_pair (hp2 : p ≠ 2) {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) (hcop : IsCoprime (A.map ψ) (B.map ψ))
    {ξ η : 𝓀[𝕂]} (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0)
    (hξη : η ^ 2 = (redK f).eval ξ) :
    Mum.ordAt (redK f) (redK A) (redK B) ξ η =
      specCount (Mum.zeroMS (f.map ψ) (A.map ψ) (B.map ψ)) ξ η := by
  have h2 : (2 : 𝓀[𝕂]) ≠ 0 := Unram.two_ne_zero_res hp2
  set N := A ^ 2 - B ^ 2 * f
  have hNr : N.map red ≠ 0 := norm_red_ne_zero hf hAB
  have hN0 : N ≠ 0 := fun h => hNr (by rw [h, Polynomial.map_zero])
  have hNψ : N.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff psi_injective).2 hN0
  set S := Mum.zeroMS (f.map ψ) (A.map ψ) (B.map ψ)
  have hSdef : S = (N.map ψ).roots.map fun α => (α, Mum.yAt (A.map ψ) (B.map ψ) α) := by
    simp only [S, N, Mum.zeroMS, map_psi_nrm]
  -- at a root of the norm, `B ≠ 0` and the zero is on the curve
  have hBne : ∀ α ∈ (N.map ψ).roots, (B.map ψ).eval α ≠ 0 := by
    intro α hα hB
    have hN := (mem_roots hNψ).1 hα
    rw [IsRoot, map_psi_nrm, Mum.nrm, eval_sub, eval_mul, eval_pow, eval_pow, hB] at hN
    have hA : (A.map ψ).eval α = 0 := by
      have : (A.map ψ).eval α ^ 2 = 0 := by simpa using hN
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' (dvd_iff_isRoot.2 hA) (dvd_iff_isRoot.2 hB))
  have hcurve : ∀ α ∈ (N.map ψ).roots,
      Mum.yAt (A.map ψ) (B.map ψ) α ^ 2 = (f.map ψ).eval α := by
    intro α hα
    have hN := (mem_roots hNψ).1 hα
    rw [IsRoot, map_psi_nrm, Mum.nrm, eval_sub, eval_mul, eval_pow, eval_pow, sub_eq_zero] at hN
    have hB := hBne α hα
    rw [Mum.yAt, div_pow, neg_sq, hN]; field_simp
  by_cases hη0 : η = 0
  · -- a Weierstrass point: the `x`-line
    subst hη0
    simp only [Mum.ordAt, ↓reduceIte]
    rw [← redK_nrm, Mum.order_sh_eq _ ((Polynomial.map_ne_zero_iff zmodK.injective).2 hNr) ξ,
      rootMult_red_eq hNr ξ, specCount, hSdef, Multiset.filter_map, Multiset.card_map]
    congr 2
    refine Multiset.filter_congr fun α hα => ?_
    simp only [Function.comp_apply]
    constructor
    · rintro ⟨h1, h2'⟩
      refine ⟨h1, h2', ?_⟩
      obtain ⟨hy1, hy2⟩ := rd_sq_of_curve (f := f) h1 (hcurve α hα)
      rw [h2', ← hξη, zero_pow two_ne_zero] at hy2
      exact pow_eq_zero_iff two_ne_zero |>.1 hy2
    · rintro ⟨h1, h2', -⟩; exact ⟨h1, h2'⟩
  · -- an ordinary point: a centre and a branch over some `𝒪_r`
    obtain ⟨r, G, c, Y, hc, hY, hY0, hYr⟩ := Unram.exists_centre hp2 f hξ hη hη0 hξη
    have hS := G.intSub
    have hrdS : (Unram.rdS hS).comp G.zp = zmodK.comp red := RingHom.ext fun z => by
      simp only [RingHom.comp_apply, Unram.rdS_apply, Unram.Gen.coe_zp, Unram.rd_psi]
    have hsub : G.R.subtype.comp G.zp = ψ := RingHom.ext fun _ => rfl
    have hmapR : ∀ Q : ℤ_[p][X], (Q.map G.zp).map (Unram.rdS hS) = redK Q := fun Q => by
      rw [Polynomial.map_map, hrdS, ← Polynomial.map_map]
    have hmapS : ∀ Q : ℤ_[p][X], (Q.map G.zp).map G.R.subtype = Q.map ψ := fun Q => by
      rw [Polynomial.map_map, hsub]
    -- the shifted series reduce to the `k`-side series
    have hsh : ∀ Q : ℤ_[p][X], (Unram.shS c (Q.map G.zp)).map (Unram.rdS hS) = Mum.sh ξ (redK Q) := by
      intro Q
      rw [Unram.shS, ← Polynomial.polynomial_map_coe, Polynomial.map_comp, hmapR,
        Polynomial.map_add, map_X, map_C, Unram.rdS_apply, hc]
    have hYbar : Y.map (Unram.rdS hS) = Mum.br (redK f) ξ η := by
      have hs := Mum.br_spec h2 (redK f) hη0 hξη
      refine Mum.branch_unique h2 (F := Mum.sh ξ (redK f)) ?_ hs.1 ?_ ?_
      · rw [← map_pow, hY, hsh]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, Unram.rdS_apply, hYr, hs.2]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, Unram.rdS_apply, hYr]; exact hη0
    -- the two reduced pair series are nonzero: their product is the reduced norm
    have hbr := (Mum.br_spec h2 (redK f) hη0 hξη).1
    have hshN : Mum.sh ξ (redK N) ≠ 0 := by
      rw [Ne, Polynomial.coe_eq_zero_iff, Polynomial.comp_eq_zero_iff]
      push Not
      refine ⟨(Polynomial.map_ne_zero_iff zmodK.injective).2 hNr, fun _ h => ?_⟩
      have := congrArg (Polynomial.coeff · 1) h
      simp at this
    have hprod : (Mum.sh ξ (redK A) + Mum.sh ξ (redK B) * Mum.br (redK f) ξ η) *
        (Mum.sh ξ (redK A) - Mum.sh ξ (redK B) * Mum.br (redK f) ξ η) = Mum.sh ξ (redK N) := by
      rw [redK_nrm, Mum.nrm, Mum.sh_sub, Mum.sh_pow, Mum.sh_mul, Mum.sh_pow, ← hbr]; ring
    have hne1 := left_ne_zero_of_mul (hprod ▸ hshN)
    have hne2 := right_ne_zero_of_mul (hprod ▸ hshN)
    have hser1 : (Unram.shS c (A.map G.zp) + Unram.shS c (B.map G.zp) * Y).map (Unram.rdS hS) =
        Mum.sh ξ (redK A) + Mum.sh ξ (redK B) * Mum.br (redK f) ξ η := by
      rw [map_add, map_mul, hsh, hsh, hYbar]
    have hser2 : (Unram.shS c (A.map G.zp) - Unram.shS c (B.map G.zp) * Y).map (Unram.rdS hS) =
        Mum.sh ξ (redK A) - Mum.sh ξ (redK B) * Mum.br (redK f) ξ η := by
      rw [map_sub, map_mul, hsh, hsh, hYbar]
    obtain ⟨φ, hφ⟩ := Unram.rdS_factor hS
    have hres : ∀ G' : PowerSeries G.R, G'.map (Unram.rdS hS) ≠ 0 →
        G'.map (IsLocalRing.residue G.R) ≠ 0 := by
      intro G' h h0; apply h
      rw [← hφ, PowerSeries.map_comp, RingHom.comp_apply, h0, map_zero]
    -- the monic norm and the interpolated `y`-coordinate
    have hκ : (N.map ψ).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hNψ
    set U := C (N.map ψ).leadingCoeff⁻¹ * N.map ψ
    have hUroots : U.roots = (N.map ψ).roots := roots_C_mul _ (inv_ne_zero hκ)
    have hUm : U.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hκ)
    set V : 𝕂[X] := Lagrange.interpolate (N.map ψ).roots.toFinset id (Mum.yAt (A.map ψ) (B.map ψ))
    have hV : ∀ α ∈ (N.map ψ).roots, V.eval α = Mum.yAt (A.map ψ) (B.map ψ) α := fun α hα =>
      Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (Multiset.mem_toFinset.2 hα)
    have hF1 : ((A.map G.zp) ^ 2 - (B.map G.zp) ^ 2 * f.map G.zp).map G.R.subtype =
        C (N.map ψ).leadingCoeff * U ^ 1 := by
      rw [pow_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hκ, C_1, one_mul, ← hmapS]
      simp only [N, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
    have horder := Unram.pair_order hS hp2 hY hY0 hUm hκ hF1
      (fun α hα => by
        rw [hUroots] at hα
        have hB := hBne α hα
        rw [hmapS, hmapS, hV α hα, Mum.yAt]
        field_simp; ring)
      (fun α hα _ hAB0 => hBne α (hUroots ▸ hα) (by rw [← hmapS]; exact hAB0.2))
      (fun α hα => by rw [hUroots] at hα; rw [hmapS, hV α hα, hcurve α hα])
      (hres _ (by rw [hser1]; exact hne1)) (hres _ (by rw [hser2]; exact hne2))
    rw [Mum.ordAt, if_neg hη0, ← hser1, horder, one_mul, specCount, hSdef, Multiset.filter_map,
      Multiset.card_map, hUroots]
    norm_cast
    congr 1
    refine Multiset.filter_congr fun α hα => ?_
    have hc1 := hS.norm_le c
    have hy1 := hS.norm_le (PowerSeries.constantCoeff Y)
    have hα1 : ‖α - (c : 𝕂)‖ < 1 → ‖α‖ ≤ 1 := fun h => by
      rw [show α = (α - c) + c by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hc1)
    simp only [Function.comp_apply]
    constructor
    · rintro ⟨h1, h2'⟩
      have hα1' := hα1 h1
      have hyA := (rd_sq_of_curve (f := f) hα1' (hcurve α hα)).1
      rw [hV α hα] at h2'
      refine ⟨hα1', ?_, ?_⟩
      · rw [← hc]; exact (rd_eq_iff hα1' hc1).2 h1
      · rw [← hYr]; exact (rd_eq_iff hyA hy1).2 h2'
    · rintro ⟨h1, h2', h3⟩
      have hyA := (rd_sq_of_curve (f := f) h1 (hcurve α hα)).1
      rw [hV α hα]
      refine ⟨(rd_eq_iff h1 hc1).1 (by rw [h2', hc]), (rd_eq_iff hyA hy1).1 (by rw [h3, hYr])⟩

/-- A root of a nonzero polynomial over `F_p` is integral over `F_p`. -/
lemma integral_of_root {Q : (ZMod p)[X]} (hQ : Q ≠ 0) {ξ : 𝓀[𝕂]} (h : (Q.map zmodK).eval ξ = 0) :
    ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0 :=
  ⟨C Q.leadingCoeff⁻¹ * Q, monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hQ)), by rw [Polynomial.map_mul, eval_mul, h, mul_zero]⟩

/-- A square root of a value of a polynomial at an integral point is integral. -/
lemma integral_sqrt {ξ η : 𝓀[𝕂]} (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (f : (ZMod p)[X]) (hη : η ^ 2 = (f.map zmodK).eval ξ) :
    ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0 := by
  letI : Algebra (ZMod p) 𝓀[𝕂] := zmodK.toAlgebra
  have hI : ∀ z : 𝓀[𝕂], IsIntegral (ZMod p) z ↔
      ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval z = 0 := fun z => by
    constructor
    · rintro ⟨g, hg, h⟩; exact ⟨g, hg, by rw [eval_map]; exact h⟩
    · rintro ⟨g, hg, h⟩; exact ⟨g, hg, by rw [← eval_map]; exact h⟩
  have hξi : IsIntegral (ZMod p) ξ := (hI ξ).2 hξ
  have hal : ∀ a : ZMod p, IsIntegral (ZMod p) (zmodK a) := fun a => isIntegral_algebraMap (x := a)
  have hfi : ∀ q : (ZMod p)[X], IsIntegral (ZMod p) ((q.map zmodK).eval ξ) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.map_C, eval_C]; exact hal a
    | add q r hq hr => rw [Polynomial.map_add, eval_add]; exact hq.add hr
    | monomial n a _ =>
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, eval_mul, eval_C,
        eval_pow, eval_X]
      exact (hal a).mul (hξi.pow (n + 1))
  have hfi := hfi f
  rw [← hη] at hfi
  exact (hI η).1 (IsIntegral.of_pow two_pos hfi)

open Classical in
/-- **`spec_pair` at every point of the reduced curve** (no algebraicity hypotheses: a point with
a nonzero count lies over a root of the reduced norm). -/
theorem spec_pair' (hp2 : p ≠ 2) {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) (hcop : IsCoprime (A.map ψ) (B.map ψ))
    {ξ η : 𝓀[𝕂]} (hξη : η ^ 2 = (redK f).eval ξ) :
    Mum.ordAt (redK f) (redK A) (redK B) ξ η =
      specCount (Mum.zeroMS (f.map ψ) (A.map ψ) (B.map ψ)) ξ η := by
  have hNr := norm_red_ne_zero hf hAB
  by_cases hr : (((A ^ 2 - B ^ 2 * f).map red).map zmodK).eval ξ = 0
  · have hξ := integral_of_root hNr hr
    exact spec_pair hp2 hf hAB hcop hξ (integral_sqrt hξ (f.map red) hξη) hξη
  · have h2 : (2 : 𝓀[𝕂]) ≠ 0 := Unram.two_ne_zero_res hp2
    have hm0 : rootMultiplicity ξ (redK (A ^ 2 - B ^ 2 * f)) = 0 := rootMultiplicity_eq_zero hr
    have hNk : redK (A ^ 2 - B ^ 2 * f) ≠ 0 := (Polynomial.map_ne_zero_iff zmodK.injective).2 hNr
    have hL := Mum.ordAt_le_nrm h2 (redK f) (redK A) (redK B) hξη
    rw [← redK_nrm, Mum.order_sh_eq _ hNk ξ, hm0, Nat.cast_zero, nonpos_iff_eq_zero] at hL
    rw [hL]
    have hR : specCount (Mum.zeroMS (f.map ψ) (A.map ψ) (B.map ψ)) ξ η ≤
        rootMultiplicity ξ (redK (A ^ 2 - B ^ 2 * f)) := by
      rw [rootMult_red_eq hNr ξ, specCount, Mum.zeroMS, ← map_psi_nrm, Multiset.filter_map,
        Multiset.card_map]
      exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun α h => ⟨h.1, h.2.1⟩)
    rw [hm0, Nat.le_zero] at hR
    rw [hR, Nat.cast_zero]

end Risch.JacK
