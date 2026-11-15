import Risch.JacK.TheoremK
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# ADR 0027 K6 (F7): the unramified model `𝒪_r = ℤ_p[θ] ⊂ ℚ̄_p`

For `θ ∈ 𝕂 = ℚ̄_p` a root of a monic `F ∈ ℤ_p[X]` of degree `r` whose reduction is irreducible
(`Gen.ofIrreducible`), the residues `1, θ̄, …, θ̄^{r−1}` are independent over `F_p`
(`li_of_irreducible`), so `‖Σ uᵢ θⁱ‖ = max ‖uᵢ‖` (`norm_elt_of_max`) and coordinates are unique.
The ring `𝒪_r = {Σ uᵢ θⁱ}` (`Gen.R`) is local with maximal ideal `(p)` (inverses through `ℚ_p⟮θ⟯`
and the max norm) and `p`-adically complete coordinatewise, so Mathlib's Weierstrass preparation
applies (`Gen.exists_factorization`). This generalizes K1b's `𝒪₂ = ℤ_p[√a]` (`O2.lean`) to every
`r`: F7 needs `r ≤ 6` (ADR 0027, "K6 plan"). From the `iQ2` spike (scratch, 2026-11-15).
-/

open Polynomial Valued

namespace Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma rd_psi (z : ℤ_[p]) : rd (ψ z) = zmodK (red z) := by
  have : ψ z = ((zpToO z : 𝒪[𝕂]) : 𝕂) := by
    rw [zpToO_coe, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂]; rfl
  rw [this, rd_coe, resK_zpToO]

lemma norm_psi_le (z : ℤ_[p]) : ‖ψ z‖ ≤ 1 := by
  rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one z

/-- The hypotheses on `θ`. -/
structure Gen (p : ℕ) [Fact p.Prime] (r : ℕ) where
  θ : PadicAlgCl p
  hθ : ‖θ‖ ≤ 1
  li : ∀ c : Fin r → ZMod p, ∑ i, zmodK (c i) * rd θ ^ (i : ℕ) = 0 → ∀ i, c i = 0
  F : ℤ_[p][X]
  hFm : F.Monic
  hFr : F.natDegree = r
  hroot : (F.map (algebraMap ℤ_[p] (PadicAlgCl p))).eval θ = 0

namespace Gen

variable {r : ℕ} (G : Gen p r)

/-- The element `Σ uᵢ θⁱ`. -/
noncomputable def elt (u : Fin r → ℤ_[p]) : 𝕂 := ∑ i, ψ (u i) * G.θ ^ (i : ℕ)

lemma norm_elt_le_one (u : Fin r → ℤ_[p]) : ‖G.elt u‖ ≤ 1 := by
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (norm_psi_le _) (pow_le_one₀ (norm_nonneg _) G.hθ) (by positivity)
    zero_le_one).trans (by rw [one_mul])

lemma rd_finset_sum {ι : Type*} (s : Finset ι) (x : ι → 𝕂) (h : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    rd (∑ i ∈ s, x i) = ∑ i ∈ s, rd (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (rd_eq_zero_iff (by simp)).2 (by simp)
  | insert a s ha ih =>
    have hs : ‖∑ i ∈ s, x i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi =>
        h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rd_add (h a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma rd_elt (u : Fin r → ℤ_[p]) : rd (G.elt u) = ∑ i, zmodK (red (u i)) * rd G.θ ^ (i : ℕ) := by
  have hle : ∀ i : Fin r, ‖G.θ ^ (i : ℕ)‖ ≤ 1 := fun i => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) G.hθ
  rw [elt, rd_finset_sum _ _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [rd_mul (norm_psi_le _) (hle i), rd_pow G.hθ, rd_psi]
  · rw [norm_mul]
    exact (mul_le_mul (norm_psi_le _) (hle i) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

/-- A primitive coordinate vector gives a unit. -/
lemma norm_elt_eq_one {u : Fin r → ℤ_[p]} (hu : ∃ i, IsUnit (u i)) : ‖G.elt u‖ = 1 := by
  refine le_antisymm (G.norm_elt_le_one u) (not_lt.1 fun hlt => ?_)
  obtain ⟨i, hi⟩ := hu
  have h0 := (rd_eq_zero_iff (G.norm_elt_le_one u)).2 hlt
  rw [rd_elt] at h0
  exact (isUnit_iff_red.1 hi) (G.li _ h0 i)

/-- **The max norm**: `‖Σ uᵢ θⁱ‖ = ‖u_{i₀}‖` for a coordinate of maximal norm. -/
lemma norm_elt_of_max {u : Fin r → ℤ_[p]} (i₀ : Fin r) (hmax : ∀ j, ‖u j‖ ≤ ‖u i₀‖) :
    ‖G.elt u‖ = ‖u i₀‖ := by
  by_cases h0 : u i₀ = 0
  · have : ∀ j, u j = 0 := fun j =>
      norm_eq_zero.1 (le_antisymm (by simpa [h0] using hmax j) (norm_nonneg _))
    simp [elt, this]
  have hc0 : (u i₀ : ℚ_[p]) ≠ 0 := fun h => h0 (Subtype.ext h)
  let u' : Fin r → ℤ_[p] := fun j => ⟨(u j : ℚ_[p]) / (u i₀ : ℚ_[p]), by
    rw [PadicInt.mem_subring_iff, norm_div]; exact div_le_one_of_le₀ (hmax j) (norm_nonneg _)⟩
  have hmul : ∀ j, u i₀ * u' j = u j := fun j => Subtype.ext (by
    show (u i₀ : ℚ_[p]) * ((u j : ℚ_[p]) / (u i₀ : ℚ_[p])) = u j
    field_simp)
  have he : G.elt u = ψ (u i₀) * G.elt u' := by
    simp only [elt, Finset.mul_sum, ← mul_assoc, ← map_mul, hmul]
  have h1 : u' i₀ = 1 := Subtype.ext (by show (u i₀ : ℚ_[p]) / (u i₀ : ℚ_[p]) = 1; field_simp)
  rw [he, norm_mul, G.norm_elt_eq_one ⟨i₀, by rw [h1]; exact isUnit_one⟩, mul_one,
    norm_algebraMap_zp]

/-- Coordinates are unique. -/
lemma elt_injective : Function.Injective G.elt := by
  intro u w h
  have hs : G.elt (u - w) = 0 := by
    simp only [elt, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  rcases isEmpty_or_nonempty (Fin r) with he | hne
  · funext j; exact (IsEmpty.false j).elim
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j => ‖(u - w) j‖)
    Finset.univ_nonempty
  have := G.norm_elt_of_max i₀ fun j => hi₀ j (Finset.mem_univ j)
  rw [hs, norm_zero] at this
  funext j
  have hj := (hi₀ j (Finset.mem_univ j)).trans this.symm.le
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hj)

/-! ## Part 2: the ring `𝒪_r` -/

lemma F_ne_one : G.F ≠ 1 := fun h => by
  have := G.hroot; rw [h, Polynomial.map_one, eval_one] at this; exact one_ne_zero this

/-- Every `ℤ_p`-polynomial in `θ` has coordinates (reduce mod `F`). -/
lemma eval_eq_elt (g : ℤ_[p][X]) :
    (g.map ψ).eval G.θ = G.elt (fun i => (g %ₘ G.F).coeff i) := by
  have hd : (g %ₘ G.F).natDegree < r := by
    have := natDegree_modByMonic_lt g G.hFm G.F_ne_one; rwa [G.hFr] at this
  conv_lhs => rw [← modByMonic_add_div g G.F]
  rw [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, G.hroot, zero_mul, add_zero,
    eval_map, eval₂_eq_sum_range' ψ hd, Finset.sum_range (fun i => ψ ((g %ₘ G.F).coeff i) * G.θ ^ i)]
  rfl

/-- The polynomial with coordinates `u`. -/
noncomputable def poly (u : Fin r → ℤ_[p]) : ℤ_[p][X] := ∑ i, C (u i) * X ^ (i : ℕ)

lemma eval_poly (u : Fin r → ℤ_[p]) : ((poly u).map ψ).eval G.θ = G.elt u := by
  simp [poly, elt, Polynomial.map_sum, eval_finsetSum]

/-- `𝒪_r = ℤ_p[θ]`, as the elements with coordinates. -/
def R : Subring 𝕂 where
  carrier := Set.range G.elt
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
    exact ⟨_, (G.eval_eq_elt (poly u * poly w)).symm.trans
      (by rw [Polynomial.map_mul, eval_mul, G.eval_poly, G.eval_poly])⟩
  one_mem' := ⟨_, (G.eval_eq_elt 1).symm.trans (by rw [Polynomial.map_one, eval_one])⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
    exact ⟨u + w, by simp only [elt, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp [elt]⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨-u, by simp only [elt, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]⟩

lemma norm_le_one (x : G.R) : ‖(x : 𝕂)‖ ≤ 1 := by
  obtain ⟨u, hu⟩ := x.2; rw [← hu]; exact G.norm_elt_le_one u

/-- **Inverses**: an element of norm `1` has its inverse in `𝒪_r` (through `ℚ_p⟮θ⟯` and the max
norm). -/
lemma inv_mem {x : 𝕂} (hx : x ∈ G.R) (h1 : ‖x‖ = 1) : x⁻¹ ∈ G.R := by
  classical
  obtain ⟨u, rfl⟩ := hx
  set ι := algebraMap ℚ_[p] 𝕂
  set F' : ℚ_[p][X] := G.F.map PadicInt.Coe.ringHom with hF'
  have hF'm : F'.Monic := G.hFm.map _
  have hF'r : F'.natDegree = r := by rw [hF', G.hFm.natDegree_map, G.hFr]
  have hpsi : ψ = ι.comp PadicInt.Coe.ringHom := psi_eq_comp
  have hF'root : aeval G.θ F' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hF', Polynomial.map_map]
    show eval G.θ (G.F.map (ι.comp PadicInt.Coe.ringHom)) = 0
    rw [← hpsi]; exact G.hroot
  have hθalg : IsAlgebraic ℚ_[p] G.θ := ⟨F', hF'm.ne_zero, hF'root⟩
  have hmem : G.elt u ∈ Algebra.adjoin ℚ_[p] {G.θ} := by
    unfold elt
    refine Subalgebra.sum_mem _ fun i _ => ?_
    have h1 : ψ (u i) ∈ Algebra.adjoin ℚ_[p] {G.θ} := by
      rw [hpsi, RingHom.comp_apply]; exact Subalgebra.algebraMap_mem _ _
    have h2 : G.θ ∈ Algebra.adjoin ℚ_[p] {G.θ} := Algebra.subset_adjoin (Set.mem_singleton _)
    exact Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 _)
  have hinv : (G.elt u)⁻¹ ∈ Algebra.adjoin ℚ_[p] {G.θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθalg] at hmem ⊢
    exact IntermediateField.inv_mem _ hmem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hinv
  obtain ⟨g, hg⟩ := hinv
  have hF'1 : F' ≠ 1 := fun h => G.F_ne_one (by
    have := congrArg natDegree h; rw [hF'r, natDegree_one] at this
    exact eq_one_of_monic_natDegree_zero G.hFm (by rw [G.hFr, this]))
  have hd : (g %ₘ F').natDegree < r := by
    have := natDegree_modByMonic_lt g hF'm hF'1; rwa [hF'r] at this
  set w : Fin r → ℚ_[p] := fun i => (g %ₘ F').coeff i
  have hx' : (G.elt u)⁻¹ = ∑ i, ι (w i) * G.θ ^ (i : ℕ) := by
    rw [← show aeval G.θ g = (G.elt u)⁻¹ from hg]
    conv_lhs => rw [← modByMonic_add_div g F']
    rw [map_add, map_mul, hF'root, zero_mul, add_zero, aeval_def, eval₂_eq_sum_range' ι hd,
      Finset.sum_range (fun i => ι ((g %ₘ F').coeff i) * G.θ ^ i)]
  have hx0 : G.elt u ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hrpos : Nonempty (Fin r) := by
    by_contra hne; rw [not_nonempty_iff] at hne
    apply hx0; simp [elt]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖) Finset.univ_nonempty
  have hw0 : w i₀ ≠ 0 := by
    intro h0
    have hall : ∀ j, w j = 0 := fun j =>
      norm_eq_zero.1 (le_antisymm (by simpa [h0] using hi₀ j (Finset.mem_univ j)) (norm_nonneg _))
    apply inv_ne_zero hx0
    rw [hx']; simp [hall]
  let v : Fin r → ℤ_[p] := fun j => ⟨w j / w i₀, by
    rw [PadicInt.mem_subring_iff, norm_div]
    exact div_le_one_of_le₀ (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)⟩
  have hv : G.elt v = ι (w i₀)⁻¹ * (G.elt u)⁻¹ := by
    rw [hx', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpsi, RingHom.comp_apply, ← mul_assoc, ← map_mul]
    congr 2
    show w j / w i₀ = (w i₀)⁻¹ * w j
    rw [div_eq_inv_mul]
  have hv1 : ‖G.elt v‖ = 1 := G.norm_elt_eq_one ⟨i₀, by
    have : v i₀ = 1 := Subtype.ext (by show w i₀ / w i₀ = 1; exact div_self hw0)
    rw [this]; exact isUnit_one⟩
  have hn : ‖w i₀‖ = 1 := by
    rw [hv, norm_mul, norm_inv, h1, inv_one, mul_one, norm_algebraMap', norm_inv] at hv1
    exact inv_eq_one.1 hv1
  let w' : Fin r → ℤ_[p] := fun j => ⟨w j, by
    rw [PadicInt.mem_subring_iff]; exact (hi₀ j (Finset.mem_univ j)).trans hn.le⟩
  refine ⟨w', ?_⟩
  rw [hx']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpsi]; rfl

lemma isUnit_iff (x : G.R) : IsUnit x ↔ ‖(x : 𝕂)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h := congrArg (fun y : G.R => ‖(y : 𝕂)‖) w.mul_inv
    simp only [Subring.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h
    have h1 := G.norm_le_one w
    have h2 := G.norm_le_one ↑w⁻¹
    nlinarith [norm_nonneg ((w : G.R) : 𝕂), norm_nonneg ((↑w⁻¹ : G.R) : 𝕂)]
  · intro h1
    have hx0 : (x : 𝕂) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine IsUnit.of_mul_eq_one (⟨_, G.inv_mem x.2 h1⟩ : G.R) (Subtype.ext ?_)
    show (x : 𝕂) * (x : 𝕂)⁻¹ = 1
    exact mul_inv_cancel₀ hx0

lemma mem_nonunits_iff' (x : G.R) : x ∈ nonunits G.R ↔ ‖(x : 𝕂)‖ < 1 := by
  rw [_root_.mem_nonunits_iff, G.isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne (G.norm_le_one x) h, fun h => h.ne⟩

instance : IsLocalRing G.R :=
  IsLocalRing.of_nonunits_add fun x y hx hy => by
    rw [G.mem_nonunits_iff'] at hx hy ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)

/-- The coordinates. -/
noncomputable def co (x : G.R) : Fin r → ℤ_[p] := Classical.choose x.2
lemma co_spec (x : G.R) : G.elt (G.co x) = (x : 𝕂) := Classical.choose_spec x.2

lemma elt_smul (c : ℤ_[p]) (u : Fin r → ℤ_[p]) : G.elt (fun i => c * u i) = ψ c * G.elt u := by
  simp only [elt, map_mul, Finset.mul_sum, mul_assoc]

/-- `x ∈ (pⁿ) ⇔ pⁿ` divides every coordinate. -/
lemma mem_span_pow_iff {x : G.R} {u : Fin r → ℤ_[p]} (hx : G.elt u = (x : 𝕂)) (n : ℕ) :
    x ∈ Ideal.span {((p : G.R)) ^ n} ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ u i := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, hy⟩ i
    have h := congrArg (fun z : G.R => (z : 𝕂)) hy
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at h
    rw [← G.co_spec y, ← hx, show ((p : 𝕂)) ^ n = ψ ((p : ℤ_[p]) ^ n) by simp, mul_comm,
      ← G.elt_smul] at h
    have := congrFun (G.elt_injective h) i
    exact ⟨G.co y i, by rw [← this]⟩
  · intro h
    choose w hw using h
    refine ⟨⟨G.elt w, w, rfl⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
    rw [← hx, show ((p : 𝕂)) ^ n = ψ ((p : ℤ_[p]) ^ n) by simp, mul_comm, ← G.elt_smul]
    congr 1; funext i; rw [hw i]

lemma maximalIdeal_eq : IsLocalRing.maximalIdeal G.R = Ideal.span {(p : G.R)} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, G.mem_nonunits_iff', ← pow_one (p : G.R),
    G.mem_span_pow_iff (G.co_spec x) 1, pow_one, ← G.co_spec x]
  rcases isEmpty_or_nonempty (Fin r) with he | hne
  · have : (1 : 𝕂) ∈ G.R := G.R.one_mem
    obtain ⟨u, hu⟩ := this
    have : (1 : 𝕂) = 0 := by rw [← hu]; simp [elt]
    exact absurd this one_ne_zero
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖G.co x i‖)
    Finset.univ_nonempty
  rw [G.norm_elt_of_max i₀ fun j => hi₀ j (Finset.mem_univ j)]
  constructor
  · intro h i; rw [← PadicInt.norm_lt_one_iff_dvd]
    exact (hi₀ i (Finset.mem_univ i)).trans_lt h
  · intro h; rw [PadicInt.norm_lt_one_iff_dvd]; exact h i₀

lemma smul_top_eq (n : ℕ) :
    (IsLocalRing.maximalIdeal G.R ^ n • ⊤ : Submodule G.R G.R) = Ideal.span {(p : G.R) ^ n} := by
  rw [smul_eq_mul, Ideal.mul_top, G.maximalIdeal_eq, Ideal.span_singleton_pow]

lemma zp_smul_top (n : ℕ) (z : ℤ_[p]) :
    z ∈ (IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p]) ↔ (p : ℤ_[p]) ^ n ∣ z := by
  rw [smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

lemma smodEq_iff {x y : G.R} {u w : Fin r → ℤ_[p]} (hx : G.elt u = (x : 𝕂)) (hy : G.elt w = (y : 𝕂))
    (n : ℕ) :
    x ≡ y [SMOD (IsLocalRing.maximalIdeal G.R ^ n • ⊤ : Submodule G.R G.R)] ↔
      ∀ i, u i ≡ w i [SMOD (IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p])] := by
  have hxy : G.elt (u - w) = ((x - y : G.R) : 𝕂) := by
    rw [show ((x - y : G.R) : 𝕂) = (x : 𝕂) - (y : 𝕂) from rfl, ← hx, ← hy]
    simp only [elt, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [SModEq.sub_mem, G.smul_top_eq, G.mem_span_pow_iff hxy n]
  simp only [SModEq.sub_mem, zp_smul_top, Pi.sub_apply]

instance : IsAdicComplete (IsLocalRing.maximalIdeal G.R) G.R where
  haus' x h := by
    have hc : ∀ i, G.co x i = 0 := fun i => IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[p])
      _ fun n => by
        rw [SModEq.zero, zp_smul_top]
        have := h n
        rw [SModEq.zero, G.smul_top_eq, G.mem_span_pow_iff (G.co_spec x)] at this
        exact this i
    apply Subtype.ext
    rw [← G.co_spec x]; simp [elt, hc]
  prec' f hf := by
    have hf' := fun {m n : ℕ} (hmn : m ≤ n) =>
      (G.smodEq_iff (G.co_spec (f m)) (G.co_spec (f n)) m).1 (hf hmn)
    have hL : ∀ i, ∃ L : ℤ_[p], ∀ n, G.co (f n) i ≡ L
        [SMOD (IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p])] := fun i =>
      IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p]) (fun n => G.co (f n) i)
        fun hmn => hf' hmn i
    choose L hL using hL
    exact ⟨⟨G.elt L, L, rfl⟩, fun n => (G.smodEq_iff (G.co_spec (f n)) rfl n).2 fun i => hL i n⟩

/-- **Weierstrass preparation over `𝒪_r`** (Mathlib's, for complete local rings). -/
theorem exists_factorization {g : PowerSeries G.R}
    (hg : g.map (IsLocalRing.residue G.R) ≠ 0) :
    ∃ (f : Polynomial G.R) (h : PowerSeries G.R), g.IsWeierstrassFactorization f h :=
  PowerSeries.exists_isWeierstrassFactorization hg

end Gen

end Risch.JacK.Unram

namespace Risch.JacK.Unram

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-! ## Part 5: building `Gen` from an irreducible reduction -/

/-- Roots of a monic polynomial over `ℤ_p` are integral. -/
lemma norm_le_one_of_root_monic {F : ℤ_[p][X]} (hF : F.Monic) {β : 𝕂}
    (hβ : (F.map ψ).eval β = 0) : ‖β‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set k := F.natDegree
  have hev : (F.map ψ).eval β = β ^ k + ∑ i ∈ Finset.range k, ψ (F.coeff i) * β ^ i := by
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ, hF.coeff_natDegree, map_one, one_mul,
      add_comm]
  have hsmall : ‖∑ i ∈ Finset.range k, ψ (F.coeff i) * β ^ i‖ < ‖β ^ k‖ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact zero_lt_one
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range k) ⟨0, Finset.mem_range.2 hk⟩ (fun i => ψ (F.coeff i) * β ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖ψ (F.coeff i)‖ * ‖β‖ ^ i ≤ 1 * ‖β‖ ^ i :=
          mul_le_mul_of_nonneg_right (norm_psi_le _) (by positivity)
      _ = ‖β‖ ^ i := one_mul _
      _ < ‖β‖ ^ k := pow_lt_pow_right₀ hgt (Finset.mem_range.1 hi)
  have hβk : ‖β ^ k‖ ≠ 0 := by rw [norm_pow]; exact pow_ne_zero _ (by linarith)
  have heq : ‖(F.map ψ).eval β‖ = ‖β ^ k‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero] at heq
  exact hβk heq.symm

lemma redP_map_psi (F : ℤ_[p][X]) : redP (F.map ψ) = (F.map red).map zmodK := by
  ext k; rw [coeff_redP, coeff_map, coeff_map, coeff_map, rd_psi]

lemma intPoly_map_psi (F : ℤ_[p][X]) : IntPoly (F.map ψ) := fun k => by
  rw [coeff_map]; exact norm_psi_le _

/-- **Independence of `1, θ̄, …, θ̄^{r−1}`** when `F̄` is irreducible and `θ̄` is a root. -/
lemma li_of_irreducible {θ : 𝕂} (hθ : ‖θ‖ ≤ 1) {F : ℤ_[p][X]} (hFm : F.Monic)
    (hroot : (F.map ψ).eval θ = 0) (hirr : Irreducible (F.map red)) {r : ℕ} (hr : F.natDegree = r) :
    ∀ c : Fin r → ZMod p, ∑ i, zmodK (c i) * rd θ ^ (i : ℕ) = 0 → ∀ i, c i = 0 := by
  intro c hc
  let _ : Algebra (ZMod p) 𝓀[𝕂] := (zmodK (p := p)).toAlgebra
  set g : (ZMod p)[X] := ∑ i : Fin r, Polynomial.C (c i) * X ^ (i : ℕ) with hg
  have hFb : (F.map red).Monic := hFm.map red
  have hFdeg : (F.map red).natDegree = r := by rw [hFm.natDegree_map, hr]
  have hroot' : aeval (rd θ) (F.map red) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    show eval (rd θ) ((F.map red).map zmodK) = 0
    rw [← redP_map_psi, ← rd_eval (intPoly_map_psi F) hθ, hroot]
    exact (rd_eq_zero_iff (by simp)).2 (by simp)
  have hmin : minpoly (ZMod p) (rd θ) = F.map red :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot' hFb).symm
  have hgr : aeval (rd θ) g = 0 := by
    rw [hg, map_sum]; simpa [Algebra.algebraMap_eq_smul_one, RingHom.algebraMap_toAlgebra] using hc
  have hdvd : F.map red ∣ g := hmin ▸ minpoly.dvd (ZMod p) (rd θ) hgr
  have hgdeg : g.degree < (F.map red).degree := by
    rw [degree_eq_natDegree hFb.ne_zero, hFdeg, degree_lt_iff_coeff_zero]
    intro m hm
    simp only [hg, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right (by have := i.2; omega), mul_zero]
  have hg0 : g = 0 := eq_zero_of_dvd_of_degree_lt hdvd hgdeg
  intro i
  have := congrArg (fun q => q.coeff (i : ℕ)) hg0
  simp only [hg, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (fun h => hj (Fin.ext h.symm))]; simp)
    (by simp)] at this
  simpa using this

/-- **`Gen` from a monic `F` with irreducible reduction**: any root `θ ∈ 𝕂`. -/
noncomputable def Gen.ofIrreducible {F : ℤ_[p][X]} (hFm : F.Monic) (hirr : Irreducible (F.map red))
    {θ : 𝕂} (hroot : (F.map ψ).eval θ = 0) : Gen p F.natDegree where
  θ := θ
  hθ := norm_le_one_of_root_monic hFm hroot
  li := li_of_irreducible (norm_le_one_of_root_monic hFm hroot) hFm hroot hirr rfl
  F := F
  hFm := hFm
  hFr := rfl
  hroot := hroot

end Risch.JacK.Unram
