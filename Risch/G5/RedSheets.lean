import Risch.G5.RedCentre

/-!
# G5c milestone 2 (C2bc): the `n` sheet expansions over `𝒪_r` and their Weierstrass factors

Over a complete `IntSub S`, with a branch `Y` (`Yⁿ = f(c + t)`, `Y(0)` a unit) and a primitive
`n`-th root of unity `ζ ∈ S`, the sheet expansions are `gⱼ = Σₖ bₖ(c + t)(ζʲY)ᵏ`.
* `shS_det_eq_prod`: their product is the shifted norm `N(c + t)` (`det_mulMatG_eq_prod`).
* `sheets_factor`: if no `gⱼ` reduces to `0`, each has a Weierstrass factor `Zⱼ` (distinguished,
  `Zⱼ ∣ gⱼ`) with `ord(ḡⱼ) = deg Zⱼ` (K6's `order_map_rdS`), and `N(c + t) = (∏ Zⱼ)·q` with `q`
  a polynomial whose constant term is a unit (so `q` has no root in the open disc).
-/

namespace Risch.G5

open Polynomial Valued Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

/-- `shS c` as a ring hom. -/
noncomputable def shSRH (c : S) : S[X] →+* PowerSeries S :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.compRingHom (X + C c))

omit [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
lemma shSRH_apply (c : S) (A : S[X]) : shSRH c A = shS c A := rfl

/-- The sheet expansions. -/
noncomputable def sheetG (n : ℕ) (B : Fin n → S[X]) (c : S) (Y : PowerSeries S) (ζ : S) (j : ℕ) :
    PowerSeries S :=
  ∑ k : Fin n, shS c (B k) * (PowerSeries.C ζ ^ j * Y) ^ (k : ℕ)

omit [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
/-- **The product of the sheet expansions is the shifted norm.** -/
lemma shS_det_eq_prod (n : ℕ) (fS : S[X]) (B : Fin n → S[X]) (c : S) (Y : PowerSeries S)
    (hY : Y ^ n = shS c fS) (hY0 : PowerSeries.constantCoeff Y ≠ 0) (ζ : S)
    (hζ : IsPrimitiveRoot ζ n) :
    shS c (mulMatG n fS B).det = ∏ j : Fin n, sheetG n B c Y ζ j := by
  rw [← shSRH_apply, RingHom.map_det, map_mulMatG]
  refine det_mulMatG_eq_prod n _ _ _ (fun j => ?_) (fun i j h => ?_)
  · rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, ← map_pow, hζ.pow_eq_one, map_one,
      one_pow, one_mul, hY]; rfl
  · have h' := congrArg PowerSeries.constantCoeff h
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C] at h'
    exact Fin.ext (hζ.pow_inj i.2 j.2 (mul_right_cancel₀ hY0 h'))

omit [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
lemma isDistinguishedAt_one' : (1 : S[X]).IsDistinguishedAt (IsLocalRing.maximalIdeal S) :=
  ⟨⟨fun {k} hk => by rw [natDegree_one] at hk; omega⟩, monic_one⟩

omit [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
lemma isDistinguishedAt_prod {ι : Type*} (s : Finset ι) (Z : ι → S[X])
    (h : ∀ i ∈ s, (Z i).IsDistinguishedAt (IsLocalRing.maximalIdeal S)) :
    (∏ i ∈ s, Z i).IsDistinguishedAt (IsLocalRing.maximalIdeal S) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isDistinguishedAt_one'
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Weierstrass factors of the sheets, and the shifted norm.** -/
theorem sheets_factor (hS : IntSub S) (n : ℕ) (fS : S[X]) (B : Fin n → S[X]) (c : S)
    (Y : PowerSeries S) (hY : Y ^ n = shS c fS) (hY0 : PowerSeries.constantCoeff Y ≠ 0) (ζ : S)
    (hζ : IsPrimitiveRoot ζ n)
    (hred : ∀ j : Fin n, (sheetG n B c Y ζ j).map (rdS hS) ≠ 0) :
    ∃ Z : Fin n → S[X], (∀ j, (Z j).IsDistinguishedAt (IsLocalRing.maximalIdeal S)) ∧
      (∀ j : Fin n, (Z j : PowerSeries S) ∣ sheetG n B c Y ζ j) ∧
      (∀ j : Fin n, ((sheetG n B c Y ζ j).map (rdS hS)).order = (Z j).natDegree) ∧
      ∃ q : S[X], IsUnit (q.coeff 0) ∧ (mulMatG n fS B).det.comp (X + C c) = (∏ j, Z j) * q := by
  obtain ⟨φ, hφ⟩ := rdS_factor hS
  have hres : ∀ j : Fin n, (sheetG n B c Y ζ j).map (IsLocalRing.residue S) ≠ 0 := fun j h0 => by
    apply hred j
    rw [← hφ, PowerSeries.map_comp, RingHom.comp_apply, h0, map_zero]
  choose Z h hW using fun j => PowerSeries.exists_isWeierstrassFactorization (hres j)
  refine ⟨Z, fun j => (hW j).isDistinguishedAt, fun j => ⟨h j, (hW j).eq_mul⟩,
    fun j => order_map_rdS hS (hW j).isDistinguishedAt (hW j).isUnit (hW j).eq_mul, ?_⟩
  have hprod : (((mulMatG n fS B).det.comp (X + C c) : S[X]) : PowerSeries S) =
      ((∏ j, Z j : S[X]) : PowerSeries S) * ∏ j, h j := by
    rw [show (((mulMatG n fS B).det.comp (X + C c) : S[X]) : PowerSeries S) =
      shS c (mulMatG n fS B).det from rfl, shS_det_eq_prod n fS B c Y hY hY0 ζ hζ,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (hW j).eq_mul
  obtain ⟨q, hq, hPq⟩ := eq_mul_poly_of_dist_gen
    (isDistinguishedAt_prod _ _ fun j _ => (hW j).isDistinguishedAt) hprod
  refine ⟨q, ?_, hPq⟩
  rw [← Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff, hq]
  exact (IsUnit.prod_univ_iff.2 fun j => (hW j).isUnit).map _

end Risch.G5
