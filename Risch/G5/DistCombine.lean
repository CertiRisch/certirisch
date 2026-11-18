import Risch.G5.OtherSheets
import Risch.JacK.DistRoots

/-!
# ADR 0038 P4, part 9: combining distinguished divisors

`dvd_mul_of_dvd_dist`: if distinguished `D₁, D₂ ∈ ℤ_p[s]`, coprime over `ℚ_p`, both divide `S ∈ ℤ_p⟦s⟧`,
then so does `D₁D₂` (Weierstrass division `S = D₁D₂q + r`; `D₁, D₂ ∣ r` as polynomials by ADR 0027's
`eq_mul_poly_of_dist`, so `D₁D₂ ∣ r` and `r = 0` by degree). `dvd_prod_of_dvd_dist`: the same for a
finite family.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

lemma polyDvd_of_dist {D : ℤ_[p][X]} (hD : D.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {r : ℤ_[p][X]} (h : (D : PowerSeries ℤ_[p]) ∣ (r : PowerSeries ℤ_[p])) : D ∣ r := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨q, -, hq⟩ := Risch.JacK.eq_mul_poly_of_dist hD hg
  exact ⟨q, hq⟩

/-- **Two coprime distinguished divisors combine.** -/
theorem dvd_mul_of_dvd_dist {D₁ D₂ : ℤ_[p][X]}
    (h₁ : D₁.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (h₂ : D₂.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hcop : IsCoprime (D₁.map ι) (D₂.map ι)) {S : PowerSeries ℤ_[p]}
    (hS₁ : (D₁ : PowerSeries ℤ_[p]) ∣ S) (hS₂ : (D₂ : PowerSeries ℤ_[p]) ∣ S) :
    ((D₁ * D₂ : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∣ S := by
  obtain ⟨q, r, hdeg, hqr⟩ := exists_div_dist (D₁ * D₂) (h₁.mul h₂) S
  have hr : (r : PowerSeries ℤ_[p]) = S - ((D₁ * D₂ : ℤ_[p][X]) : PowerSeries ℤ_[p]) * q := by
    rw [hqr]; ring
  have hd₁ : D₁ ∣ r := polyDvd_of_dist h₁ (by
    rw [hr, Polynomial.coe_mul]
    exact dvd_sub hS₁ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  have hd₂ : D₂ ∣ r := polyDvd_of_dist h₂ (by
    rw [hr, Polynomial.coe_mul]
    exact dvd_sub hS₂ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hr0 : r = 0 := by
    by_contra hne
    have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
    have hboth : (D₁ * D₂).map ι ∣ r.map ι := by
      rw [Polynomial.map_mul]
      exact hcop.mul_dvd (Polynomial.map_dvd _ hd₁) (Polynomial.map_dvd _ hd₂)
    have hrne : r.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hne
    have h1 := natDegree_le_of_dvd hboth hrne
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at h1
    have h2 : r.natDegree < (D₁ * D₂).natDegree := by
      rw [degree_eq_natDegree hne] at hdeg; exact_mod_cast hdeg
    omega
  rw [hqr, hr0, Polynomial.coe_zero, add_zero]
  exact dvd_mul_right _ _

lemma dist_prod {ι' : Type*} (s : Finset ι') (D : ι' → ℤ_[p][X])
    (hD : ∀ i ∈ s, (D i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    (∏ i ∈ s, D i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨fun {n} hn => by simp at hn⟩, monic_one⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hD a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hD i (Finset.mem_insert_of_mem hi))

/-- **A pairwise coprime family of distinguished divisors combines.** -/
theorem dvd_prod_of_dvd_dist {ι' : Type*} (s : Finset ι') (D : ι' → ℤ_[p][X])
    (hD : ∀ i ∈ s, (D i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hcop : (s : Set ι').Pairwise fun i j => IsCoprime ((D i).map ι) ((D j).map ι))
    {S : PowerSeries ℤ_[p]} (hS : ∀ i ∈ s, (D i : PowerSeries ℤ_[p]) ∣ S) :
    ((∏ i ∈ s, D i : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∣ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hDs : (∏ i ∈ s, D i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
      dist_prod s D fun i hi => hD i (Finset.mem_insert_of_mem hi)
    refine dvd_mul_of_dvd_dist (hD a (Finset.mem_insert_self _ _)) hDs ?_
      (hS a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
        (hcop.mono fun i hi => Finset.mem_insert_of_mem hi)
        (fun i hi => hS i (Finset.mem_insert_of_mem hi)))
    rw [Polynomial.map_prod]
    exact IsCoprime.prod_right fun i hi =>
      hcop (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))

end Risch.G5
