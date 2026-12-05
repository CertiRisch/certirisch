import Risch.AlgC.M3.InfCount3
import Risch.AlgC.M3.RedModel3

/-!
# ADR 0060 stage S4: D-S3c on the K1 model (`redDiv_deg_of3`)

`deg red D = degEK + Σ_∞ mult·deg μ` without `gcd(n, deg f) = 1`: the finite listed places count
`deg μ` points each (D-S3b, `overPl_card_ofσ`, through `ncard_overPlσ3_inl`), and each listed place at
infinity counts `deg μ` points (`overPlσ3_card_inf`). The count is over `𝕂` (characteristic `0`),
so no `p ∤ n` is needed (ADR 0060 §11d's check: M3-S13K1 is applied over `𝕂`, not the residue field).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The finite places' point sets on `PtK3` and on D-D1's `PtK` have the same size. -/
lemma ncard_overPlσ3_inl {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : IsDedekindDomain.HeightOneSpectrum (Risch.GC.K.OC C)) :
    {P : PtK3 T | OverPlσ3 σ C f (.inl v) P}.ncard = {P : Risch.G5.PtK T | Risch.G5.K.OverPlσ σ C f (.inl v) P}.ncard := by
  set A : Set (T × T) := {x | Risch.G5.K.OverPlσ σ C f (.inl v) (some x)}
  have h3 : {P : PtK3 T | OverPlσ3 σ C f (.inl v) P} = Sum.inl '' A := by
    ext P
    rcases P with ⟨ξ, η⟩ | u
    · simp [A, OverPlσ3]
    · simp [OverPlσ3]
  have h2 : {P : Risch.G5.PtK T | Risch.G5.K.OverPlσ σ C f (.inl v) P} = some '' A := by
    ext P
    rcases P with _ | ⟨ξ, η⟩
    · simp [Risch.G5.K.OverPlσ]
    · simp [A]
  rw [h3, h2, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ (Option.some_injective _)]

/-- A sum over a zipped list, as a sum over its indices. -/
lemma sum_zip_map {α : Type*} (l : List α) (m : List ℤ) (h : m.length = l.length) (g : α → ℤ) :
    ((l.zip m).map fun wk => wk.2 * g wk.1).sum = ∑ j : Fin l.length, m.getD j 0 * g (l.get j) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons, add_left_inj] at h
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih m h]
      erw [Fin.sum_univ_succ]
      simp

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `ptsRedσ3`'s degree is the point count (`0` for an infinite set). -/
lemma degK3_ptsRedσ3 (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (v : Risch.GC.K.Place C) :
    degK3 (ptsRedσ3 σ₀ C f v) = ({P | OverPlσ3 (Risch.G5.K.embσ σ₀) C f v P}.ncard : ℤ) := by
  unfold ptsRedσ3
  split_ifs with h
  · rw [degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    rw [Set.ncard_eq_toFinset_card _ h]; simp
  · rw [Set.Infinite.ncard h]; rfl

/-- The degree of `red D` is `Σ D(v)·#(points over v)`. -/
lemma degK3_redDivσ3 (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (D : Risch.GC.K.Divisor C) :
    degK3 (redDivσ3 σ₀ C f D) = D.sum fun v m => m * ({P | OverPlσ3 (Risch.G5.K.embσ σ₀) C f v P}.ncard : ℤ) := by
  rw [redDivσ3, Finsupp.sum, degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, ← degK3, degK3_ptsRedσ3]

end Padic

end Risch.AlgC.M3

section
namespace Risch.G5.K
open Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem)
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}
variable {p : ℕ} [hp : Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-redDiv_deg_of (`redDiv_deg_of`; source: D-S3c).** Generated K1 text (ADR 0060 part 2). -/
theorem redDiv_deg_of3 (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : (WSuppK K W)) (m : Mults)
    (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s) (hm : Risch.GC.K.checkMults s m = true)
    (D : Risch.GC.K.Divisor C) (hD : ∀ v, D v = Risch.GC.K.wdivFun C s m v) :
    Risch.AlgC.M3.degK3 (Risch.AlgC.M3.redDivσ3 σ₀ C f D) =
      degEK s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hB_basis := hs.fin
  have hBi_basis := hs.inf
  have hfib := hs.fibs
  have hfi := hs.fibInf
  have hπ := hs.piInf
  have hdist := hs.dist
  have hmax := hB_basis
  obtain ⟨-, -, hl3⟩ := Risch.GC.K.checkMults_spec hm
  -- the places named by the listed finite witnesses
  have hnamed : ∀ x : LPlaceK s, ∃ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.PlaceIs C (s.fins[x.1].places[x.2]) v.asIdeal ∧
        ∀ v' : HeightOneSpectrum (Risch.GC.K.OC C), Risch.GC.K.PlaceIs C (s.fins[x.1].places[x.2]) v'.asIdeal → v' = v := by
    intro x
    obtain ⟨v, -, -, -, huniq, -, -⟩ := Risch.GC.K.fibre_place B mc hmax s.fins[x.1] (hfib _ (List.getElem_mem _)) x.2
    exact ⟨v, (huniq v).2 rfl, fun v' h => (huniq v').1 h⟩
  choose nm hnm huniq using hnamed
  have hinj : ∀ x y : LPlaceK s, nm x = nm y → x = y := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ hxy
    by_cases hk : k = k'
    · subst hk
      by_contra hne
      have hii : i ≠ i' := fun h => hne (by rw [h])
      exact Risch.GC.K.placeIs_inj hmax s.fins[k] (hfib _ (List.getElem_mem _)) hii (hnm ⟨k, i⟩)
        (hxy ▸ hnm ⟨k, i'⟩)
    · exfalso
      have hne : s.fins[k].π ≠ s.fins[k'].π := by
        have := hdist k k' k.2 k'.2 (fun h => hk (Fin.ext h))
        simpa [List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem k'.2] using this
      have := (nm ⟨k, i⟩).isPrime
      exact Risch.GC.K.placeIs_disjoint (hfib _ (List.getElem_mem _)) (hfib _ (List.getElem_mem _)) hne
        (List.getElem_mem _) (List.getElem_mem _) (hnm ⟨k, i⟩) (hxy ▸ hnm ⟨k', i'⟩)
  -- the places named by the listed witnesses at infinity (every place at infinity is one)
  have hnamedI : ∀ j : Fin s.inf.places.length, ∃ w : Risch.GC.K.InfPlace C,
      Risch.GC.K.PlaceIs C.atInf (s.inf.places.get j) w.1.asIdeal ∧
        ∀ w' : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf (s.inf.places.get j) w'.1.asIdeal → w' = w := by
    intro j
    obtain ⟨w, -, -, -, huq, -⟩ := Risch.GC.K.val_bridge_inf_of C Bi mci hBi_basis s.inf hπ hfi j
    exact ⟨w, (huq w).2 rfl, fun w' h => (huq w').1 h⟩
  choose nmI hnmI huniqI using hnamedI
  have hinjI : ∀ j k, nmI j = nmI k → j = k := by
    intro j k hjk
    by_contra hne
    exact Risch.GC.K.placeIs_inj hBi_basis s.inf hfi hne (hnmI j) (hjk ▸ hnmI k)
  set V : Finset (Risch.GC.K.Place C) := (Finset.univ.image fun x => (Sum.inl (nm x) : Risch.GC.K.Place C)) ∪
    (Finset.univ.image fun j => (Sum.inr (nmI j) : Risch.GC.K.Place C))
  have hsupp : D.support ⊆ V := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    rcases v with v | w
    · by_contra hnot
      apply hv
      rw [hD]
      refine Risch.GC.K.wdivFun_inl_zero C v fun fw hfw w hw hPl => hnot ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hfw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
      have := huniq ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ v hPl
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨⟨k, hk⟩, ⟨i, hi⟩⟩, Finset.mem_univ _,
        by rw [this]⟩)
    · obtain ⟨k, hk, hPk⟩ := Risch.GC.K.inf_listed_of C hs w
      have := huniqI ⟨k, hk⟩ w hPk
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨k, hk⟩, Finset.mem_univ _, by rw [this]⟩)
  rw [Risch.AlgC.M3.degK3_redDivσ3, Finsupp.sum, Finset.sum_subset hsupp (fun v _ hv => by
    rw [Finsupp.notMem_support_iff.1 hv, zero_mul])]
  rw [Finset.sum_union (by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 h2
    exact Sum.inr_ne_inl h),
    Finset.sum_image (fun x _ y _ h => hinj x y (Sum.inl_injective h)),
    Finset.sum_image (fun x _ y _ h => hinjI x y (Sum.inr_injective h))]
  -- the finite places
  have hfin : ∀ x : LPlaceK s, D (Sum.inl (nm x)) *
      ({P | Risch.AlgC.M3.OverPlσ3 (embσ σ₀) C f (Sum.inl (nm x)) P}.ncard : ℤ) =
        multAtK s m x * ((s.fins[x.1].places[x.2]).μ.natDegree : ℤ) := by
    intro x
    rw [Risch.AlgC.M3.ncard_overPlσ3_inl, hD, Risch.GC.K.wdivFun_inl_of C hs hm x.1 x.1.2 x.2 x.2.2 (nm x) (hnm x),
      (overPl_card_ofσ (embσ σ₀) C f hf gw hgw B mc Bi mci s hs s.fins[x.1] (List.getElem_mem _)
        (s.fins[x.1].places[x.2]) (List.getElem_mem _) (nm x) (hnm x)).2]
    rfl
  rw [Finset.sum_congr rfl fun x _ => hfin x, ← degE_eq_sumK s m hm]
  congr 1
  -- the places at infinity
  rw [Risch.AlgC.M3.sum_zip_map s.inf.places m.inf hl3 (fun w => (w.μ.natDegree : ℤ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hPj : Risch.GC.K.PlaceIs C.atInf s.inf.places[(j : ℕ)] (nmI j).1.asIdeal := hnmI j
  rw [hD, Risch.GC.K.wdivFun_inr_of C hs hm j j.2 (nmI j) hPj,
    (Risch.AlgC.M3.overPlσ3_card_inf (embσ σ₀) hf gw hgw hs j j.2 (nmI j) hPj).2]
  rfl
end Risch.G5.K
end

