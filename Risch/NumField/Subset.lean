import Risch.GC.Irreducible
import Risch.NumField.RemMonic
import Risch.NumField.SubSums

/-!
# ADR 0033 N1: the subset lemma (proof helpers for S1b, S1f)

A monic divisor of a product of pairwise distinct monic irreducibles is a sub-product; irreducibility
from `rabinCheck`; sub-sums over indices.
-/

/-! ADR 0033 N1, S1b (scratch): a checked factorization mod `p` constrains the degree of every
monic integer factor of `f`. The two lemmas marked PLACEHOLDER are being proved separately
(`Bridges.lean`, `SubSums.lean`); this file is re-pointed at them when they land. -/

open Polynomial CompPoly Risch.GC

namespace Risch.NumField

section Field
variable {K : Type*} [Field K]

/-- Distinct monic irreducibles are coprime. -/
lemma isCoprime_of_monic_irreducible {a b : K[X]} (ha : a.Monic) (hb : b.Monic)
    (ia : Irreducible a) (ib : Irreducible b) (hne : a ≠ b) : IsCoprime a b := by
  rw [Irreducible.coprime_iff_not_dvd ia]
  intro hd
  exact hne (eq_of_monic_of_associated ha hb ((ia.associated_of_dvd ib hd)))

open Classical in
/-- **The subset lemma.** A monic divisor of a product of pairwise distinct monic irreducibles is the
product of those factors that divide it. -/
lemma eq_prod_of_dvd_prod {ι : Type*} (s : Finset ι) (G : ι → K[X]) (hm : ∀ i ∈ s, (G i).Monic)
    (hi : ∀ i ∈ s, Irreducible (G i)) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G i ≠ G j)
    {g : K[X]} (hg : g.Monic) (hdvd : g ∣ ∏ i ∈ s, G i) :
    g = ∏ i ∈ s.filter (fun i => G i ∣ g), G i := by
  set T := s.filter (fun i => G i ∣ g)
  have hcop : (T : Set ι).Pairwise (Function.onFun IsCoprime G) := by
    intro i hi' j hj' hij
    have hi'' := (Finset.mem_filter.mp hi').1
    have hj'' := (Finset.mem_filter.mp hj').1
    exact isCoprime_of_monic_irreducible (hm i hi'') (hm j hj'') (hi i hi'') (hi j hj'')
      (hd i hi'' j hj'' hij)
  have hTdvd : ∏ i ∈ T, G i ∣ g :=
    Finset.prod_dvd_of_coprime hcop fun i hi' => (Finset.mem_filter.mp hi').2
  obtain ⟨c, hc⟩ := hTdvd
  have hTm : (∏ i ∈ T, G i).Monic :=
    monic_prod_of_monic _ _ fun i hi' => hm i (Finset.mem_filter.mp hi').1
  have hcu : IsUnit c := by
    by_contra hcn
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hg.ne_zero hc
    obtain ⟨q, hq, hqc⟩ := WfDvdMonoid.exists_irreducible_factor hcn hc0
    have hqg : q ∣ g := hc ▸ dvd_mul_of_dvd_right hqc _
    obtain ⟨j, hj, hqj⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (hqg.trans hdvd)
    have hassoc : Associated q (G j) := hq.associated_of_dvd (hi j hj) hqj
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hassoc.symm.dvd.trans hqg⟩
    have hGc : G j ∣ c := hassoc.symm.dvd.trans hqc
    have hsq : G j * G j ∣ ∏ i ∈ s, G i :=
      (hc ▸ mul_dvd_mul (Finset.dvd_prod_of_mem G hjT) hGc).trans hdvd
    rw [← Finset.mul_prod_erase s G hj] at hsq
    have hrest := (mul_dvd_mul_iff_left (hi j hj).ne_zero).mp hsq
    obtain ⟨k, hk, hjk⟩ := (Prime.dvd_finsetProd_iff (hi j hj).prime _).mp hrest
    have hks := Finset.mem_of_mem_erase hk
    exact hd k hks j hj (Finset.ne_of_mem_erase hk)
      (eq_of_monic_of_associated (hm k hks) (hm j hj) ((hi j hj).associated_of_dvd (hi k hks) hjk).symm)
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hcu
  have hr1 : r = 1 := by
    have := hg.leadingCoeff
    rwa [hc, leadingCoeff_mul, hTm.leadingCoeff, one_mul, leadingCoeff_C] at this
  rw [hc, hr1, C_1, mul_one]

end Field

/-- `subSums` of a mapped list contains every sub-sum over indices. -/
lemma sum_mem_subSums_map {α : Type*} (L : List α) (f : α → ℕ) (T : Finset (Fin L.length)) :
    (∑ i ∈ T, f L[i]) ∈ subSums (L.map f) := by
  have h := sum_mem_subSums (L.map f) (T.map (finCongr (List.length_map f).symm).toEmbedding)
  rw [Finset.sum_map] at h
  simpa [List.get_eq_getElem] using h

/-- Irreducibility of a factor that passes `rabinCheck` at its own degree. -/
lemma irreducible_of_rabinCheck (q : ℕ) [Fact q.Prime] (g : Poly (ZMod q))
    (hg : (CPolynomial.toPoly g).Monic) (hn : 1 ≤ g.natDegree) (w : List (List ℤ × List ℤ))
    (h : rabinCheck q g g.natDegree w = true) : Irreducible (CPolynomial.toPoly g) := by
  have hdeg : (CPolynomial.toPoly g).natDegree = g.natDegree := (CPolynomial.natDegree_toPoly g).symm
  obtain ⟨hdiv, hcop⟩ := rabinCheck_spec q g hg _ w h
  refine rabin hg (by omega) ?_ ?_
  · rw [ZMod.card, hdeg]; exact hdiv
  · intro r hr hrd; rw [ZMod.card, hdeg]; rw [hdeg] at hrd; exact hcop r hr hrd (by omega)

end Risch.NumField
