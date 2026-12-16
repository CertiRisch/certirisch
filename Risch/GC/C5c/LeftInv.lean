import Risch.GC.C5b.C9
import Risch.GC.C5c.Defs

/-!
# ADR 0065 C5c-4, L6: a left inverse at `d` from one at `g` (§19.26, D-C5c4-3)

`taylorC … d`'s rows are the first `d` entries of `taylorC … g`'s (`taylorC_take`), and the first `d` rows of a left
inverse of a matrix are a left inverse of its first `d` columns (`leftInvPK_take`). The left inverse at `d` is computed
from the witness at `g` (rule 9c).
-/

namespace Risch.GC.C5c

open Risch.GC.K Risch.GC.C5b

variable {K : Type} [Field K]

lemma sgetK_take (r : List K) {d b : ℕ} (hb : b < d) : sgetK (r.take d) b = sgetK r b := by
  unfold sgetK
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hb]

/-- The first `d` rows of a left inverse are a left inverse of the first `d` columns. -/
theorem leftInvPK_take (R : DegOnePrime K) (L M : List (List K)) (N d : ℕ) (hd : d ≤ N)
    (h : leftInvPK R L M N = true) : leftInvPK R (L.take d) (M.map (·.take d)) d = true := by
  unfold leftInvPK at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨⟨⟨hlen, hL⟩, hM⟩, hid⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.length_take, hlen]; exact min_eq_left hd
  · intro r hr
    have hr' := hL r (List.mem_of_mem_take hr)
    rw [List.length_map]; exact hr'
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    intro z hz
    exact hM r' hr' z (List.mem_of_mem_take hz)
  · intro a ha b hb
    have h1 := hid a (lt_of_lt_of_le ha hd) b (lt_of_lt_of_le hb hd)
    have hrow : (L.take d).getD a [] = L.getD a [] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos ha]
    rw [hrow, List.zip_map_right, List.map_map]
    convert h1 using 4
    refine List.map_congr_left fun lr _ => ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [sgetK_take _ hb]

/-- `taylorC … d` is the first `d` columns of `taylorC … g`. -/
theorem taylorC_take (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ) {d g : ℕ} (hd : d ≤ g) :
    taylorC n mc xA a δ d = (taylorC n mc xA a δ g).map (·.take d) := by
  rw [taylorC_eq, taylorC_eq, List.map_map]
  refine List.map_congr_left fun ia _ => ?_
  simp only [Function.comp_apply]
  rw [← List.map_take, List.take_range, min_eq_left hd]

/-- **L6 (`leftInv_take`).** -/
theorem leftInv_take (R : DegOnePrime ℚ) (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ)
    (Lg : List (List ℚ)) (hLg : leftInvPK R Lg (taylorC n mc xA a δ (genusC δ)) (genusC δ) = true) (d : ℕ)
    (hd : d ≤ genusC δ) : leftInvPK R (Lg.take d) (taylorC n mc xA a δ d) d = true := by
  rw [taylorC_take n mc xA a δ hd]
  exact leftInvPK_take R Lg _ _ d hd hLg

end Risch.GC.C5c
