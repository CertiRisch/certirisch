import Risch.GC.C5c.LeftInv
import Risch.GC.C6.C5b.C9
import Risch.GC.C6.C5c.Defs

/-!
# ADR 0065 C6-7c: L6 over `K` (C5c's `LeftInv`; `leftInvPK_take` is field-generic and reused)
-/

namespace Risch.GC.C5c.OverK

open Risch.GC.K Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `taylorCK … d` is the first `d` columns of `taylorCK … g`. -/
theorem taylorC_take (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ) {d g : ℕ} (hd : d ≤ g) :
    taylorCK n mc xA a δ d = (taylorCK n mc xA a δ g).map (·.take d) := by
  rw [taylorC_eq, taylorC_eq, List.map_map]
  refine List.map_congr_left fun ia _ => ?_
  simp only [Function.comp_apply]
  rw [← List.map_take, List.take_range, min_eq_left hd]

/-- **L6 (`leftInv_take`).** -/
theorem leftInv_take (R : DegOnePrime K) (n : ℕ) (mc : MaxCert K) (xA : K) (a : List K) (δ : List ℤ)
    (Lg : List (List K)) (hLg : leftInvPK R Lg (taylorCK n mc xA a δ (genusC δ)) (genusC δ) = true) (d : ℕ)
    (hd : d ≤ genusC δ) : leftInvPK R (Lg.take d) (taylorCK n mc xA a δ d) d = true := by
  rw [taylorC_take n mc xA a δ hd]
  exact Risch.GC.C5c.leftInvPK_take R Lg _ _ d hd hLg

end Risch.GC.C5c.OverK
