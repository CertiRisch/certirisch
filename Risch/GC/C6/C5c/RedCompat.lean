import Risch.GC.C5c.RedCompat
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedInf

/-!
# ADR 0065 C5c-3, S1 (second part): `t^M·φ(a)` in the lattice at infinity, and its reduction

On an accepted curve, `t^M·φ(Σ uⱼ·wⱼ) = Σ reflect_{M−δⱼ}(uⱼ)(t)·Biⱼ` when `deg uⱼ + δⱼ ≤ M` (`tpow_phi_sum`): `φ(x) = 1/t`
and `φ(wⱼ) = t^{−δⱼ}·Biⱼ`. Reduction commutes with `reflect` (`redK_reflect hR`), so on `C̄` the same identity holds for
the reductions: `(t^M·φ(a))‾ = t̄^M·φ̄(ā)` (`LamF_inf_eq`, `LamK_inf_eq`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

section Red

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} {hR : R.Realizes σ}

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

lemma coeff_redK (hR : R.Realizes σ) (r : K[X]) (k : ℕ) :
    (redK R r).coeff k = algebraMap (ZMod R.p) (Kbar R.p) (R.res (r.coeff k)) :=
  coeff_resKbar hR r k

lemma natDegree_redK_le (hR : R.Realizes σ) (r : K[X]) : (redK R r).natDegree ≤ r.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [coeff_redK hR, Polynomial.coeff_eq_zero_of_natDegree_lt hk, res_eq_σS hR ⟨0, (ZS hR).zero_mem⟩,
      show (⟨0, (ZS hR).zero_mem⟩ : ZS hR) = 0 from rfl, map_zero, map_zero]

lemma redK_reflect (hR : R.Realizes σ) (N : ℕ) (r : K[X]) : redK R (reflect N r) = reflect N (redK R r) := by
  ext k
  rw [coeff_redK hR, Polynomial.coeff_reflect, Polynomial.coeff_reflect, coeff_redK hR]

lemma IntP_reflect {r : K[X]} (hr : IntP hR r) (N : ℕ) : IntP hR (reflect N r) := fun k => by
  rw [Polynomial.coeff_reflect]; exact hr _

end Red

end Risch.GC.C5c.OverK
