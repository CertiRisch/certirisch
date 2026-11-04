import Risch.Run.Run
import Risch.Run.LimIntXSpec
import Risch.Rde.IPP

/-!
# The IPP loop never fails (ADR 0005 P10c status 7, Appendix I v2 §8, row 4)

`ippLoop_ne_err_of`: for any LimitedIntegrate oracle that never fails and whose `sol` answers solve
the equation, the IPP loop with fuel `deg p + 1` never answers `err`: each checked step lowers
the degree (`ipp_next`). `ippLoop_ne_err` (signed off) instantiates it with `limitedIntegrateX`.
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **The IPP step lowers the degree** (`ipp_next` on representatives). -/
theorem ippNextX_natDegree_lt (η₀ : K) (p : Poly K) (b c : K) (hp : 0 < p.natDegree)
    (hc : c′ = 0) (h : p.leadingCoeff = b′ + c * η₀) :
    (ippNextX η₀ p b c).natDegree < p.natDegree := by
  have hD : ∀ x : K, (RingHom.id K) x′ = ((RingHom.id K) x)′ := fun _ => rfl
  have e := ippNextX_agree (RingHom.id K) hD η₀ p b c
  have hlc : (pm (RingHom.id K) p).leadingCoeff = b′ + c * η₀ := by
    rw [leadingCoeff_pm]; exact h
  have hlt := ipp_next η₀ (pm (RingHom.id K) p) b c hc hlc
  simp only [RingHom.id_apply] at e
  rw [← e, natDegree_pm] at hlt
  rw [← natDegree_pm (RingHom.id K) (ippNextX η₀ p b c)]
  by_cases h0 : pm (RingHom.id K) (ippNextX η₀ p b c) = 0
  · rw [h0, natDegree_zero]; exact hp
  · exact (natDegree_lt_iff_degree_lt h0).mpr hlt

/-- **The IPP loop never fails** for an oracle that never fails and whose `sol` is a solution. -/
theorem ippLoop_ne_err_of (η₀ : K) (LI : K → LIAnswer K) (hLI : ∀ a, LI a ≠ .fail)
    (hsol : ∀ a b c, LI a = .sol b c → c′ = 0 ∧ a = b′ + c * η₀) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K), p.natDegree < fuel → ippLoop η₀ LI fuel p acc ≠ .err
  | 0, p, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, p, acc, h => by
    unfold ippLoop
    split_ifs with h0
    · exact fun e => by cases e
    · cases hl : LI p.leadingCoeff with
      | fail => exact absurd hl (hLI _)
      | no => simp [ippFromLI]
      | sol b c =>
        obtain ⟨hc, hb⟩ := hsol _ _ _ hl
        have hchk : ippCheckX η₀ p b c = true := by
          simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb, hc⟩
        simp only [ippFromLI, hchk, ite_true]
        refine ippLoop_ne_err_of η₀ LI hLI hsol fuel _ _ ?_
        have := ippNextX_natDegree_lt η₀ p b c (Nat.pos_of_ne_zero h0) hc hb
        omega

end Generic

end Risch.Run
