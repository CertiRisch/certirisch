import Risch.NumField.Realizes
import Risch.NatFindImpl

/-!
# ADR 0058 part A, S1: `NF P`'s service instance (ADR 0057 Appendix D.1, K0-R8)

`degOnePrimeNF`, Appendix D.1's text (`find`, `gt` verbatim), with the five fields the draft left unproved now proved:
`prime`, `cong` (from `isDegOnePrime`), `realizes` (K0-R10), `cofinite` (past the coordinates'
denominators of `a` and `a⁻¹`, `σ(a)` is a unit of `ℤ_p`), `least` (`Nat.find`'s minimality).
-/

namespace Risch.GC.K

open Polynomial Risch.NumField CompPoly.Extension

section NFsys

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

theorem norm_nfSigma_le_one {p : ℕ} [Fact p.Prime] (ρ : ℤ_[p])
    (hρ : (P.poly.map (algebraMap ℚ ℚ_[p])).eval (ρ : ℚ_[p]) = 0) (a : NF P)
    (h : ∀ i, ¬ p ∣ (a.coord i).den) : ‖nfSigma P (ρ : ℚ_[p]) hρ a‖ ≤ 1 := by
  rw [nfSigma_apply]
  refine Finset.sum_induction _ (fun y : ℚ_[p] => ‖y‖ ≤ 1)
    (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb)) (by simp) ?_
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (Padic.norm_rat_le_one (h i)) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one ρ))

omit [Fact (Irreducible P.poly)] in
theorem isDegOnePrime_cong {n p : ℕ} (hp : isDegOnePrime P n p = true) : p % max n 1 = 1 % max n 1 := by
  simp only [isDegOnePrime, Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1.1.2

/-- **K0-R8.** -/
def degOnePrimeNF : DegOnePrimeSystem (NF P) where
  find B n := nfAt P (Nat.find (exists_degOnePrimeNF P B n))
  prime B n := (isDegOnePrime_spec P (Nat.find_spec (exists_degOnePrimeNF P B n)).2).1
  gt B n := (Nat.find_spec (exists_degOnePrimeNF P B n)).1
  cong B n hn := by
    have hm : max n 1 = n := by omega
    have key : ∀ q : ℕ, q % max n 1 = 1 % max n 1 → q % n = 1 % n := fun q hq => by rwa [hm] at hq
    exact key _ (isDegOnePrime_cong P (Nat.find_spec (exists_degOnePrimeNF P B n)).2)
  realizes B n := by
    have h := (Nat.find_spec (exists_degOnePrimeNF P B n)).2
    have : Fact (Nat.find (exists_degOnePrimeNF P B n)).Prime := ⟨(isDegOnePrime_spec P h).1⟩
    exact nfAt_realizes P n _ h
  cofinite n a ha := by
    refine ⟨∑ i, (a.coord i).den + ∑ i, (a⁻¹.coord i).den, fun B hB => ?_⟩
    set p := Nat.find (exists_degOnePrimeNF P B n)
    have hpB : B < p := (Nat.find_spec (exists_degOnePrimeNF P B n)).1
    have h := (Nat.find_spec (exists_degOnePrimeNF P B n)).2
    have : Fact p.Prime := ⟨(isDegOnePrime_spec P h).1⟩
    have hden : ∀ b : NF P, ∑ i, (b.coord i).den ≤ B → ∀ i, ¬ p ∣ (b.coord i).den := fun b hb i =>
      Nat.not_dvd_of_pos_of_lt (b.coord i).den_pos
        ((Finset.single_le_sum (f := fun i => (b.coord i).den) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans_lt (hb.trans_lt hpB))
    obtain ⟨ρ, hρ, hρr⟩ := nf_hensel_root P h
    have hR := nfSigma_realizes P h ρ hρ hρr
    have : Fact (nfAt P p).p.Prime := ‹Fact p.Prime›
    set σ := nfSigma P (ρ : ℚ_[p]) hρ
    have h1 : ‖σ a‖ ≤ 1 := norm_nfSigma_le_one P ρ hρ a (hden a (by omega))
    have h2 : ‖σ a⁻¹‖ ≤ 1 := norm_nfSigma_le_one P ρ hρ a⁻¹ (hden a⁻¹ (by omega))
    refine ⟨(hR.isInt_iff a).2 h1, ?_⟩
    rw [← hR.res_eq a h1]
    intro h0
    set u : ℤ_[p] := ⟨σ a, h1⟩
    set v : ℤ_[p] := ⟨σ a⁻¹, h2⟩
    have hmul : u * v = 1 := Subtype.ext (show σ a * σ a⁻¹ = (1 : ℚ_[p]) by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one])
    have h3 : PadicInt.toZMod u * PadicInt.toZMod v = 1 := by rw [← map_mul, hmul, map_one]
    rw [show PadicInt.toZMod u = 0 from h0, zero_mul] at h3
    exact zero_ne_one h3
  least B n p hB hp := by
    show Nat.find (exists_degOnePrimeNF P p n) = Nat.find (exists_degOnePrimeNF P B n)
    have hq := Nat.find_spec (exists_degOnePrimeNF P B n)
    change p < Nat.find (exists_degOnePrimeNF P B n) at hp
    rw [Nat.find_eq_iff]
    refine ⟨⟨hp, hq.2⟩, fun m hm ⟨hpm, hdm⟩ => ?_⟩
    exact Nat.find_min (exists_degOnePrimeNF P B n) hm ⟨by omega, hdm⟩

end NFsys

end Risch.GC.K
