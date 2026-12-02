import Risch.AlgC.M2.RB.RBNotElem
import Risch.AlgC.M2.RB.LinkK
import Risch.AlgC.M2.RB.TdsComp
import Risch.AlgC.M2.RB.DescentK

/-!
# ADR 0058 part B, B5 (for M2-S1, D1): helpers for the `notPrin` answer without a base point

* `primeRBS_A`: without a base point, the run's R-B prime passes `primeOKRBAS` (at `x0A`);
* `hensel_of_primeOKA`: at such a prime, `Yⁿ − a` (`a = T(x₀)`) has a monic irreducible factor;
* `aeval_gen_NF`: `NF.gen` is a root of the modulus;
* `principal_divBCK`, `divBCK_nsmul`: the relative base change keeps principal divisors and multiples.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial Risch.NumField

set_option linter.unusedSectionVars false

/-- Without a base point, the run's R-B prime passes `primeOKRBAS` at `x0A`. -/
lemma primeRBS_A (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] {W : Type}
    (s : Risch.GC.K.WSuppK (NF P) W) (fK : Poly (NF P)) (C : Curve) (h : superM1 C = true) (f : PQ)
    (hf : Risch.G5.superF C = some f) (hA : basePt C = none) :
    primeOKRBAS P s fK C.n f (gwOf f) (x0A C f (exists_nonWeierA C h f hf))
      (primeRBS P s fK C h f hf) = true := by
  unfold primeRBS
  split
  · rename_i x y hA'
    rw [hA] at hA'; cases hA'
  · exact Nat.find_spec (p := fun i => primeOKRBAS P s fK C.n f (gwOf f)
      (x0A C f (exists_nonWeierA C h f hf)) (0 + 1 + i) = true) _

/-- At a route (a) prime, `Yⁿ − a` has a monic irreducible factor over ℚ (M2-S14). -/
lemma hensel_of_primeOKA (n : ℕ) (f : PQ) (gw : GoodW) (x₀ : ℤ) (p : ℕ) [hp : Fact p.Prime]
    (h : primeOKA n f gw x₀ p = true) :
    ∃ F : Polynomial ℚ, F.Monic ∧ Irreducible F ∧
      F ∣ (Polynomial.X ^ n - Polynomial.C (f.eval (x₀ : ℚ))) := by
  unfold primeOKA at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h5, hu⟩, hpow⟩, -⟩ := h
  have hmod : p % n = 1 := by
    unfold goodRed5 at h5
    simp only [Bool.and_eq_true, beq_iff_eq] at h5
    exact h5.1.1.1.1.1.2
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mod_zero] at hmod; have := hp.out.two_le; omega
    · exact h0
  have hpn : ¬ p ∣ n := fun hd => by
    have hle := Nat.le_of_dvd hn hd
    rcases Nat.lt_or_ge p n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; have := hp.out.two_le; omega
    · have : p = n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; omega
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨y, hy⟩ := (powResMod_iff p n _).1 hpow
  obtain ⟨F, hm, hirr, hFd, -⟩ := exists_hensel_factor p n hn hpn _ hu y hy
  exact ⟨F, hm, hirr, hFd⟩

/-- `NF.gen` is a root of the modulus. -/
lemma aeval_gen_NF (G : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible G.poly)] :
    aeval (NF.gen : NF G) G.poly = 0 := by
  have h1 : (NF.algEquivAdjoinRoot (P := G)) (AdjoinRoot.root G.poly) = NF.gen := by
    apply (NF.equivAdjoinRoot G).injective
    rw [equivAdjoinRoot_gen]
    show (NF.equivAdjoinRoot G) ((NF.equivAdjoinRoot G).symm _) = _
    exact RingEquiv.apply_symm_apply _ _
  rw [← h1, Polynomial.aeval_algEquiv, AlgHom.comp_apply]
  have : aeval (AdjoinRoot.root G.poly) G.poly = 0 := by
    rw [aeval_def]; exact AdjoinRoot.eval₂_root G.poly
  rw [this, map_zero]

section BCK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K')
  [Fact (Irreducible C'.toPolyK)] (ιF : FF C →+* FF C') (hF : RelMapK ι C C' ιF)
  (hcov : ∀ Q' : Risch.GC.K.Place C', ∃ (Q : Risch.GC.K.Place C) (e : ℕ), 1 ≤ e ∧
    ∀ z, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z ^ e)

include hF hcov in
/-- The relative base change of a principal divisor is principal. -/
lemma principal_divBCK (E : Risch.GC.K.Divisor C) (a : FF C) (h : Risch.GC.K.PrincipalRel C E 0 a) :
    Risch.GC.K.PrincipalRel C' (divBCK ι C C' E) 0 (ιF a) := by
  refine ⟨(map_ne_zero_iff _ ιF.injective).2 h.1, fun Q' => ?_⟩
  obtain ⟨Q, e, he, hv⟩ := hcov Q'
  rw [hv, h.2 Q, divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι C C' E ⟨he, ιF, hF, hv⟩,
    ← WithZero.exp_nsmul]
  congr 1
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_sub, nsmul_eq_mul]
  ring

include hF hcov in
lemma divBCK_nsmul (N : ℕ) (E : Risch.GC.K.Divisor C) :
    divBCK ι C C' (N • E) = N • divBCK ι C C' E := by
  ext Q'
  obtain ⟨Q, e, he, hv⟩ := hcov Q'
  have hlo : LiesOverK ι C C' Q' Q e := ⟨he, ιF, hF, hv⟩
  rw [Finsupp.smul_apply, divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι C C' _ hlo, divBCK,
    Finsupp.onFinset_apply, divBCFunK_eq ι C C' _ hlo, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  ring

end BCK

end Risch.AlgC.M2
