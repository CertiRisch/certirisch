import Risch.AlgC.M1.Run
import Risch.Rational.IntegrateSound

/-!
# ADR 0054 stage M1g-a, G1: the rational part's log terms

On `S₁` the rational part `g₀ = num₀/den` may have nonzero (rational) residues, so its integral has
log terms. The run takes them from `integrateRational`'s certificate (computed from the input,
rule 9c):

* `ratCert inp`: `integrateRational (g₀)`'s certificate, if it answers `integral`;
* `ratV`, `ratLogs`: its rational part and its logs `(a, G)` as an answer's `AElt`s over `μ = X`
  (`a` a constant in `ℚ[z]`, `G` a polynomial in `x`);
* `g0Val_ratCert`: in every realization, `g₀ = (v)′ + Σ a·G′/G` (`integrateRational_sound`, carried to
  `L` by `R.toG`'s differential map `Φ₀`), with every denominator and every `G` nonzero.
-/

namespace Risch.AlgC.M1

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- **M1g-a, G1. The rational part's certificate** (computed): `integrateRational` on `g₀`. -/
def ratCert (inp : AlgInput) : Option (IntegralCert ℚ) :=
  if h : inp.den = 0 then none else
    match integrateRational (g0Fn inp h) with
    | .integral c => some c
    | _ => none

/-- A certificate's rational part, as an `AElt`. -/
def ratV (c : IntegralCert ℚ) : AElt := ⟨[aeltPoly c.v.num], aeltPoly c.v.den⟩

/-- A certificate's logs `(a, G)`, as an answer's `(pC a, G)`. -/
def ratLogs (c : IntegralCert ℚ) : List (PQ × AElt) :=
  c.logs.map fun aG => (pC aG.1, ⟨[aeltPoly aG.2], aeltPoly 1⟩)

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

lemma eval_single (R : AlgReal inp Ck L) (ρ : Ck) (p q : PQ) :
    R.eval ρ ⟨[aeltPoly p], aeltPoly q⟩ = R.vx p / R.vx q := by
  simp only [AlgReal.eval, List.length_singleton, Finset.sum_range_one, pow_zero, mul_one,
    List.getD_cons_zero, kx_aeltPoly]

omit [IsAlgClosed Ck] in
lemma cval_pC (ρ : Ck) (a : ℚ) : cval ρ (pC a) = algebraMap ℚ Ck a := by
  simp [cval, pC, CPolynomial.C_toPoly]

omit [IsAlgClosed Ck] [CharZero Ck] in
lemma vx_one (R : AlgReal inp Ck L) : R.vx 1 = 1 := by
  simp [AlgReal.vx, CPolynomial.toPoly_one]

/-- **G1. The rational part with its log terms**, in every realization. -/
theorem g0Val_ratCert (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (c : IntegralCert ℚ)
    (hc : ratCert inp = some c) (ρ : Ck) :
    R.kx ρ (ratV c).den ≠ 0 ∧ (∀ cu ∈ ratLogs c, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
    g0Val R = (R.eval ρ (ratV c))′ +
      ((ratLogs c).map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum := by
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  have hd : inp.den ≠ 0 := by
    intro h0; simp [ratCert, h0] at hc
  have hres : integrateRational (g0Fn inp hd) = .integral c := by
    unfold ratCert at hc
    rw [dif_neg hd] at hc
    split at hc
    · rename_i c' hc'; cases hc; exact hc'
    · cases hc
  have hsound := integrateRational_sound (g0Fn inp hd)
  rw [hres] at hsound
  obtain ⟨heq, hne⟩ := hsound
  have hΦ : ∀ q : PQ, G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp q)) = R.vx q := fun q => by
    rw [G.Φ₀_algebraMap]; rfl
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  refine ⟨?_, ?_, ?_⟩
  · show R.kx ρ (aeltPoly c.v.den) ≠ 0
    rw [kx_aeltPoly]; exact vx_ne_zero hS R c.v.den_ne_zero
  · intro cu hcu
    obtain ⟨aG, haG, rfl⟩ := List.mem_map.1 hcu
    refine ⟨by show R.kx ρ (aeltPoly 1) ≠ 0; rw [kx_aeltPoly, vx_one]; exact one_ne_zero, ?_⟩
    rw [eval_single, vx_one, div_one]
    exact vx_ne_zero hS R (hne aG haG)
  · have hg0 : g0Val R = G.Φ₀ (g0Fn inp hd).toRatFunc := by
      rw [g0Val, RatFn.toRatFunc_def, map_div₀, hΦ, hΦ]; rfl
    rw [hg0, heq, map_add, G.Φ₀_deriv, map_list_sum, List.map_map]
    congr 1
    · show (G.Φ₀ c.v.toRatFunc)′ = (R.eval ρ ⟨[aeltPoly c.v.num], aeltPoly c.v.den⟩)′
      rw [eval_single, RatFn.toRatFunc_def, map_div₀, hΦ, hΦ]
    · rw [ratLogs, List.map_map]
      congr 1
      refine List.map_congr_left fun aG _ => ?_
      simp only [Function.comp_apply]
      have hsc : G.Φ₀ (RatFunc.C aG.1) = algebraMap Ck L (algebraMap ℚ Ck aG.1) := by
        rw [← RatFunc.algebraMap_C, G.Φ₀_algebraMap, aeval_C, ← RingHom.comp_apply, hcomp]
      rw [map_mul, Differential.logDeriv, map_div₀, G.Φ₀_deriv, hΦ, eval_single, vx_one, div_one,
        cval_pC, hsc, mul_div_assoc]

end Risch.AlgC.M1
