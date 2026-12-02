import Risch.NumField.Field
import Risch.NumField.Embed
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# ADR 0058 part B, B5: M2-S20 `exists_compositum` (D1, proof only)

`L = Kᵢ[Y]/(h)`, `h` an irreducible factor of `G` over `Kᵢ = NF P`; `NF P'` is `L` presented by a
primitive element over ℚ (`powerBasisOfFiniteOfSeparable`, `AdjoinRoot.equiv'`). `ι₁` is `Kᵢ → L`,
`ι₂` sends `G`'s root to `root h`. An embedding `σ : Kᵢ → ℚ_p` extends to `L` by `root h ↦ r`, `r` a
root of `hᵠ`: `hᵠ ∣ Gᵠ ∣ Yⁿ − a`, which splits in `ℚ_p` (`ζ`, `β`). The run builds neither field (L-6).
-/

namespace Risch.AlgC.M2

open Polynomial Risch.NumField

set_option linter.style.haveILetI false

/-- A monic `m ∈ ℚ[X]` of degree `≥ 2` is some `P'.poly`. -/
lemma exists_params_poly (m : ℚ[X]) (hm : m.Monic) (hd : 2 ≤ m.natDegree) :
    ∃ P' : CompPoly.Extension.ExtensionParams ℚ, P'.poly = m := by
  set m' : CompPoly.CPolynomial ℚ := (CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm m
  have ht : CompPoly.CPolynomial.toPoly m' = m := by
    rw [← CompPoly.CPolynomial.ringEquiv_apply]; exact RingEquiv.apply_symm_apply _ _
  have hd' : 2 ≤ m'.natDegree := by
    have := CompPoly.CPolynomial.natDegree_toPoly m'; rw [ht] at this; omega
  have hl : m'.leadingCoeff = 1 := by
    have := CompPoly.CPolynomial.leadingCoeff_toPoly m'; rw [ht] at this; rw [this]; exact hm
  exact ⟨nfParams m' hd', by rw [nfParams_poly m' hd' hl, ht]⟩

/-- **M2-S20 (v3; D1, proof only: the compositum and its primes; review 2's H-2).** For
`Kᵢ = NF P` and route (a)'s `a = T(x₀)` with `Yⁿ − a`'s Hensel factor `G` (part A, M2-S14), there is
a number field `NF P'` with embeddings `ι₁` of `NF P` and `ι₂` of `ℚ[Y]/(G)` (primitive element
theorem), such that every `σ : NF P → ℚ_p` with `Yⁿ − a` split in `ℚ_p` extends to
`σ' : NF P' → ℚ_p` (`σ' ∘ ι₁ = σ`): the minimal polynomial of `ι₂ α` over `ι₁(NF P)` divides `G`,
whose roots lie in `ℚ_p`. Then `σ'(ι₂ α)` is an `n`-th root of `a`; which one is covered by part A's
unit scaling (M2-S20b). Under `primeOKA`, `Yⁿ − a` splits in `ℚ_p` (`p ≡ 1 mod n`, Hensel): owed as a
one-line lemma at B5 (`primeOKA` → `(ζ, β)`; part A's built code has both halves inside proofs:
`exists_hensel_factor` for `β`, the `ζ` at `CertR.lean:368`; the confirmation's nit). The run builds
neither field (L-6). -/
theorem exists_compositum (P G : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible G.poly)] (n : ℕ) (hn : 1 ≤ n) (a : ℚ)
    (hG : G.poly ∣ Polynomial.X ^ n - Polynomial.C a) :
    ∃ (P' : CompPoly.Extension.ExtensionParams ℚ) (_ : Fact (Irreducible P'.poly))
      (ι₁ : NF P →+* NF P') (ι₂ : NF G →+* NF P'),
      ∀ (p : ℕ) [Fact p.Prime] (σ : NF P →+* ℚ_[p]),
        (∃ ζ β : ℚ_[p], IsPrimitiveRoot ζ n ∧ β ^ n = (a : ℚ_[p])) →
        ∃ σ' : NF P' →+* ℚ_[p], σ'.comp ι₁ = σ ∧ σ' (ι₂ NF.gen) ^ n = (a : ℚ_[p]) := by
  classical
  -- `h`: an irreducible factor of `G` over `K₁ = NF P`
  set K₁ := NF P
  have hG0 : G.poly.natDegree ≠ 0 := by
    rw [CompPoly.Extension.ExtensionParams.natDegree_poly]; have := G.two_le; omega
  set Gk : K₁[X] := G.poly.map (algebraMap ℚ K₁) with hGk
  have hGk0 : Gk.natDegree ≠ 0 := by
    rw [hGk, natDegree_map]; exact hG0
  set h := factor Gk with hhdef
  haveI hirr : Fact (Irreducible h) := ⟨irreducible_factor Gk⟩
  have hdvd : h ∣ Gk := factor_dvd_of_natDegree_ne_zero hGk0
  set L := AdjoinRoot h
  haveI : Module.Finite K₁ L := (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
  haveI : Module.Finite ℚ L := Module.Finite.trans K₁ L
  haveI : Algebra.IsSeparable ℚ L := Algebra.IsSeparable.of_integral ℚ L
  -- `L` presented by a primitive element
  set pb := Field.powerBasisOfFiniteOfSeparable ℚ L
  set m := minpoly ℚ pb.gen with hmdef
  have hmi : IsIntegral ℚ pb.gen := pb.isIntegral_gen
  have hmon : m.Monic := minpoly.monic hmi
  have hdim : 2 ≤ m.natDegree := by
    rw [hmdef, pb.natDegree_minpoly, ← pb.finrank, ← Module.finrank_mul_finrank ℚ K₁ L]
    have h1 : 2 ≤ Module.finrank ℚ K₁ := by
      have e1 := (NF.algEquivAdjoinRoot (P := P)).toLinearEquiv.finrank_eq
      have e2 := (AdjoinRoot.powerBasis P.monic_poly.ne_zero).finrank
      rw [AdjoinRoot.powerBasis_dim, CompPoly.Extension.ExtensionParams.natDegree_poly] at e2
      change 2 ≤ Module.finrank ℚ (NF P)
      rw [← e1, e2]; exact P.two_le
    have h2 : 0 < Module.finrank K₁ L := Module.finrank_pos
    nlinarith
  obtain ⟨P', hP'⟩ := exists_params_poly m hmon hdim
  haveI hP'irr : Fact (Irreducible P'.poly) := ⟨hP' ▸ minpoly.irreducible hmi⟩
  have h1 : aeval (AdjoinRoot.root P'.poly) (minpoly ℚ pb.gen) = 0 := by
    rw [← hmdef, ← hP', aeval_def]; exact AdjoinRoot.eval₂_root P'.poly
  have h2 : aeval pb.gen P'.poly = 0 := by rw [hP']; exact minpoly.aeval ℚ pb.gen
  set eL : NF P' ≃+* L :=
    (NF.equivAdjoinRoot P').trans (AdjoinRoot.equiv' P'.poly pb h1 h2).toRingEquiv
  -- `ι₁`, `ι₂`
  have hGroot : G.poly.eval₂ (algebraMap ℚ L) (AdjoinRoot.root h) = 0 := by
    have : Gk.eval₂ (algebraMap K₁ L) (AdjoinRoot.root h) = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, eval₂_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, zero_mul]
    rwa [hGk, eval₂_map, ← IsScalarTower.algebraMap_eq] at this
  set ι₁ : NF P →+* NF P' := eL.symm.toRingHom.comp (algebraMap K₁ L)
  set ι₂ : NF G →+* NF P' := eL.symm.toRingHom.comp
    ((AdjoinRoot.lift (algebraMap ℚ L) (AdjoinRoot.root h) hGroot).comp (NF.equivAdjoinRoot G).toRingHom)
  refine ⟨P', hP'irr, ι₁, ι₂, fun p _ σ ⟨ζ, β, hζ, hβ⟩ => ?_⟩
  -- a root of `hᵠ` in `ℚ_p`
  have hsplit : (X ^ n - C (a : ℚ_[p])).Splits := X_pow_sub_C_splits_of_isPrimitiveRoot hζ hβ
  have hne : (X ^ n - C (a : ℚ_[p])) ≠ 0 := X_pow_sub_C_ne_zero (by omega) _
  have hhd : h.map σ ∣ X ^ n - C (a : ℚ_[p]) := by
    have e1 : (Gk.map σ) = G.poly.map (algebraMap ℚ ℚ_[p]) := by
      rw [hGk, Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
    have e2 : G.poly.map (algebraMap ℚ ℚ_[p]) ∣ X ^ n - C (a : ℚ_[p]) := by
      have := Polynomial.map_dvd (algebraMap ℚ ℚ_[p]) hG
      simpa using this
    exact (Polynomial.map_dvd σ hdvd).trans (e1 ▸ e2)
  have hdeg : (h.map σ).degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr.out).ne'
  obtain ⟨r, hr⟩ := (hsplit.of_dvd hne hhd).exists_eval_eq_zero hdeg
  have hr' : h.eval₂ σ r = 0 := by rwa [eval_map] at hr
  set σL : L →+* ℚ_[p] := AdjoinRoot.lift σ r hr'
  refine ⟨σL.comp eL.toRingHom, ?_, ?_⟩
  · ext x
    simp only [ι₁, σL, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
    exact AdjoinRoot.lift_of hr'
  · have hrn : r ^ n = (a : ℚ_[p]) := by
      obtain ⟨q, hq⟩ := hhd
      have := congrArg (eval r) hq
      rw [eval_mul, hr, zero_mul, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
      exact this
    have : σL (eL (ι₂ NF.gen)) = r := by
      simp [ι₂, σL, Risch.NumField.equivAdjoinRoot_gen]
      exact AdjoinRoot.lift_root hr'
    simpa [this] using hrn

end Risch.AlgC.M2
