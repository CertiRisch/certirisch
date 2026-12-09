import Risch.AlgC.M4.TopDefs
import Risch.AlgC.M4.L6
import Risch.G5.Base.DiscKernel

/-!
# ADR 0062 §2.19: Theorem PK′'s proof, as internal statements (the lead, 2026-12-09: no sign-off needed; checked by
composing into T1)

* Lemmas 0–5, 6 (characteristic `p`), and the step statements: step 1 (`ψ`, its basis coefficients and their degrees),
  steps 2–4 (the coefficients mod `p`), steps 5–6 (the discs for tiny Abel, with the residues and the rank).
* Lemma 6′ is `L6.lean`; Lemma 7 is B3 (`weierstrass_count`); Lemma 8 is B2 (`checkI_inDisc`).
* `pkPrime_of_steps`: T1 from the steps and `disc_kernel5` (milestone 3's step 7, reused unchanged).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

/-! ### The lemmas of §2.2 (internal) -/

section Lemmas

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-I0 (§2.1's remark).** Good reduction (H4) and integrality (H1) give smoothness over `K̄`. -/
theorem smooth_of_goodRed (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) :
    SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  sorry

/-- **M4-I1 (Lemma 1, normality).** On a smooth affine curve, every element of the integral closure `OC C` is
`Σ_{k<n} b_k(x) yᵏ` with polynomial `b_k`. -/
theorem lemma1_normal (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (z : OC C) :
    ∃ b : Fin C.n → K[X], Risch.G5.K.InRK C (z : FF C) b := by
  sorry

/-- The canonical degree `cdeg(Σ b_k yᵏ) = max_k (deg b_k + k)` over the nonzero `b_k` (`0` if all vanish). -/
noncomputable def cdegB {n : ℕ} (b : Fin n → K[X]) : ℕ :=
  (Finset.univ.filter fun k => b k ≠ 0).sup fun k => (b k).natDegree + k

/-- **M4-I2 (Lemma 2, the degree at infinity).** Under H1 and H2, for `z = Σ b_k yᵏ ≠ 0`, the pole order of `z` at every
place at infinity is at most `cdeg`, with equality at one of them. -/
theorem lemma2_cdeg (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) (z : FF C) (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b)
    (hz0 : z ≠ 0) :
    (∀ w : InfPlace C, Place.val C (.inr w) z ≤ WithZero.exp (cdegB b : ℤ)) ∧
      ∃ w : InfPlace C, Place.val C (.inr w) z = WithZero.exp (cdegB b : ℤ) := by
  sorry

/-- **M4-I3 (Lemma 3, Euler).** `Tr_{K/k(x)}(yⁱ/F_y) = 0` for `i ≤ n − 2`, and `= 1` for `i = n − 1`. -/
theorem lemma3_euler (C : Curve K) [Fact (Irreducible C.toPolyK)] (i : ℕ) (hi : i < C.n) :
    Algebra.trace (RatFunc K) (FF C) (yF C ^ i / (Polynomial.aeval (yF C) (derivative C.toPolyK))) =
      if i = C.n - 1 then 1 else 0 := by
  sorry

/-- **M4-I4 (Lemma 4, the trace over an unramified fibre).** If `ι_1, …, ι_n` are ring homomorphisms `FF C → Ω` that
agree with `ι₀` on `k(x)` and send `y` to the `n` distinct roots of `F` over `ι₀(k(x))`, then
`ι₀(Tr ρ) = Σ_i ι_i(ρ)`. (With `Ω` the Laurent series in `x − x_A` and the branches of H6, the residues follow.) -/
theorem lemma4_trace (C : Curve K) [Fact (Irreducible C.toPolyK)] {Ω : Type*} [Field Ω]
    (ι₀ : RatFunc K →+* Ω) (ι : Fin C.n → (FF C →+* Ω))
    (hι₀ : ∀ i r, ι i (algebraMap (RatFunc K) (FF C) r) = ι₀ r)
    (hinj : Function.Injective fun i => ι i (yF C)) (ρ : FF C) :
    ι₀ (Algebra.trace (RatFunc K) (FF C) ρ) = ∑ i, ι i ρ := by
  sorry

/-- **M4-I5 (Lemma 5, Hensel factorization over `ℤ_p⟦t⟧`).** A monic polynomial whose reduction mod `(p, t)` is a
product of pairwise coprime monic factors is the product of monic lifts of them. -/
theorem lemma5_hensel {p : ℕ} [Fact p.Prime] (P : (PowerSeries ℤ_[p])[X]) (hP : P.Monic)
    {ι : Type} [Fintype ι] (g : ι → (ZMod p)[X]) (hg : ∀ i, (g i).Monic)
    (hcop : Pairwise fun i j => IsCoprime (g i) (g j)) (hprod : redPT P = ∏ i, g i) :
    ∃ Rf : ι → (PowerSeries ℤ_[p])[X], (∀ i, (Rf i).Monic) ∧ (∀ i, redPT (Rf i) = g i) ∧ P = ∏ i, Rf i := by
  sorry

/-- **M4-I6 (Lemma 6, the reduced tube in characteristic `p`).** Let `R̄` be a monic factor of
`F̄(x̄_A + t, y) ∈ 𝔽_p⟦t⟧[y]`, coprime mod `t` to its cofactor, with `F̄` smooth over `𝔽̄_p`. If the norm of `ψ̄` on `R̄` has
`t`-order `M·deg R̄` (`M` copies of `t`'s norm), then `ψ̄ ≡ t^M·σ (mod R̄)`. -/
theorem lemma6_reduced {p : ℕ} [Fact p.Prime] (Fbar : (ZMod p)[X][X]) (n : ℕ) (hsm : SmoothProjP n
      (Fbar.map (mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))
    (xA : ZMod p) (Rbar T : (PowerSeries (ZMod p))[X]) (hR : Rbar.Monic) (hT : T.Monic)
    (hfac : Fbar.map (coeToPowerSeries.ringHom.comp (compRingHom (X + C xA))) = Rbar * T)
    (hcop : IsCoprime (Rbar.map PowerSeries.constantCoeff) (T.map PowerSeries.constantCoeff))
    (ψ : (PowerSeries (ZMod p))[X]) (M : ℕ)
    (hN : (resultant Rbar ψ).order = (M * Rbar.natDegree : ℕ)) :
    ∃ s : (PowerSeries (ZMod p))[X], Rbar ∣ ψ - Polynomial.C (PowerSeries.X ^ M) * s := by
  sorry

end Lemmas

/-! ### The steps of §2.3–§2.7 (internal), under T1's hypotheses -/

section Steps

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
  (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
  (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  (hp2 : R.p ≠ 2) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
  (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
  (hyA : Risch.GC.K.pIntK R yA = true) (hsep : (fibre C xA).Separable)
  (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
  (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
  (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
  (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
  (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true)
  (N : ℕ) (hN : 1 ≤ N)

include hC hsq hR hp2 hint hgood hA hxA hyA hsep hchart hvA hE0 hEaff hd hix hiy hL hN

/-- **M4-I7 (step 1).** If `N·X = (a)`, then `ψ = (x − x_A)^{Nd}·c₀a` (`c₀ ≠ 0` a scaling) is `Σ_{k<n} b_k yᵏ` with
`deg b_k + k ≤ Nd`, every coefficient `p`-integral, and some coefficient a `p`-unit. -/
theorem pk_step1 (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a) :
    ∃ (c₀ : K) (b : Fin C.n → K[X]), c₀ ≠ 0 ∧
      Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b ∧
      (∀ k : Fin C.n, (b k).natDegree + k ≤ N * d) ∧ (∀ k i, R.isInt ((b k).coeff i) = true) ∧
      ∃ k i, R.res ((b k).coeff i) ≠ 0 := by
  sorry

/-- **M4-I8 (steps 2–4).** Mod `p`, `ψ ≡ c·(x − x_A)^{Nd}`: the coefficient of `y⁰` reduces to `c̄·(T − x̄_A)^{Nd}` with
`c̄ ≠ 0`, and the others to `0`. -/
theorem pk_step234 (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a)
    (c₀ : K) (b : Fin C.n → K[X]) (hc₀ : c₀ ≠ 0)
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hdeg : ∀ k : Fin C.n, (b k).natDegree + k ≤ N * d) (hbint : ∀ k i, R.isInt ((b k).coeff i) = true)
    (hb1 : ∃ k i, R.res ((b k).coeff i) ≠ 0) :
    ∃ cbar : ZMod R.p, cbar ≠ 0 ∧ ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0 := by
  sorry

/-- **M4-I9 (steps 5–6, and the rank).** From step 4's congruence: `g` discs for tiny Abel (one per `ω_h`), with zeros
`Wᴺ` and poles `(sᵈ)ᴺ` (`W` the shifted norm `u_x(x_A + s)`), the vanishing residues (step 6), the rank condition
(H9 through B4 and `Realizes`), and `W = sᵈ ⇒ E = d·A`. -/
theorem pk_step56 (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a)
    (c₀ : K) (b : Fin C.n → K[X]) (hc₀ : c₀ ≠ 0)
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hdeg : ∀ k : Fin C.n, (b k).natDegree + k ≤ N * d) (hbint : ∀ k i, R.isInt ((b k).coeff i) = true)
    (cbar : ZMod R.p) (hcbar : cbar ≠ 0)
    (hred : ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0) :
    ∃ (W : ℤ_[R.p][X]) (δ : Fin (holoIdxP C.n).length → Risch.Jac.Padic.Disc R.p),
      Risch.Jac.Padic.Dist W ∧ W.natDegree = d ∧ (∀ j, (δ j).Hyp) ∧
      (∀ j, (δ j).F = Risch.Jac.Padic.integ (δ j).ω) ∧ (∀ j, (δ j).Z = W ^ N) ∧ (∀ j, (δ j).D = (X ^ d) ^ N) ∧
      (∀ j k, 1 ≤ k → Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0) ∧
      (∀ x : Fin d → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
        ∃ j, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1) ∧
      (W = X ^ d → E = d • Finsupp.single (.inl vA) 1) := by
  sorry

omit hC hsq hR hp2 hint hgood hA hxA hyA hsep hchart hvA hE0 hEaff hd hix hiy hL hN in
/-- **T1 from the steps.** -/
theorem pkPrime_of_steps (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hR : R.Realizes σ) (hp2 : R.p ≠ 2) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true) (hsep : (fibre C xA).Separable)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hvA : IsPlaceAt C vA xA yA) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (hd : 1 ≤ d)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (hL : Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true) (hN : 1 ≤ N) :
    ¬ ∃ a : FF C, PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a := by
  rintro ⟨a, ha⟩
  obtain ⟨c₀, b, hc₀, hb, hdeg, hbint, hb1⟩ := pk_step1 C hC hsq R σ hR hp2 hint hgood xA yA hA hxA hyA hsep hchart
    vA hvA E hE0 hEaff d hd hix hiy L hL N hN a ha
  obtain ⟨cbar, hcbar, hred⟩ := pk_step234 C hC hsq R σ hR hp2 hint hgood xA yA hA hxA hyA hsep hchart vA hvA E
    hE0 hEaff d hd hix hiy L hL N hN a ha c₀ b hc₀ hb hdeg hbint hb1
  obtain ⟨W, δ, hW, hWd, hδ, hF, hZ, hD, hres, hrank, hEA⟩ := pk_step56 C hC hsq R σ hR hp2 hint hgood xA yA hA
    hxA hyA hsep hchart vA hvA E hE0 hEaff d hd hix hiy L hL N hN a ha c₀ b hc₀ hb hdeg hbint cbar hcbar hred
  exact hDA (hEA (Risch.G5.disc_kernel5 hp2 δ hδ hF hW hWd hN hZ hD hres hrank))

end Steps

end Risch.AlgC.M4
