import Risch.AlgC.M4.PKSteps
import Risch.AlgC.M4.B1
import Risch.AlgC.M4.B2
import Risch.AlgC.M4.RationalPt
import Risch.AlgC.M4.ClassPB
import Risch.AlgC.M4.B5
import Risch.AlgC.M4.C2

/-!
# ADR 0062 §2.17: milestone 4's top-level statements (signed off; T1 proved)

* **T1, Theorem PK′ over `K`** (`pkPrime`): under H1–H10, no positive multiple of `X = E − d·A` is principal. Every
  hypothesis that the checker reads `p`-adically is stated through the degree-one prime `R` (`pIntK`, `pUnitK`,
  `leftInvPK`, `CheckI`: what is computed over `K` and read in `𝔽_p`), and `R.Realizes σ` ties it to `σ : K → ℚ_p`.
  H2, H6 are stated over `K` (`Separable`), H4 over `𝔽̄_p` (`SmoothProjP` of `redBivσ`): their certificates are P1's.
* **T2, milestone 4's completeness** is `completeOn_M4 : CompleteOn2 S4 integrateM4`, milestone 3's form with the
  scope `S4` (M4-D27′); the run `integrateM4` is P2–P8's, so only `S4` is drafted here. Its §2.12 (c) is
  `primeSearch_cofinite` (internal), proved in `Risch.AlgC.M4.C2`, as B5 `leftInv_of_det_unit` is in
  `Risch.AlgC.M4.B5` (both kept off `Risch/` until proved; lead, 2026-12-09).
* **B1–B4 (internal)**: where the argument passes from `ℂ_p` (Lemma 6′) to `K`, `ℚ_p` and `𝔽_p` (§2.17's table).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

section Top

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-T1 (Theorem PK′ over `K`; §2.1, §2.1a).** Under H1–H10 at the degree-one prime `R` (realized by `σ`), no
positive multiple of `X = E − d·A` is principal. -/
theorem pkPrime (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp2 : R.p ≠ 2) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true) (hsep : (fibre C xA).Separable)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ a : FF C, PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a := by
  exact pkPrime_of_steps C R σ xA yA vA E d L N hC hsq hR hp2 hint hgood hA hxA hyA hsep hchart hvA hE0 hEaff hd
    hix hiy hDA hL hN

/-- **M4-C2 (§2.12 (c), internal; number fields only).** For a class P curve over a number field `K` and a base point
with H6 that is not a Weierstrass point in characteristic 0 (`det M_g ≠ 0`), the checks hold at every service prime
`find B 1` past some bound (`n = 1`: class P has no roots-of-unity condition). -/
theorem primeSearch_cofinite [NumberField K] (S : Risch.GC.K.DegOnePrimeSystem K) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hsep : (fibre C xA).Separable)
    (hW : Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B₀, ∀ B, B₀ ≤ B →
      letI : Fact (S.find B 1).p.Prime := ⟨S.prime B 1⟩
      ∀ σ : K →+* ℚ_[(S.find B 1).p], (S.find B 1).Realizes σ →
        (S.find B 1).p ≠ 2 ∧ BivIntK (S.find B 1) C.toPoly ∧ SmoothProjP C.n (redBivσ σ C.toPoly) ∧
        Risch.GC.K.pIntK (S.find B 1) xA = true ∧ Risch.GC.K.pIntK (S.find B 1) yA = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (evalAt (derivative C.toPoly) xA yA) = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true :=
  primeSearch_cofinite_aux S C hC hsm xA yA hA hsep hW

end Top

section Bridge

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime]

/-- **M4-B1 (places over `K` → points over `ℂ_p`).** At a `ℂ_p`-point over a finite place `v`, the order of
`z = Σ bₖ yᵏ` read through any local parametrization (Lemma 6′'s `ord_P`) is `v`'s valuation of `z` (`Place.val`, over
`K`): `F` is smooth over `ℂ_p`, and constant field extension does not ramify. -/
theorem order_parAt_eq_val (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsm : SmoothCp (bivσ σ C.toPoly))
    (v : HeightOneSpectrum (OC C)) (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η)
    (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys)
    (z : FF C) (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (m : ℕ) :
    (evalSer (bivσ σ (bivOfVec b)) Xs Ys).order = m ↔
      Place.val C (.inl v) z = WithZero.exp (-(m : ℤ)) :=
  b1_main σ C hint hsm v ξ η hP Xs Ys hpar z b hz hb m

/-- **M4-B2 (check (i), Lemma 8: `K`/`𝔽_p` → `ℂ_p`).** If `A` is `p`-integral (H5) and both coordinate norms of `E`
pass check (i), every `ℂ_p`-point of `E` lies in A's residue disc (both coordinates). Without H5, `R.res` is
unconstrained off the integers and the statement is false (review E1). -/
theorem checkI_inDisc (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0)
    (xA yA : K) (hxA : Risch.GC.K.pIntK R xA = true) (hyA : Risch.GC.K.pIntK R yA = true)
    (d : ℕ) (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (v : HeightOneSpectrum (OC C)) (hv : E (.inl v) ≠ 0) (ξ η : ℂ_[R.p]) (hP : OverPlC σ C v ξ η) :
    ‖ξ - embC σ xA‖ < 1 ∧ ‖η - embC σ yA‖ < 1 :=
  b2_main C R σ hR E hE0 xA yA hxA hyA d hix hiy v hv ξ η hP

/-- **M4-B3 (Lemma 7 with Lemma 6′'s orders: `ℂ_p` → `𝔽_p`).** The Weierstrass degree of `f ∈ ℤ_p⟦t⟧` (the order of
`f mod p`) counts `f`'s zeros in the open unit disc of `ℂ_p`, with multiplicity (`orderAt`). -/
theorem weierstrass_count (f : PowerSeries ℤ_[p]) (hf : PowerSeries.map PadicInt.toZMod f ≠ 0) :
    (PowerSeries.map PadicInt.toZMod f).order = ∑ᶠ t₀ : {t : ℂ_[p] // ‖t‖ < 1}, orderAt t₀.1 f :=
  weierstrass_count' f hf

/-- **M4-B4 (check (ii): `K` → `ℂ_p`).** Through `σ`, the checker's Taylor coefficients over `K` are those of `ω_h/ds`
along A's branch over `ℂ_p` (the parametrization `(x_A + s, Y(s))` of Lemma 6′ at A). -/
theorem taylorEntry_embC (σ : K →+* ℚ_[p]) (C : Curve K) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : ‖σ xA‖ ≤ 1) (hyA : ‖σ yA‖ ≤ 1)
    (hchart : ‖σ (evalAt (derivative C.toPoly) xA yA)‖ = 1)
    (Ys : PowerSeries ℂ_[p]) (hY0 : PowerSeries.constantCoeff Ys = embC σ yA)
    (hY : evalSer (bivσ σ C.toPoly) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys = 0) (i j k : ℕ) :
    embC σ (taylorEntry C xA yA i j k) =
      PowerSeries.coeff k
        (evalSer (bivσ σ (monomial j (monomial i 1))) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys *
          (evalSer (bivσ σ (derivative C.toPoly)) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys)⁻¹) := by
  exact taylorEntry_embC' σ C hint xA yA hA hchart Ys hY0 hY i j k

end Bridge

section Scope

/-- **M4-S0 (as M3-S0c `S3_of_S2`).** `S₄` contains milestone 3's scope. -/
theorem S4_of_S3 (inp : AlgInput) (h : Risch.AlgC.M3.S3 inp) : S4 inp := Or.inl h

/-- **M4-S0b.** `classPB` decides class P (§2.17, M4-D31). -/
theorem classPB_iff (C : Curve) : classPB C = true ↔ ClassP C := by
  exact PB.classPB_iff_main C

end Scope

section Bridge2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-B5 (§2.12 (c)'s consumer; review M5).** At a degree-one prime where `F` and `A` are integral, `F_y(A)` and
`det M_g` are units, the Taylor matrix has a left inverse mod `p` for every `d ≤ g` (H9 at every `d`; milestone 3's
`hL`). -/
theorem leftInv_of_det_unit (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (C : Curve K) (hC : ClassPShape C) (hint : BivIntK R C.toPoly)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hdet : Risch.GC.K.pUnitK R (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true) :
    ∀ d, 1 ≤ d → d ≤ (C.n - 1) * (C.n - 2) / 2 →
      ∃ L : List (List K), Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true :=
  leftInv_of_det_unit_aux R σ hR C hint xA yA hA hxA hyA hchart hdet

end Bridge2

end Risch.AlgC.M4
