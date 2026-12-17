import Risch.GC.C6.C5b.Step6

/-!
# ADR 0065 C5b-3: C5b-I3 (steps 5–6 of Theorem CK′) by amendment B

From (4C): A's tube `ε₀`, `ι₀` (B-A); step 5 (`step5_C`: `S = Wᴺ·u`, `W = sᵈ ⇒ E = d·A`); the disc data of tiny Abel,
one per `ω_{i,a}` (`omegaC`, integral by Lemma C9); the residues (`step6_C`); the rank condition (`rank_omega`, HC9 via
U1).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

/-- **C5b-I3 (steps 5–6), by amendment B.** -/
theorem step56_main (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true) (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (hix : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C)) xA d)
    (hiθ : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E θO) (thetaAK C.n xA θ a) d)
    (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)
    (N : ℕ) (hN : 1 ≤ N) (φ : FF C)
    (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ)
    (c₀ : K) (b : Fin C.n → Polynomial K) (hc₀ : c₀ ≠ 0)
    (hb : InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b)
    (hbint : ∀ i k, R.isInt ((b i).coeff k) = true) (cbar : ZMod R.p) (hcbar : cbar ≠ 0)
    (hred : ∀ i : Fin C.n, Risch.AlgC.M4.resPoly R (b i) =
      if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0) :
    ∃ (W : ℤ_[R.p][X]) (Δ : Fin (holoIdxC C.n δ).length → Risch.Jac.Padic.Disc R.p),
      Risch.Jac.Padic.Dist W ∧ W.natDegree = d ∧ (∀ j, (Δ j).Hyp) ∧
      (∀ j, (Δ j).F = Risch.Jac.Padic.integ (Δ j).ω) ∧ (∀ j, (Δ j).Z = W ^ N) ∧ (∀ j, (Δ j).D = (X ^ d) ^ N) ∧
      (∀ j k, 1 ≤ k → Risch.Jac.Padic.res ((Δ j).D ^ k) ((Δ j).ω * (Δ j).B ^ k) = 0) ∧
      (∀ x : Fin d → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
        ∃ j, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ) (Δ j).ω * x k‖ = 1) ∧
      (W = X ^ d → E = d • Finsupp.single (.inl vA) 1) := by
  have hxAn : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have han : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1 := fun i => (hR.isInt_iff _).1 (ha i)
  have hbn : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hbint i j)
  obtain ⟨ε₀, ι₀, -, hidem, hredε, -, -, hι, -⟩ := tubeA_C R σ hR hA hgood xA hxAn a han ε θ η hε hsep
  obtain ⟨W, S, hWd, hWdeg, hCS, hdvd, hsmall, hEA⟩ := step5_C C hA R σ hR hgood xA hxA hxAn a hPA han vA hvA ε hε
    θ θO hθO η hsep ε₀ hidem hredε ι₀ hι E hE0 hEaff d hd hix hiθ N hN φ hφ c₀ hc₀ b hb hbn cbar hcbar hred
  obtain ⟨hU, hUinv, G₁, hUU, hSU, hG₁⟩ := Risch.G5.unit_split S W hWd N hdvd hsmall
  have hNd : 1 ≤ N * d := Nat.mul_le_mul hN hd
  set rows := holoIdxC C.n δ
  set ω : Fin rows.length → PowerSeries ℚ_[R.p] := fun j => omegaC R σ hR hA hgood xA hxAn ε₀ rows[j]
  have hωint : ∀ j, Risch.G5.IntPS (ω j) := fun j => Risch.G5.intPS_map _
  set Δ : Fin rows.length → Risch.Jac.Padic.Disc R.p := fun j => Risch.G5.disc5 (ω j) W N hU hUinv G₁
  refine ⟨W, Δ, Risch.G5.dist_of_isDist hWd, hWdeg,
    fun j => Risch.G5.disc5_hyp (ω j) (hωint j) W hWd N S hU hUinv G₁ hUU hSU hG₁, fun j => rfl, fun j => rfl,
    fun j => by show (X ^ W.natDegree) ^ N = _; rw [hWdeg], ?_, ?_, hEA⟩
  · -- the residues (step 6)
    intro j k hk
    have hSint : Risch.G5.IntPS (PowerSeries.map (algebraMap ℤ_[R.p] ℚ_[R.p]) S) := Risch.G5.intPS_map S
    have hlift : Risch.G5.liftZ _ hSint = S := Risch.G5.map_ι_injective (by rw [Risch.G5.map_liftZ])
    refine Risch.G5.res5 (ω j) W N (N * d) (by rw [hWdeg]) hNd hU hUinv G₁ _ hSint (by rw [hlift]; exact hG₁) k hk ?_
    exact step6_C R σ hR hA hgood xA hxAn a hPA han hD vA hvA ε hε ε₀ hidem hredε ι₀ hι E hE0 hEaff d N hNd φ hφ
      c₀ hc₀ b hb hbn cbar hcbar S hCS rows[j] (List.getElem_mem _) k hk
  · -- the rank (HC9 through U1 and Lemma C9)
    intro x hx hxu
    exact rank_omega R σ hR hA hgood xA hxAn a hPA han hD ε hε ε₀ hidem hredε ι₀ hι d hd L hL x hx hxu

end Risch.GC.C5b.OverK
