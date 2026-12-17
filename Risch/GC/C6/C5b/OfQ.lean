import Risch.GC.C6.C5b.Steps
import Risch.GC.C5b.Steps
import Risch.K0.G5Compat

/-!
# ADR 0065 C6b-P2: `ckPrime_ofK`, C5b's Theorem CK′ re-derived from `ckPrime_K` at `K = ℚ`

`ckPrime_ofK`'s statement is `ckPrime`'s text exactly (ADR 0065 §23.3; pinned by `type_of%` `rfl` in
`Test/Adr65Statements.lean`). Its proof is `ckPrime_K` at `K = ℚ`:
* `goodRedC R.p` gives `goodRedCK R` (`goodRedCK_ofRealizes`: over `ℚ` the embedding `σ` is `algebraMap`, so `R.isInt`
  and `R.res` agree with K0's `Rp R.p` on `ℚ`, and C6-7a's `redRatK_Rp` applies);
* the `K`-definitions at `K = ℚ` are C5b's, by unfolding (`rfl`).
-/

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.GC.K (DegOnePrime pIntK leftInvPK)
open Risch.AlgC.M4 (CheckI normCoord xOC)

namespace Risch.GC.C5b.OverK

local notation "tp" => CPolynomial.toPoly

/-- At `K = ℚ`, `redRatK R` is C5's `redRat R.p` for every `R` that realizes an embedding. -/
lemma redRatK_ofRealizes (R : DegOnePrime ℚ) [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]} (hR : R.Realizes σ) (r : ℚ) :
    Risch.GC.C6.redRatK R r = Risch.GC.C5.redRat R.p r := by
  haveI : Fact (Risch.K0.G5C.Rp R.p).p.Prime := ‹Fact R.p.Prime›
  have h0 := Risch.K0.G5C.realizes_alg (p := R.p)
  have hσ : σ = algebraMap ℚ ℚ_[R.p] := Subsingleton.elim _ _
  subst hσ
  rw [← Risch.GC.C6.redRatK_Rp R.p r]
  unfold Risch.GC.C6.redRatK
  have hi : R.isInt r = (Risch.K0.G5C.Rp R.p).isInt r :=
    Bool.eq_iff_iff.2 ((hR.isInt_iff r).trans (h0.isInt_iff r).symm)
  rw [hi]
  split_ifs with h
  · have hn := (h0.isInt_iff r).1 h
    exact congrArg some ((hR.res_eq r hn).symm.trans (h0.res_eq r hn))
  · rfl

/-- At `K = ℚ`, `goodRedCK R` is C5a's `goodRedC R.p` for every `R` that realizes an embedding. -/
theorem goodRedCK_ofRealizes (R : DegOnePrime ℚ) [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]} (hR : R.Realizes σ)
    (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ) (Bi : OrderBasis ℚ) (mci : MaxCert ℚ) (δ : List ℤ) :
    Risch.GC.C6.goodRedCK R C B mc Bi mci δ = Risch.GC.C5.goodRedC R.p C B mc Bi mci δ := by
  open Risch.GC.C6 in
  have hf : redRatK R = Risch.GC.C5.redRat R.p := funext (redRatK_ofRealizes R hR)
  open Risch.GC.C6 in
  have hP : redPK R = Risch.GC.C5.redP R.p := by
    funext a; simp only [redPK, Risch.GC.C5.redP, hf]
  open Risch.GC.C6 in
  have hL : redLK R = Risch.GC.C5.redL R.p := by
    funext l; simp only [redLK, Risch.GC.C5.redL, hP]
  open Risch.GC.C6 in
  have hM : redMK R = Risch.GC.C5.redM R.p := by
    funext m; simp only [redMK, Risch.GC.C5.redM, hL]
  open Risch.GC.C6 in
  have hM3 : redM3K R = Risch.GC.C5.redM3 R.p := by
    funext m; simp only [redM3K, Risch.GC.C5.redM3, hM]
  open Risch.GC.C6 in
  have hC : redCK R C = Risch.GC.C5.redC R.p C := by simp only [redCK, Risch.GC.C5.redC, hL]
  open Risch.GC.C6 in
  have hB : ∀ B : OrderBasis ℚ, redBK R B = Risch.GC.C5.redB R.p B := fun B => by
    simp only [redBK, Risch.GC.C5.redB, hL, hM]
  open Risch.GC.C6 in
  have hMC : ∀ c : MaxCert ℚ, redMCK R c = Risch.GC.C5.redMC R.p c := fun c => by
    simp only [redMCK, Risch.GC.C5.redMC, hL, hM, hM3, hP]
  simp only [Risch.GC.C6.goodRedCK, Risch.GC.C5.goodRedC, hC, hB, hMC]
  generalize Risch.GC.C5.redC R.p C = a1
  generalize Risch.GC.C5.redB R.p B = a2
  generalize Risch.GC.C5.redMC R.p mc = a3
  generalize Risch.GC.C5.redB R.p Bi = a4
  generalize Risch.GC.C5.redMC R.p mci = a5
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl

open Risch.GC.C5b in
/-- **C6b-P2.** C5b's Theorem CK′ (`ckPrime`'s text exactly), from `ckPrime_K` at `K = ℚ`. -/
theorem ckPrime_ofK (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by
  have hgood' : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true := (goodRedCK_ofRealizes R hR C B mc Bi mci δ).trans hgood
  -- `IsPlaceA` reads `algebraMap ℚ (FF C)` through ℚ's own algebra instance; both are `Rat.cast` (`eq_ratCast`)
  have hvA' : IsPlaceAK C B vA xA a := by
    obtain ⟨h1, h2⟩ := hvA
    refine ⟨h1, fun i z hz => h2 i z ?_⟩
    rw [hz, eq_ratCast (algebraMap ℚ (FF C))]
    congr 1
    apply eq_ratCast
  exact ckPrime_K C hn hl hA R σ hR hp2 hgood' xA a hPA hxA ha hD vA hvA' ε hε E hE0 hEaff d hd θ θO hθO η hsep hix hiθ
    hDA L hL N hN

end Risch.GC.C5b.OverK
