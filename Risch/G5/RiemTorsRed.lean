import Risch.G5.RiemTors
import Risch.G5.RedGood
import Risch.G5.RedDeg

/-!
# G5c milestone 3 (C3): E-S5, `red(D)` is torsion on `C̄`

ADR 0038 amendment E, E-S5 `redDiv_torsion` (signed off 2026-11-19, v2). `torsion_of_frob` over
`K = 𝓀[𝕂]` as an `F_p`-algebra (the local `zmodK.toAlgebra`), for `F̄ = (zLift f).map red` with
`F̄ = redPoly f`:
* `f̄` is separable (the reduced Bézout identity) and `deg f̄ = deg f` (`natDegree_redPoly_eq`);
* `red D` lies on `C̄` (`redPt_onCurve`: reductions of points of `C` are on `C̄`);
* `deg red D = 0` (D-S3c `redDiv_deg` and `hdeg`); `red D` is Frobenius-stable (E-S4);
* its affine support is algebraic over `F_p` (`ptsRed_witnessed`: the points are `(ᾱ(t), Ȳ₀(t))`
  for roots `t` of `μ̄`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma rd_zero : Risch.JacK.rd (0 : 𝕂) = 0 := by
  rw [show (0 : 𝕂) = ((0 : 𝒪[𝕂]) : 𝕂) from rfl, Risch.JacK.rd_coe, map_zero]

/-- `deg f̄ = deg f` for a `p`-integral `f` with a `p`-unit leading coefficient. -/
lemma natDegree_redPoly_eq (P : ℚ[X]) (hlc : pUnit p (P.coeff P.natDegree) = true) :
    (redPoly (p := p) P).natDegree = P.natDegree := by
  refine le_antisymm ?_ (natDegree_redPoly_ge P hlc)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [redPoly, Risch.JacK.coeff_redP, toKK, coeff_map, coeff_eq_zero_of_natDegree_lt hk, map_zero,
    rd_zero]

/-- **Reductions of points of `C` lie on `C̄`.** -/
lemma redPt_onCurve (n : ℕ) (hn : 0 < n) (P : ℚ[X]) (hP : QInt p P) (Q : PtK 𝕂)
    (hQ : onCurveK n (toKK (p := p) P) Q) : onCurveK n (redPoly (p := p) P) (redPt Q) := by
  rcases Q with _ | ⟨ξ, η⟩
  · trivial
  · by_cases hξ : ‖ξ‖ ≤ 1
    · rw [redPt_int ξ η hξ]
      have hint := intPoly_toKK (p := p) P hP
      have hev : ‖(toKK (p := p) P).eval ξ‖ ≤ 1 := Risch.JacK.norm_eval_le_one hint hξ
      have hη : ‖η‖ ≤ 1 := by
        by_contra h
        push Not at h
        have : 1 < ‖η ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ h hn.ne'
        rw [show η ^ n = (toKK (p := p) P).eval ξ from hQ] at this
        exact absurd hev (not_le.2 this)
      show (Risch.JacK.rd η) ^ n = (redPoly (p := p) P).eval (Risch.JacK.rd ξ)
      rw [← Risch.JacK.rd_pow hη, show η ^ n = (toKK (p := p) P).eval ξ from hQ,
        Risch.JacK.rd_eval hint hξ]
      rfl
    · rw [redPt_big ξ η (not_le.1 hξ)]
      trivial

section Support

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)

lemma exists_ptsRed_ne (D : Divisor C) (Q : PtK 𝓀[𝕂]) (h : redDiv (p := p) C f D Q ≠ 0) :
    ∃ v, D v ≠ 0 ∧ ptsRed (p := p) C f v Q ≠ 0 := by
  classical
  rw [redDiv_apply C f D Q D.support subset_rfl] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, Finsupp.mem_support_iff.1 hv, right_ne_zero_of_mul hne⟩

/-- The support of `ptsRed v` lies on `C̄`. -/
lemma ptsRed_onCurve (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hfi : QInt p (CPolynomial.toPoly f)) (v : Place C)
    (Q : PtK 𝓀[𝕂]) (h : ptsRed (p := p) C f v Q ≠ 0) :
    onCurveK C.n (redPoly (p := p) (CPolynomial.toPoly f)) Q := by
  classical
  have hfin := overPl_finite (p := p) C hf gw hgw v
  rw [ptsRed_apply C f v hfin Q] at h
  have hne : (hfin.toFinset.filter fun P => redPt P = Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; rw [h0, Finset.card_empty, Nat.cast_zero] at h; exact h rfl
  obtain ⟨P, hP⟩ := hne
  obtain ⟨hP1, rfl⟩ := Finset.mem_filter.1 hP
  have hon := overPl_onCurve C v P (hfin.mem_toFinset.1 hP1)
  exact redPt_onCurve C.n (by have := two_le_n_of_superF hf; omega) _ hfi P hon

end Support

section Alg

/-- `F_p` acting on `𝓀[𝕂]` through `zmodK` (proof-internal, local to this section). -/
noncomputable local instance zmodAlg : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

lemma algebraMap_zmodAlg : algebraMap (ZMod p) 𝓀[𝕂] = Risch.JacK.zmodK := rfl

/-- `P̄ = G.map zmodK` with `G` over `F_p`. -/
lemma redPoly_eq_map (P : ℚ[X]) (h : QInt p P) :
    ((zLift P h).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).map (algebraMap (ZMod p) 𝓀[𝕂]) =
      redPoly (p := p) P := (redPoly_zLift P h).symm

lemma isIntegral_of_mem_roots_red (P : ℚ[X]) (h : QInt p P) (t : 𝓀[𝕂])
    (ht : t ∈ (redPoly (p := p) P).roots) : IsIntegral (ZMod p) t := by
  have hne : redPoly (p := p) P ≠ 0 := fun h0 => by
    rw [h0, roots_zero] at ht; exact Multiset.notMem_zero _ ht
  have hG := redPoly_eq_map P h
  have hG0 : (zLift P h).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ≠ 0 := fun h0 =>
    hne (by rw [← hG, h0, Polynomial.map_zero])
  refine IsAlgebraic.isIntegral ⟨_, hG0, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hG]
  exact (mem_roots hne).1 ht

lemma isIntegral_eval_red (P : ℚ[X]) (h : QInt p P) (t : 𝓀[𝕂]) (ht : IsIntegral (ZMod p) t) :
    IsIntegral (ZMod p) ((redPoly (p := p) P).eval t) := by
  rw [← redPoly_eq_map P h, eval_map, ← aeval_def]
  have := (aeval (⟨t, ht⟩ : integralClosure (ZMod p) 𝓀[𝕂])
    ((zLift P h).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p))).2
  rw [Polynomial.aeval_subalgebra_coe] at this
  exact (mem_integralClosure_iff (ZMod p) 𝓀[𝕂]).1 this

/-- **The affine support of `red D` is algebraic over `F_p`.** -/
lemma redDiv_alg_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : SuppFacts C B mc Bi mci s)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (ξ η : 𝓀[𝕂])
    (h : redDiv (p := p) C f D (some (ξ, η)) ≠ 0) :
    IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η := by
  classical
  obtain ⟨v, hv, hne⟩ := exists_ptsRed_ne C f D _ h
  rcases v with v | w
  · have hne' : wdivFun C s m (.inl v) ≠ 0 := by rw [← hD]; exact hv
    have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal := by
      by_contra hno
      push Not at hno
      exact hne' (wdivFun_inl_zero C v fun fw hfw w hw hP => hno fw hfw w hw hP)
    obtain ⟨fw, hfw, w, hw, hP⟩ := hex
    obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w hw
    rw [ptsRed_witnessed_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi] at hne
    have hmem := Multiset.count_ne_zero.1 (by exact_mod_cast hne)
    obtain ⟨t, ht, he⟩ := Multiset.mem_map.1 hmem
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    have hti := isIntegral_of_mem_roots_red _ (qInt_toPoly _ hμi) t ht
    rw [← he.1, ← he.2]
    exact ⟨isIntegral_eval_red _ (qInt_toPoly _ hαi) t hti, isIntegral_eval_red _ (qInt_toPoly _ hyi) t hti⟩
  · rw [ptsRed_inr C f w] at hne
    simp at hne

lemma redDiv_alg (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (ξ η : 𝓀[𝕂])
    (h : redDiv (p := p) C f D (some (ξ, η)) ≠ 0) :
    IsIntegral (ZMod p) ξ ∧ IsIntegral (ZMod p) η := by
  classical
  apply redDiv_alg_of (hs := checkSupp_facts C hs) <;> assumption

/-- **E-S5 (C3), `red(D)` is torsion on `C̄`.** (Signed off, ADR 0038 amendment E v2.) -/
theorem redDiv_torsion (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (hdeg : degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    ∃ N : ℕ, 1 ≤ N ∧
      LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0 := by
  classical
  obtain ⟨hmod, hfp, hsp, htp, hlc, hgw⟩ := goodRed5_unpack hp
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  have hnK : (C.n : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hfi := qInt_toPoly (p := p) f hfp
  set F' : (ZMod p)[X] := (zLift (CPolynomial.toPoly f) hfi).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have hF' : F'.map (algebraMap (ZMod p) 𝓀[𝕂]) = redPoly (p := p) (CPolynomial.toPoly f) :=
    redPoly_eq_map _ hfi
  -- `f̄` separable
  have hsep : (redPoly (p := p) (CPolynomial.toPoly f)).Separable := by
    have hsi := qInt_toPoly (p := p) gw.s hsp
    have hti := qInt_toPoly (p := p) gw.t htp
    have hB := congrArg (redPoly (p := p)) (bezout_toPoly hgw)
    rw [redPoly_add (qInt_mul hsi hfi) (qInt_mul hti (qInt_derivative hfi)), redPoly_mul hsi hfi,
      redPoly_mul hti (qInt_derivative hfi), redPoly_derivative hfi, redPoly_one] at hB
    exact ⟨_, _, hB⟩
  -- `deg F' = deg f`
  have hlc' : pUnit p ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F'.natDegree = f.natDegree := by
    have h1 : (F'.map (algebraMap (ZMod p) 𝓀[𝕂])).natDegree = F'.natDegree := natDegree_map _
    rw [hF', natDegree_redPoly_eq _ hlc', ← CPolynomial.natDegree_toPoly] at h1
    exact h1.symm
  have hgcd' : Nat.gcd C.n F'.natDegree = 1 := by rw [hdF]; exact hgcd
  have hDc : ∀ Q, redDiv (p := p) C f D Q ≠ 0 →
      onCurveK C.n (F'.map (algebraMap (ZMod p) 𝓀[𝕂])) Q := by
    intro Q hQ
    rw [hF']
    obtain ⟨v, -, hne⟩ := exists_ptsRed_ne C f D Q hQ
    exact ptsRed_onCurve C f hf gw hgw hfi v Q hne
  have hdeg0 : degK (redDiv (p := p) C f D) = 0 := by
    rw [redDiv_deg C f hf gw hgw hgcd B mc Bi mci s m hs hm D hD, hdeg]
  have hfrob := redDiv_frob C f hf gw hp hgcd B mc Bi mci s m hs hm hint D hD
  obtain ⟨N, hN, hlin⟩ := torsion_of_frob p C.n hn hnK F' (by rw [hF']; exact hsep) hgcd'
    (redDiv (p := p) C f D) hDc hdeg0 hfrob
    (redDiv_alg C f hf gw hgw B mc Bi mci s m hs hint D hD)
  rw [hF'] at hlin
  exact ⟨N, hN, hlin⟩

end Alg

end Risch.G5
