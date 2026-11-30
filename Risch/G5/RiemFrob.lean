import Risch.G5.RiemDefs
import Risch.G5.RedCard
import Risch.G5.RedInt
import Risch.G5.NilDisc
import Risch.G5.PsiReg
import Risch.JacK.UnramLift

/-!
# G5c milestone 3 (C3b): `red(D)` is Frobenius-stable (E-S4)

ADR 0038 amendment E, E-S4 (signed off 2026-11-19, v2). For `D` on a checked support whose finite
witnesses are `p`-integral, at a good prime, `red(D)` takes the same value at `P̄` and at its
Frobenius image.

* `count_frob` (generic): over an algebraically closed field of characteristic `p`, for `μ`, `a`, `y`
  with coefficients fixed by Frobenius, the multiset `{(a(t), y(t)) : t a root of μ}` has the same
  multiplicity at `Frob Q` as at `Q` (Frobenius permutes the roots of `μ`, and commutes with `a`, `y`).
* `redPoly_frob`: the reduction of a `p`-integral `P ∈ ℚ[x]` has coefficients in `F_p`.
* `ptsRed_witnessed`: at a witnessed finite place, the reduction of its points is that multiset for
  `μ̄`, `ᾱ`, `Ȳ₀` (the L-1 point description `overPl_iff_root`; the roots of `μ` are integral, and
  reduce to the roots of `μ̄` with multiplicity: `redP_eq_finRed`).
* `ptsRed_inr`: the infinite place reduces to `∞̄`.

No automorphism of `𝕂` is used (E-T2 does not fire).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued

section FrobGeneric

variable {k : Type*} [Field k] (p : ℕ) [ExpChar k p]

lemma frobPt_injective : Function.Injective (frobPt (K := k) p) := by
  rintro (_ | ⟨a, b⟩) (_ | ⟨c, d⟩) h
  · rfl
  · exact absurd h (by simp [frobPt])
  · exact absurd h (by simp [frobPt])
  · simp only [frobPt, Option.some.injEq, Prod.mk.injEq] at h
    rw [frobenius_inj k p h.1, frobenius_inj k p h.2]

lemma eval_frob_of_fixed (q : k[X]) (hq : q.map (frobenius k p) = q) (t : k) :
    q.eval (frobenius k p t) = frobenius k p (q.eval t) := by
  conv_lhs => rw [← hq]
  rw [eval_map, eval₂_at_apply]

open Classical in
/-- **Frobenius permutes the points `(a(t), y(t))` over the roots of `μ`** (coefficients fixed by
Frobenius). -/
lemma count_frob [IsAlgClosed k] (μ a y : k[X]) (hμ : μ.map (frobenius k p) = μ)
    (ha : a.map (frobenius k p) = a) (hy : y.map (frobenius k p) = y) (Q : PtK k) :
    (μ.roots.map fun t => (some (a.eval t, y.eval t) : PtK k)).count (frobPt p Q) =
      (μ.roots.map fun t => (some (a.eval t, y.eval t) : PtK k)).count Q := by
  have hr : μ.roots.map (frobenius k p) = μ.roots := by
    have := (IsAlgClosed.splits μ).roots_map (frobenius k p)
    rw [hμ] at this
    exact this.symm
  have hc : (fun t => (some (a.eval t, y.eval t) : PtK k)) ∘ (frobenius k p) =
      frobPt p ∘ (fun t => (some (a.eval t, y.eval t) : PtK k)) := by
    funext t
    simp only [Function.comp, frobPt, eval_frob_of_fixed p a ha, eval_frob_of_fixed p y hy]
  conv_lhs => rw [← hr, Multiset.map_map, hc, ← Multiset.map_map]
  exact Multiset.count_map_eq_count' _ _ (frobPt_injective p) Q

end FrobGeneric

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- The reduction of a `p`-integral polynomial over `ℚ` has coefficients in `F_p`. -/
lemma redPoly_frob (P : ℚ[X]) (h : QInt p P) :
    (redPoly (p := p) P).map (frobenius 𝓀[𝕂] p) = redPoly (p := p) P := by
  rw [redPoly_zLift P h, Polynomial.map_map]
  congr 1
  ext a
  rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card]

section Witnessed

open Classical in
/-- **The reduction of the points over a witnessed finite place** (`p`-integral witness): the
multiset `{(ᾱ(t), Ȳ₀(t)) : t a root of μ̄}`. -/
lemma ptsRed_witnessed_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal)
    (hμi : polyInt p w.μ = true) (hαi : polyInt p w.α = true) (hyi : polyInt p (lget w.ys 0) = true)
    (Q : PtK 𝓀[𝕂]) :
    ptsRed (p := p) C f (.inl v) Q =
      (((redPoly (p := p) (CPolynomial.toPoly w.μ)).roots.map fun t =>
        (some ((redPoly (p := p) (CPolynomial.toPoly w.α)).eval t,
          (redPoly (p := p) (CPolynomial.toPoly (lget w.ys 0))).eval t) : PtK 𝓀[𝕂])).count Q : ℤ) := by
  set R := ((CPolynomial.toPoly w.μ).map (algebraMap ℚ 𝕂)).roots.toFinset
  set pt : 𝕂 → PtK 𝕂 := fun θ =>
    some (aeval θ (CPolynomial.toPoly w.α), aeval θ (CPolynomial.toPoly (lget w.ys 0)))
  set φ : 𝓀[𝕂] → PtK 𝓀[𝕂] := fun t =>
    some ((redPoly (p := p) (CPolynomial.toPoly w.α)).eval t,
      (redPoly (p := p) (CPolynomial.toPoly (lget w.ys 0))).eval t)
  have hfins := hs.fibs
  have pc := placeCheck_of ((checkFibre_spec (hfins fw hfw)).1 w hw)
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  set μK := (CPolynomial.toPoly w.μ).map (algebraMap ℚ 𝕂) with hμKdef
  have hμK : μK ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hμirr.ne_zero
  have hmemR : ∀ θ, θ ∈ R ↔ aeval θ (CPolynomial.toPoly w.μ) = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμK, IsRoot, eval_map, ← aeval_def]
  have hset : {P : PtK 𝕂 | OverPl (p := p) C f (.inl v) P} = ↑(R.image pt) := by
    ext P
    rw [Set.mem_setOf_eq, overPl_iff_root_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv,
      Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).2 hθ, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, (hmemR θ).1 hθ, rfl⟩
  have hinj : Set.InjOn pt ↑R := by
    intro θ₁ h₁ θ₂ h₂ h
    simp only [pt, Option.some.injEq, Prod.mk.injEq] at h
    exact pt_root_injective_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv θ₁ θ₂
      ((hmemR θ₁).1 h₁) ((hmemR θ₂).1 h₂) h.1 h.2
  have hfin : {P : PtK 𝕂 | OverPl (p := p) C f (.inl v) P}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  have hT : hfin.toFinset = R.image pt := by
    ext P
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, ← hset]
  -- the roots are integral, and reduce through `φ`
  have hθint : ∀ θ ∈ R, ‖θ‖ ≤ 1 := fun θ hθ =>
    norm_le_one_of_root w.μ hμm hμi θ ((hmemR θ).1 hθ)
  have hred : ∀ θ ∈ R, redPt (pt θ) = φ (Risch.JacK.rd θ) := by
    intro θ hθ
    have h1 := hθint θ hθ
    simp only [pt, φ]
    rw [redPt_int _ _ (norm_aeval_le_one w.α hαi θ h1), aeval_eq_toKK, aeval_eq_toKK,
      Risch.JacK.rd_eval (intPoly_toKK _ (qInt_toPoly w.α hαi)) h1,
      Risch.JacK.rd_eval (intPoly_toKK _ (qInt_toPoly _ hyi)) h1]
    rfl
  -- the reduction of the roots of `μ` is the roots of `μ̄`
  have hroots : (redPoly (p := p) (CPolynomial.toPoly w.μ)).roots = μK.roots.map Risch.JacK.rd := by
    have hmK : μK.Monic := hμm.map _
    have hiK : Risch.JacK.IntPoly μK := intPoly_toKK _ (qInt_toPoly w.μ hμi)
    rw [show redPoly (p := p) (CPolynomial.toPoly w.μ) = Risch.JacK.redP μK from rfl,
      Risch.JacK.Unram.redP_eq_finRed hmK hiK, Risch.JacK.finRed_roots, Risch.JacK.finRoots,
      Multiset.filter_eq_self.2]
    intro θ hθ
    exact hθint θ (Multiset.mem_toFinset.2 hθ)
  rw [ptsRed_apply C f _ hfin Q, hT, Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
    hroots, Multiset.map_map, Multiset.count_map]
  congr 1
  have hRv : R.val = μK.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots (hμirr.separable.map))]
  rw [Finset.card_def, Finset.filter_val, hRv]
  congr 1
  refine Multiset.filter_congr fun θ hθ => ?_
  rw [Function.comp_apply, hred θ (Multiset.mem_toFinset.2 hθ), eq_comm]

open Classical in
lemma ptsRed_witnessed (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal)
    (hμi : polyInt p w.μ = true) (hαi : polyInt p w.α = true) (hyi : polyInt p (lget w.ys 0) = true)
    (Q : PtK 𝓀[𝕂]) :
    ptsRed (p := p) C f (.inl v) Q =
      (((redPoly (p := p) (CPolynomial.toPoly w.μ)).roots.map fun t =>
        (some ((redPoly (p := p) (CPolynomial.toPoly w.α)).eval t,
          (redPoly (p := p) (CPolynomial.toPoly (lget w.ys 0))).eval t) : PtK 𝓀[𝕂])).count Q : ℤ) := by
  classical
  apply ptsRed_witnessed_of (hs := checkSupp_facts C hs) <;> assumption

open Classical in
/-- The infinite place reduces to `∞̄`. -/
lemma ptsRed_inr (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (w : InfPlace C)
    (Q : PtK 𝓀[𝕂]) :
    ptsRed (p := p) C f (.inr w) Q = if Q = none then 1 else 0 := by
  have hset : {P : PtK 𝕂 | OverPl (p := p) C f (.inr w) P} = {none} := by
    ext P; rcases P with _ | ⟨ξ, η⟩ <;> simp [OverPl]
  have hfin : {P : PtK 𝕂 | OverPl (p := p) C f (.inr w) P}.Finite := by
    rw [hset]; exact Set.finite_singleton _
  have hT : hfin.toFinset = {none} := by
    ext P; rw [Set.Finite.mem_toFinset, hset]; simp
  rw [ptsRed_apply C f _ hfin Q, hT, Finset.filter_singleton]
  by_cases hQ : Q = none
  · subst hQ; simp [redPt]
  · simp [redPt, Ne.symm hQ, hQ]

end Witnessed

/-- **E-S4 (C3b), `red(D)` is Frobenius-stable.** (Signed off, ADR 0038 amendment E v2.) -/
theorem redDiv_frob_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : SuppFacts C B mc Bi mci s) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (P : PtK 𝓀[𝕂]) :
    redDiv (p := p) C f D (frobPt p P) = redDiv (p := p) C f D P := by
  classical
  have hgw := bezout_of_goodRed5 hp
  rw [redDiv_apply C f D _ D.support subset_rfl, redDiv_apply C f D _ D.support subset_rfl]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  rcases v with v | w
  · have hne : wdivFun C s m (.inl v) ≠ 0 := by rw [← hD]; exact Finsupp.mem_support_iff.1 hv
    have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v.asIdeal := by
      by_contra hno
      push Not at hno
      exact hne (wdivFun_inl_zero C v fun fw hfw w hw hP => hno fw hfw w hw hP)
    obtain ⟨fw, hfw, w, hw, hP⟩ := hex
    obtain ⟨hμi, hαi, hyi⟩ := hint fw hfw w hw
    rw [ptsRed_witnessed_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi,
      ptsRed_witnessed_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi]
    exact_mod_cast count_frob p _ _ _ (redPoly_frob _ (qInt_toPoly _ hμi))
      (redPoly_frob _ (qInt_toPoly _ hαi)) (redPoly_frob _ (qInt_toPoly _ hyi)) P
  · rw [ptsRed_inr C f w, ptsRed_inr C f w]
    rcases P with _ | ⟨ξ, η⟩ <;> simp [frobPt]

theorem redDiv_frob (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (P : PtK 𝓀[𝕂]) :
    redDiv (p := p) C f D (frobPt p P) = redDiv (p := p) C f D P := by
  classical
  apply redDiv_frob_of (hs := checkSupp_facts C hs) <;> assumption

end Risch.G5
