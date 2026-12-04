import Risch.G5.RiemFrob
import Risch.AlgC.M3.InfCount3
import Risch.AlgC.M3.BridgeQ3

/-!
# ADR 0060 stage S4: E-S4 on the K1 model (`redDiv_frob_of3`)

`red(D)` takes the same value at `P̄` and at its Frobenius image, on `PtK3`:
* finite places: milestone 2's description (`ptsRed_witnessed_of`): with `p`-integral witnesses the
  points are integral, so they reduce to affine points `(ᾱ(t), Ȳ₀(t))`, `t` a root of `μ̄`;
* places at infinity (new): the points over `w₀` are `.inr u`, `u` the roots of `q`, the minimal
  polynomial of `z̄₀` in `OC/w₀` (`overInf_iff_minpoly`); `q ∣ Yᵍ − lc f` with `lc f` a `p`-unit, so the
  roots have norm `1`, `q` is `p`-integral, and the reductions are the roots of `q̄ ∈ 𝔽_p[X]`, which
  Frobenius permutes.
No automorphism of `𝕂` is used.
-/

namespace Risch.AlgC.M3

open Polynomial Risch.GC CompPoly IsDedekindDomain Valued Risch.G5

section FrobGeneric

variable {k : Type*} [Field k] (p : ℕ) [ExpChar k p]

lemma frobPt3_injective : Function.Injective (frobPt3 (K := k) p) := by
  rintro (⟨a, b⟩ | u) (⟨c, d⟩ | v) h
  · simp only [frobPt3, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [frobenius_inj k p h.1, frobenius_inj k p h.2]
  · exact absurd h (by simp [frobPt3])
  · exact absurd h (by simp [frobPt3])
  · simp only [frobPt3, Sum.inr.injEq] at h
    rw [frobenius_inj k p h]

open Classical in
lemma count_frob3_inl [IsAlgClosed k] (μ a y : k[X]) (hμ : μ.map (frobenius k p) = μ)
    (ha : a.map (frobenius k p) = a) (hy : y.map (frobenius k p) = y) (Q : PtK3 k) :
    (μ.roots.map fun t => (.inl (a.eval t, y.eval t) : PtK3 k)).count (frobPt3 p Q) =
      (μ.roots.map fun t => (.inl (a.eval t, y.eval t) : PtK3 k)).count Q := by
  have hr : μ.roots.map (frobenius k p) = μ.roots := by
    have := (IsAlgClosed.splits μ).roots_map (frobenius k p)
    rw [hμ] at this
    exact this.symm
  have hc : (fun t => (.inl (a.eval t, y.eval t) : PtK3 k)) ∘ (frobenius k p) =
      frobPt3 p ∘ (fun t => (.inl (a.eval t, y.eval t) : PtK3 k)) := by
    funext t
    simp only [Function.comp, frobPt3, eval_frob_of_fixed p a ha, eval_frob_of_fixed p y hy]
  conv_lhs => rw [← hr, Multiset.map_map, hc, ← Multiset.map_map]
  exact Multiset.count_map_eq_count' _ _ (frobPt3_injective p) Q

open Classical in
lemma count_frob3_inr [IsAlgClosed k] (μ : k[X]) (hμ : μ.map (frobenius k p) = μ) (Q : PtK3 k) :
    (μ.roots.map fun t => (.inr t : PtK3 k)).count (frobPt3 p Q) =
      (μ.roots.map fun t => (.inr t : PtK3 k)).count Q := by
  have hr : μ.roots.map (frobenius k p) = μ.roots := by
    have := (IsAlgClosed.splits μ).roots_map (frobenius k p)
    rw [hμ] at this
    exact this.symm
  have hc : (fun t => (.inr t : PtK3 k)) ∘ (frobenius k p) = frobPt3 p ∘ (fun t => (.inr t : PtK3 k)) := by
    funext t; rfl
  conv_lhs => rw [← hr, Multiset.map_map, hc, ← Multiset.map_map]
  exact Multiset.count_map_eq_count' _ _ (frobPt3_injective p) Q

end FrobGeneric

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- Integral polynomials are closed under products. -/
lemma intPoly_mul {G H : 𝕂[X]} (hG : Risch.JacK.IntPoly G) (hH : Risch.JacK.IntPoly H) :
    Risch.JacK.IntPoly (G * H) := fun k => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hG _) (norm_nonneg _) (hH _)

lemma intPoly_prod_X_sub_C (s : Multiset 𝕂) (hs : ∀ u ∈ s, ‖u‖ ≤ 1) :
    Risch.JacK.IntPoly (s.map fun u => X - C u).prod := by
  induction s using Multiset.induction_on with
  | empty => intro k; rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine intPoly_mul ?_ (ih fun u hu => hs u (Multiset.mem_cons_of_mem hu))
    intro k
    rw [coeff_sub, coeff_X, coeff_C]
    have ha := hs a (Multiset.mem_cons_self _ _)
    split_ifs with h1 h2 <;> try simp [ha]
    omega

open Classical in
lemma ptsRed3_apply (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (v : Place C)
    (hfin : {P : PtK3 𝕂 | OverPl3 (p := p) C f v P}.Finite) (Pb : PtK3 𝓀[𝕂]) :
    ptsRed3 (p := p) C f v Pb =
      ((hfin.toFinset.filter fun P => redPt3 C.n f.natDegree P = Pb).card : ℤ) := by
  rw [ptsRed3, dif_pos hfin, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

open Classical in
/-- **The reduction of the points over a witnessed finite place**, on `PtK3` (`p`-integral witness):
the multiset `{.inl (ᾱ(t), Ȳ₀(t)) : t a root of μ̄}`. -/
lemma ptsRed3_witnessed_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal)
    (hμi : polyInt p w.μ = true) (hαi : polyInt p w.α = true) (hyi : polyInt p (lget w.ys 0) = true)
    (Q : PtK3 𝓀[𝕂]) :
    ptsRed3 (p := p) C f (.inl v) Q =
      (((redPoly (p := p) (CPolynomial.toPoly w.μ)).roots.map fun t =>
        (.inl ((redPoly (p := p) (CPolynomial.toPoly w.α)).eval t,
          (redPoly (p := p) (CPolynomial.toPoly (lget w.ys 0))).eval t) : PtK3 𝓀[𝕂])).count Q : ℤ) := by
  set R := ((CPolynomial.toPoly w.μ).map (algebraMap ℚ 𝕂)).roots.toFinset
  set pt : 𝕂 → PtK3 𝕂 := fun θ =>
    .inl (aeval θ (CPolynomial.toPoly w.α), aeval θ (CPolynomial.toPoly (lget w.ys 0)))
  set φ : 𝓀[𝕂] → PtK3 𝓀[𝕂] := fun t =>
    .inl ((redPoly (p := p) (CPolynomial.toPoly w.α)).eval t,
      (redPoly (p := p) (CPolynomial.toPoly (lget w.ys 0))).eval t)
  have hfins := hs.fibs
  have pc := placeCheck_of ((checkFibre_spec (hfins fw hfw)).1 w hw)
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  have hμm : (CPolynomial.toPoly w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  set μK := (CPolynomial.toPoly w.μ).map (algebraMap ℚ 𝕂) with hμKdef
  have hμK : μK ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hμirr.ne_zero
  have hmemR : ∀ θ, θ ∈ R ↔ aeval θ (CPolynomial.toPoly w.μ) = 0 := fun θ => by
    rw [Multiset.mem_toFinset, mem_roots hμK, IsRoot, eval_map, ← aeval_def]
  have hset : {P : PtK3 𝕂 | OverPl3 (p := p) C f (.inl v) P} = ↑(R.image pt) := by
    ext P
    rw [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image]
    rcases P with x | u
    · change OverPl (p := p) C f (.inl v) (some x) ↔ _
      rw [overPl_iff_root_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv]
      constructor
      · rintro ⟨θ, hθ, hx⟩
        exact ⟨θ, (hmemR θ).2 hθ, by simp only [pt]; rw [Option.some.inj hx]⟩
      · rintro ⟨θ, hθ, hx⟩
        refine ⟨θ, (hmemR θ).1 hθ, ?_⟩
        simp only [pt, Sum.inl.injEq] at hx
        rw [hx]
    · constructor
      · intro h; exact absurd h (by simp [OverPl3])
      · rintro ⟨θ, -, h⟩; exact absurd h (by simp [pt])
  have hinj : Set.InjOn pt ↑R := by
    intro θ₁ h₁ θ₂ h₂ h
    simp only [pt, Sum.inl.injEq, Prod.mk.injEq] at h
    exact pt_root_injective_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hv θ₁ θ₂
      ((hmemR θ₁).1 h₁) ((hmemR θ₂).1 h₂) h.1 h.2
  have hfin : {P : PtK3 𝕂 | OverPl3 (p := p) C f (.inl v) P}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  have hT : hfin.toFinset = R.image pt := by
    ext P
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, ← hset]
  have hθint : ∀ θ ∈ R, ‖θ‖ ≤ 1 := fun θ hθ =>
    norm_le_one_of_root w.μ hμm hμi θ ((hmemR θ).1 hθ)
  have hred : ∀ θ ∈ R, redPt3 C.n f.natDegree (pt θ) = φ (Risch.JacK.rd θ) := by
    intro θ hθ
    have h1 := hθint θ hθ
    simp only [pt, φ, redPt3]
    rw [if_pos (norm_aeval_le_one w.α hαi θ h1), aeval_eq_toKK, aeval_eq_toKK,
      Risch.JacK.rd_eval (intPoly_toKK _ (qInt_toPoly w.α hαi)) h1,
      Risch.JacK.rd_eval (intPoly_toKK _ (qInt_toPoly _ hyi)) h1]
    rfl
  have hroots : (redPoly (p := p) (CPolynomial.toPoly w.μ)).roots = μK.roots.map Risch.JacK.rd := by
    have hmK : μK.Monic := hμm.map _
    have hiK : Risch.JacK.IntPoly μK := intPoly_toKK _ (qInt_toPoly w.μ hμi)
    rw [show redPoly (p := p) (CPolynomial.toPoly w.μ) = Risch.JacK.redP μK from rfl,
      Risch.JacK.Unram.redP_eq_finRed hmK hiK, Risch.JacK.finRed_roots, Risch.JacK.finRoots,
      Multiset.filter_eq_self.2]
    intro θ hθ
    exact hθint θ (Multiset.mem_toFinset.2 hθ)
  rw [ptsRed3_apply C f _ hfin Q, hT, Finset.filter_image,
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
/-- **The reduction of the points over a place at infinity** (K1): the multiset `{.inr t : t a root of
q̄}` for a `p`-integral `q ∈ ℚ[X]`. -/
lemma ptsRed3_inr (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (hlc : pUnit p (f.coeff f.natDegree) = true) (w : InfPlace C) :
    ∃ q : ℚ[X], QInt p q ∧ ∀ Q : PtK3 𝓀[𝕂],
      ptsRed3 (p := p) C f (.inr w) Q = (((redPoly (p := p) q).roots.map fun t => (.inr t : PtK3 𝓀[𝕂])).count Q : ℤ) := by
  have hfQ : Risch.GC.K.superF C = some f := hf
  obtain ⟨q, hqm, hqirr, hqR, hiff⟩ := overInf_iff_minpoly (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) hfQ w
  have hiff' : ∀ u : 𝕂, OverPl3 (p := p) C f (.inr w) (.inr u) ↔ q.eval₂ (algebraMap ℚ 𝕂) u = 0 := by
    intro u
    have := (overPlσ3_iff C f (.inr w) (.inr u)).symm.trans (hiff u)
    rwa [Risch.K0.G5C.embσ_alg] at this
  set qK := q.map (algebraMap ℚ 𝕂) with hqK
  have hqK0 : qK ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ 𝕂).injective).2 hqirr.ne_zero
  have hmem : ∀ u, u ∈ qK.roots ↔ q.eval₂ (algebraMap ℚ 𝕂) u = 0 := fun u => by
    rw [mem_roots hqK0, IsRoot, eval_map]
  have hlc1 : ‖algebraMap ℚ 𝕂 (CPolynomial.toPoly f).leadingCoeff‖ = 1 := by
    rw [Polynomial.leadingCoeff, ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]
    exact norm_eq_one_of_pUnit _ hlc
  obtain ⟨hg, -⟩ := Risch.AlgC.M3.infK_arith hfQ
  have hunit : ∀ u ∈ qK.roots, ‖u‖ = 1 := by
    intro u hu
    obtain ⟨r, hr⟩ := hqR
    have h1 : (infDatumK1 C.n (CPolynomial.toPoly f)).R.eval₂ (algebraMap ℚ 𝕂) u = 0 := by
      rw [hr, eval₂_mul, (hmem u).1 hu, zero_mul]
    change (X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree -
      Polynomial.C (CPolynomial.toPoly f).leadingCoeff).eval₂ (algebraMap ℚ 𝕂) u = 0 at h1
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h1
    have h2 := congrArg norm h1
    rw [norm_pow, hlc1, ← CPolynomial.natDegree_toPoly] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) hg.ne').1 h2
  have hint : Risch.JacK.IntPoly qK := by
    have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hqm.map (algebraMap ℚ 𝕂))
      IsAlgClosed.card_roots_eq_natDegree
    rw [show qK = _ from hprod.symm]
    exact intPoly_prod_X_sub_C _ fun u hu => (hunit u hu).le
  have hQI : QInt p q := fun i => by
    have := hint i
    rw [hqK, coeff_map, show algebraMap ℚ 𝕂 (q.coeff i) = algebraMap ℚ_[p] 𝕂 ((q.coeff i : ℚ) : ℚ_[p]) by simp,
      norm_algebraMap'] at this
    exact this
  refine ⟨q, hQI, fun Q => ?_⟩
  set R := qK.roots.toFinset
  have hset : {P : PtK3 𝕂 | OverPl3 (p := p) C f (.inr w) P} = ↑(R.image (Sum.inr : 𝕂 → PtK3 𝕂)) := by
    ext P
    rw [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image]
    rcases P with x | u
    · constructor
      · intro h; exact absurd h (by simp [OverPl3])
      · rintro ⟨θ, -, h⟩; exact absurd h (by simp)
    · rw [hiff']
      constructor
      · intro h; exact ⟨u, Multiset.mem_toFinset.2 ((hmem u).2 h), rfl⟩
      · rintro ⟨θ, hθ, h⟩
        rw [← Sum.inr_injective h]
        exact (hmem θ).1 (Multiset.mem_toFinset.1 hθ)
  have hfin : {P : PtK3 𝕂 | OverPl3 (p := p) C f (.inr w) P}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  have hT : hfin.toFinset = R.image Sum.inr := by
    ext P
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, ← hset]
  have hroots : (redPoly (p := p) q).roots = qK.roots.map Risch.JacK.rd := by
    rw [show redPoly (p := p) q = Risch.JacK.redP qK from rfl,
      Risch.JacK.Unram.redP_eq_finRed (hqm.map _) hint, Risch.JacK.finRed_roots, Risch.JacK.finRoots,
      Multiset.filter_eq_self.2]
    intro θ hθ
    exact (hunit θ hθ).le
  rw [ptsRed3_apply C f _ hfin Q, hT, Finset.filter_image,
    Finset.card_image_of_injective _ Sum.inr_injective, hroots, Multiset.map_map, Multiset.count_map]
  congr 1
  have hRv : R.val = qK.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots (hqirr.separable.map))]
  rw [Finset.card_def, Finset.filter_val, hRv]
  congr 1
  refine Multiset.filter_congr fun θ hθ => ?_
  simp only [Function.comp_apply, redPt3]
  exact eq_comm

lemma redDiv3_apply (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D : Divisor C) (Pb : PtK3 𝓀[𝕂])
    (U : Finset (Place C)) (hU : D.support ⊆ U) :
    redDiv3 (p := p) C f D Pb = ∑ v ∈ U, D v * ptsRed3 (p := p) C f v Pb := by
  rw [redDiv3, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_subset hU (fun v _ hv => by rw [Finsupp.notMem_support_iff.1 hv, zero_smul,
    Finsupp.zero_apply])]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]

end Risch.AlgC.M3

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-redDiv_frob_of (`redDiv_frob_of`; source: E-S4 [C3b], 'red[D]' is Frobenius-stable).** Generated K1 text (ADR 0060 part 2). -/
theorem redDiv_frob_of3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : SuppFacts C B mc Bi mci s) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (P : Risch.AlgC.M3.PtK3 𝓀[𝕂]) :
    Risch.AlgC.M3.redDiv3 (p := p) C f D (Risch.AlgC.M3.frobPt3 p P) = Risch.AlgC.M3.redDiv3 (p := p) C f D P := by
  classical
  have hgw := bezout_of_goodRed5 hp
  obtain ⟨-, -, -, -, hlc, -⟩ := goodRed5_unpack hp
  rw [Risch.AlgC.M3.redDiv3_apply C f D _ D.support subset_rfl,
    Risch.AlgC.M3.redDiv3_apply C f D _ D.support subset_rfl]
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
    rw [Risch.AlgC.M3.ptsRed3_witnessed_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi,
      Risch.AlgC.M3.ptsRed3_witnessed_of C f hf gw hgw B mc Bi mci s hs fw hfw w hw v hP hμi hαi hyi]
    exact_mod_cast Risch.AlgC.M3.count_frob3_inl p _ _ _ (redPoly_frob _ (qInt_toPoly _ hμi))
      (redPoly_frob _ (qInt_toPoly _ hαi)) (redPoly_frob _ (qInt_toPoly _ hyi)) P
  · obtain ⟨q, hq, hcount⟩ := Risch.AlgC.M3.ptsRed3_inr C f hf hlc w
    rw [hcount, hcount]
    exact_mod_cast Risch.AlgC.M3.count_frob3_inr p _ (redPoly_frob q hq) P
end Risch.G5
end

