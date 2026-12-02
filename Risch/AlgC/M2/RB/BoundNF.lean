import Risch.AlgC.M2.RB.OrdKComplete
import Risch.AlgC.M2.RB.NFEmb

/-!
# ADR 0058 part B, B3: M2-S23 `hint_sepRed_of_boundNF` (`HintK`, `SepRedK` met by the run)

Milestone 1's `polyInt_of_witBound` and `sepRed_of_sepBound` (amendment E items 4, 6) over `NF P`.
Past `boundNF`, every coordinate of every coefficient `boundNF` reads, and every lower coefficient of
`P`'s modulus, is `p`-integral (`pInt_of_lt`); then at a realized degree-1 prime the generator is
integral (`norm_gen_le_one`: a root of a monic `p`-integral polynomial) and so is every element with
`p`-integral coordinates (`pIntK_of_coords`: `σ x = Σᵢ xᵢ·σ(gen)ⁱ`, `sigma_eq_sum_coord`). The
Bézout pairs of `Π π, (Π π)′` and of each `π, f` then reduce, as in milestone 1.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Risch.NumField

section Ultra

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- A root of a monic polynomial with coefficients of norm `≤ 1` has norm `≤ 1`. -/
lemma norm_le_one_of_monic_root (q : L[X]) (hm : q.Monic) (hc : ∀ i, ‖q.coeff i‖ ≤ 1) (x : L)
    (hx : q.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set n := q.natDegree with hn
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hm this, eval_one] at hx
    exact one_ne_zero hx
  have hsplit : q.eval x = x ^ n + ∑ i ∈ Finset.range n, q.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_comm]
  have hx1 : (1 : ℝ) ≤ ‖x‖ := hgt.le
  have hbound : ‖∑ i ∈ Finset.range n, q.coeff i * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖q.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
          mul_le_mul (hc i) (pow_le_pow_right₀ hx1 hi') (by positivity) zero_le_one
      _ = _ := one_mul _
  have hlt : ‖∑ i ∈ Finset.range n, q.coeff i * x ^ i‖ < ‖x ^ n‖ := by
    rw [norm_pow]
    calc _ ≤ ‖x‖ ^ (n - 1) := hbound
      _ < ‖x‖ ^ n := pow_lt_pow_right₀ hgt (by omega)
  have heq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
  rw [← hsplit, hx, norm_zero, max_eq_left hlt.le, norm_pow] at heq
  exact absurd heq.symm (pow_ne_zero _ (by linarith))

end Ultra

section NF

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

lemma aeval_gen_poly : aeval (NF.gen : NF P) P.poly = 0 := by
  set e := NF.equivAdjoinRoot P
  apply e.injective
  rw [map_zero, aeval_def, ← RingEquiv.coe_toRingHom, Polynomial.hom_eval₂,
    show (e : NF P →+* AdjoinRoot P.poly).comp (algebraMap ℚ (NF P)) = algebraMap ℚ (AdjoinRoot P.poly) from
      RingHom.ext_rat _ _, RingEquiv.coe_toRingHom, equivAdjoinRoot_gen,
    show algebraMap ℚ (AdjoinRoot P.poly) = AdjoinRoot.of P.poly from RingHom.ext_rat _ _]
  exact AdjoinRoot.eval₂_root P.poly

/-- Every ring hom out of `NF P` reads coordinates: `σ x = Σᵢ xᵢ·σ(gen)ⁱ`. -/
lemma sigma_eq_sum_coord {L : Type} [Field L] [CharZero L] (σ : NF P →+* L) (x : NF P) :
    σ x = ∑ i : Fin P.d, (x.coord i : L) * σ NF.gen ^ (i : ℕ) := by
  have hρ : aeval (σ NF.gen) P.poly = 0 := by
    have h0 := congrArg σ (aeval_gen_poly P)
    rw [map_zero, aeval_def, Polynomial.hom_eval₂,
      show σ.comp (algebraMap ℚ (NF P)) = algebraMap ℚ L from RingHom.ext_rat _ _] at h0
    rw [aeval_def]; exact h0
  rw [← embAt_apply P (σ NF.gen) hρ x]
  set e := NF.equivAdjoinRoot P
  have hext : σ.comp e.symm.toRingHom = (embAt P (σ NF.gen) hρ).comp e.symm.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext_rat _ _
    · simp only [RingHom.comp_apply]
      rw [show e.symm.toRingHom (AdjoinRoot.root P.poly) = NF.gen from by
        rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq,
          equivAdjoinRoot_gen], embAt_gen]
  have := DFunLike.congr_fun hext (e x)
  simpa using this

lemma poly_coeff_eq (k : ℕ) : P.poly.coeff k = (if k = P.d then 1 else 0) + P.lowerCoeffNat k := by
  rw [CompPoly.Extension.ExtensionParams.poly, coeff_add, coeff_X_pow, finsetSum_coeff]
  congr 1
  by_cases hk : k < P.d
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, ← P.lowerCoeffNat_coe]
    · intro b _ hb
      rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
    · simp
  · rw [Finset.sum_eq_zero fun b _ => by rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero],
      P.lowerCoeffNat_of_ge (by omega)]

variable {P}

/-- **Integrality from coordinates.** At a realized degree-1 prime, with `P`'s lower coefficients
`p`-integral, an element with `p`-integral coordinates is integral. -/
lemma pIntK_of_coords (R : DegOnePrime (NF P)) [Fact R.p.Prime] {σ : NF P →+* ℚ_[R.p]}
    (hR : R.Realizes σ) (hP : ∀ k < P.d, pInt R.p (P.lowerCoeffNat k) = true) (x : NF P)
    (hx : ∀ i : Fin P.d, pInt R.p (x.coord i) = true) : pIntK R x = true := by
  have hgen : ‖σ NF.gen‖ ≤ 1 := by
    have hρ : (P.poly.map (algebraMap ℚ ℚ_[R.p])).eval (σ NF.gen) = 0 := by
      have h0 := congrArg σ (aeval_gen_poly P)
      rw [map_zero, aeval_def, Polynomial.hom_eval₂,
        show σ.comp (algebraMap ℚ (NF P)) = algebraMap ℚ ℚ_[R.p] from RingHom.ext_rat _ _] at h0
      rw [eval_map]; exact h0
    refine norm_le_one_of_monic_root _ ((CompPoly.Extension.ExtensionParams.monic_poly P).map _) (fun i => ?_) _ hρ
    rw [coeff_map, poly_coeff_eq, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · by_cases hi : i < P.d
      · have := norm_rat_le_one_of_pInt (p := R.p) _ (hP i hi)
        rwa [eq_ratCast]
      · rw [P.lowerCoeffNat_of_ge (by omega), map_zero, norm_zero]; exact zero_le_one
  rw [pIntK, hR.isInt_iff, sigma_eq_sum_coord P σ x]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  have h1 := norm_rat_le_one_of_pInt (p := R.p) _ (hx i)
  have h2 : ‖σ NF.gen‖ ^ (i : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hgen
  calc ‖((x.coord i : ℚ) : ℚ_[R.p])‖ * ‖σ NF.gen‖ ^ (i : ℕ) ≤ 1 * 1 :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

end NF

end Risch.AlgC.M2

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Risch.NumField
open Risch.AlgC.M1 (superM1)

section Sep

variable {K : Type} [Field K] [DecidableEq K]

/-- For coprime inputs, `normXgcd`'s cofactors are a Bézout pair for `1` (over any field). -/
lemma normXgcd_bezout_oneK (a b : Poly K) (h : IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) :
    (CPolynomial.normXgcd a b 0).2.1 * a + (CPolynomial.normXgcd a b 0).2.2 * b = 1 := by
  have h1 : (CPolynomial.normXgcd a b 0).1 = 1 := by
    rw [← CPolynomial.toPoly_inj, CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one,
      normalize_eq_one]
    obtain ⟨u, v, huv⟩ := h
    refine isUnit_of_dvd_one ?_
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  have hb := CPolynomial.normXgcd_bezout a b 0
  revert h1 hb
  rcases CPolynomial.normXgcd a b 0 with ⟨r, u, v⟩
  intro h1 hb
  simp only [CPolynomial.Bezout] at h1 hb ⊢
  rw [h1] at hb
  exact hb.symm

variable [CharZero K] {p : ℕ} [Fact p.Prime] {σ₀ : K →+* ℚ_[p]}

/-- An integral Bézout identity reduces to coprimality over the residue field. -/
lemma redPoly_isCoprime_of_bezoutσ {u a v b : K[X]} (hu : QIntσ σ₀ u) (ha : QIntσ σ₀ a)
    (hv : QIntσ σ₀ v) (hb : QIntσ σ₀ b) (h : u * a + v * b = 1) :
    IsCoprime (redPolyσ σ₀ a) (redPolyσ σ₀ b) := by
  have hB := congrArg (redPolyσ σ₀) h
  rw [redPoly_addσ (qInt_mulσ hu ha) (qInt_mulσ hv hb), redPoly_mulσ hu ha, redPoly_mulσ hv hb,
    redPoly_oneσ] at hB
  exact ⟨_, _, hB⟩

end Sep

/-- The first half of B3's M2-S23 proof (§11j): past `boundNF`, at a realized degree-1 prime, every
polynomial of `polysNF` is integral. -/
lemma polyIntK_of_boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} (s : Risch.GC.K.WSuppK (NF P) W) (f : Poly (NF P))
    (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp : boundNF P s f < R.p) : ∀ a ∈ polysNF s f, polyIntK R a = true := by
  classical
  set crds : NF P → List ℚ := fun x => (List.range P.d).map fun k =>
    if h : k < P.d then x.coord ⟨k, h⟩ else 0 with hcrds
  set Q : List ℚ := (List.range P.d).map (fun k => P.lowerCoeffNat k) ++
    (polysNF s f).flatMap fun a => (List.range (a.natDegree + 1)).flatMap fun k => crds (a.coeff k) with hQ
  have hpQ : ratBound Q < R.p := hp
  have hint_q : ∀ q ∈ Q, pInt R.p q = true := fun q hq =>
    pInt_of_lt R.p q (lt_of_le_of_lt (le_ratBound hq) hpQ)
  have hPl : ∀ k < P.d, pInt R.p (P.lowerCoeffNat k) = true := fun k hk =>
    hint_q _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
  intro a ha
  unfold polyIntK
  simp only [List.all_eq_true, List.mem_range]
  intro i hi
  refine pIntK_of_coords R hR hPl _ fun j => hint_q _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩⟩
  rw [hcrds]
  exact List.mem_map.2 ⟨j, List.mem_range.2 j.2, by simp⟩

/-- **M2-S23 (amended, §11j): `HintK` and `SepRedK` from the direct check.** M2-S23's binders, with
`hp : boundNF P s f < R.p` replaced by `hck`. -/
theorem hint_sepRed_of_checkNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W) (C : Curve (NF P))
    [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange (NF P))
    (f : Poly (NF P)) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK (NF P)) (B : Risch.GC.OrderBasis (NF P)) (mc : Risch.GC.MaxCert (NF P))
    (Bi : Risch.GC.OrderBasis (NF P)) (mci : Risch.GC.MaxCert (NF P))
    (s : Risch.GC.K.WSuppK (NF P) W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hck : checkNF R s f = true) :
    HintK R s ∧ SepRedK R σ s f := by
  classical
  set Pp := piProdK s with hPp
  set bz := CPolynomial.normXgcd Pp (CPolynomial.derivative Pp) 0 with hbz
  set polys : List (Poly (NF P)) := polysNF s f with hpolys
  have hpoly : ∀ a ∈ polys, polyIntK R a = true := List.all_eq_true.1 hck
  have hmemF : ∀ fw ∈ s.fins, ∀ a ∈ [fw.π, (CPolynomial.normXgcd fw.π f 0).2.1,
      (CPolynomial.normXgcd fw.π f 0).2.2], a ∈ polys := fun fw hfw a ha =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨fw, hfw, List.mem_append_left _ ha⟩)
  have hmemW : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ∀ a ∈ [w.μ, w.α, lget w.ys 0], a ∈ polys :=
    fun fw hfw w hw a ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨fw, hfw,
      List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, ha⟩)⟩)
  refine ⟨fun fw hfw w hw => ⟨hpoly _ (hmemW fw hfw w hw _ (by simp)),
    hpoly _ (hmemW fw hfw w hw _ (by simp)), hpoly _ (hmemW fw hfw w hw _ (by simp))⟩, ?_⟩
  -- `SepRedK`
  obtain ⟨-, hfp, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hfq := qInt_toPolyσ R hR f hfp
  have hq : ∀ a ∈ polys, QIntσ σ (CPolynomial.toPoly a) := fun a ha => qInt_toPolyσ R hR a (hpoly a ha)
  have hn2 := two_le_n_of_superFK hf
  have hpi : ∀ fw ∈ s.fins, (CPolynomial.toPoly fw.π).Monic ∧ Irreducible (CPolynomial.toPoly fw.π) :=
    fun fw hfw => pi_monic_irrK C (by omega) s hs fw hfw
  have hprod : ∀ l : List (Poly (NF P)), CPolynomial.toPoly l.prod = (l.map CPolynomial.toPoly).prod := by
    intro l
    induction l with
    | nil => simp [CPolynomial.toPoly_one]
    | cons a l ih => simp [List.prod_cons, CPolynomial.toPoly_mul, ih]
  have hPpoly : CPolynomial.toPoly Pp = ∏ i : Fin s.fins.length, CPolynomial.toPoly (s.fins[i]).π := by
    rw [hPp, piProdK, hprod, List.map_map, ← List.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have hcop : ∀ (j k : Fin s.fins.length), j ≠ k →
      IsCoprime (CPolynomial.toPoly (s.fins[j]).π) (CPolynomial.toPoly (s.fins[k]).π) := by
    intro j k hjk
    have hj := hpi _ (List.getElem_mem j.2)
    have hk := hpi _ (List.getElem_mem k.2)
    refine (hj.2.coprime_iff_not_dvd).2 fun hd => ?_
    have heq := Polynomial.eq_of_monic_of_associated hj.1 hk.1 (hj.2.associated_of_dvd hk.2 hd)
    apply hs.dist j k j.2 k.2 (fun e => hjk (Fin.ext e))
    simp only [List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem k.2, Option.map_some,
      Option.getD_some]
    exact CPolynomial.toPoly_injective heq
  have hPsep : (CPolynomial.toPoly Pp).Separable := by
    rw [hPpoly]
    exact Polynomial.separable_prod (fun j k hjk => hcop j k hjk)
      (fun j => (hpi _ (List.getElem_mem j.2)).2.separable)
  have hbzP := normXgcd_bezout_oneK Pp (CPolynomial.derivative Pp) (by
    rw [CPolynomial.derivative_toPoly]; exact hPsep)
  have hbz' := congrArg CPolynomial.toPoly hbzP
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at hbz'
  have hm0 : ∀ a ∈ [Pp, bz.2.1, bz.2.2], a ∈ polys := fun a ha => List.mem_append_left _ ha
  have hPq : QIntσ σ (CPolynomial.toPoly Pp) := hq Pp (hm0 _ (by simp))
  refine ⟨fun fw hfw => hpoly _ (hmemF fw hfw _ (by simp)), ?_, fun fw hfw => ?_⟩
  · have hm1 : bz.2.1 ∈ polys := hm0 _ (by simp)
    have hm2 : bz.2.2 ∈ polys := hm0 _ (by simp)
    have hc := redPoly_isCoprime_of_bezoutσ (hq _ hm1) hPq (hq _ hm2) (qInt_derivativeσ hPq) hbz'
    rw [redPoly_derivativeσ hPq] at hc
    exact hc
  · obtain ⟨hπm, hπi⟩ := hpi fw hfw
    have hπq : QIntσ σ (CPolynomial.toPoly fw.π) := hq _ (hmemF fw hfw _ (by simp))
    by_cases hd : CPolynomial.toPoly fw.π ∣ CPolynomial.toPoly f
    · exact Or.inl hd
    · right
      have hcop' : IsCoprime (CPolynomial.toPoly fw.π) (CPolynomial.toPoly f) :=
        (hπi.coprime_iff_not_dvd).2 hd
      have hb := congrArg CPolynomial.toPoly (normXgcd_bezout_oneK fw.π f hcop')
      rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
        CPolynomial.toPoly_one] at hb
      exact redPoly_isCoprime_of_bezoutσ (hq _ (hmemF fw hfw _ (by simp))) hπq
        (hq _ (hmemF fw hfw _ (by simp))) hfq hb

/-- **M2-S23 (B3's text; since §11j a corollary of the restated M2-S23 and the first half of B3's proof,
kept as proved and pinned).** On a `SuppFacts` support over `NF P` of the base change of a `superM1`
curve (review 2's M-1), past `boundNF`, every degree-1 prime with `goodRed5K` meets both. -/
theorem hint_sepRed_of_boundNF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W : Type} [Inhabited W] (S : IrrCertSystem (NF P) W) (C : Curve (NF P))
    [Fact (Irreducible C.toPolyK)] (C₀ : Curve) (hS : superM1 C₀ = true) (hC : C = C₀.baseChange (NF P))
    (f : Poly (NF P)) (hf : Risch.GC.K.superF C = some f)
    (gw : Risch.GC.K.GoodWK (NF P)) (B : Risch.GC.OrderBasis (NF P)) (mc : Risch.GC.MaxCert (NF P))
    (Bi : Risch.GC.OrderBasis (NF P)) (mci : Risch.GC.MaxCert (NF P))
    (s : Risch.GC.K.WSuppK (NF P) W) (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (R : Risch.GC.K.DegOnePrime (NF P)) [Fact R.p.Prime] (σ : NF P →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp5 : Risch.GC.K.goodRed5K R C.n f gw = true) (hp : boundNF P s f < R.p) :
    HintK R s ∧ SepRedK R σ s f :=
  hint_sepRed_of_checkNF P S C C₀ hS hC f hf gw B mc Bi mci s hs R σ hR hp5
    (List.all_eq_true.2 (polyIntK_of_boundNF P s f R σ hR hp))

end Risch.AlgC.M2
