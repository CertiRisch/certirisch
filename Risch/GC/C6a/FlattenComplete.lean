import Risch.GC.C6a.Flatten

/-!
# ADR 0065 C6a-1: `flattenNF` is complete (D-C6a-3; Trager's shift lemma)

For `q` monic and irreducible over `NF P`, F2's shift `s` makes the norm `M = Norm(q(z − s·α))`
squarefree (`findShift_spec`), hence irreducible (`irreducible_normQ`), monic, of degree
`P.d · deg q ≥ 2`, so `zcertOf` certifies it (`zcertOf_complete`). In `K = NF M` with generator `γ`,
over an algebraic closure `E` of `K`, `M^E = Π_θ b^{ψ θ}` (`θ` over the roots of `P`, `b` the shifted
`q`), so `γ` is a root of exactly one factor `b^{ψ θ₀}` (`M` squarefree). The common roots of
`P(w)` and `q̃(w, γ − s·w)` in `E` are then exactly `θ₀`, and `P` is squarefree, so their gcd over `K`
is linear (`gcd_linear`), with root `β ↦ θ₀`; and `α = γ − s·β` is a root of `q^ι`.
-/

set_option autoImplicit false

namespace Risch.GC.C6a

open CompPoly Risch Risch.NumField Risch.AlgC.F2 Polynomial
local notation "tp" => CPolynomial.toPoly

section Complete

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- Ring homs out of `NF P` are fixed by the image of the generator. -/
lemma nf_ringHom_ext {R : Type*} [Field R] {σ₁ σ₂ : NF P →+* R} (h : σ₁ NF.gen = σ₂ NF.gen) : σ₁ = σ₂ := by
  have h' : σ₁.comp (NF.equivAdjoinRoot P).symm.toRingHom = σ₂.comp (NF.equivAdjoinRoot P).symm.toRingHom := by
    refine AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← equivAdjoinRoot_gen, RingEquiv.symm_apply_apply, h]
  ext x
  have := congrArg (fun σ : AdjoinRoot P.poly →+* R => σ (NF.equivAdjoinRoot P x)) h'
  simpa using this

lemma map_eval_hom {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] (f : R →+* S)
    (g : S →+* T) (p : R[X]) (z : S) : g ((p.map f).eval z) = (p.map (g.comp f)).eval (g z) := by
  rw [eval_map, eval_map, hom_eval₂]

/-- `q̃(w, γ − s·w)`: `q`'s coefficients as polynomials in `w`, at `z = γ − s·w`. -/
noncomputable def qW {K : Type*} [Field K] [CharZero K] (q : Poly (NF P)) (s : ℚ) (γ : K) : K[X] :=
  ∑ k ∈ Finset.range (q.natDegree + 1),
    (tp (q.coeff k).toCPoly).map (algebraMap ℚ K) * (C γ - C (algebraMap ℚ K s) * X) ^ k

/-- **The gcd is linear** (Trager). If `γ` is a root of the squarefree norm of `q(z − s·α)`, then
`gcd(P(w), q̃(w, γ − s·w))` is `w − β`, with `P(β) = 0` and `q^ι(γ − s·β) = 0` for `ι : α ↦ β`. -/
theorem gcd_linear {K : Type*} [Field K] [CharZero K] [DecidableEq K] (q : Poly (NF P)) (s : ℚ) (γ : K)
    (hγ : (tp (normQ (shiftNF s q))).eval₂ (algebraMap ℚ K) γ = 0)
    (hsq : Squarefree (tp (normQ (shiftNF s q)))) :
    ∃ β : K, normalize (EuclideanDomain.gcd (P.poly.map (algebraMap ℚ K)) (qW q s γ)) = X - C β ∧
      P.poly.eval₂ (algebraMap ℚ K) β = 0 ∧
      ∀ ι : NF P →+* K, ι NF.gen = β → ((tp q).map ι).eval (γ - algebraMap ℚ K s * β) = 0 := by
  classical
  let E := AlgebraicClosure K
  let j : K →+* E := algebraMap K E
  let ιL : ℚ →+* LF P := algebraMap ℚ (LF P)
  let τ : LF P →+* E := (IsAlgClosed.lift (M := E) (R := ℚ) (S := LF P)).toRingHom
  have hjq : j.comp (algebraMap ℚ K) = τ.comp ιL := Subsingleton.elim _ _
  have hrat : ∀ f : ℚ →+* E, f s = (s : E) := fun f => eq_ratCast f s
  set x : E := j γ with hx
  let F : {θ // θ ∈ rts P} → E[X] := fun θ => (tp (shiftNF s q)).map (τ.comp (φ θ.2))
  have hprod : (tp (normQ (shiftNF s q))).map (τ.comp ιL) = ((rts P).attach.map F).prod := by
    rw [← Polynomial.map_map, normQ_map_eq_prod, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun θ _ => by simp only [Function.comp_apply, F, Polynomial.map_map]
  have hxroot : ((tp (normQ (shiftNF s q))).map (τ.comp ιL)).eval x = 0 := by
    rw [← hjq, eval_map, hx, ← hom_eval₂, hγ, map_zero]
  have hsepM : ((tp (normQ (shiftNF s q))).map (τ.comp ιL)).Separable :=
    (PerfectField.separable_iff_squarefree.2 hsq).map
  -- the value of each factor at `x`
  have hFeval : ∀ θ : {θ // θ ∈ rts P},
      (F θ).eval x = ((tp q).map (τ.comp (φ θ.2))).eval (x - (s : E) * τ θ.1) := by
    intro θ
    simp only [F]
    rw [← Polynomial.map_map, map_shiftNF, Polynomial.map_comp, eval_comp, Polynomial.map_map]
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C, map_mul,
      show τ (algebraMap ℚ (LF P) s) = (s : E) from hrat (τ.comp ιL)]
  -- one factor vanishes at `x`, and only one
  obtain ⟨θ₀, -, hθ₀⟩ : ∃ θ₀ ∈ (rts P).attach, (F θ₀).eval x = 0 := by
    rw [hprod, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hxroot
    obtain ⟨θ, hθ, h0⟩ := Multiset.mem_map.1 hxroot
    exact ⟨θ, hθ, h0⟩
  have huniq : ∀ θ : {θ // θ ∈ rts P}, (F θ).eval x = 0 → θ = θ₀ := by
    intro θ hθ
    by_contra hne
    have hsplit : (rts P).attach = θ₀ ::ₘ ((rts P).attach.erase θ₀) :=
      (Multiset.cons_erase (Multiset.mem_attach _ _)).symm
    have hmem : θ ∈ (rts P).attach.erase θ₀ := (Multiset.mem_erase_of_ne hne).2 (Multiset.mem_attach _ _)
    have hdvd : F θ₀ * F θ ∣ ((rts P).attach.map F).prod := by
      rw [hsplit, Multiset.map_cons, Multiset.prod_cons]
      exact mul_dvd_mul_left _ (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hmem))
    have h1 : X - C x ∣ F θ₀ := dvd_iff_isRoot.2 hθ₀
    have h2 : X - C x ∣ F θ := dvd_iff_isRoot.2 hθ
    have h3 : (X - C x) * (X - C x) ∣ ((rts P).attach.map F).prod :=
      (mul_dvd_mul h1 h2).trans hdvd
    rw [← hprod] at h3
    exact not_isUnit_X_sub_C x (hsepM.squarefree _ h3)
  -- `P` over `K` and `E`
  set A : K[X] := P.poly.map (algebraMap ℚ K) with hA
  have hA0 : A ≠ 0 := Polynomial.map_ne_zero P.monic_poly.ne_zero
  have hAj : A.map j = (P.poly.map ιL).map τ := by rw [hA, Polynomial.map_map, Polynomial.map_map, hjq]
  have hAj0 : A.map j ≠ 0 := Polynomial.map_ne_zero hA0
  have hAroots : (A.map j).roots = (rts P).map τ := by
    rw [hAj, (Polynomial.SplittingField.splits P.poly).roots_map]; rfl
  have hAsep : (A.map j).Separable := ((Fact.out : Irreducible P.poly).separable.map).map
  have hAeval : ∀ θ ∈ rts P, (A.map j).eval (τ θ) = 0 := fun θ hθ =>
    (Polynomial.mem_roots hAj0).1 (hAroots ▸ Multiset.mem_map_of_mem τ hθ)
  -- `q̃(w, γ − s·w)` at the roots of `P`
  have hBeval : ∀ θ : {θ // θ ∈ rts P},
      ((qW q s γ).map j).eval (τ θ.1) = ((tp q).map (τ.comp (φ θ.2))).eval (x - (s : E) * τ θ.1) := by
    intro θ
    rw [qW, Polynomial.map_sum, eval_finsetSum, eval_map,
      eval₂_eq_sum_range' _ (n := q.natDegree + 1) (by
        rw [← CPolynomial.natDegree_toPoly]; omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, Polynomial.map_map, hjq]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eval_sub,
      eval_mul, eval_C, eval_X]
    rw [eval_map, ← hom_eval₂, ← φ_apply θ.2, RingHom.comp_apply, ← CPolynomial.coeff_toPoly,
      show j (algebraMap ℚ K s) = (s : E) from hrat (j.comp (algebraMap ℚ K))]
  -- the gcd
  set G := EuclideanDomain.gcd A (qW q s γ) with hG
  have hG0 : G ≠ 0 := fun h => hA0 (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  have hGj0 : G.map j ≠ 0 := Polynomial.map_ne_zero hG0
  have hroot0 : (G.map j).eval (τ θ₀.1) = 0 := by
    rw [hG, EuclideanDomain.gcd_eq_gcd_ab, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      eval_add, eval_mul, eval_mul, hAeval _ θ₀.2, hBeval, ← hFeval, hθ₀, zero_mul, zero_mul, add_zero]
  have hsub : ∀ y ∈ (G.map j).roots, y = τ θ₀.1 := by
    intro y hy
    have hyG : (G.map j).IsRoot y := (Polynomial.mem_roots hGj0).1 hy
    have hyA : (A.map j).IsRoot y := hyG.dvd (Polynomial.map_dvd j (EuclideanDomain.gcd_dvd_left _ _))
    have hyB : ((qW q s γ).map j).IsRoot y :=
      hyG.dvd (Polynomial.map_dvd j (EuclideanDomain.gcd_dvd_right _ _))
    have hyA' : y ∈ (rts P).map τ := hAroots ▸ (Polynomial.mem_roots hAj0).2 hyA
    obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hyA'
    have hF0 : (F ⟨θ, hθ⟩).eval x = 0 := by
      rw [hFeval]; rw [← hBeval ⟨θ, hθ⟩]; exact hyB
    exact congrArg (fun t : {θ // θ ∈ rts P} => τ t.1) (huniq _ hF0)
  have hsepG : (G.map j).Separable := hAsep.of_dvd (Polynomial.map_dvd j (EuclideanDomain.gcd_dvd_left _ _))
  have hcard : (G.map j).roots.card ≤ 1 := by
    have hle : (G.map j).roots ≤ {τ θ₀.1} :=
      (Multiset.le_iff_subset (Polynomial.nodup_roots hsepG)).2 fun y hy =>
        Multiset.mem_singleton.2 (hsub y hy)
    simpa using Multiset.card_le_card hle
  have hmem0 : τ θ₀.1 ∈ (G.map j).roots := (Polynomial.mem_roots hGj0).2 hroot0
  have hdeg : G.natDegree = 1 := by
    have h1 := (IsAlgClosed.splits (G.map j)).natDegree_eq_card_roots
    rw [Polynomial.natDegree_map] at h1
    have h2 : 0 < (G.map j).roots.card := Multiset.card_pos_iff_exists_mem.2 ⟨_, hmem0⟩
    omega
  -- its normalization `X − C β`
  set N := normalize G with hN
  have hNm : N.Monic := Polynomial.monic_normalize hG0
  have hNdeg : N.natDegree = 1 := by rw [hN, Polynomial.natDegree_normalize, hdeg]
  have hNX : N = X - C (-N.coeff 0) := by
    rw [C_neg, sub_neg_eq_add]; exact hNm.eq_X_add_C hNdeg
  refine ⟨-N.coeff 0, hNX, ?_, ?_⟩
  · -- P(β) = 0 (needed below too)
    have hjβ : j (-N.coeff 0) = τ θ₀.1 := by
      have h0 : (N.map j).eval (τ θ₀.1) = 0 := by
        rw [hN, normalize_apply, Polynomial.map_mul, eval_mul, hroot0, zero_mul]
      rw [hNX, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
        sub_eq_zero] at h0
      exact h0.symm
    apply j.injective
    rw [hom_eval₂, RingHom.map_zero j, hjq, hjβ, ← hom_eval₂, eval₂_of_mem_rts θ₀.2, RingHom.map_zero τ]
  · intro ι hι
    have hjβ : j (-N.coeff 0) = τ θ₀.1 := by
      have h0 : (N.map j).eval (τ θ₀.1) = 0 := by
        rw [hN, normalize_apply, Polynomial.map_mul, eval_mul, hroot0, zero_mul]
      rw [hNX, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
        sub_eq_zero] at h0
      exact h0.symm
    have hjι : j.comp ι = τ.comp (φ θ₀.2) :=
      nf_ringHom_ext (by rw [RingHom.comp_apply, RingHom.comp_apply, hι, hjβ, φ_gen])
    apply j.injective
    rw [map_eval_hom, RingHom.map_zero j, hjι, map_sub, map_mul,
      show j (algebraMap ℚ K s) = (s : E) from hrat (j.comp (algebraMap ℚ K)), hjβ,
      ← hFeval, hθ₀]

/-- The norm's degree: `Norm(q(z − s·α))` has degree `d · deg q`. -/
lemma natDegree_normQ_shift (q : Poly (NF P)) (hq : (tp q).Monic) (s : ℚ) :
    (tp (normQ (shiftNF s q))).natDegree = P.d * q.natDegree := by
  have hb : (tp (shiftNF s q)).Monic := by rw [toPoly_shiftNF]; exact hq.comp_X_sub_C _
  have h := congrArg Polynomial.natDegree (normQ_map_eq_prod (shiftNF s q))
  rw [Polynomial.natDegree_map, Polynomial.natDegree_multiset_prod_of_monic _
    (fun f hf => by obtain ⟨θ, -, rfl⟩ := Multiset.mem_map.1 hf; exact hb.map _), Multiset.map_map] at h
  rw [h, Multiset.map_congr rfl fun θ _ => by
    rw [Function.comp_apply, Polynomial.natDegree_map, toPoly_shiftNF, Polynomial.natDegree_comp,
      Polynomial.natDegree_X_sub_C, mul_one, ← CPolynomial.natDegree_toPoly],
    Multiset.map_const', Multiset.sum_replicate, Multiset.card_attach, card_rts, smul_eq_mul]

lemma ofCPoly_toCPoly {Q : CompPoly.Extension.ExtensionParams ℚ} (x : NF Q) : (NF.ofCPoly x.toCPoly : NF Q) = x := by
  apply (NF.equivAdjoinRoot Q).injective
  rw [equivAdjoinRoot_ofCPoly, equivAdjoinRoot_apply]

/-- The generator is a root of its modulus. -/
lemma eval₂_gen {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] :
    Q.poly.eval₂ (algebraMap ℚ (NF Q)) NF.gen = 0 := by
  apply (NF.equivAdjoinRoot Q).injective
  rw [← RingEquiv.coe_toRingHom, hom_eval₂, RingEquiv.coe_toRingHom, equivAdjoinRoot_gen, map_zero,
    show ((NF.equivAdjoinRoot Q : NF Q →+* AdjoinRoot Q.poly).comp (algebraMap ℚ (NF Q))) =
      AdjoinRoot.of Q.poly from Subsingleton.elim _ _]
  exact AdjoinRoot.eval₂_root _

/-- A witness passes `checkFlat` when `M` is certified, `P(β) = 0` and `α` is a root of `q^ι`. -/
lemma checkFlat_of (q : Poly (NF P)) (M : PQ) (hd : 2 ≤ M.natDegree) [Fact (Irreducible (nfParams M hd).poly)]
    (hlc : M.leadingCoeff = 1) (hc : checkIrrZ M (Risch.AlgC.zcertOf M) = true) (β α : NF (nfParams M hd))
    (hP : P.poly.eval₂ (algebraMap ℚ (NF (nfParams M hd))) β = 0)
    (hq : ∀ ι : NF P →+* NF (nfParams M hd), ι NF.gen = β → ((tp q).map ι).eval α = 0) :
    checkFlat q ⟨M, β.toCPoly, α.toCPoly⟩ = true := by
  have hff : flatField ⟨M, β.toCPoly, α.toCPoly⟩ = nfParams M hd := by
    simp only [flatField, hd, ↓reduceDIte]
  unfold checkFlat
  rw [hff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ofCPoly_toCPoly]
  refine ⟨⟨⟨⟨hd, hlc⟩, hc⟩, ?_⟩, ?_⟩
  · rw [evalQ_eq, toPoly_modulusC]; exact hP
  · obtain ⟨ι, hι, hgen⟩ := exists_lift β hP
    rw [← CPolynomial.toPoly_eval, toPoly_mapNF β ι hι]; exact hq ι hgen

/-- The producer's `q̃(w, γ − s·w)`, as CompPoly computes it. -/
def qWc {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] (q : Poly (NF P)) (s : ℚ)
    (γ : NF Q) : Poly (NF Q) :=
  ((List.range (q.natDegree + 1)).map fun k =>
    liftQ (P := Q) (q.coeff k).toCPoly * (CPolynomial.C γ - CPolynomial.C (NF.ofRat s) * CPolynomial.X) ^ k).sum

lemma toPoly_qWc {Q : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible Q.poly)] (q : Poly (NF P))
    (s : ℚ) (γ : NF Q) : tp (qWc q s γ) = qW q s γ := by
  rw [qWc, qW, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, CPolynomial.toPoly_mul, toPoly_liftQ, CPolynomial.toPoly_pow, CPolynomial.toPoly_sub,
    CPolynomial.C_toPoly, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.X_toPoly, ofRat_eq_algebraMap]

/-- `checkFlat_of`, with `β` read off a linear `g = X − C β₀` as the producer does. -/
lemma checkFlat_of_gcd (q : Poly (NF P)) (s : ℚ) (M : PQ) (hd : 2 ≤ M.natDegree)
    [Fact (Irreducible (nfParams M hd).poly)] (hlc : M.leadingCoeff = 1)
    (hc : checkIrrZ M (Risch.AlgC.zcertOf M) = true) (g : Poly (NF (nfParams M hd))) (β₀ : NF (nfParams M hd))
    (hg : tp g = X - C β₀) (hP : P.poly.eval₂ (algebraMap ℚ (NF (nfParams M hd))) β₀ = 0)
    (hq : ∀ ι : NF P →+* NF (nfParams M hd), ι NF.gen = β₀ →
      ((tp q).map ι).eval (NF.gen - algebraMap ℚ (NF (nfParams M hd)) s * β₀) = 0) :
    checkFlat q ⟨M, (-(g.coeff 0) / g.coeff 1).toCPoly,
      (NF.gen - NF.ofRat s * (-(g.coeff 0) / g.coeff 1)).toCPoly⟩ = true := by
  have hβ : -(g.coeff 0) / g.coeff 1 = β₀ := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, hg]
    simp
  rw [hβ, ofRat_eq_algebraMap]
  exact checkFlat_of q M hd hlc hc β₀ _ hP hq

end Complete

section Main

variable {P : CompPoly.Extension.ExtensionParams ℚ}

/-- **C6a-1 completeness** (D-C6a-3: Trager's shift lemma, in C6a). For `q` monic and irreducible over `NF P`, the
producer's witness passes. -/
theorem checkFlat_flattenNF [Fact (Irreducible P.poly)] (q : Poly (NF P)) (hm : q.leadingCoeff = 1)
    (hirr : Irreducible (tp q)) : checkFlat q (flattenNF q) = true := by
  have hmon : (tp q).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly]; exact hm
  have hgood := findShift_spec q hm hirr.squarefree
  have hsq : Squarefree (tp q) := hirr.squarefree
  set s : ℕ := findShift q (shiftBound q) with hs
  have hbmon : (tp (shiftNF (s : ℚ) q)).Monic := by rw [toPoly_shiftNF]; exact hmon.comp_X_sub_C _
  have hbirr : Irreducible (tp (shiftNF (s : ℚ) q)) := by
    rw [show tp (shiftNF (s : ℚ) q) = (shiftEquiv (NF.ofRat (s : ℚ) * NF.gen)).symm (tp q) by
      rw [shiftEquiv_symm_apply, toPoly_shiftNF]]
    exact (MulEquiv.irreducible_iff _).2 hirr
  have hMsq : Squarefree (tp (normQ (shiftNF (s : ℚ) q))) := (sqfreeQ_iff _).1 hgood
  have hMirr : Irreducible (tp (normQ (shiftNF (s : ℚ) q))) := irreducible_normQ _ hbmon hbirr hMsq
  have hMlc : (normQ (shiftNF (s : ℚ) q)).leadingCoeff = 1 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact monic_normQ _ hbmon
  have hMdeg : 2 ≤ (normQ (shiftNF (s : ℚ) q)).natDegree := by
    rw [CPolynomial.natDegree_toPoly, natDegree_normQ_shift q hmon]
    have h1 := P.two_le
    have h2 : 1 ≤ q.natDegree := by rw [CPolynomial.natDegree_toPoly]; exact hirr.natDegree_pos
    nlinarith
  have hMc := Risch.AlgC.zcertOf_complete _ hMlc hMirr
  have : Fact (Irreducible (nfParams _ hMdeg).poly) := fact_irreducible_of_checkIrrZ _ hMdeg _ hMc
  have hγ : (tp (normQ (shiftNF (s : ℚ) q))).eval₂ (algebraMap ℚ (NF (nfParams _ hMdeg))) NF.gen = 0 := by
    rw [← nfParams_poly _ hMdeg hMlc]; exact eval₂_gen
  obtain ⟨β₀, hN, hP, hι⟩ := gcd_linear q (s : ℚ) (NF.gen : NF (nfParams _ hMdeg)) hγ hMsq
  have hg : tp (CPolynomial.normXgcd (liftQ (P := nfParams _ hMdeg) (modulusC P))
      (qWc q (s : ℚ) (NF.gen : NF (nfParams _ hMdeg)))).1 = X - C β₀ := by
    rw [CPolynomial.normXgcd_fst_toPoly, toPoly_liftQ, toPoly_modulusC, toPoly_qWc, hN]
  unfold flattenNF
  dsimp only
  split
  · exact checkFlat_of_gcd q (s : ℚ) _ hMdeg hMlc hMc _ β₀ hg hP hι
  · next h => exact absurd ⟨hMdeg, hMc⟩ h

end Main

end Risch.GC.C6a
