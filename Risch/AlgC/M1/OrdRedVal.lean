import Risch.AlgC.M1.OrdRedGeoRed

/-!
# ADR 0054 `ordRed`: the reduced divisor at reduced points

* `exists_lift_pt`: every reduced point over a root of `π̄` is the reduction of a point over `π`'s
  roots (exhaustion, from `roots_redP`).
-/

namespace Risch.AlgC.M1

open Polynomial Risch.GC Risch.G5 Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **Exhaustion.** A reduced point over a root of `π̄` lifts to a point over a root of `π`. -/
theorem exists_lift_pt (n : ℕ) (hn : 0 < n) (f : PQ) (hfi : polyInt p f = true) (π : PQ)
    (hπm : (CompPoly.CPolynomial.toPoly π).Monic) (hπi : polyInt p π = true) (x y : 𝓀[𝕂])
    (hx : (redPoly (p := p) (CompPoly.CPolynomial.toPoly π)).eval x = 0)
    (hy : y ^ n = (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)).eval x) :
    ∃ ξ η : 𝕂, aeval ξ (CompPoly.CPolynomial.toPoly π) = 0 ∧
      η ^ n = aeval ξ (CompPoly.CPolynomial.toPoly f) ∧
      Risch.JacK.rd ξ = x ∧ Risch.JacK.rd η = y := by
  classical
  -- `x̄` is the reduction of a root of `π`
  set G := toKK (p := p) (CompPoly.CPolynomial.toPoly π) with hG
  have hGm : G.Monic := hπm.map _
  have hGi : Risch.JacK.IntPoly G := intPoly_toKK _ (qInt_toPoly _ hπi)
  have hGr : ∀ ξ ∈ G.roots, ‖ξ‖ ≤ 1 := fun ξ hξ => by
    rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hξ
    exact norm_le_one_of_root _ hπm hπi ξ hξ
  have hxr : x ∈ (Risch.JacK.redP G).roots := by
    have hne : Risch.JacK.redP G ≠ 0 := by
      rw [redP_prod G hGm hGi hGr]
      exact (monic_multiset_prod_of_monic _ _ fun ξ _ => monic_X_sub_C _).ne_zero
    rw [mem_roots hne, IsRoot]
    exact hx
  rw [roots_redP G hGm hGi hGr] at hxr
  obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.1 hxr
  have hξ0 : aeval ξ (CompPoly.CPolynomial.toPoly π) = 0 := by
    rw [mem_roots hGm.ne_zero, IsRoot, ← aeval_eq_toKK] at hξ; exact hξ
  have hξ1 := hGr ξ hξ
  -- `ȳ` is the reduction of an `n`-th root of `f(ξ)`
  set c := aeval ξ (CompPoly.CPolynomial.toPoly f) with hc
  have hc1 : ‖c‖ ≤ 1 := norm_aeval_le_one f hfi ξ hξ1
  obtain ⟨hHi, hHr⟩ := redP_X_pow_sub_C n hn c hc1
  have hHm : (X ^ n - C c : 𝕂[X]).Monic := monic_X_pow_sub_C c (by omega)
  have hHr' : ∀ r ∈ (X ^ n - C c : 𝕂[X]).roots, ‖r‖ ≤ 1 := fun r hr => by
    rw [mem_roots hHm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    by_contra h
    push Not at h
    have : 1 < ‖r‖ ^ n := one_lt_pow₀ h (by omega)
    rw [← norm_pow, hr] at this
    linarith
  have hyr : y ∈ (Risch.JacK.redP (X ^ n - C c : 𝕂[X])).roots := by
    rw [hHr, mem_roots (monic_X_pow_sub_C _ (by omega)).ne_zero, IsRoot, eval_sub, eval_pow, eval_X,
      eval_C, hc, rd_aeval f hfi ξ hξ1, hy, sub_self]
  rw [roots_redP _ hHm hHi hHr'] at hyr
  obtain ⟨η, hη, rfl⟩ := Multiset.mem_map.1 hyr
  rw [mem_roots hHm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hη
  exact ⟨ξ, η, hξ0, hη, rfl, rfl⟩

/-- The fibre polynomials of a checked support are monic and irreducible. -/
lemma pi_monic_irr (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) (fw : FibreW) (hfw : fw ∈ s.fins) :
    (CompPoly.CPolynomial.toPoly fw.π).Monic ∧ Irreducible (CompPoly.CPolynomial.toPoly fw.π) := by
  have hF := checkSuppP_facts hs
  obtain ⟨hpl, hsum, -⟩ := checkFibre_spec (hF.fibs _ hfw)
  obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
    by_contra hno
    push Not at hno
    rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
    obtain ⟨-, -, hn2, -⟩ := infData_facts h
    omega
  have pc' := placeCheck_of (hpl w hw)
  exact ⟨monic_of_checkIrrQZ pc'.πIrr, irreducible_of_checkIrrQZ _ _ _ pc'.πIrr⟩

open Classical in
/-- A point over a listed place lies over its fibre's `π`. -/
lemma pt_of_overPl (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (fw : FibreW) (hfw : fw ∈ s.fins) (j : Fin fw.places.length)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (hv : PlaceIs C (fw.places.get j) v.asIdeal)
    (P : PtK 𝕂) (hP : OverPl (p := p) C f (.inl v) P) :
    ∃ ξ η : 𝕂, P = some (ξ, η) ∧ aeval ξ (CompPoly.CPolynomial.toPoly fw.π) = 0 ∧
      η ^ C.n = aeval ξ (CompPoly.CPolynomial.toPoly f) := by
  have hfib := hs.fibs fw hfw
  obtain ⟨θ, hθ, rfl⟩ := (overPl_iff_root_of C f hf gw hgw B mc Bi mci s hs fw hfw _
    (List.get_mem _ _) v hv P).1 hP
  refine ⟨_, _, rfl, ?_, ((overPl_inl_iff C v _ _).1 hP).1.trans ?_⟩
  · have hθm : θ ∈ Risch.GCInt.rootsμ 𝕂 fw j := by
      have := (placeCheck_of ((checkFibre_spec hfib).1 (fw.places.get j) (List.get_mem fw.places j))).μIrr
      have hm : (CompPoly.CPolynomial.toPoly (fw.places.get j).μ).map (algebraMap ℚ 𝕂) ≠ 0 :=
        ((monic_of_checkIrrQZ this).map _).ne_zero
      rw [Risch.GCInt.rootsμ, Multiset.mem_toFinset, mem_roots hm, IsRoot, eval_map, ← aeval_def]
      exact hθ
    have := Risch.GCInt.π_α_root hfib j ⟨θ, hθm⟩
    rw [aeval_def, aeval_def]; exact this
  · rw [toKK, eval_map, ← aeval_def]

open Classical in
/-- **The reduced divisor at the reduction of a listed point** is the place's multiplicity. -/
theorem redDiv_at_red (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
    (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true) (hsep : SepRed p s f)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (k : Fin s.fins.length)
    (j : Fin (s.fins[(k : ℕ)]).places.length) (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hv : PlaceIs C ((s.fins[(k : ℕ)]).places.get j) v.asIdeal) (P : PtK 𝕂)
    (hP : OverPl (p := p) C f (.inl v) P) :
    redDiv (p := p) C f D (redPt P) = (m.fin.getD k []).getD j 0 := by
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨hmod, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hnK : ((C.n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res C.n hmod
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  have hπm : ∀ k' : Fin s.fins.length, (CompPoly.CPolynomial.toPoly (s.fins[(k' : ℕ)]).π).Monic :=
    fun k' => (pi_monic_irr C h s hs _ (List.getElem_mem k'.2)).1
  have hπi : ∀ k' : Fin s.fins.length, polyInt p (s.fins[(k' : ℕ)]).π = true :=
    fun k' => hsep.1 _ (List.getElem_mem k'.2)
  obtain ⟨ξ, η, rfl, hπ, hη⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF _ (List.getElem_mem k.2) j
    v hv P hP
  have hξ1 := (red_pt_facts C.n hn f hfi _ (hπm k) (hπi k) ξ η hπ hη).1
  have hred : redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
    simp [redPt, hξ1]
  -- the key: a point over a place of `D` reducing to the same point is the same, over `v`
  have key : ∀ (u : Place C) (P' : PtK 𝕂), D u ≠ 0 → OverPl (p := p) C f u P' →
      redPt P' = redPt (some (ξ, η)) → u = .inl v ∧ P' = some (ξ, η) := by
    intro u P' hDu hP' hrP
    rcases u with u | w
    · have hne : wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact hDu
      have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w u.asIdeal := by
        by_contra hno
        push Not at hno
        exact hne (wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
      obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
      obtain ⟨ξ', η', rfl, hπ', hη'⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF _ hfw ⟨j', hj'⟩
        u hPl P' hP'
      have hξ1' := (red_pt_facts C.n hn f hfi _ (hπm ⟨k', hk'⟩) (hπi ⟨k', hk'⟩) ξ' η' hπ' hη').1
      have hred' : redPt (some (ξ', η')) = some (Risch.JacK.rd ξ', Risch.JacK.rd η') := by
        simp [redPt, hξ1']
      rw [hred, hred'] at hrP
      simp only [Option.some.injEq, Prod.mk.injEq] at hrP
      obtain ⟨-, rfl, rfl⟩ := red_inj C.n hn hnK s f hfi hsep hπm ⟨k', hk'⟩ k ξ' η' ξ η hπ' hη' hπ hη
        hrP.1 hrP.2
      refine ⟨?_, rfl⟩
      exact overPl_atMostOne C hf gw hgw hgcd _ _ _ hP' hP
    · exfalso
      rcases P' with _ | ⟨ξ', η'⟩
      · rw [hred] at hrP; exact absurd hrP (by simp [redPt])
      · exact hP'
  have hDv : D (.inl v) = (m.fin.getD k []).getD j 0 := by
    rw [hD]; exact wdivFun_inl_of C hsF hm k k.2 j j.2 v hv
  rw [redDiv_apply C f D _ (insert (.inl v) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inl v)]
  · by_cases h0 : D (.inl v) = 0
    · rw [h0, zero_mul, ← hDv, h0]
    · rw [ptsRed_apply C f _ (overPl_finite C hf gw hgw _), hDv]
      have hc : ((overPl_finite C hf gw hgw (.inl v)).toFinset.filter
          fun P' => redPt P' = redPt (some (ξ, η))) = {some (ξ, η)} := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact (key _ _ h0 h1 h2).2
        · rintro rfl; exact ⟨hP, rfl⟩
      rw [hc, Finset.card_singleton, Nat.cast_one, mul_one]
  · intro u _ hu
    by_cases hDu : D u = 0
    · rw [hDu, zero_mul]
    · rw [ptsRed_apply C f _ (overPl_finite C hf gw hgw _)]
      have : ((overPl_finite C hf gw hgw u).toFinset.filter fun P' => redPt P' = redPt (some (ξ, η))) = ∅ := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        exact hu (key _ _ hDu h1 h2).1
      rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

open Classical in
/-- **Away from the fibres** the reduced divisor vanishes at affine points. -/
theorem redDiv_off (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
    (hs : checkSuppP C s = true) (m : Mults) (hsep : SepRed p s f)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (x y : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    redDiv (p := p) C f D (some (x, y)) = 0 := by
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  rw [redDiv_apply C f D _ D.support subset_rfl]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [ptsRed_apply C f _ (overPl_finite C hf gw hgw _)]
  have : ((overPl_finite C hf gw hgw u).toFinset.filter fun P' => redPt P' = some (x, y)) = ∅ := by
    ext P'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
      Finset.notMem_empty, iff_false, not_and]
    intro hP' hr
    rcases u with u | w
    · have hne : wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact Finsupp.mem_support_iff.1 hu
      have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w u.asIdeal := by
        by_contra hno
        push Not at hno
        exact hne (wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
      obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
      obtain ⟨ξ', η', rfl, hπ', hη'⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF _ hfw ⟨j', hj'⟩
        u hPl P' hP'
      obtain ⟨hξ1', -, hroot, -⟩ := red_pt_facts C.n hn f hfi _
        (pi_monic_irr C h s hs _ hfw).1 (hsep.1 _ hfw) ξ' η' hπ' hη'
      simp only [redPt, hξ1', if_true, Option.some.injEq, Prod.mk.injEq] at hr
      exact hx ⟨k', hk'⟩ (hr.1 ▸ hroot)
    · rcases P' with _ | ⟨ξ', η'⟩
      · simp [redPt] at hr
      · exact hP'
  rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]

open Classical in
/-- **At `∞`** the reduced divisor is the multiplicity at infinity. -/
theorem redDiv_none (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) (f : PQ)
    (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true) (s : WSupp)
    (hs : checkSuppP C s = true) (m : Mults) (hm : checkMults s m = true)
    (hsep : SepRed p s f) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    redDiv (p := p) C f D none = m.inf.getD 0 0 := by
  have hsF := checkSuppP_facts hs
  have hgw := bezout_of_goodRed5 hp5
  obtain ⟨-, hfi, -, -, -, -⟩ := goodRed5_unpack hp5
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hgcd : Nat.gcd C.n f.natDegree = 1 := by
    have h' := h
    simp only [superM1, inScope5, hf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    exact h'.1.1.1
  -- the place at infinity
  obtain ⟨w₀⟩ := exists_infPlace_of hsF (by omega)
  have hDw : D (.inr w₀) = m.inf.getD 0 0 := by
    obtain ⟨i, hi, hPl⟩ := inf_listed_of C hsF w₀
    have hlen := inf_places_length_of C f hf gw hgw hgcd hsF
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hD]; exact wdivFun_inr_of C hsF hm 0 hi w₀ hPl
  rw [redDiv_apply C f D _ (insert (.inr w₀) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inr w₀)]
  · rw [ptsRed_inr C f w₀, if_pos rfl, mul_one, hDw]
  · intro u hu hne
    rcases u with u | w
    · by_cases hDu : D (.inl u) = 0
      · rw [hDu, zero_mul]
      · rw [ptsRed_apply C f _ (overPl_finite C hf gw hgw _)]
        have : ((overPl_finite (p := p) C hf gw hgw (.inl u)).toFinset.filter fun P' => redPt P' = (none : PtK 𝓀[𝕂])) = ∅ := by
          ext P'
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
            Finset.notMem_empty, iff_false, not_and]
          intro hP' hr
          have hne' : wdivFun C s m (.inl u) ≠ 0 := by rw [← hD]; exact hDu
          have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w u.asIdeal := by
            by_contra hno
            push Not at hno
            exact hne' (wdivFun_inl_zero C u fun fw hfw w hw hPl => hno fw hfw w hw hPl)
          obtain ⟨fw, hfw, w, hw, hPl⟩ := hex
          obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hfw
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
          obtain ⟨ξ', η', rfl, hπ', hη'⟩ := pt_of_overPl C f hf gw hgw _ _ _ _ s hsF _ hfw ⟨j', hj'⟩
            u hPl P' hP'
          have hξ1' := (red_pt_facts C.n hn f hfi _ (pi_monic_irr C h s hs _ hfw).1 (hsep.1 _ hfw)
            ξ' η' hπ' hη').1
          simp [redPt, hξ1'] at hr
        rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
    · exact absurd (by rw [infPlace_unique C f hf hgcd gw hgw w w₀]) hne
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

end Risch.AlgC.M1
