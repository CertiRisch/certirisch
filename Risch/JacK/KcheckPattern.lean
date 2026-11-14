import Risch.JacK.KGlue

/-!
# ADR 0027 T7 (`kcheck_pattern`, Prop. 5.1; stage K4): the kernel criterion is sound

If `kcheck` passes, then for every embedding `σ : ℚ(√d) → ℚ̄_p` that agrees with `e`, the pair `X`
has the disc pattern (K1) over `ℚ̄_p`. The statement is ADR 0027's T7 verbatim (Appendix A, v2;
signed off 2026-11-14 with K0–K5).

Proof: `kcheck`'s checks are read over `𝕂 = ℚ̄_p` (`KGlue`, `FinPart`, `Trace`) and fed to
`pattern_core`: validity gives `V(α)² = F(α)` at the roots; `finPart` and the centre product give
`∏_{‖α‖≤1}(X − ᾱ) = ∏ (X − cᵢ)^{nᵢ}`; the multiplicities bound `#centres ≤ deg u ≤ g < p`, so
`freeRes` is no centre; `P̄` is `F`'s reduction; the Bézout witness is `(α − a)^{−M}` at the roots;
and each tested trace is the root sum, in `𝓂` by the reduction test (rational for a rational
pair, by conjugation).
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac Risch.Hyp CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- **T7 (Prop. 5.1, the criterion is sound; H-1).** If `kcheck` passes, then for every embedding
`σ` that agrees with `e`, the pair `X` satisfies the disc pattern (K1) over `ℚ̄_p`. -/
theorem kcheck_pattern {P : Lvl 0} {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [Fact (Nat.Prime e.p)]
    {X : MP (QF d)} {w : KWit} (hk : kcheck P e X w = true) (σ : QF d →+* PadicAlgCl e.p)
    (hσ : EmbAgrees σ e (ratMP X)) :
    K1Pattern (polyCl σ (polyQF d P)) (polyCl σ X.u) (polyCl σ X.v) := by
  unfold kcheck at hk
  cases hfp : finPart e X.u with
  | none => simp [hfp] at hk
  | some r =>
  obtain ⟨dfin, ub⟩ := r
  simp only [hfp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hval, hdeg1⟩, hgp⟩, hpint⟩, -⟩, -⟩, hcen⟩, hW⟩, hbez⟩, htr⟩ := hk
  obtain ⟨⟨⟨hcen1, hnodup⟩, hprod⟩, hdfin⟩ := hcen
  simp only [validRed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hval
  obtain ⟨⟨⟨⟨hodd, hmon⟩, hdegu⟩, hvdeg⟩, hdiv⟩ := hval
  have hvalid : X.Valid (polyQF d P) := ⟨hmon, hvdeg, hdiv⟩
  obtain ⟨hum, -, hdvd⟩ := (valid_iff _ _).1 hvalid
  have hpint' := pInt_all hpint
  -- the objects over `𝕂`
  set F := polyCl σ (polyQF d P) with hFdef
  set U := polyCl σ X.u with hUdef
  set V := polyCl σ X.v with hVdef
  set g := genus P with hgdef
  set m := w.cen.length with hmdef
  set cc : ℕ → ℕ := fun j => (w.cen.getD j (0, 0)).1 with hccdef
  set nn : ℕ → ℕ := fun j => (w.cen.getD j (0, 0)).2 with hnndef
  set a := freeRes e.p w.cen with hadef
  have hU : U.Monic := hum.map σ
  have hUdeg : U.natDegree = X.u.natDegree := by
    rw [hUdef, polyCl, hum.natDegree_map, CPolynomial.natDegree_toPoly]
  have hPdeg : (polyQF d P).natDegree = pdeg P := by
    rw [CPolynomial.natDegree_toPoly, natDegree_tp_polyQF]
  rw [hPdeg] at hodd hdegu
  have hUg : U.natDegree ≤ g := by rw [hUdeg]; exact hdegu
  have hFdeg : F.natDegree ≤ 2 * g + 1 :=
    (natDegree_F σ P).trans (by obtain ⟨k, hk⟩ := hodd; rw [hgdef, genus, hk]; omega)
  have hF : IntPoly F := intPoly_F σ hpint'
  -- `V(α)² = F(α)` at the roots
  have hroot : ∀ α ∈ U.roots, V.eval α ^ 2 = F.eval α := by
    intro α hα
    have hd := Polynomial.map_dvd σ hdvd
    rw [Polynomial.map_sub, Polynomial.map_pow] at hd
    have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero hd (eval_root σ hum hα)
    rw [eval_sub, eval_pow] at h0
    exact (sub_eq_zero.1 h0).symm
  -- the finite part
  have hag : ∀ j (q : ℚ), AgreesAt σ e (X.u.coeff j * (q : QF d)) := by
    intro j q
    rcases hσ with hr | hp
    · left
      have hz := (ratMP_spec hr).1 j
      generalize X.u.coeff j = z at hz ⊢
      simp [hz]
    · right; exact hp
  have hmon' : X.u.leadingCoeff = 1 := hmon
  obtain ⟨hcard, hub⟩ := finPart_spec hmon' σ hag hfp
  have hfin : finRed U = ∏ j ∈ Finset.range m,
      (Polynomial.X - Polynomial.C ((cc j : 𝓀[PadicAlgCl e.p]))) ^ nn j := by
    rw [← hub, ← hprod, foldl_mul_eq, one_mul, ← CPolynomial.toPolyRingHom_apply, map_list_prod,
      Polynomial.map_list_prod, List.map_map, List.map_map,
      list_prod_range_getD _ ((0 : ℕ), (0 : ℕ))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPolyRingHom_apply, CPolynomial.toPoly_pow,
      CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly, Polynomial.map_pow,
      Polynomial.map_sub, map_X, map_natCast, hccdef, hnndef, Polynomial.map_natCast]
  -- `#centres ≤ g < p`
  have hlen : m < e.p := by
    have h1 : m ≤ dfin := by
      rw [hdfin, hmdef, ← List.length_map (f := Prod.snd)]
      exact List.length_le_sum_of_one_le _ fun n hn => by
        obtain ⟨cn, hcn, rfl⟩ := List.mem_map.1 hn; exact hcen1 cn hcn
    have h2 : dfin ≤ g := by
      rw [← hcard]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        ((Polynomial.card_roots' U).trans hUg)
    omega
  have hinj : Function.Injective (zmodK (p := e.p)) := (zmodK (p := e.p)).injective
  have hcast : ∀ n : ℕ, (n : 𝓀[PadicAlgCl e.p]) = zmodK (n : ZMod e.p) := fun n => by
    rw [map_natCast]
  have hgetD : ∀ j (hj : j < m), w.cen.getD j (0, 0) = w.cen[j] := fun j hj => by
    rw [List.getD_eq_getElem]
  have hdist : ∀ j < m, ∀ k < m, (cc j : 𝓀[PadicAlgCl e.p]) = cc k → j = k := by
    intro j hj k hk h
    rw [hcast, hcast] at h
    have h' := hinj h
    have hl := (List.Nodup.getElem_inj_iff hnodup (hi := by simpa using hj)
      (hj := by simpa using hk)).1
    apply hl
    simp only [List.getElem_map]
    simp only [hccdef, hgetD j hj, hgetD k hk] at h'
    exact h'
  have ha : ∀ j < m, (a : 𝓀[PadicAlgCl e.p]) ≠ cc j := by
    intro j hj h
    rw [hcast, hcast] at h
    have := freeRes_spec w.cen hlen w.cen[j] (List.getElem_mem _)
    simp only [hccdef, hgetD j hj] at h
    exact this (hinj h)
  -- `P̄` is `F`'s reduction
  have hred : ∀ i, (redP F).eval (cc i : 𝓀[PadicAlgCl e.p]) =
      zmodK (CPolynomial.eval ((cc i : ℕ) : ZMod e.p) (pbarPoly e.p P)) := by
    intro i
    rw [hFdef, redP_F σ hpint', hcast, eval_map, eval₂_at_apply, CompPoly.CPolynomial.eval_toPoly]
  have hWe : ∀ i < m, (redP F).eval (cc i : 𝓀[PadicAlgCl e.p]) = 0 → Even (nn i) := by
    intro i hi h0
    rw [hred, map_eq_zero_iff _ hinj] at h0
    rcases hW w.cen[i] (List.getElem_mem _) with h | h
    · simp only [hccdef, hgetD i hi] at h0
      rw [h0] at h; simp at h
    · rw [Nat.even_iff]; simp only [hnndef, hgetD i hi]; exact h
  have htr' : ∀ i < m, (redP F).eval (cc i : 𝓀[PadicAlgCl e.p]) ≠ 0 →
      ‖(U.roots.map fun α => V.eval α * Wv m cc i α * ((α - (a : PadicAlgCl e.p)) ^ (m + g))⁻¹).sum‖
        < 1 := by
    intro i hi hne
    have hT := htr i (List.mem_range.2 hi)
    rcases hT with h | h
    · exfalso; apply hne
      rw [hred, map_eq_zero_iff _ hinj]
      simp only [hccdef]; exact h
    · have hTsum := trace_formula σ hum hdeg1 hbez w.cen i (v := X.v)
      rw [← hTsum]
      refine small_of_check σ ?_ h
      rcases hσ with hr | hp
      · left
        exact trace_im σ hum hdeg1 hbez (ratMP_spec hr).1 (ratMP_spec hr).2 w.cen i
      · right; exact hp
  exact pattern_core hUg hgp hF hFdeg hroot hfin hdist ha hWe htr'

end Risch.JacK
