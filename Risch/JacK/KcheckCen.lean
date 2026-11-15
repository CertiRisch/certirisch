import Risch.JacK.KcheckPattern

/-!
# ADR 0027 (amendment of 2026-11-14): `kcheck` certifies `F_p`-rational `x`-centres

T9 obtains T8's `hcen` from `kcheck`: `finPart_spec` and the centre product give
`∏_{‖α‖≤1}(X − ᾱ) = ∏ (X − cᵢ)^{nᵢ}` over the residue field, so every integral root `α` of `u`
reduces to some `cᵢ ∈ F_p`, i.e. lies in the disc of the point `cᵢ ∈ ℤ_p`.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac Risch.Hyp CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- **`kcheck` gives `hcen`**: every integral root of `u` is within `< 1` of a point of `ℤ_p`. -/
theorem kcheck_hcen {P : Lvl 0} {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [Fact (Nat.Prime e.p)]
    {X : MP (QF d)} {w : KWit} (hk : kcheck P e X w = true) (σ : QF d →+* PadicAlgCl e.p)
    (hσ : EmbAgrees σ e (ratMP X)) :
    ∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[e.p], ‖α - (c : PadicAlgCl e.p)‖ < 1 := by
  unfold kcheck at hk
  cases hfp : finPart e X.u with
  | none => simp [hfp] at hk
  | some r =>
  obtain ⟨dfin, ub⟩ := r
  simp only [hfp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hval, -⟩, -⟩, -⟩, -⟩, -⟩, hcen⟩, -⟩, -⟩, -⟩ := hk
  obtain ⟨⟨-, hprod⟩, -⟩ := hcen
  simp only [validRed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hval
  obtain ⟨⟨⟨⟨-, hmon⟩, -⟩, -⟩, -⟩ := hval
  set U := polyCl σ X.u with hUdef
  set m := w.cen.length with hmdef
  set cc : ℕ → ℕ := fun j => (w.cen.getD j (0, 0)).1 with hccdef
  set nn : ℕ → ℕ := fun j => (w.cen.getD j (0, 0)).2 with hnndef
  have hag : ∀ j (q : ℚ), AgreesAt σ e (X.u.coeff j * (q : QF d)) := by
    intro j q
    rcases hσ with hr | hp
    · left
      have hz := (ratMP_spec hr).1 j
      generalize X.u.coeff j = z at hz ⊢
      simp [hz]
    · right; exact hp
  have hmon' : X.u.leadingCoeff = 1 := hmon
  obtain ⟨-, hub⟩ := finPart_spec hmon' σ hag hfp
  have hfin : finRed U = ∏ j ∈ Finset.range m,
      (Polynomial.X - Polynomial.C ((cc j : 𝓀[PadicAlgCl e.p]))) ^ nn j := by
    rw [← hub, ← hprod, foldl_mul_eq, one_mul, ← CPolynomial.toPolyRingHom_apply, map_list_prod,
      Polynomial.map_list_prod, List.map_map, List.map_map,
      list_prod_range_getD _ ((0 : ℕ), (0 : ℕ))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, CPolynomial.toPolyRingHom_apply, CPolynomial.toPoly_pow,
      CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly, Polynomial.map_pow,
      Polynomial.map_sub, map_X, map_natCast, hccdef, hnndef, Polynomial.map_natCast]
  intro α hα h1
  have hαf : α ∈ finRoots U := Multiset.mem_filter.2 ⟨hα, h1⟩
  have hr : rd α ∈ (finRed U).roots := by
    rw [finRed_roots]; exact Multiset.mem_map_of_mem _ hαf
  have h0 : (finRed U).eval (rd α) = 0 := (mem_roots (finRed_monic U).ne_zero).1 hr
  rw [hfin, eval_prod] at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h0
  rw [eval_pow, eval_sub, eval_X, eval_C] at hj
  have hj' : rd α = (cc j : 𝓀[PadicAlgCl e.p]) := sub_eq_zero.1 (eq_zero_of_pow_eq_zero hj)
  refine ⟨(cc j : ℤ_[e.p]), ?_⟩
  have hcast : ((cc j : ℤ_[e.p]) : PadicAlgCl e.p) = (((cc j : 𝒪[PadicAlgCl e.p])) : PadicAlgCl e.p) := by
    simp
  have hc1 : ‖((cc j : ℤ_[e.p]) : PadicAlgCl e.p)‖ ≤ 1 := by
    rw [hcast]; exact (mem_integer_iff' _).1 (cc j : 𝒪[PadicAlgCl e.p]).2
  rw [← rd_eq_iff h1 hc1, hj', hcast, rd_coe, map_natCast]

end Risch.JacK
