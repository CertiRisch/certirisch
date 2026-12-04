import Risch.AlgC.M1.ResDivC0

/-!
# ADR 0054 stage M1e: every point over a factor of `D` comes from a witness (for `degW = 0`)

For a root `α` of a factor `π` of `D` and `β` with `βⁿ = T(α)`, some witness `w` of `fibreOf F C π`
and root `θ` of `μ_w` have `α_w(θ) = α`, `β_w(θ) = β` (`exists_witness_of_point`): a place through
`(α, β)` (`exists_dplace`) sees `FF C` (`π(x)` vanishes there), so it lies over a place of `FF C`
(M1-S18), finite (`x` is regular), containing `π`, hence listed (fibre completeness), and
`exists_theta` gives `θ`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.Hyp Polynomial IsDedekindDomain HahnSeries
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- At an infinite place `x` has negative order at `p`. -/
lemma x_order_neg_inr {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (w' : InfPlace inp.C) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inr w') a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) : (p.φ R.x).order < 0 := by
  have hX : algebraMap ℚ[X] (OC inp.C.atInf) X ∈ w'.1.asIdeal := w'.2
  have hlt := (w'.1.valuation_lt_one_iff_mem (K := FF inp.C.atInf) _).2 hX
  have hx0 : xF inp.C ≠ 0 := by
    rw [xF_eq_algebraMap]; intro h0
    exact X_ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hxval : Place.val inp.C (.inr w') (xF inp.C) =
      (w'.1.valuation (FF inp.C.atInf) (algebraMap ℚ[X] (FF inp.C.atInf) X))⁻¹ := by
    simp only [Place.val]
    rw [phiInf_xF, map_inv₀, xF_eq_algebraMap (C := inp.C.atInf)]
  have hne : Place.val inp.C (.inr w') (xF inp.C) ≠ 0 := by
    simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx0)
  have hX0 : w'.1.valuation (FF inp.C.atInf) (algebraMap ℚ[X] (FF inp.C.atInf) X) ≠ 0 := by
    rw [hxval] at hne; exact fun h0 => hne (by rw [h0, inv_zero])
  have hgt : 1 < Place.val inp.C (.inr w') (xF inp.C) := by
    rw [hxval]; exact (one_lt_inv₀ (zero_lt_iff.2 hX0)).2 hlt
  have hxord := hD (xF inp.C) (-WithZero.log (Place.val inp.C (.inr w') (xF inp.C))) hx0
    (by rw [neg_neg, WithZero.exp_log hne])
  rw [embR_x] at hxord
  have hlog : 0 < WithZero.log (Place.val inp.C (.inr w') (xF inp.C)) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hne, WithZero.exp_zero]; exact hgt
  rw [hxord]
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- An element of positive order at `p` lies in the prime under `p`. -/
lemma mem_of_order_pos {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (p : DPlace Ck L) (v : HeightOneSpectrum (OC inp.C)) (k : ℕ)
    (hD : ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C (.inl v) a = WithZero.exp (-j) →
      (p.φ (embR R a)).order = (k : ℤ) * j) (z : OC inp.C) (hz : (z : FF inp.C) ≠ 0)
    (hpos : 1 ≤ (p.φ (embR R z)).order) : z ∈ v.asIdeal := by
  have hvne : Place.val inp.C (.inl v) z ≠ 0 := by
    simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 hz
  have hord := hD _ (-WithZero.log (Place.val inp.C (.inl v) z)) hz (by rw [neg_neg, WithZero.exp_log hvne])
  rw [hord] at hpos
  have hj : 0 < -WithZero.log (Place.val inp.C (.inl v) z) := by
    by_contra hle; push Not at hle; nlinarith
  have hlt : Place.val inp.C (.inl v) z < 1 := by
    rw [← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  exact (v.valuation_lt_one_iff_mem (K := FF inp.C) _).1 hlt

/-- `exists_witness_of_point` from its inputs (generalized in place, ADR 0060 S3). -/
theorem exists_witness_of_point_of (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    {T s t : PQ} (hT : superF inp.C = some T) (hsq : Squarefree (tp T))
    (hd1 : 1 ≤ T.natDegree) (hbez : s * T + t * CPolynomial.derivative T = 1) (R : AlgReal inp Ck L)
    (hirr : Irreducible R.fK)
    (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (α β : Ck)
    (hα : ((tp π).map (algebraMap ℚ Ck)).eval α = 0) (hβ : β ^ inp.C.n = (tCk T).eval α) :
    ∃ i : Fin (fibreOf F inp.C π).places.length, ∃ θ ∈ rootsμ Ck (fibreOf F inp.C π) i,
      evθ θ ((fibreOf F inp.C π).places.get i).α = α ∧
        evθ θ (lget ((fibreOf F inp.C π).places.get i).ys 0) = β := by
  classical
  obtain ⟨p, Dp, hpψ, hpy, -⟩ := exists_dplace_of R hirr (R.deg_of hirr) hT hsq hd1 α β hβ
  have hx : p.φ R.x = Dp.s := by rw [← R.ψ_X, hpψ, Hyp.expand_X]
  have hsα : (1 : WithTop ℤ) ≤ (Dp.s - Cc α).orderTop := by
    rw [Dp.hse]; exact_mod_cast Dp.he
  have hc0 : Dp.s.coeff 0 = α := by
    have := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := Dp.s - Cc α) (i := 0) (lt_of_lt_of_le (by norm_num) hsα)
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at this
    exact this
  have hx0 : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    rw [hx, show Dp.s = (Dp.s - Cc α) + Cc α by ring]
    refine le_trans (le_min (le_trans (by norm_num) hsα) ?_) HahnSeries.min_orderTop_le_orderTop_add
    by_cases h0 : α = 0
    · rw [h0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · rw [HahnSeries.C_apply, HahnSeries.orderTop_single h0]; rfl
  -- `π(x)` has positive order at `p`
  have hπ0 : algebraMap ℚ[X] (FF inp.C) (tp π) ≠ 0 := by
    intro h0; exact hπirr.ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hφ0 : p.φ (embR R (algebraMap ℚ[X] (FF inp.C) (tp π))) ≠ 0 :=
    (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hπ0)
  have hpos : 1 ≤ (p.φ (embR R (algebraMap ℚ[X] (FF inp.C) (tp π)))).order := by
    obtain ⟨h0, hc⟩ := coeff_zero_eval₂ (RingHom.id Ck) (p.φ R.x) hx0 ((tp π).map (algebraMap ℚ Ck))
    rw [RingHom.comp_id, eval₂_id, hx, hc0, hα, ← hx, eval₂_map, ← phi_embR_ιA] at hc
    rw [RingHom.comp_id, eval₂_map, ← phi_embR_ιA] at h0
    have h00 : 0 ≤ (p.φ (embR R (algebraMap ℚ[X] (FF inp.C) (tp π)))).order := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0] at h0; exact_mod_cast h0
    by_contra hlt
    have h' : (p.φ (embR R (algebraMap ℚ[X] (FF inp.C) (tp π)))).order = 0 := by omega
    exact HahnSeries.coeff_orderTop_ne (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, h']) hc
  -- the place of `FF C` under `p`
  obtain ⟨P, k, hk, hD⟩ := dplace_over_of Ck L R p ⟨_, hπ0, by omega⟩
  cases P with
  | inr w' =>
    exfalso
    have := x_order_neg_inr R p w' k hk hD
    have hφx0 : p.φ R.x ≠ 0 := by
      rw [← embR_x]; refine (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ?_)
      rw [xF_eq_algebraMap]; intro h0
      exact X_ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφx0] at hx0
    have : (0 : ℤ) ≤ (p.φ R.x).order := by exact_mod_cast hx0
    omega
  | inl v =>
    have hmem := mem_of_order_pos R p v k hD (algebraMap ℚ[X] (OC inp.C) (tp π)) hπ0 hpos
    obtain ⟨i, hi⟩ := listed_of_pi_mem_of F hT hbez π hπm hπirr v hmem
    have hys : 0 < ((fibreOf F inp.C π).places.get i).ys.length := by
      have := (fibreOfN_prec_of F inp.C (two_le_n_of_superF hT) π 2 le_rfl ((fibreOf F inp.C π).places.get i)
        (by rw [← fibreOf_eq]; exact List.get_mem _ _)).1
      omega
    obtain ⟨θ, hθ, hθα, hθβ⟩ := exists_theta_of hT R p (fibreOf F inp.C π)
      (checkFibre_fibreOf_of F hT hbez π hπm hπirr) i hys v hi k hk hD
    refine ⟨i, θ, ?_, by rw [hθα, hx, hc0], by rw [hθβ, hpy, Dp.hYc]⟩
    have pc := placeCheck_get (checkFibre_fibreOf_of F hT hbez π hπm hπirr) i
    have hm := monic_of_checkIrrQZ pc.μIrr
    unfold Risch.GCInt.rootsμ
    rw [Multiset.mem_toFinset, mem_roots ((hm.map _).ne_zero), IsRoot, eval_map]
    exact hθ

/-- **Every point over a factor of `D` comes from a witness.** -/
theorem exists_witness_of_point (F : FactorDeliverable) {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    (hS : superM1 inp.C = true) {T : PQ} (hT : superF inp.C = some T) (R : AlgReal inp Ck L)
    (π : PQ) (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (α β : Ck)
    (hα : ((tp π).map (algebraMap ℚ Ck)).eval α = 0) (hβ : β ^ inp.C.n = (tCk T).eval α) :
    ∃ i : Fin (fibreOf F inp.C π).places.length, ∃ θ ∈ rootsμ Ck (fibreOf F inp.C π) i,
      evθ θ ((fibreOf F inp.C π).places.get i).α = α ∧
        evθ θ (lget ((fibreOf F inp.C π).places.get i).ys 0) = β := by
  obtain ⟨T', s, t, hT', hsq, hd1, hbez⟩ := superM1_in hS
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  exact exists_witness_of_point_of F hT' hsq hd1 hbez R (R.fK_irreducible hS) π hπm hπirr α β hα hβ

end Risch.AlgC.M1
