import Risch.AlgC.M4.P7.DescP
import Risch.AlgC.M3.BiInfMax
import Risch.AlgC.M1.DescentCoord

/-!
# ADR 0062 P7 (D, descent): polynomial coordinates on class P (`coord_poly_P`)

An element `z` of a realization with `ord φ(z) ≥ 0` wherever `ord φ(x) ≥ 0` has polynomial coordinates
`z = Σₖ bₖ(x) yᵏ`, `bₖ ∈ Ck[x]`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.Hyp

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma lsub_orderTop (e : ℕ) (he : 0 < e) (f : LaurentSeries Ck) (m : ℤ) (hf : ((m : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (hm : 0 ≤ m) : (((e : ℤ) * m : ℤ) : WithTop ℤ) ≤ (lsub 1 one_ne_zero e he f).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  by_cases hd : (e : ℤ) ∣ j
  · obtain ⟨n', rfl⟩ := hd
    rw [lsub_coeff_mul, one_zpow, one_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    have h1 := WithTop.coe_lt_coe.1 hj
    have : n' < m := by
      by_contra hc
      push Not at hc
      have : (e : ℤ) * m ≤ (e : ℤ) * n' := mul_le_mul_of_nonneg_left hc (by positivity)
      omega
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 this) hf
  · exact lsub_coeff_of_not_dvd _ _ _ _ _ hd

lemma lsub_coeff0 (e : ℕ) (he : 0 < e) (f : LaurentSeries Ck) :
    (lsub 1 one_ne_zero e he f).coeff 0 = f.coeff 0 := by
  have := lsub_coeff_mul (1 : Ck) one_ne_zero e he f 0
  rwa [mul_zero, zpow_zero, one_mul] at this

/-- `φ ∘ ψ` at a branch place `x ↦ α + Tᵉ` is the expansion at `α` followed by `T ↦ Tᵉ`. -/
lemma phi_psi_lsub (hC : ClassP inp.C) (R : AlgReal inp Ck L) (p : DPlace Ck L) (α : Ck) (e : ℕ) (he : 0 < e)
    (hpx : p.φ R.x = algebraMap Ck (LaurentSeries Ck) α + T ^ e) (w : RatFunc Ck) :
    p.φ ((toGP R hC).ψ w) = lsub 1 one_ne_zero e he (expand _ (isTransc_shift α) w) := by
  have h : p.φ.comp (toGP R hC).ψ = (lsub 1 one_ne_zero e he).comp (expand _ (isTransc_shift α)) := by
    refine Risch.G0.ringHom_ext_RF (fun c => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, GReal.ψ_C, p.φ_C, Risch.Hyp.expand_C, lsub_algebraMap,
        Risch.GCInt.C_eq_algebraMap]
    · rw [RingHom.comp_apply, RingHom.comp_apply, GReal.ψ_X, Risch.Hyp.expand_X, lsub_shift]
      exact hpx
  exact RingHom.congr_fun h w

/-- **`φ(y)` has order `≥ 0` where `φ(x)` is a power series** (`y` is integral over `ℚ[x]`). -/
lemma phi_y_nonneg (R : AlgReal inp Ck L) (p : DPlace Ck L) (u₀ : PowerSeries Ck)
    (hx : p.φ R.x = HahnSeries.ofPowerSeries ℤ Ck u₀) : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
  set ψ : ℚ[X] →+* PowerSeries Ck := eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) u₀ with hψ
  have hcomp : (HahnSeries.ofPowerSeries ℤ Ck).comp ψ = eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (p.φ R.x) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((HahnSeries.ofPowerSeries ℤ Ck).comp ψ).comp Polynomial.C)
        ((eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (p.φ R.x)).comp Polynomial.C))
    · simp [ψ, hx]
  refine Risch.AlgC.M3.orderTop_nonneg_of_root (p.φ R.y) (inp.C.toPoly.map ψ)
    ((Risch.GC.K.toPoly_monic _).map _) ?_
  rw [eval₂_map, show algebraMap (PowerSeries Ck) (LaurentSeries Ck) = HahnSeries.ofPowerSeries ℤ Ck from rfl, hcomp]
  exact φ_curve R p

/-- **At a root `β` of multiplicity `e` of `F(α, ·)`, a polynomial `G` with `ord G(φ(y)) ≥ e` at `β`'s branch place
has a root of multiplicity `≥ e` at `β`.** -/
lemma mult_ge_of_branch (hC : ClassP inp.C) (R : AlgReal inp Ck L) (α β : Ck)
    (hβ : β ∈ ((FCk Ck inp.C).map (evalRingHom α)).roots) (G : Ck[X]) (hG0 : G ≠ 0)
    (hord : ∀ p : DPlace Ck L, p.φ R.x = algebraMap Ck (LaurentSeries Ck) α +
        T ^ rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) → (p.φ R.y).coeff 0 = β →
      ((rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) : ℤ) : WithTop ℤ) ≤
        (G.eval₂ HahnSeries.C (p.φ R.y)).orderTop) :
    rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) ≤ rootMultiplicity β G := by
  classical
  set f := (FCk Ck inp.C).map (evalRingHom α) with hf
  have hf0 : f ≠ 0 := ((FCk_monic Ck inp.C).map _).ne_zero
  set e := rootMultiplicity β f with he
  have he0 : 0 < e := (rootMultiplicity_pos hf0).2 ((mem_roots hf0).1 hβ)
  obtain ⟨Rs, hRc, hRs⟩ := root_data (inp := gin inp) hC α β hβ
  obtain ⟨ζ, hζ⟩ : Rs.Nonempty := Finset.card_pos.1 (by rw [hRc]; exact he0)
  obtain ⟨p, hpx, hp0, hp1⟩ := exists_place_fin (toGP R hC) α β ζ hf0 e he.symm he0 (hRs ζ hζ).1 (hRs ζ hζ).2 e he0
    dvd_rfl
  have hpx' : p.φ R.x = algebraMap Ck (LaurentSeries Ck) α + T ^ e := hpx
  have hp0' : (p.φ R.y).coeff 0 = β := hp0
  have hp1' : (p.φ R.y).coeff 1 = ζ := by have := hp1; rwa [Nat.div_self he0] at this
  have hy : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
    refine phi_y_nonneg R p (PowerSeries.C α + PowerSeries.X ^ e) ?_
    rw [hpx', map_add, map_pow, HahnSeries.ofPowerSeries_X, ← Risch.GCInt.C_eq_algebraMap,
      HahnSeries.ofPowerSeries_C, T]
  have h := hord p hpx' hp0'
  -- `G = (Y − β)^m · H`, `H(β) ≠ 0`
  obtain ⟨H, hGH, hHβ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG0 β
  set m := rootMultiplicity β G with hm
  have hHβ' : H.eval β ≠ 0 := fun h0 => hHβ (dvd_iff_isRoot.2 h0)
  have hH := coeff0_evalC hy H
  rw [hp0'] at hH
  have hHne : H.eval₂ HahnSeries.C (p.φ R.y) ≠ 0 := fun h0 => hHβ' (by rw [← hH.2, h0, HahnSeries.coeff_zero])
  have hHord : (H.eval₂ HahnSeries.C (p.φ R.y)).order = 0 := by
    have h1 : 0 ≤ (H.eval₂ HahnSeries.C (p.φ R.y)).order := by
      have := hH.1; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hHne] at this; exact_mod_cast this
    by_contra hne
    exact hHβ' (by rw [← hH.2]; exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_ne h1 (Ne.symm hne)))
  by_cases he1 : e = 1
  · -- `e = 1`: the constant coefficient `G(β)` vanishes
    rw [he1] at h ⊢
    have hG := coeff0_evalC hy G
    rw [hp0'] at hG
    have hGβ : G.eval β = 0 := by
      rw [← hG.2]; exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by norm_num) h)
    exact Nat.one_le_iff_ne_zero.2 fun h0 => hG0 (rootMultiplicity_eq_zero_iff.1 h0 hGβ)
  · -- `e ≥ 2`: `F_y(α, β) = 0`, so `F_x(α, β) ≠ 0` (smoothness), so `ζ ≠ 0` and `ord (φ(y) − β) = 1`
    have hζ0 : ζ ≠ 0 := by
      intro hz0
      have hQ := (hRs ζ hζ).1
      rw [hz0, Q0, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_C, zero_pow (show rootMultiplicity β (map (evalRingHom α) (FCk Ck (gin inp).C)) ≠ 0 from he0.ne'), mul_zero,
        add_zero, bco_one_zero] at hQ
      have hfy : (derivative f).IsRoot β :=
        (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hf0).1 (by rw [← he]; omega) 1 le_rfl
      have hsm := (Risch.AlgC.M4.P4.smoothProjP_any Ck inp.C hC).1 α β ((mem_roots hf0).1 hβ)
      rcases hsm with hx | hyy
      · exact hx hQ
      · apply hyy
        rw [hf, derivative_map] at hfy
        exact hfy
    set d := p.φ R.y - HahnSeries.C β with hd
    have hdc0 : d.coeff 0 = 0 := by rw [hd, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, hp0', sub_self]
    have hdc1 : d.coeff 1 = ζ := by
      rw [hd, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by norm_num), sub_zero, hp1']
    have hd0 : d ≠ 0 := fun h0 => hζ0 (by rw [← hdc1, h0, HahnSeries.coeff_zero])
    have hdtop : (0 : WithTop ℤ) ≤ d.orderTop :=
      le_trans (le_min hy (nn_C β).1) (HahnSeries.min_orderTop_le_orderTop_sub)
    have hd1 : d.order = 1 := by
      have h0 : 0 ≤ d.order := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd0] at hdtop; exact_mod_cast hdtop
      have hne0 : d.order ≠ 0 := fun h0' => by
        have := (HahnSeries.coeff_order_eq_zero (x := d)).not.2 hd0; rw [h0', hdc0] at this; exact this rfl
      have hle : d.order ≤ 1 := HahnSeries.order_le_of_coeff_ne_zero (by rw [hdc1]; exact hζ0)
      omega
    have hdeval : G.eval₂ HahnSeries.C (p.φ R.y) = d ^ m * H.eval₂ HahnSeries.C (p.φ R.y) := by
      rw [hGH, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
    have hprod : d ^ m * H.eval₂ HahnSeries.C (p.φ R.y) ≠ 0 := mul_ne_zero (pow_ne_zero _ hd0) hHne
    rw [hdeval, ← HahnSeries.order_eq_orderTop_of_ne_zero hprod, HahnSeries.order_mul (pow_ne_zero _ hd0) hHne,
      HahnSeries.order_pow, hHord, add_zero, hd1, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h

lemma ot_mul_ge {a b : LaurentSeries Ck} {A : WithTop ℤ} (ha : A ≤ a.orderTop) (hb : (0 : WithTop ℤ) ≤ b.orderTop) :
    A ≤ (a * b).orderTop :=
  le_trans (by simpa using add_le_add ha hb) HahnSeries.orderTop_add_le_mul

lemma ot_sum_ge {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries Ck) {A : WithTop ℤ}
    (h : ∀ i ∈ s, A ≤ (f i).orderTop) : A ≤ (∑ i ∈ s, f i).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => (HahnSeries.le_orderTop_iff_forall.1 (h i hi)) j hj

lemma ot_sub_ge {a b : LaurentSeries Ck} {A : WithTop ℤ} (ha : A ≤ a.orderTop) (hb : A ≤ b.orderTop) :
    A ≤ (a - b).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.coeff_sub, HahnSeries.le_orderTop_iff_forall.1 ha j hj, HahnSeries.le_orderTop_iff_forall.1 hb j hj,
    sub_zero]

lemma ot_single_mul_ge (b : ℤ) (x : LaurentSeries Ck) (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    ((b : ℤ) : WithTop ℤ) ≤ (HahnSeries.single b (1 : Ck) * x).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.coeff_single_mul, one_mul]
  exact HahnSeries.le_orderTop_iff_forall.1 hx _ (WithTop.coe_lt_coe.2 (by have := WithTop.coe_lt_coe.1 hj; omega))

/-- **No poles over `α`.** If `z = Σ ψ(Wₖ) yᵏ` has order `≥ 0` at every branch place over `x = α`, the expansions of
the `Wₖ` at `α` have no polar part. Otherwise the leading polar coefficients `cₖ` give `G = Σ cₖ Yᵏ ≠ 0`, of degree
`< n`, with a root of multiplicity `≥ e_β` at every root `β` of `F(α, ·)`; these multiplicities add up to `n`. -/
lemma noPole_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (z : L) (W : ℕ → RatFunc Ck)
    (hW : z = ∑ k ∈ Finset.range inp.C.n, (toGP R hC).ψ (W k) * R.y ^ k)
    (hz : ∀ (q : DPlace Ck L) (α : Ck) (e : ℕ), 0 < e → q.φ R.x = algebraMap Ck (LaurentSeries Ck) α + T ^ e →
      (0 : WithTop ℤ) ≤ (q.φ z).orderTop) (α : Ck) :
    ∀ k < inp.C.n, ∀ j < (0 : ℤ), (expand _ (isTransc_shift α) (W k)).coeff j = 0 := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℕ → LaurentSeries Ck, E = fun k => expand _ (isTransc_shift α) (W k) := ⟨_, rfl⟩
  have hEk : ∀ k, expand _ (isTransc_shift α) (W k) = E k := fun k => by rw [hE]
  simp only [hEk]
  have hex : ∃ m : ℕ, ∀ k < inp.C.n, ∀ j < -(m : ℤ), (E k).coeff j = 0 := by
    refine ⟨∑ k ∈ Finset.range inp.C.n, (-(E k).order).toNat, fun k hk j hj => ?_⟩
    by_cases h0 : E k = 0
    · rw [h0, HahnSeries.coeff_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      have h1 : (-(E k).order).toNat ≤ ∑ k ∈ Finset.range inp.C.n, (-(E k).order).toNat :=
        Finset.single_le_sum (f := fun k => (-(E k).order).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
      have h2 : -(E k).order ≤ ((-(E k).order).toNat : ℤ) := Int.self_le_toNat _
      omega
  by_cases hm0 : Nat.find hex = 0
  · have := Nat.find_spec hex
    rw [hm0] at this
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hP1 := Nat.find_spec hex
  rw [hm] at hP1
  have hPm := Nat.find_min hex (show m < Nat.find hex by omega)
  push Not at hPm
  obtain ⟨k1, hk1, j1, hj1, hc1⟩ := hPm
  have hj1' : j1 = -((m + 1 : ℕ) : ℤ) := by
    by_contra hne
    exact hc1 (hP1 k1 hk1 j1 (by push_cast at hne ⊢; omega))
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Ck, c = fun k => (E k).coeff (-((m + 1 : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hck1 : c k1 ≠ 0 := by rw [hc]; dsimp only; rw [← hj1']; exact hc1
  obtain ⟨G, hG⟩ : ∃ G : Ck[X], G = ∑ k ∈ Finset.range inp.C.n, C (c k) * X ^ k := ⟨_, rfl⟩
  have hGc : G.coeff k1 = c k1 := by
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range inp.C.n) k1 c, if_pos (Finset.mem_range.2 hk1)]
  have hG0 : G ≠ 0 := fun h0 => hck1 (by rw [← hGc, h0, coeff_zero])
  have hn1 : 1 ≤ inp.C.n := by have := hC.1.1; omega
  have hGdeg : G.natDegree < inp.C.n := by
    have : G.natDegree ≤ inp.C.n - 1 := by
      rw [hG]
      exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hk; omega)
    omega
  -- the multiplicity bound at every root
  set f := (FCk Ck inp.C).map (evalRingHom α) with hf
  have hf0 : f ≠ 0 := ((FCk_monic Ck inp.C).map _).ne_zero
  have hmult : ∀ β ∈ f.roots, rootMultiplicity β f ≤ rootMultiplicity β G := by
    intro β hβ
    refine mult_ge_of_branch hC R α β hβ G hG0 fun p hpx _ => ?_
    have he0 : 0 < rootMultiplicity β f := (rootMultiplicity_pos hf0).2 ((mem_roots hf0).1 hβ)
    set e := rootMultiplicity β f with he
    have hphi : ∀ k, p.φ ((toGP R hC).ψ (W k)) = lsub 1 one_ne_zero e he0 (E k) := fun k => by
      rw [← hEk]; exact phi_psi_lsub hC R p α e he0 hpx (W k)
    have hpz : p.φ z = ∑ k ∈ Finset.range inp.C.n, lsub 1 one_ne_zero e he0 (E k) * p.φ R.y ^ k := by
      rw [hW, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hphi]
    have hy : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
      refine phi_y_nonneg R p (PowerSeries.C α + PowerSeries.X ^ e) ?_
      rw [hpx, map_add, map_pow, HahnSeries.ofPowerSeries_X, ← Risch.GCInt.C_eq_algebraMap,
        HahnSeries.ofPowerSeries_C, T]
    have hyk : ∀ k : ℕ, (0 : WithTop ℤ) ≤ (p.φ R.y ^ k).orderTop := fun k => by
      induction k with
      | zero => rw [pow_zero]; exact (nn_C (1 : Ck)).1.trans_eq (by rw [map_one])
      | succ k ih => rw [pow_succ]; exact ot_mul_ge ih hy
    have hsing : lsub 1 one_ne_zero e he0 (HahnSeries.single ((m + 1 : ℕ) : ℤ) (1 : Ck)) =
        HahnSeries.single ((e : ℤ) * ((m + 1 : ℕ) : ℤ)) (1 : Ck) := by
      rw [lsub_single, one_zpow, one_mul]
    -- the shifted pieces `Tᵐ⁺¹ Eₖ − cₖ` have order `≥ 1`
    have hF : ∀ k < inp.C.n, ((1 : ℤ) : WithTop ℤ) ≤
        (HahnSeries.single ((m + 1 : ℕ) : ℤ) (1 : Ck) * E k - HahnSeries.C (c k)).orderTop := by
      intro k hk
      rw [HahnSeries.le_orderTop_iff_forall]
      intro j hj
      have hj' := WithTop.coe_lt_coe.1 hj
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, HahnSeries.C_apply]
      rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hlt | heq
      · rw [hP1 k hk _ (by omega), HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [heq, HahnSeries.coeff_single_same, hc]
        simp
    have hident : G.eval₂ HahnSeries.C (p.φ R.y) =
        HahnSeries.single ((e : ℤ) * ((m + 1 : ℕ) : ℤ)) (1 : Ck) * p.φ z -
          ∑ k ∈ Finset.range inp.C.n, lsub 1 one_ne_zero e he0
            (HahnSeries.single ((m + 1 : ℕ) : ℤ) (1 : Ck) * E k - HahnSeries.C (c k)) * p.φ R.y ^ k := by
      rw [hG, eval₂_finsetSum, hpz, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_sub, map_mul, hsing, Risch.GCInt.C_eq_algebraMap,
        lsub_algebraMap, ← Risch.GCInt.C_eq_algebraMap]
      ring
    rw [hident]
    refine ot_sub_ge ?_ (ot_sum_ge _ _ fun k hk => ot_mul_ge ?_ (hyk k))
    · refine le_trans ?_ (ot_single_mul_ge _ _ (hz p α e he0 hpx))
      exact WithTop.coe_le_coe.2 (by push_cast; nlinarith)
    · have := lsub_orderTop e he0 _ 1 (hF k (Finset.mem_range.1 hk)) zero_le_one
      rwa [mul_one] at this
  -- count roots
  have hle : f.roots ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro β
    rw [count_roots, count_roots]
    by_cases hβ : β ∈ f.roots
    · exact hmult β hβ
    · rw [rootMultiplicity_eq_zero (fun h => hβ ((mem_roots hf0).2 h))]; exact Nat.zero_le _
  have hcard := (Multiset.card_le_card hle).trans (card_roots' G)
  rw [IsAlgClosed.card_roots_eq_natDegree, hf, (FCk_monic Ck inp.C).natDegree_map, FCk_natDegree Ck inp.C hC.1.2.1]
    at hcard
  omega

/-- **P7 descent: polynomial coordinates on class P.** An element with order `≥ 0` at every finite branch place has
polynomial coordinates in the basis `1, y, …, yⁿ⁻¹`. -/
theorem coord_poly_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (z : L)
    (hz : ∀ (q : DPlace Ck L) (α : Ck) (e : ℕ), 0 < e → q.φ R.x = algebraMap Ck (LaurentSeries Ck) α + T ^ e →
      (0 : WithTop ℤ) ≤ (q.φ z).orderTop) :
    ∃ b : ℕ → Ck[X], z = ∑ k ∈ Finset.range inp.C.n, aeval R.x (b k) * R.y ^ k := by
  classical
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  obtain ⟨W, hW⟩ := (toGP R hC).decomp
    (Risch.K0.Wrap.basisFacts_ofK (P6.basisFacts_powP inp.C hC.1.2.1 (by have := hC.1.1; omega))) z
  have hpol : ∀ k < inp.C.n, ∃ b : Ck[X], W k = algebraMap Ck[X] (RatFunc Ck) b := fun k hk =>
    M1.ratFunc_poly (W k) fun α hW0 => by
      by_contra hneg
      push Not at hneg
      have hne : expand _ (isTransc_shift α) (W k) ≠ 0 := fun h0 => by rw [h0, HahnSeries.order_zero] at hneg; omega
      exact (HahnSeries.coeff_order_eq_zero (x := expand _ (isTransc_shift α) (W k))).not.2 hne (noPole_P hC R z W hW hz α k hk _ hneg)
  choose! b hb using hpol
  refine ⟨b, hW.trans (Finset.sum_congr rfl fun k hk => ?_)⟩
  rw [hb k (Finset.mem_range.1 hk), GReal.ψ_algebraMap]
  rfl

end Risch.AlgC.M4.P7
