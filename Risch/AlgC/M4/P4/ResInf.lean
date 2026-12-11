import Risch.AlgC.M4.P4.ResFin

/-!
# ADR 0062 P4, L7 (infinity): the residue at an arbitrary place over `x = ∞`

At a `DPlace` `p` with `ord φ(x) = −e`, `u = φ(1/x)` is a power series of order `e`, and `φ = Ψ̃_u ∘ φ₀`, where `φ₀` is the
normalized place at the root `β = φ(y/x)(0)` of `topF` and `Ψ̃_u` substitutes `u` for the parameter (Hensel uniqueness
identifies `φ(y/x)` with the substituted branch). The residue chain rule `res(Ψ̃_u(g)·u′) = e·res(g)` then gives
`res_p = e·res_{φ₀}`.
-/

open Polynomial

namespace Risch.AlgC.M4.P4

open Risch.GC Risch.GCInt Risch.Hyp Risch.Hyp.Laurent

section Subst

variable {Ck : Type} [Field Ck] (u₀ : PowerSeries Ck) (hu : PowerSeries.constantCoeff u₀ = 0)

/-- `F(U) ↦ F(u₀)` on power series. -/
noncomputable def psub : PowerSeries Ck →+* PowerSeries Ck :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hu) : PowerSeries Ck →ₐ[Ck] PowerSeries Ck)

theorem psub_X : psub u₀ hu PowerSeries.X = u₀ :=
  PowerSeries.substAlgHom_X (PowerSeries.HasSubst.of_constantCoeff_zero' hu)

theorem psub_C (c : Ck) : psub u₀ hu (PowerSeries.C c) = PowerSeries.C c := by
  rw [psub, RingHom.coe_coe, ← PowerSeries.algebraMap_eq (R := Ck), AlgHom.commutes]

variable (hu0 : u₀ ≠ 0)

/-- `g(U) ↦ g(u₀)` on Laurent series (`u₀ ≠ 0`, so `U` goes to a unit). -/
noncomputable def lsubst : LaurentSeries Ck →+* LaurentSeries Ck :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : PowerSeries Ck)) (S := LaurentSeries Ck)
    (g := (HahnSeries.ofPowerSeries ℤ Ck).comp (psub u₀ hu)) (by
      rintro ⟨_, n, rfl⟩
      refine IsUnit.mk0 _ ?_
      rw [RingHom.comp_apply, map_pow, map_pow, psub_X]
      exact pow_ne_zero _ (fun h => hu0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))))

theorem lsubst_coe (F : PowerSeries Ck) :
    lsubst u₀ hu hu0 (HahnSeries.ofPowerSeries ℤ Ck F) = HahnSeries.ofPowerSeries ℤ Ck (psub u₀ hu F) := by
  rw [← LaurentSeries.coe_algebraMap, lsubst, IsLocalization.lift_eq]; rfl

theorem lsubst_C (c : Ck) : lsubst u₀ hu hu0 (HahnSeries.C c) = HahnSeries.C c := by
  rw [← HahnSeries.ofPowerSeries_C, lsubst_coe, psub_C, HahnSeries.ofPowerSeries_C]

theorem lsubst_T : lsubst u₀ hu hu0 (T : LaurentSeries Ck) = HahnSeries.ofPowerSeries ℤ Ck u₀ := by
  rw [T, ← HahnSeries.ofPowerSeries_X, lsubst_coe, psub_X]

theorem single_eq_zpow (m : ℤ) : (HahnSeries.single m (1 : Ck) : LaurentSeries Ck) = (T : LaurentSeries Ck) ^ m := by
  have hnat : ∀ k : ℕ, (HahnSeries.single (k : ℤ) (1 : Ck) : LaurentSeries Ck) = (T : LaurentSeries Ck) ^ k :=
    fun k => by rw [T, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [zpow_natCast, hnat]
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hm.le
    rw [hk, zpow_neg, zpow_natCast, ← hnat]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one]

theorem lsubst_single (m : ℤ) (c : Ck) :
    lsubst u₀ hu hu0 (HahnSeries.single m c) = HahnSeries.C c * HahnSeries.ofPowerSeries ℤ Ck u₀ ^ m := by
  have h1 : (HahnSeries.single m c : LaurentSeries Ck) = HahnSeries.C c * HahnSeries.single m (1 : Ck) := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [h1, map_mul, single_eq_zpow, map_zpow₀, lsubst_C, lsubst_T]

end Subst

section Chain

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `(uⁿ⁺¹)′ = (n + 1)·uⁿ·u′`. -/
theorem ld_pow_succ (u : LaurentSeries Ck) (n : ℕ) : ld (u ^ (n + 1)) = ((n + 1 : ℕ) : LaurentSeries Ck) * u ^ n * ld u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ld_mul, ih]; push_cast; ring

/-- `res(uᵐ·u′) = 0` for `m ≠ −1` and `u` a power series of positive order. -/
theorem res_zpow_ld (u₀ : PowerSeries Ck) (hu0 : (HahnSeries.ofPowerSeries ℤ Ck u₀) ≠ 0) (m : ℤ) (hm : m ≠ -1) :
    res (HahnSeries.ofPowerSeries ℤ Ck u₀ ^ m * ld (HahnSeries.ofPowerSeries ℤ Ck u₀)) = 0 := by
  haveI : CharZero (LaurentSeries Ck) :=
    charZero_of_injective_algebraMap (algebraMap Ck (LaurentSeries Ck)).injective
  set u := HahnSeries.ofPowerSeries ℤ Ck u₀ with hudef
  rcases le_or_gt 0 m with h0 | h0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hld : ld u = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.derivative (R := Ck) u₀) :=
      Risch.Hyp.Laurent.derivative_coe u₀
    rw [zpow_natCast, hld, hudef, ← map_pow, ← map_mul]
    exact res_coe _
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat h0.le
    have hk2 : 2 ≤ k := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    -- `u^{−(j+2)}·u′ = −(1/(j+1))·((u^{j+1})⁻¹)′`
    have hd := ld_inv (pow_ne_zero (j + 1) hu0)
    rw [ld_pow_succ] at hd
    have hj : ((j + 1 : ℕ) : LaurentSeries Ck) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have heq : u ^ m * ld u = -(((j + 1 : ℕ) : LaurentSeries Ck))⁻¹ * ld ((u ^ (j + 1))⁻¹) := by
      rw [hd, hk, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [heq, show -(((j + 1 : ℕ) : LaurentSeries Ck))⁻¹ = HahnSeries.C (-((j + 1 : ℕ) : Ck)⁻¹) by
      rw [map_neg, map_inv₀, map_natCast], res_smul, res_deriv, mul_zero]

theorem res_finsetSum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries Ck) : res (∑ i ∈ s, f i) = ∑ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [res]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, res_add, ih]

/-- **The residue chain rule.** For `u` a power series with `u(0) = 0`, `u ≠ 0`:
`res(g(u)·u′) = ord(u)·res(g)`. -/
theorem res_lsubst (u₀ : PowerSeries Ck) (hu : PowerSeries.constantCoeff u₀ = 0) (hu0 : u₀ ≠ 0)
    (g : LaurentSeries Ck) :
    res (lsubst u₀ hu hu0 g * ld (HahnSeries.ofPowerSeries ℤ Ck u₀)) =
      ((HahnSeries.ofPowerSeries ℤ Ck u₀).order : Ck) * res g := by
  set u := HahnSeries.ofPowerSeries ℤ Ck u₀ with hudef
  have hune : u ≠ 0 := fun h => hu0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))
  -- the principal part
  set M : ℕ := (-g.order).toNat
  set P : LaurentSeries Ck := ∑ m ∈ Finset.Ico (-(M : ℤ)) 0, HahnSeries.single m (g.coeff m)
  have hPc : ∀ k : ℤ, P.coeff k = if k ∈ Finset.Ico (-(M : ℤ)) 0 then g.coeff k else 0 := fun k => by
    simp only [P, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    by_cases hk : k ∈ Finset.Ico (-(M : ℤ)) 0
    · rw [if_pos hk, Finset.sum_eq_single_of_mem k hk (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [if_neg hk]
      exact Finset.sum_eq_zero fun b hb => by
        have : k ≠ b := fun h => hk (h ▸ hb)
        simp [this]
  have hrest : (0 : WithTop ℤ) ≤ (g - P).orderTop := by
    show ((0 : ℤ) : WithTop ℤ) ≤ _
    rw [Risch.GC.le_orderTop_iff_coeff]
    intro k hk
    rw [HahnSeries.coeff_sub, hPc]
    split_ifs with hkI
    · exact sub_self _
    · rw [sub_zero]
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkI
      rcases hkI with h1 | h1
      · by_cases hg : g = 0
        · rw [hg, HahnSeries.coeff_zero]
        · apply HahnSeries.coeff_eq_zero_of_lt_order
          have : g.order ≥ -(M : ℤ) := by simp only [M]; omega
          omega
      · exact absurd hk (by push_cast; omega)
  obtain ⟨gp, hgp⟩ := exists_ofPS hrest
  have hg : g = P + HahnSeries.ofPowerSeries ℤ Ck gp := by rw [hgp]; ring
  -- the power-series part contributes nothing
  have hpow : res (lsubst u₀ hu hu0 (HahnSeries.ofPowerSeries ℤ Ck gp) * ld u) = 0 := by
    rw [lsubst_coe, show ld u = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.derivative (R := Ck) u₀) from
      Risch.Hyp.Laurent.derivative_coe u₀, ← map_mul]
    exact res_coe _
  -- each monomial
  have hmono : ∀ m : ℤ, res (lsubst u₀ hu hu0 (HahnSeries.single m (g.coeff m)) * ld u) =
      (u.order : Ck) * res (HahnSeries.single m (g.coeff m)) := fun m => by
    rw [lsubst_single, mul_assoc, res_smul]
    by_cases hm : m = -1
    · subst hm
      rw [zpow_neg_one, inv_mul_eq_div, res_logDeriv hune, res, HahnSeries.coeff_single_same]; ring
    · rw [res_zpow_ld u₀ hune m hm, mul_zero, res, HahnSeries.coeff_single_of_ne (Ne.symm hm), mul_zero]
  rw [hg, map_add, add_mul, res_add, hpow, add_zero, res_add, res_coe, add_zero]
  simp only [P, map_sum, Finset.sum_mul, res_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => hmono m

end Chain

section Unique

variable {Ck : Type} [Field Ck]

/-- **Hensel uniqueness over `Ck⟦t⟧`.** Two roots with the same constant term, at which the derivative is a unit, agree. -/
theorem hensel_unique (Q : (PowerSeries Ck)[X]) (a b : PowerSeries Ck) (ha : Q.eval a = 0) (hb : Q.eval b = 0)
    (hab : PowerSeries.constantCoeff a = PowerSeries.constantCoeff b)
    (hd : PowerSeries.constantCoeff ((derivative Q).eval a) ≠ 0) : a = b := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion Q a (b - a)
  rw [add_sub_cancel, hb, ha, zero_add] at hk
  have h0 : (b - a) * ((derivative Q).eval a + k * (b - a)) = 0 := by linear_combination -hk
  rcases mul_eq_zero.1 h0 with h | h
  · exact (sub_eq_zero.1 h).symm
  · exfalso
    apply hd
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_mul, map_sub, hab, sub_self, mul_zero, add_zero, map_zero] at this
    exact this

end Unique

section Ext

variable {inp : Risch.GCInt.GInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (G : GReal inp Ck L)

/-- Ring homs out of `L` agreeing on `Ck⟮x⟯` and on `y` agree. -/
theorem GReal_ringHom_ext {M : Type} [CommRing M] {f g : L →+* M}
    (hK : f.comp (algebraMap G.Kx L) = g.comp (algebraMap G.Kx L)) (hy : f G.y = g G.y) : f = g := by
  have h : f.comp G.eL.toRingHom = g.comp G.eL.toRingHom := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine RingHom.ext fun a => ?_
      have hc : G.eL (AdjoinRoot.of _ a) = algebraMap G.Kx L a := by
        rw [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
      change f (G.eL (AdjoinRoot.of _ a)) = g (G.eL (AdjoinRoot.of _ a))
      rw [hc]
      exact RingHom.congr_fun hK a
    · change f (G.eL (AdjoinRoot.root _)) = g (G.eL (AdjoinRoot.root _))
      rw [G.eL_root]
      exact hy
  refine RingHom.ext fun z => ?_
  have := RingHom.congr_fun h (G.eL.symm z)
  simpa using this

end Ext

section Inf

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

open Risch.AlgC.M1

theorem isTransc_φx (p : DPlace Ck L) : IsTransc (p.φ R.x) := fun q hq h => by
  apply R.aeval_x_ne_zero_Ck hq
  apply p.φ.injective
  rw [map_zero, ← h, DPlace.φ_aeval]

/-- **L7 (infinity): the residue at an arbitrary place over `∞`.** If `ord φ(x) = −e`, there are a root `β` of `topF` and
the normalized place `p₀` at `β` (`x ↦ t⁻¹`, `y ↦ t⁻¹·Y_β(t)`) with `res_p(z dx) = e·res_{p₀}(z dx)` for every `z`. -/
theorem res_inf (hC : ClassP inp.C) (p : DPlace Ck L) {e : ℤ} (he : 0 < e)
    (hx : (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ)) :
    ∃ β : Ck, ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β ∧
      (0 : WithTop ℤ) ≤ (p.φ R.y * (p.φ R.x)⁻¹).orderTop ∧ β = (p.φ R.y * (p.φ R.x)⁻¹).coeff 0 ∧
      ∃ p₀ : DPlace Ck L, p₀.φ R.x = T⁻¹ ∧ (p₀.φ R.y).coeff (-1) = β ∧
        ∀ z : L, p.res z = (e : Ck) * p₀.res z := by
  obtain ⟨⟨hn, hv, hsh⟩, h2, -⟩ := id hC
  have hE := infExp_eq_one inp.C ⟨hn, hv, hsh⟩ h2
  have h0 := atInf_eval_zero inp.C ⟨hn, hv, hsh⟩ hE
  set X := p.φ R.x with hXdef
  have hX0 : X ≠ 0 := fun h => by rw [h, HahnSeries.orderTop_zero] at hx; exact WithTop.top_ne_coe hx
  -- `u = 1/φ(x)`, a power series of order `e`
  set u := X⁻¹ with hudef
  have hu0 : u ≠ 0 := inv_ne_zero hX0
  have huord : u.order = e := by
    have h1 : X.order = -e := by
      have := (HahnSeries.order_eq_orderTop_of_ne_zero hX0).trans hx; exact_mod_cast this
    have h2' := HahnSeries.order_mul hX0 hu0
    rw [mul_inv_cancel₀ hX0, HahnSeries.order_one, h1] at h2'
    omega
  have hutop : (1 : WithTop ℤ) ≤ u.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu0, huord]; exact_mod_cast he
  obtain ⟨u₀, hu₀⟩ := exists_ofPS (le_trans (by norm_num) hutop)
  have hcc : PowerSeries.constantCoeff u₀ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ), hu₀]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by norm_num) hutop)
  have hu₀0 : u₀ ≠ 0 := fun h => hu0 (by rw [← hu₀, h, map_zero])
  -- `Ŷ = φ(y)·u` is a root of `F̃(u, ·)`
  set Yh := p.φ R.y * u with hYh
  have hFt : inp.C.atInf.toPoly.eval₂ (eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) u) Yh = 0 := by
    rw [atInf_eval inp.C hv hE u Yh hu0, hYh, mul_assoc, mul_inv_cancel₀ hu0, mul_one, hudef, inv_inv,
      Risch.AlgC.M4.P4.φ_curve R p, mul_zero]
  set ψu : ℚ[X] →+* PowerSeries Ck := eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) u₀ with hψu
  have hcomp : (HahnSeries.ofPowerSeries ℤ Ck).comp ψu = eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) u := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((HahnSeries.ofPowerSeries ℤ Ck).comp ψu).comp C)
        ((eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) u).comp C))
    · simp [ψu, hu₀]
  set Q := inp.C.atInf.toPoly.map ψu with hQ
  have hYtop : (0 : WithTop ℤ) ≤ Yh.orderTop := by
    refine Risch.AlgC.M3.orderTop_nonneg_of_root Yh Q ((Risch.GC.K.toPoly_monic _).map _) ?_
    rw [hQ, eval₂_map, show algebraMap (PowerSeries Ck) (LaurentSeries Ck) = HahnSeries.ofPowerSeries ℤ Ck from rfl,
      hcomp]
    exact hFt
  obtain ⟨Y₀, hY₀⟩ := exists_ofPS hYtop
  have hQY : Q.eval Y₀ = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, ← hFt, ← hcomp, ← hY₀, hQ, eval_map, hom_eval₂]
  set β := PowerSeries.constantCoeff Y₀ with hβdef
  -- `constantCoeff ∘ ψu = (ℚ → Ck) ∘ eval 0`
  have hcψ : PowerSeries.constantCoeff.comp ψu = (algebraMap ℚ Ck).comp (evalRingHom 0) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim ((PowerSeries.constantCoeff.comp ψu).comp C)
        (((algebraMap ℚ Ck).comp (evalRingHom 0)).comp C))
    · simp [ψu, hcc]
  have hccQ : ∀ (P : ℚ[X][X]) (a : PowerSeries Ck), PowerSeries.constantCoeff ((P.map ψu).eval a) =
      ((P.map (evalRingHom 0)).map (algebraMap ℚ Ck)).eval (PowerSeries.constantCoeff a) := fun P a => by
    rw [eval_map, hom_eval₂, hcψ, Polynomial.map_map, eval_map]
  have hβ : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β := by
    have := hccQ inp.C.atInf.toPoly Y₀
    rw [← hQ, hQY, map_zero, h0] at this
    exact this.symm
  have hdβ : ((derivative (topF inp.C.n inp.C.toPoly)).map (algebraMap ℚ Ck)).eval β ≠ 0 := by
    have := (h2.map (f := algebraMap ℚ Ck)).aeval_derivative_ne_zero (x := β) (by
      rw [coe_aeval_eq_eval]; exact hβ)
    rwa [coe_aeval_eq_eval, derivative_map] at this
  -- the formal branch at `β`
  obtain ⟨Z, hZ0, hZ⟩ := exists_hensel_lift inp.C.atInf.toPoly 0 β
    (by rw [eval₂_at_zero_eq, h0]; exact hβ)
    (by rw [eval₂_at_zero_eq, ← derivative_map, h0]; exact hdβ)
  rw [map_zero, zero_add] at hZ
  set ψX : ℚ[X] →+* PowerSeries Ck := eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) PowerSeries.X with hψX
  have hcompX : (HahnSeries.ofPowerSeries ℤ Ck).comp ψX = eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) T := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((HahnSeries.ofPowerSeries ℤ Ck).comp ψX).comp C)
        ((eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) T).comp C))
    · simp [ψX, T, HahnSeries.ofPowerSeries_X]
  have hZp : (inp.C.atInf.toPoly.map ψX).eval Z = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, ← hZ, ← hcompX, eval_map, hom_eval₂]
  -- substituting `u₀`
  have hpsψ : (psub u₀ hcc).comp ψX = ψu := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((psub u₀ hcc).comp ψX).comp C) (ψu.comp C))
    · simp [ψX, ψu, psub_X]
  have hQZ : Q.eval (psub u₀ hcc Z) = 0 := by
    have := congrArg (psub u₀ hcc) hZp
    rwa [map_zero, eval_map, hom_eval₂, hpsψ, ← eval_map, ← hQ] at this
  have hccZ : PowerSeries.constantCoeff (psub u₀ hcc Z) = β := by
    rw [psub, RingHom.coe_coe, PowerSeries.coe_substAlgHom]
    change MvPowerSeries.constantCoeff (PowerSeries.subst u₀ Z) = β
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by exact hcc)]
    simpa using hZ0
  have hYZ0 : PowerSeries.constantCoeff Y₀ = β := rfl
  have hYZ : Y₀ = psub u₀ hcc Z := by
    refine hensel_unique Q Y₀ _ hQY hQZ hccZ.symm ?_
    rw [hQ, derivative_map, hccQ, ← derivative_map, h0, hYZ0]
    exact hdβ
  -- the normalized place at `β`
  set G := toGP R hC
  have hy0 : inp.C.toPoly.eval₂ (eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) T⁻¹)
      (HahnSeries.ofPowerSeries ℤ Ck Z * T⁻¹) = 0 := by
    rw [atInf_eval inp.C hv hE T _ T_ne_zero] at hZ
    exact (mul_eq_zero.1 hZ).resolve_left (pow_ne_zero _ T_ne_zero)
  set p₀ := G.placeOf _ isTransc_inv _ hy0
  have hp₀x : p₀.φ R.x = T⁻¹ := G.placeOf_x _ _ _ _
  have hp₀y : p₀.φ R.y = HahnSeries.ofPowerSeries ℤ Ck Z * T⁻¹ := G.placeOf_y _ _ _ _
  refine ⟨β, hβ, hYtop, ?_, p₀, hp₀x, ?_, ?_⟩
  · show PowerSeries.constantCoeff Y₀ = Yh.coeff 0
    rw [← hY₀, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [hp₀y, ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq, show (-1 : ℤ) = 0 + -((1 : ℕ) : ℤ) by simp,
      HahnSeries.coeff_mul_single_add, mul_one, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0]
  -- `φ = Ψ̃ ∘ φ₀`
  set Ψ := lsubst u₀ hcc hu₀0
  have hΨT : Ψ T⁻¹ = X := by rw [map_inv₀, lsubst_T, hu₀, hudef, inv_inv]
  have hφ : p.φ = Ψ.comp p₀.φ := by
    refine GReal_ringHom_ext G ?_ ?_
    · rw [DPlace.φ_comp_Kx G p (isTransc_φx R p) rfl, RingHom.comp_assoc,
        DPlace.φ_comp_Kx G p₀ isTransc_inv hp₀x, ← RingHom.comp_assoc]
      congr 1
      refine Risch.G0.ringHom_ext_RF (fun c => ?_) ?_
      · rw [RingHom.comp_apply, Risch.Hyp.expand_C, Risch.Hyp.expand_C, ← Risch.GCInt.C_eq_algebraMap, lsubst_C]
      · rw [RingHom.comp_apply, Risch.Hyp.expand_X, Risch.Hyp.expand_X, hΨT]
    · show p.φ R.y = Ψ (p₀.φ R.y)
      rw [hp₀y, map_mul, lsubst_coe, ← hYZ, hY₀, hΨT, hYh, hXdef, hudef, mul_assoc, inv_mul_cancel₀ hX0, mul_one]
  -- the residues
  intro z
  have hT1 : ld (T : LaurentSeries Ck) = 1 := ld_T
  have hw : p.w = ld X := DPlace.w_eq R p
  have hw₀ : p₀.w = ld T⁻¹ := rfl
  have hkey : p.φ z * p.w = Ψ (p₀.φ z * p₀.w) * ld (HahnSeries.ofPowerSeries ℤ Ck u₀) := by
    have hu' : HahnSeries.ofPowerSeries ℤ Ck u₀ ≠ 0 := by rw [hu₀]; exact hu0
    have hX' : X = (HahnSeries.ofPowerSeries ℤ Ck u₀)⁻¹ := by rw [hu₀, hudef, inv_inv]
    rw [hw, hw₀, hφ, RingHom.comp_apply, map_mul, hX', ld_inv hu', ld_inv T_ne_zero, hT1, map_div₀, map_neg,
      map_one, map_pow, lsubst_T]
    field_simp
  rw [DPlace.res, hkey, res_lsubst, hu₀, huord]
  rfl

end Inf

end Risch.AlgC.M4.P4
