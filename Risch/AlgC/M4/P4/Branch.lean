import Risch.AlgC.M4.P4.Irr
import Risch.GCInt.Complete
import Risch.GC.Places.Hensel

/-!
# ADR 0062 P4, L2–L4: branches of a class P curve over an algebraically closed `Ck`

At a root `β` of `F(α, Y)` of multiplicity `e`, the shifted polynomial `F(α + X, β + Y) = Σ bᵢⱼ XⁱYʲ` has `b₀ⱼ = 0` for
`j < e`, `b₀ₑ ≠ 0`, and `b₁₀ = F_x(α, β)`. So `F(α + sᵉ, β + sZ) = sᵉ·G(s, Z)` with `G(0, Z) = b₁₀ + b₀ₑZᵉ`, whose `e`
roots are simple (smoothness when `e ≥ 2`), and Hensel gives `e` branches `y = β + s·Z(s)` over `x = α + sᵉ`.
-/

open Polynomial

namespace Risch.AlgC.M4.P4

section Shift

variable {Ck : Type} [Field Ck] (f : Ck[X][X])

/-- `F(α + X, β + Y)` (inner variable `X`, outer `Y`). -/
noncomputable def shf (α β : Ck) : Ck[X][X] := taylorAlgHom (C β) (f.map (taylorAlgHom α : Ck[X] →+* Ck[X]))

/-- The coefficient of `XⁱYʲ` in `F(α + X, β + Y)`. -/
noncomputable def bco (α β : Ck) (i j : ℕ) : Ck := ((shf f α β).coeff j).coeff i

/-- `F(α, β + Y)`, the fibre shifted. -/
theorem shf_map_eval0 (α β : Ck) :
    (shf f α β).map (evalRingHom 0) = taylor β (f.map (evalRingHom α)) := by
  rw [shf, taylorAlgHom_apply, map_taylor, Polynomial.map_map, coe_evalRingHom, eval_C]
  congr 2
  refine RingHom.ext fun p => ?_
  simp [taylorAlgHom_apply, taylor_eval]

theorem bco_zero (α β : Ck) (j : ℕ) : bco f α β 0 j = (taylor β (f.map (evalRingHom α))).coeff j := by
  rw [bco, ← shf_map_eval0, coeff_map, coe_evalRingHom, coeff_zero_eq_eval_zero]

theorem eval_C_coeff (g : Ck[X][X]) (β : Ck) (i n : ℕ) (hn : g.natDegree < n) :
    (g.eval (C β)).coeff i = ∑ j ∈ Finset.range n, (g.coeff j).coeff i * β ^ j := by
  rw [eval_eq_sum_range' hn, finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ => by rw [← C_pow, coeff_mul_C]

theorem bco_one_zero (α β : Ck) : bco f α β 1 0 = Risch.AlgC.M4.evalAt (Risch.AlgC.M4.dXL f) α β := by
  have hlt : f.natDegree < f.natDegree + 1 := Nat.lt_succ_self _
  rw [bco, shf, taylorAlgHom_apply, taylor_coeff_zero,
    eval_C_coeff _ β 1 _ (lt_of_le_of_lt natDegree_map_le hlt), Risch.AlgC.M4.evalAt,
    eval_eq_sum_range' (n := f.natDegree + 1) (lt_of_le_of_lt natDegree_map_le (lt_of_le_of_lt
      (natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
        rw [Risch.AlgC.M4.coeff_dXL', coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]) hlt))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_map, coeff_map, Risch.AlgC.M4.coeff_dXL', RingHom.coe_coe, taylorAlgHom_apply, taylor_coeff_one,
    coe_evalRingHom]

/-- At a root of multiplicity `e`: `b₀ⱼ = 0` for `j < e` and `b₀ₑ ≠ 0`. -/
theorem bco_zero_mult (α β : Ck) (hf : f.map (evalRingHom α) ≠ 0) :
    (∀ j < rootMultiplicity β (f.map (evalRingHom α)), bco f α β 0 j = 0) ∧
      bco f α β 0 (rootMultiplicity β (f.map (evalRingHom α))) ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hf β
  set e := rootMultiplicity β (f.map (evalRingHom α))
  have ht : taylor β (f.map (evalRingHom α)) = X ^ e * taylor β q := by
    rw [hq, ← taylorAlgHom_apply, map_mul, map_pow, taylorAlgHom_apply, taylorAlgHom_apply, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [bco_zero, ht, coeff_X_pow_mul', if_neg (by omega)]
  · rw [bco_zero, ht, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, taylor_coeff_zero]
    intro h0
    exact hnd (dvd_iff_isRoot.2 h0)

end Shift

/-! ### The power-series polynomial `G` with `sᵉ·G(Z) = F(α + sᵉ, β + sZ)` -/

section Ser

variable {Ck : Type} [Field Ck] (f : Ck[X][X]) (α β : Ck) (e : ℕ)

/-- `p(x) ↦ p(sᵉ)`. -/
noncomputable def psiE : Ck[X] →+* PowerSeries Ck :=
  (Polynomial.coeToPowerSeries.ringHom).comp (expand Ck e).toRingHom

/-- `cⱼ = bⱼ(sᵉ)·sʲ`, the coefficient of `Zʲ` in `F(α + sᵉ, β + sZ)`. -/
noncomputable def cser (j : ℕ) : PowerSeries Ck := psiE e ((shf f α β).coeff j) * PowerSeries.X ^ j

/-- `cⱼ / sᵉ`. -/
noncomputable def gser (j : ℕ) : PowerSeries Ck := PowerSeries.mk fun m => PowerSeries.coeff (m + e) (cser f α β e j)

/-- `G(Z) = Σ_{j < N} gⱼ Zʲ`. -/
noncomputable def Gpol (N : ℕ) : (PowerSeries Ck)[X] := ∑ j ∈ Finset.range N, C (gser f α β e j) * X ^ j

variable (he : 0 < e)
include he

theorem coeff_cser (j m : ℕ) : PowerSeries.coeff m (cser f α β e j) =
    if j ≤ m then (if e ∣ (m - j) then bco f α β ((m - j) / e) j else 0) else 0 := by
  rw [cser, PowerSeries.coeff_mul_X_pow']
  split_ifs <;> simp_all [psiE, Polynomial.coeff_coe, coeff_expand he, bco]

theorem cser_low (hb : ∀ j < e, bco f α β 0 j = 0) (j m : ℕ) (hm : m < e) :
    PowerSeries.coeff m (cser f α β e j) = 0 := by
  rw [coeff_cser f α β e he]
  split_ifs with h1 h2
  · obtain ⟨c, hc⟩ := h2
    have : c = 0 := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exact h
      · exfalso; have : e * c ≥ e := Nat.le_mul_of_pos_right e h; omega
    subst this
    have hmj : m - j = 0 := by simpa using hc
    rw [hmj, Nat.zero_div]; exact hb j (by omega)
  · rfl
  · rfl

theorem X_pow_mul_gser (hb : ∀ j < e, bco f α β 0 j = 0) (j : ℕ) :
    PowerSeries.X ^ e * gser f α β e j = cser f α β e j := by
  ext m
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [gser, PowerSeries.coeff_mk, Nat.sub_add_cancel h]
  · exact (cser_low f α β e he hb j m (by omega)).symm

theorem constantCoeff_gser (j : ℕ) : PowerSeries.constantCoeff (gser f α β e j) =
    (if j = 0 then bco f α β 1 0 else 0) + (if j = e then bco f α β 0 e else 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, gser, PowerSeries.coeff_mk, zero_add,
    coeff_cser f α β e he]
  rcases lt_trichotomy j e with h | rfl | h
  · rw [if_pos h.le, if_neg (show j ≠ e by omega), add_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Nat.sub_zero, if_pos dvd_rfl, Nat.div_self he, if_pos rfl]
    · rw [if_neg (fun ⟨c, hc⟩ => by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · subst h0; omega
          · have : e * c ≥ e := Nat.le_mul_of_pos_right e h0; omega),
        if_neg (by omega)]
  · rw [if_pos le_rfl, Nat.sub_self, if_pos (dvd_zero _), Nat.zero_div, if_neg (by omega), if_pos rfl, zero_add]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem Gpol_map (N : ℕ) (hN : e < N) :
    (Gpol f α β e N).map PowerSeries.constantCoeff = C (bco f α β 1 0) + C (bco f α β 0 e) * X ^ e := by
  ext j
  rw [Gpol, Polynomial.map_sum, finsetSum_coeff]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, coeff_add, coeff_C, coeff_C_mul_X_pow]
  by_cases h1 : j < N
  · rw [if_pos (Finset.mem_range.2 h1), constantCoeff_gser f α β e he]
  · rw [if_neg (fun h => h1 (Finset.mem_range.1 h)), if_neg (by omega), if_neg (by omega), add_zero]

theorem eval_Gpol (hb : ∀ j < e, bco f α β 0 j = 0) (N : ℕ) (Z : PowerSeries Ck) :
    PowerSeries.X ^ e * (Gpol f α β e N).eval Z = ∑ j ∈ Finset.range N, cser f α β e j * Z ^ j := by
  rw [Gpol, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← mul_assoc, X_pow_mul_gser f α β e he hb]

omit he in
theorem sum_cser (N : ℕ) (hN : (shf f α β).natDegree < N) (Z : PowerSeries Ck) :
    ∑ j ∈ Finset.range N, cser f α β e j * Z ^ j =
      f.eval₂ ((psiE e).comp (taylorAlgHom α : Ck[X] →+* Ck[X])) (PowerSeries.C β + PowerSeries.X * Z) := by
  have h1 : ∑ j ∈ Finset.range N, cser f α β e j * Z ^ j = (shf f α β).eval₂ (psiE e) (PowerSeries.X * Z) := by
    rw [eval₂_eq_sum_range' _ hN]
    exact Finset.sum_congr rfl fun j _ => by rw [cser, mul_pow]; ring
  rw [h1, shf, taylorAlgHom_apply, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C, eval₂_map]
  congr 1
  · rw [psiE, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_C]
    rw [add_comm, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]

end Ser

/-! ### The branches -/

section Branch

variable {Ck : Type} [Field Ck] [CharZero Ck] (f : Ck[X][X]) (α β : Ck)

/-- `G(0, Z) = b₁₀ + b₀ₑ Zᵉ`. -/
noncomputable def Q0 (e : ℕ) : Ck[X] := C (bco f α β 1 0) + C (bco f α β 0 e) * X ^ e

/-- **L2 (one branch).** At a root `β` of `F(α, ·)` of multiplicity `e ≥ 1`, a root `ζ` of `G(0, Z)` that is simple
lifts to `Z(s)` with `F(α + sᵉ, β + s·Z(s)) = 0` and `Z(0) = ζ`. -/
theorem exists_branch (hf : f.map (evalRingHom α) ≠ 0) (e : ℕ)
    (he : e = rootMultiplicity β (f.map (evalRingHom α))) (he0 : 0 < e) (ζ : Ck) (hζ : (Q0 f α β e).eval ζ = 0)
    (hζ' : (derivative (Q0 f α β e)).eval ζ ≠ 0) :
    ∃ Z : PowerSeries Ck, PowerSeries.constantCoeff Z = ζ ∧
      f.eval₂ ((psiE e).comp (taylorAlgHom α : Ck[X] →+* Ck[X])) (PowerSeries.C β + PowerSeries.X * Z) = 0 := by
  have hb : ∀ j < e, bco f α β 0 j = 0 := fun j hj => (bco_zero_mult f α β hf).1 j (he ▸ hj)
  set N := max (e + 1) ((shf f α β).natDegree + 1)
  have hmap := Gpol_map f α β e he0 N (by omega)
  obtain ⟨Z, hZ, hZ0⟩ := Risch.GC.PowerSeries.exists_root_hensel (Gpol f α β e N) ζ
    (by rw [hmap]; exact hζ) (by rw [hmap]; exact hζ')
  refine ⟨Z, hZ0, ?_⟩
  rw [← sum_cser f α β e N (by omega) Z, ← eval_Gpol f α β e he0 hb N Z, hZ.eq_zero, mul_zero]

/-- **The `e` simple roots of `G(0, Z)`** (`b₀ₑ ≠ 0`; `b₁₀ ≠ 0` unless `e = 1`). -/
theorem Q0_roots [IsAlgClosed Ck] (e : ℕ) (he0 : 0 < e) (hb0 : bco f α β 0 e ≠ 0)
    (hsm : e = 1 ∨ bco f α β 1 0 ≠ 0) :
    ∃ R : Finset Ck, R.card = e ∧ ∀ ζ ∈ R, (Q0 f α β e).eval ζ = 0 ∧ (derivative (Q0 f α β e)).eval ζ ≠ 0 := by
  classical
  set a := -(bco f α β 1 0) / bco f α β 0 e
  set P : Ck[X] := X ^ e - C a
  have hQ : Q0 f α β e = C (bco f α β 0 e) * P := by
    rw [Q0, mul_sub, ← C_mul, show bco f α β 0 e * a = -(bco f α β 1 0) by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hb0, mul_one]]
    simp only [map_neg]; ring
  have hsep : P.Separable := by
    by_cases ha : a = 0
    · have h1 : e = 1 := by
        rcases hsm with h | h
        · exact h
        · exfalso; apply h
          have : -(bco f α β 1 0) / bco f α β 0 e = 0 := ha
          rw [neg_div, neg_eq_zero, div_eq_zero_iff] at this
          exact this.resolve_right hb0
      simp only [P, ha, map_zero, sub_zero, h1, pow_one]; exact separable_X
    · exact separable_X_pow_sub_C a (by exact_mod_cast he0.ne') ha
  refine ⟨P.roots.toFinset, ?_, fun ζ hζ => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_X_pow_sub_C]
  · have hr : P.IsRoot ζ := (mem_roots hsep.ne_zero).1 (Multiset.mem_toFinset.1 hζ)
    refine ⟨by rw [hQ, eval_mul, hr.eq_zero, mul_zero], ?_⟩
    rw [hQ, derivative_C_mul, eval_mul, eval_C]
    refine mul_ne_zero hb0 ?_
    have := hsep.aeval_derivative_ne_zero (x := ζ) (by rw [coe_aeval_eq_eval]; exact hr.eq_zero)
    rwa [coe_aeval_eq_eval] at this

end Branch

/-! ### Places of a realization at the branches over a finite `α` -/

section Emb

open Risch.GCInt Risch.Hyp

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `g(t) ↦ g(sᵐ)`, power series into Laurent series. -/
noncomputable def Φm (m : ℕ) (hm : 0 < m) : PowerSeries Ck →+* LaurentSeries Ck :=
  (lsub 1 one_ne_zero m hm).comp (HahnSeries.ofPowerSeries ℤ Ck)

theorem Φm_coeff (m : ℕ) (hm : 0 < m) (g : PowerSeries Ck) (j : ℕ) :
    (Φm m hm g).coeff ((m : ℤ) * j) = PowerSeries.coeff j g := by
  rw [Φm, RingHom.comp_apply, lsub_coeff_mul, one_zpow, one_mul, HahnSeries.ofPowerSeries_apply_coeff]

theorem lsub_shift (α : Ck) (k : ℕ) (hk : 0 < k) :
    lsub 1 one_ne_zero k hk (algebraMap Ck (LaurentSeries Ck) α + T) = algebraMap Ck (LaurentSeries Ck) α + T ^ k := by
  rw [T_pow_eq, map_add, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, lsub_single, T, lsub_single]
  simp

theorem isTransc_shiftk (α : Ck) (k : ℕ) (hk : 0 < k) : IsTransc (algebraMap Ck (LaurentSeries Ck) α + T ^ k) := by
  refine isTransc_of_ne_C fun r h => ?_
  have := congrArg (fun z : LaurentSeries Ck => z.coeff (k : ℤ)) h
  simp only [HahnSeries.coeff_add, T_pow_eq, HahnSeries.coeff_single_same, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (show (k : ℤ) ≠ 0 by omega)] at this
  simp at this

theorem expand_shiftk (α : Ck) (k : ℕ) (hk : 0 < k) :
    expand _ (isTransc_shiftk α k hk) = (lsub 1 one_ne_zero k hk).comp (expand _ (isTransc_shift α)) := by
  refine Risch.G0.ringHom_ext_RF (fun c => ?_) ?_
  · rw [RingHom.comp_apply, Risch.Hyp.expand_C, Risch.Hyp.expand_C, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, lsub_single]; simp
  · rw [RingHom.comp_apply, Risch.Hyp.expand_X, Risch.Hyp.expand_X, lsub_shift]

theorem Φm_shift (α : Ck) (e m : ℕ) (he : 0 < e) (hm : 0 < m) :
    Φm m hm ((psiE e).comp (taylorAlgHom α : Ck[X] →+* Ck[X]) X) =
      algebraMap Ck (LaurentSeries Ck) α + T ^ (m * e) := by
  rw [RingHom.comp_apply, AlgHom.coe_toRingHom, taylorAlgHom_apply, taylor_X, psiE, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, Polynomial.expand_X, Polynomial.expand_C, map_add, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
    Polynomial.coe_C, Φm, RingHom.comp_apply, map_add, map_pow, HahnSeries.ofPowerSeries_X,
    HahnSeries.ofPowerSeries_C, map_add, map_pow, T_pow_eq, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply,
    lsub_single, lsub_single]
  simp only [one_zpow, one_mul, mul_zero, mul_one, HahnSeries.single_pow, one_pow]
  rw [add_comm]; congr 2; push_cast; ring

variable {inp : Risch.GCInt.GInput} {L : Type} [Field L] [Differential L] [Algebra Ck L] [CharZero L]
  (G : GReal inp Ck L)

/-- **L2 (a place).** A simple root `ζ` of `G(0, Z)` at a root `β` of multiplicity `e ∣ k` of `F(α, ·)` gives a place of
the realization with `x ↦ α + tᵏ`, `y ↦ β + ζ·t^{k/e} + …`. -/
theorem exists_place_fin (α β ζ : Ck) (hf : (FCk Ck inp.C).map (evalRingHom α) ≠ 0) (e : ℕ)
    (he : e = rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α))) (he0 : 0 < e)
    (hζ : (Q0 (FCk Ck inp.C) α β e).eval ζ = 0) (hζ' : (derivative (Q0 (FCk Ck inp.C) α β e)).eval ζ ≠ 0)
    (k : ℕ) (hk : 0 < k) (hek : e ∣ k) :
    ∃ p : DPlace Ck L, p.φ G.x = algebraMap Ck (LaurentSeries Ck) α + T ^ k ∧ (p.φ G.y).coeff 0 = β ∧
      (p.φ G.y).coeff ((k / e : ℕ) : ℤ) = ζ := by
  obtain ⟨Z, hZ0, hZ⟩ := exists_branch (FCk Ck inp.C) α β hf e he he0 ζ hζ hζ'
  obtain ⟨m, rfl⟩ := hek
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; simp at hk
  have hkm : e * m / e = m := Nat.mul_div_cancel_left m he0
  set ρ := (psiE e).comp (taylorAlgHom α : Ck[X] →+* Ck[X])
  set yp := Φm m hm (PowerSeries.C β + PowerSeries.X * Z)
  have hs : Φm m hm (ρ X) = algebraMap Ck (LaurentSeries Ck) α + T ^ (e * m) := by
    rw [Φm_shift α e m he0 hm, mul_comm]
  have hy : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries Ck))
      (algebraMap Ck (LaurentSeries Ck) α + T ^ (e * m))) yp = 0 := by
    have h1 := congrArg (Φm m hm) hZ
    rw [map_zero, FCk, eval₂_map, hom_eval₂] at h1
    rw [← h1]
    congr 1
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim ((Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries Ck))
        (algebraMap Ck (LaurentSeries Ck) α + T ^ (e * m))).comp C) (((Φm m hm).comp (ρ.comp
          (mapRingHom (algebraMap ℚ Ck)))).comp C))
    · simp only [coe_eval₂RingHom, eval₂_X, RingHom.comp_apply, coe_mapRingHom, map_X]
      exact hs.symm
  refine ⟨G.placeOf _ (isTransc_shiftk α (e * m) hk) yp hy, G.placeOf_x _ _ _ _, ?_, ?_⟩
  · rw [G.placeOf_y, show ((0 : ℤ)) = (m : ℤ) * ((0 : ℕ) : ℤ) by simp, Φm_coeff]
    simp
  · rw [G.placeOf_y, hkm, show ((m : ℕ) : ℤ) = (m : ℤ) * ((1 : ℕ) : ℤ) by simp, Φm_coeff]
    simp [hZ0]

/-- The data at one root `β` of `F(α, ·)`: its multiplicity's `e` simple roots of `G(0, Z)`. -/
theorem root_data (hC : ClassP inp.C) (α β : Ck) (hβ : β ∈ ((FCk Ck inp.C).map (evalRingHom α)).roots) :
    ∃ R : Finset Ck, R.card = rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) ∧
      ∀ ζ ∈ R, (Q0 (FCk Ck inp.C) α β (rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)))).eval ζ = 0 ∧
        (derivative (Q0 (FCk Ck inp.C) α β (rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α))))).eval ζ ≠ 0 := by
  set fα := (FCk Ck inp.C).map (evalRingHom α)
  have hf0 : fα ≠ 0 := (Polynomial.ne_zero_of_mem_roots hβ)
  have hr : fα.IsRoot β := (mem_roots hf0).1 hβ
  set e := rootMultiplicity β fα
  have he0 : 0 < e := (rootMultiplicity_pos hf0).2 hr
  have hb := bco_zero_mult (FCk Ck inp.C) α β hf0
  refine Q0_roots _ α β e he0 hb.2 ?_
  by_cases h1 : e = 1
  · exact Or.inl h1
  · right
    have hd : (derivative fα).IsRoot β := ((one_lt_rootMultiplicity_iff_isRoot hf0).1 (by omega)).2
    rw [bco_one_zero]
    have hsm := (smoothProjP_any Ck inp.C hC).1 α β (by
      rw [Risch.AlgC.M4.evalAt]; exact hr.eq_zero)
    refine hsm.resolve_right fun h => h ?_
    rw [Risch.AlgC.M4.evalAt, ← derivative_map]; exact hd.eq_zero

/-- **L2. `n` distinct embeddings over `x ↦ α + tⁿ!`**, pole-free at any `w` pole-free at every place. -/
theorem embOver_fin (hC : ClassP inp.C) (α : Ck) (w : L)
    (hw : ∀ p : DPlace Ck L, (0 : WithTop ℤ) ≤ (p.φ G.x).orderTop → NN (p.φ w)) :
    G.EmbOver (G.τfin α (inp.C.n).factorial (Nat.factorial_pos _)) w := by
  classical
  set k := (inp.C.n).factorial
  have hk : 0 < k := Nat.factorial_pos _
  set fα := (FCk Ck inp.C).map (evalRingHom α)
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hfm : fα.Monic := (FCk_monic Ck inp.C).map _
  have hfn : fα.natDegree = inp.C.n := by rw [(FCk_monic Ck inp.C).natDegree_map, FCk_natDegree Ck inp.C hv]
  have hf0 : fα ≠ 0 := hfm.ne_zero
  set rts := fα.roots.toFinset
  -- the simple roots of `G(0, Z)` at each `β`
  have hR : ∀ β, ∃ R : Finset Ck, β ∈ rts → R.card = rootMultiplicity β fα ∧
      ∀ ζ ∈ R, (Q0 (FCk Ck inp.C) α β (rootMultiplicity β fα)).eval ζ = 0 ∧
        (derivative (Q0 (FCk Ck inp.C) α β (rootMultiplicity β fα))).eval ζ ≠ 0 := fun β => by
    by_cases hβ : β ∈ rts
    · obtain ⟨R, h1, h2⟩ := root_data hC α β (Multiset.mem_toFinset.1 hβ)
      exact ⟨R, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hβ⟩
  choose R hRs using hR
  set S : Finset (Ck × Ck) := rts.biUnion fun β => (R β).map ⟨fun ζ => (β, ζ), fun a b h => (Prod.ext_iff.1 h).2⟩
  have hSc : S.card = inp.C.n := by
    rw [Finset.card_biUnion]
    · simp only [Finset.card_map]
      rw [Finset.sum_congr rfl fun β hβ => (hRs β hβ).1, ← hfn, ← IsAlgClosed.card_roots_eq_natDegree,
        ← Multiset.toFinset_sum_count_eq]
      exact Finset.sum_congr rfl fun β _ => (count_roots _).symm
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hqa hqb
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hqa hqb
      obtain ⟨_, _, rfl⟩ := hqa
      obtain ⟨_, _, h⟩ := hqb
      exact hab (Prod.ext_iff.1 h).1.symm
  have hmem : ∀ q ∈ S, q.1 ∈ rts ∧ q.2 ∈ R q.1 := fun q hq => by
    simp only [S, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk] at hq
    obtain ⟨β, hβ, ζ, hζ, rfl⟩ := hq
    exact ⟨hβ, hζ⟩
  have hP : ∀ q : S, ∃ p : DPlace Ck L, p.φ G.x = algebraMap Ck (LaurentSeries Ck) α + T ^ k ∧
      (p.φ G.y).coeff 0 = q.1.1 ∧
        (p.φ G.y).coeff ((k / rootMultiplicity q.1.1 fα : ℕ) : ℤ) = q.1.2 := fun q => by
    obtain ⟨h1, h2⟩ := hmem q.1 q.2
    have hβ := Multiset.mem_toFinset.1 h1
    have he0 : 0 < rootMultiplicity q.1.1 fα := (rootMultiplicity_pos hf0).2 ((mem_roots hf0).1 hβ)
    have hle : rootMultiplicity q.1.1 fα ≤ inp.C.n := by
      rw [← count_roots, ← hfn, ← IsAlgClosed.card_roots_eq_natDegree]; exact Multiset.count_le_card _ _
    exact exists_place_fin G α q.1.1 q.1.2 hf0 _ rfl he0 ((hRs _ h1).2 _ h2).1 ((hRs _ h1).2 _ h2).2 k hk
      (Nat.dvd_factorial he0 hle)
  choose P hPx hP0 hPm using hP
  let eqv : S ≃ Fin inp.C.n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])
  have hx0 : (0 : WithTop ℤ) ≤ (algebraMap Ck (LaurentSeries Ck) α + T ^ k).orderTop := by
    rw [T_pow_eq, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply]
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · by_cases h : α = 0
      · simp [h]
      · simp [HahnSeries.orderTop_single h]
    · rw [HahnSeries.orderTop_single one_ne_zero]; exact_mod_cast Nat.zero_le k
  refine ⟨fun i => (P (eqv.symm i)).φ, fun i j hij => ?_, fun i => ?_, fun i => hw _ (by rw [hPx]; exact hx0)⟩
  · have hy := RingHom.congr_fun hij G.y
    simp only at hy
    have h0 : (eqv.symm i).1.1 = (eqv.symm j).1.1 := by rw [← hP0, ← hP0, hy]
    have h1 : (eqv.symm i).1.2 = (eqv.symm j).1.2 := by rw [← hPm, ← hPm, hy, h0]
    exact eqv.symm.injective (Subtype.ext (Prod.ext h0 h1))
  · rw [GReal.τfin, DPlace.φ_comp_Kx G _ (isTransc_shiftk α k hk) (hPx _), expand_shiftk, RingHom.comp_assoc]

end Emb

end Risch.AlgC.M4.P4
