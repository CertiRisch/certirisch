import Risch.AlgC.M4.Chart
import Risch.JacK.ResAlgClosed

/-!
# ADR 0062 PK′: smoothness in characteristic 0 from good reduction (I0, and `SmoothCp`)

`F` of class P's shape, `σ`-integral, with `F̄ = redBivσ σ F` smooth projective over `𝓀[𝕂]` (H4). Then `F` (through
`σ`) is smooth over `𝕂 = ℚ̄_p`: a singular point with `‖ξ‖ ≤ 1` is integral and reduces to a singular affine point
of `F̄`; one with `‖ξ‖ > 1` is, in the chart at infinity `(s, u) = (1/ξ, η/ξ)`, a singular point of `F*` with
`‖s‖ < 1`, which reduces to a singular point of `F̄` at infinity (`F*(0, ·) = F_n(1, ·)`, `F*_s(0, ·) = F_{n−1}(1, ·)`).
-/

open Polynomial Valued Risch.GC

namespace Risch.AlgC.M4

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ι" => algebraMap 𝒪[𝕂] 𝕂

/-- A root of a monic polynomial with integral coefficients is integral. -/
theorem norm_le_one_of_root (G : 𝕂[X]) (hG : G.Monic) (hint : ∀ k, ‖G.coeff k‖ ≤ 1) (β : 𝕂)
    (hβ : G.eval β = 0) : ‖β‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set n := G.natDegree
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [eq_one_of_monic_natDegree_zero hG h0, eval_one] at hβ; exact one_ne_zero hβ
  have hsum := eval_eq_sum_range (p := G) β
  rw [Finset.sum_range_succ, hG.coeff_natDegree, one_mul, hβ] at hsum
  have hlow : ‖∑ k ∈ Finset.range n, G.coeff k * β ^ k‖ ≤ ‖β‖ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_pow]
    calc ‖G.coeff k‖ * ‖β‖ ^ k ≤ 1 * ‖β‖ ^ k := mul_le_mul_of_nonneg_right (hint k) (by positivity)
      _ = ‖β‖ ^ k := one_mul _
      _ ≤ ‖β‖ ^ (n - 1) := pow_le_pow_right₀ hgt.le (by omega)
  have heq : β ^ n = -∑ k ∈ Finset.range n, G.coeff k * β ^ k := by linear_combination -hsum
  have : ‖β‖ ^ n ≤ ‖β‖ ^ (n - 1) := by rw [← norm_pow, heq, norm_neg]; exact hlow
  have h2 : ‖β‖ ^ (n - 1) < ‖β‖ ^ n := pow_lt_pow_right₀ hgt (by omega)
  linarith

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (σ : K →+* ℚ_[p])

omit [DecidableEq K] [CharZero K] in
theorem norm_embσ (c : K) : ‖Risch.G5.K.embσ σ c‖ = ‖σ c‖ := by
  rw [Risch.G5.K.embσ, RingHom.comp_apply, norm_algebraMap']

/-- The lift of a `σ`-integral `P` to `𝒪[𝕂][x][y]`. -/
noncomputable def liftB (P : K[X][X]) : 𝒪[𝕂][X][X] :=
  ∑ i ∈ P.support, monomial i (Risch.JacK.intLift ((P.coeff i).map (Risch.G5.K.embσ σ)))

theorem lift_zero' : Risch.JacK.lift (p := p) 0 = 0 := Subtype.ext (by simp [Risch.JacK.lift])

theorem intLift_zero : Risch.JacK.intLift (0 : 𝕂[X]) = 0 := by
  ext k; rw [Risch.JacK.coeff_intLift, Polynomial.coeff_zero, Polynomial.coeff_zero]
  simp [Risch.JacK.lift]

omit [DecidableEq K] [CharZero K] in
theorem coeff_liftB (P : K[X][X]) (i : ℕ) :
    (liftB σ P).coeff i = Risch.JacK.intLift ((P.coeff i).map (Risch.G5.K.embσ σ)) := by
  classical
  rw [liftB, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Polynomial.map_zero, intLift_zero]

omit [DecidableEq K] [CharZero K] in
theorem liftB_map (P : K[X][X]) (hP : ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1) :
    (liftB σ P).map (mapRingHom ι) = P.map (mapRingHom (Risch.G5.K.embσ σ)) := by
  ext1 i
  rw [coeff_map, coeff_map, coeff_liftB, coe_mapRingHom, coe_mapRingHom]
  refine Risch.JacK.intLift_map fun k => ?_
  rw [coeff_map, norm_embσ]; exact hP i k

omit [DecidableEq K] [CharZero K] in
theorem redBivσ_eq (P : K[X][X]) : redBivσ σ P = (liftB σ P).map (mapRingHom Risch.JacK.resK) := by
  classical
  ext1 i
  rw [coeff_map, coeff_liftB, redBivσ, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq', coe_mapRingHom]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Polynomial.map_zero, intLift_zero, Polynomial.map_zero]

omit [DecidableEq K] [CharZero K] in
theorem liftB_unique (P : K[X][X]) (hP : ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1) (Q : 𝒪[𝕂][X][X])
    (hQ : Q.map (mapRingHom ι) = P.map (mapRingHom (Risch.G5.K.embσ σ))) : Q = liftB σ P := by
  apply Polynomial.map_injective (mapRingHom ι) (Polynomial.map_injective ι Subtype.val_injective)
  rw [hQ, liftB_map σ P hP]

omit [DecidableEq K] [CharZero K] in
theorem coeff_coeff_liftB (P : K[X][X]) (i j : ℕ) :
    ((liftB σ P).coeff i).coeff j = Risch.JacK.lift (Risch.G5.K.embσ σ ((P.coeff i).coeff j)) := by
  rw [coeff_liftB, Risch.JacK.coeff_intLift, coeff_map]

theorem evalAt_lift {Q : 𝒪[𝕂][X][X]} (a b : 𝒪[𝕂]) : evalAt (Q.map (mapRingHom ι)) (ι a) (ι b) = ι (evR Q a b) := by
  rw [evR_map, evR_eq_evalAt]

theorem evalAt_res {Q : 𝒪[𝕂][X][X]} (a b : 𝒪[𝕂]) :
    evalAt (Q.map (mapRingHom Risch.JacK.resK)) (Risch.JacK.resK a) (Risch.JacK.resK b) =
      Risch.JacK.resK (evR Q a b) := by
  rw [evR_map, evR_eq_evalAt]

omit [DecidableEq K] [CharZero K] in
theorem norm_eval_coeff_le (P : K[X][X]) (hP : ∀ i j, ‖σ ((P.coeff i).coeff j)‖ ≤ 1) (i : ℕ) (ξ : 𝕂)
    (hξ : ‖ξ‖ ≤ 1) : ‖((P.coeff i).map (Risch.G5.K.embσ σ)).eval ξ‖ ≤ 1 :=
  Risch.JacK.norm_eval_le_one (fun k => by rw [coeff_map, norm_embσ]; exact hP i k) hξ

/-- **The chart at infinity reduces to a point at infinity of `F̄`.** A singular point `(s, u)` of `F*` with `‖s‖ < 1`
contradicts H4. -/
theorem chart_contra (C : Curve K) (hC : ClassPShape C) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) (s u : 𝕂) (hs : ‖s‖ < 1)
    (c0 : evalAt (Fst C.n (C.toPoly.map (mapRingHom (Risch.G5.K.embσ σ)))) s u = 0)
    (cy : evalAt (derivative (Fst C.n (C.toPoly.map (mapRingHom (Risch.G5.K.embσ σ))))) s u = 0)
    (cx : evalAt (dXL (Fst C.n (C.toPoly.map (mapRingHom (Risch.G5.K.embσ σ))))) s u = 0) : False := by
  set F := C.toPoly
  set n := C.n
  set Fσ := F.map (mapRingHom (Risch.G5.K.embσ σ))
  set Q := liftB σ F
  have hQ : Q.map (mapRingHom ι) = Fσ := liftB_map σ F hint
  have hFk : redBivσ σ F = Q.map (mapRingHom Risch.JacK.resK) := redBivσ_eq σ F
  have hFm : F.Monic := Risch.GC.K.toPoly_monic C
  have hFn : F.natDegree = n := Risch.G5.K.natDegree_toPolyK C
  have hFσm : Fσ.Monic := hFm.map _
  have hshF : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n := hC.2.2
  have hshk : ∀ i j, ((redBivσ σ F).coeff i).coeff j ≠ 0 → i + j ≤ n := fun i j h => hshF i j (by
    intro h0'; apply h
    rw [hFk, coeff_map, coe_mapRingHom, coeff_map, coeff_coeff_liftB, h0', map_zero, lift_zero', map_zero])
  -- `F*` is monic in `u` with integral coefficients, so `u` is integral
  have hcn : Fσ.coeff n = 1 := by
    rw [← hFn, ← hFm.natDegree_map (mapRingHom (Risch.G5.K.embσ σ))]; exact hFσm.coeff_natDegree
  have hFstm : (Fst n Fσ).Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
    · rw [Fst]
      exact natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    · rw [Fst, finsetSum_coeff, Finset.sum_eq_single n]
      · rw [coeff_monomial_same, Nat.sub_self, hcn]
        simp
      · intro j _ hj; exact coeff_monomial_of_ne _ hj.symm
      · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hFstQ : (Fst n Q).map (mapRingHom ι) = Fst n Fσ := by rw [Fst_map, hQ]
  set a := Risch.JacK.lift s
  have ha : ι a = s := Risch.JacK.lift_coe hs.le
  have hint1 : ∀ (R : 𝒪[𝕂][X]) (c : 𝒪[𝕂]), ‖(R.map ι).eval (ι c)‖ ≤ 1 := fun R c => by
    rw [eval_map, eval₂_at_apply]
    exact (Risch.JacK.mem_integer_iff' _).1 (Subtype.prop _)
  have hu : ‖u‖ ≤ 1 := by
    refine norm_le_one_of_root ((Fst n Fσ).map (evalRingHom s)) (hFstm.map _) (fun k => ?_) u c0
    rw [coeff_map, coe_evalRingHom, ← hFstQ, coeff_map, coe_mapRingHom, ← ha]
    exact hint1 _ _
  set b := Risch.JacK.lift u
  have hb : ι b = u := Risch.JacK.lift_coe hu
  have e0 : evR (Fst n Q) a b = 0 := by
    apply Subtype.val_injective
    change ι (evR (Fst n Q) a b) = ι 0
    rw [← evalAt_lift, hFstQ, ha, hb, c0, map_zero]
  have ex : evR (dXR (Fst n Q)) a b = 0 := by
    apply Subtype.val_injective
    change ι (evR (dXR (Fst n Q)) a b) = ι 0
    rw [← evalAt_lift, dXR_map, hFstQ, dXR_eq_dXL, ha, hb, cx, map_zero]
  have ey : evR (derivative (Fst n Q)) a b = 0 := by
    apply Subtype.val_injective
    change ι (evR (derivative (Fst n Q)) a b) = ι 0
    rw [← evalAt_lift, ← derivative_map, hFstQ, ha, hb, cy, map_zero]
  have ha0 : Risch.JacK.resK a = 0 := (Risch.JacK.resK_eq_zero_iff a).2 (by show ‖ι a‖ < 1; rw [ha]; exact hs)
  have hFstk : (Fst n Q).map (mapRingHom Risch.JacK.resK) = Fst n (redBivσ σ F) := by rw [Fst_map, hFk]
  set y := Risch.JacK.resK b
  have k0 : (topF n (redBivσ σ F)).eval y = 0 := by
    have := evalAt_res (Q := Fst n Q) a b
    rw [hFstk, ha0, e0, map_zero, evalAt, Fst_zero] at this
    exact this
  have ky : (derivative (topF n (redBivσ σ F))).eval y = 0 := by
    have := evalAt_res (Q := derivative (Fst n Q)) a b
    rw [← derivative_map, hFstk, ha0, ey, map_zero, evalAt, ← derivative_map, Fst_zero] at this
    exact this
  have kx : (subTopF n (redBivσ σ F)).eval y = 0 := by
    have := evalAt_res (Q := dXR (Fst n Q)) a b
    rw [dXR_map, hFstk, dXR_eq_dXL, ha0, ex, map_zero, evalAt, Fst_s_zero n _ hshk] at this
    exact this
  rcases hgood.2 y k0 with h | h
  · exact h ky
  · exact h kx

/-- **Smoothness over `𝕂 = ℚ̄_p` from good reduction.** -/
theorem smooth_K (C : Curve K) (hC : ClassPShape C) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) (ξ η : 𝕂)
    (h0 : evalAt (C.toPoly.map (mapRingHom (Risch.G5.K.embσ σ))) ξ η = 0) :
    evalAt (dXL (C.toPoly.map (mapRingHom (Risch.G5.K.embσ σ)))) ξ η ≠ 0 ∨
      evalAt (derivative (C.toPoly.map (mapRingHom (Risch.G5.K.embσ σ)))) ξ η ≠ 0 := by
  set F := C.toPoly
  set n := C.n
  set Fσ := F.map (mapRingHom (Risch.G5.K.embσ σ))
  set Q := liftB σ F
  have hQ : Q.map (mapRingHom ι) = Fσ := liftB_map σ F hint
  have hFk : redBivσ σ F = Q.map (mapRingHom Risch.JacK.resK) := redBivσ_eq σ F
  have hFm : F.Monic := Risch.GC.K.toPoly_monic C
  have hFn : F.natDegree = n := Risch.G5.K.natDegree_toPolyK C
  have hFσm : Fσ.Monic := hFm.map _
  have hshF : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n := hC.2.2
  have hshσ : ∀ i j, (Fσ.coeff i).coeff j ≠ 0 → i + j ≤ n := fun i j h => hshF i j (by
    intro h0'; apply h; rw [coeff_map, coe_mapRingHom, coeff_map, h0', map_zero])
  have hshk : ∀ i j, ((redBivσ σ F).coeff i).coeff j ≠ 0 → i + j ≤ n := fun i j h => hshF i j (by
    intro h0'; apply h
    rw [hFk, coeff_map, coe_mapRingHom, coeff_map, coeff_coeff_liftB, h0', map_zero, lift_zero', map_zero])
  by_contra hsing
  simp only [not_or, not_not] at hsing
  obtain ⟨hx, hy⟩ := hsing
  rcases le_or_gt ‖ξ‖ 1 with hξ | hξ
  · -- an integral point
    have hη : ‖η‖ ≤ 1 := by
      refine norm_le_one_of_root (Fσ.map (evalRingHom ξ)) (hFσm.map _) (fun k => ?_) η h0
      rw [coeff_map, coe_evalRingHom, coeff_map, coe_mapRingHom]
      exact norm_eval_coeff_le σ F hint k ξ hξ
    set a := Risch.JacK.lift ξ
    set b := Risch.JacK.lift η
    have ha : ι a = ξ := Risch.JacK.lift_coe hξ
    have hb : ι b = η := Risch.JacK.lift_coe hη
    have e0 : evR Q a b = 0 := by
      apply Subtype.val_injective
      change ι (evR Q a b) = ι 0
      rw [← evalAt_lift, hQ, ha, hb, h0, map_zero]
    have ex : evR (dXR Q) a b = 0 := by
      apply Subtype.val_injective
      change ι (evR (dXR Q) a b) = ι 0
      rw [← evalAt_lift, dXR_map, hQ, dXR_eq_dXL, ha, hb, hx, map_zero]
    have ey : evR (derivative Q) a b = 0 := by
      apply Subtype.val_injective
      change ι (evR (derivative Q) a b) = ι 0
      rw [← evalAt_lift, ← derivative_map, hQ, ha, hb, hy, map_zero]
    rcases hgood.1 (Risch.JacK.resK a) (Risch.JacK.resK b) (by rw [hFk, evalAt_res, e0, map_zero]) with h | h
    · exact h (by rw [hFk, ← dXR_eq_dXL, ← dXR_map, evalAt_res, ex, map_zero])
    · exact h (by rw [hFk, derivative_map, evalAt_res, ey, map_zero])
  · -- a point at infinity of the chart
    have hξ0 : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξ; linarith
    set s := ξ⁻¹
    set u := η * ξ⁻¹
    have hs : ‖s‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hξ
    have hpow : ∀ m, ξ ^ m ≠ 0 := fun m => pow_ne_zero m hξ0
    have c0 : evalAt (Fst n Fσ) s u = 0 := by
      have := Fst_eval n Fσ hshσ ξ η hξ0
      rw [h0] at this
      exact (mul_eq_zero.1 this).resolve_right (hpow n)
    have cy : evalAt (derivative (Fst n Fσ)) s u = 0 := by
      have := Fst_eval_y n Fσ hshσ ξ η hξ0
      rw [hy] at this
      exact (mul_eq_zero.1 this).resolve_right (hpow _)
    have cx : evalAt (dXL (Fst n Fσ)) s u = 0 := by
      have := Fst_eval_s n Fσ hshσ ξ η hξ0
      rw [h0, hy, hx] at this
      simp only [mul_zero, sub_zero, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (hpow n)
    exact chart_contra σ C hC hint hgood s u hs c0 cy cx

/-! ### I0: smoothness over `K̄` -/

section I0

theorem topF_map {L L' : Type} [Field L] [Field L'] (f : L →+* L') (n : ℕ) (P : L[X][X]) :
    topF n (P.map (mapRingHom f)) = (topF n P).map f := by
  rw [topF, topF, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial, coeff_map, coe_mapRingHom, coeff_map]

theorem subTopF_map {L L' : Type} [Field L] [Field L'] (f : L →+* L') (n : ℕ) (P : L[X][X]) :
    subTopF n (P.map (mapRingHom f)) = (subTopF n P).map f := by
  rw [subTopF, subTopF, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial, coeff_map, coe_mapRingHom, coeff_map]

theorem dXL_map {L L' : Type} [Field L] [Field L'] (f : L →+* L') (P : L[X][X]) :
    dXL (P.map (mapRingHom f)) = (dXL P).map (mapRingHom f) := by
  rw [← dXR_eq_dXL, ← dXR_eq_dXL, dXR_map]

theorem evalAt_map_hom {L L' : Type} [Field L] [Field L'] (f : L →+* L') (P : L[X][X]) (a b : L) :
    f (evalAt P a b) = evalAt (P.map (mapRingHom f)) (f a) (f b) := by
  rw [← evR_eq_evalAt, ← evR_eq_evalAt, evR_map]

/-- **M4-I0.** -/
theorem smooth_of_goodRed' (C : Curve K) (hC : ClassPShape C)
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) :
    SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  set F := C.toPoly
  set n := C.n
  let _ : Algebra K 𝕂 := (Risch.G5.K.embσ σ).toAlgebra
  let φ : AlgebraicClosure K →ₐ[K] 𝕂 := IsAlgClosed.lift
  set φr : AlgebraicClosure K →+* 𝕂 := φ.toRingHom
  set Fσ := F.map (mapRingHom (Risch.G5.K.embσ σ))
  have hφK : φr.comp (algebraMap K (AlgebraicClosure K)) = Risch.G5.K.embσ σ := φ.comp_algebraMap
  have hmapP : ∀ P : K[X][X], (P.map (mapRingHom (algebraMap K (AlgebraicClosure K)))).map (mapRingHom φr) =
      P.map (mapRingHom (Risch.G5.K.embσ σ)) := fun P => by
    rw [Polynomial.map_map, mapRingHom_comp, hφK]
  have hshF : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n := hC.2.2
  have hshσ : ∀ i j, (Fσ.coeff i).coeff j ≠ 0 → i + j ≤ n := fun i j h => hshF i j (by
    intro h0'; apply h; rw [coeff_map, coe_mapRingHom, coeff_map, h0', map_zero])
  refine ⟨fun ξ η h0 => ?_, fun β hβ => ?_⟩
  · by_contra hsing
    simp only [not_or, not_not] at hsing
    obtain ⟨hx, hy⟩ := hsing
    have e : ∀ P : (AlgebraicClosure K)[X][X], evalAt P ξ η = 0 →
        evalAt (P.map (mapRingHom φr)) (φr ξ) (φr η) = 0 := fun P hP => by
      rw [← evalAt_map_hom, hP, map_zero]
    rcases smooth_K σ C hC hint hgood (φr ξ) (φr η) (by have := e _ h0; rwa [hmapP] at this) with h | h
    · exact h (by have := e _ hx; rwa [dXL_map, hmapP, ← dXL_map] at this)
    · exact h (by have := e _ hy; rwa [← derivative_map, hmapP] at this)
  · by_contra hsing
    simp only [not_or, not_not] at hsing
    obtain ⟨hd, hs⟩ := hsing
    set FK := F.map (mapRingHom (algebraMap K (AlgebraicClosure K)))
    have e : ∀ q : (AlgebraicClosure K)[X], q.eval β = 0 → (q.map φr).eval (φr β) = 0 := fun q hq => by
      rw [eval_map, eval₂_at_apply, hq, map_zero]
    have htop : topF n Fσ = (topF n FK).map φr := by rw [show Fσ = _ from (hmapP F).symm, topF_map]
    have hsub : subTopF n Fσ = (subTopF n FK).map φr := by rw [show Fσ = _ from (hmapP F).symm, subTopF_map]
    refine chart_contra σ C hC hint hgood 0 (φr β) (by rw [norm_zero]; exact zero_lt_one) ?_ ?_ ?_
    · rw [evalAt, Fst_zero, htop]; exact e _ hβ.eq_zero
    · rw [evalAt, ← derivative_map, Fst_zero, htop, derivative_map]; exact e _ hd
    · rw [evalAt, Fst_s_zero n Fσ hshσ, hsub]; exact e _ hs

end I0

end Risch.AlgC.M4
