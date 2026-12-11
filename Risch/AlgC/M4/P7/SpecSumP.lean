import Risch.AlgC.M4.P7.SpecBrP
import Risch.AlgC.M4.BranchA

/-!
# ADR 0062 P7 (A3, step 2): `ord_{P̄}(ā) ≤ Σ_{P ↦ P̄} ord_P(a)` along a branch over `𝒪_r`

With `Y` a branch of `F(c + t, Y) = 0` over a complete `IntSub S` (`F_y(c, Y(0))` a unit), `P̄ = (c̄, Ȳ(0))` and
`g = a(c + t, Y)` with `ḡ ≠ 0`:
* `ord_{P̄}(ā) = ord ḡ`, since `Ȳ` is the branch `brY` of `F̄` at `P̄` (`ord_red_eq`);
* `ḡ`'s order is the degree of `g`'s Weierstrass factor `Z` (`order_map_rdS`), which is `Σ_β mult_β Z` over its roots;
* at each root `β`, `mult_β Z ≤ ord_{P_β}(a)` (`ordAff_ge_of_dvd`), and the points `P_β = (β + c, Y(β))` are distinct
  zeros of `a` reducing to `P̄`.
So `ord_{P̄}(ā)` is at most the sum of `ord_P(a)` over any finite set containing the zeros of `a` that reduce to `P̄`
(`ord_red_le_sum`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Risch.JacK Risch.JacK.Unram Risch.G5 Risch.AlgC.M4

/-- A polynomial composed with `X + ξ`, as a power series (any commutative ring). -/
lemma coe_comp_X_add_C' {L : Type*} [CommRing L] (q : L[X]) (ξ : L) :
    ((q.comp (X + C ξ) : L[X]) : PowerSeries L) = q.eval₂ PowerSeries.C (PowerSeries.C ξ + PowerSeries.X) := by
  rw [comp, ← Polynomial.coeToPowerSeries.ringHom_apply, hom_eval₂]
  congr 1
  · ext a; simp
  · simp [add_comm]

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
  (hS : IntSub S)

/-- The reduction of `Q(c + t, Y)` is `Q̄(c̄ + t, Ȳ)`. -/
lemma map_rdS_eval_shS (c : S) (Q : S[X][X]) (Y : PowerSeries S) :
    PowerSeries.map (rdS hS) ((Q.map (shSRH c)).eval Y) =
      (P6.shiftX (Q.map (mapRingHom (rdS hS))) (rdS hS c)).eval (Y.map (rdS hS)) := by
  have h := hom_eval_shS (PowerSeries.map (rdS hS)) c Q Y
  rw [h, P6.shiftX, Polynomial.map_map]
  congr 2
  refine RingHom.ext fun q => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, shSRH_apply, shS, ← Polynomial.polynomial_map_coe, map_comp,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, coe_comp_X_add_C']
  rfl

/-- The constant term of `Q(ξ + t, W)`. -/
lemma cc_shiftX_eval {E : Type*} [Field E] (Q : E[X][X]) (ξ : E) (W : PowerSeries E) :
    PowerSeries.constantCoeff ((P6.shiftX Q ξ).eval W) = evalAt Q ξ (PowerSeries.constantCoeff W) := by
  rw [evalAt, ← P6.shiftX_cc, Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

include hS in
/-- **The reduced order is the order of `ḡ`.** -/
theorem ord_red_eq (F a : S[X][X]) (c : S) (Y : PowerSeries S) (hY : (F.map (shSRH c)).IsRoot Y)
    (hYu : IsUnit (PowerSeries.constantCoeff ((F.derivative.map (shSRH c)).eval Y))) :
    evalAt (F.map (mapRingHom (rdS hS))) (rdS hS c) (rdS hS (PowerSeries.constantCoeff Y)) = 0 ∧
      evalAt (derivative (F.map (mapRingHom (rdS hS)))) (rdS hS c) (rdS hS (PowerSeries.constantCoeff Y)) ≠ 0 ∧
      P6.ordAff (F.map (mapRingHom (rdS hS))) (a.map (mapRingHom (rdS hS))) (rdS hS c)
        (rdS hS (PowerSeries.constantCoeff Y)) = (PowerSeries.map (rdS hS) ((a.map (shSRH c)).eval Y)).order := by
  set Fb := F.map (mapRingHom (rdS hS))
  set ξb := rdS hS c
  set Yb := Y.map (rdS hS)
  have hYb0 : PowerSeries.constantCoeff Yb = rdS hS (PowerSeries.constantCoeff Y) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hYb : (P6.shiftX Fb ξb).IsRoot Yb := by
    have := map_rdS_eval_shS hS c F Y
    rw [hY.eq_zero, map_zero] at this
    exact this.symm
  have hon : evalAt Fb ξb (rdS hS (PowerSeries.constantCoeff Y)) = 0 := by
    rw [← hYb0, ← cc_shiftX_eval, hYb.eq_zero, map_zero]
  have hFy : evalAt (derivative Fb) ξb (rdS hS (PowerSeries.constantCoeff Y)) ≠ 0 := by
    have h := congrArg PowerSeries.constantCoeff (map_rdS_eval_shS hS c F.derivative Y)
    rw [cc_shiftX_eval, hYb0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    rw [derivative_map, ← h]
    intro h0
    rw [rdS_eq_zero_iff] at h0
    exact (IsLocalRing.mem_maximalIdeal _).1 h0 hYu
  refine ⟨hon, hFy, ?_⟩
  have hbr : P6.brY Fb ξb (rdS hS (PowerSeries.constantCoeff Y)) = Yb := P6.brY_unique Fb ξb _ hFy Yb hYb hYb0
  rw [P6.ordAff, P6.parP, if_pos hFy, hbr, map_rdS_eval_shS]
  rfl

include hS in
/-- **`ord_{P̄}(ā) ≤ Σ ord_P(a)`** over any finite set containing the zeros of `a` reducing to `P̄`. -/
theorem ord_red_le_sum (F a : S[X][X]) (c : S) (Y : PowerSeries S) (hY : (F.map (shSRH c)).IsRoot Y)
    (hYu : IsUnit (PowerSeries.constantCoeff ((F.derivative.map (shSRH c)).eval Y)))
    (hg : PowerSeries.map (rdS hS) ((a.map (shSRH c)).eval Y) ≠ 0) (T : Finset (𝕂 × 𝕂))
    (hT : ∀ ξ η : 𝕂, evalAt (F.map (mapRingHom S.subtype)) ξ η = 0 →
      evalAt (a.map (mapRingHom S.subtype)) ξ η = 0 → ‖ξ‖ ≤ 1 → rd ξ = rdS hS c → ‖η‖ ≤ 1 →
      rd η = rdS hS (PowerSeries.constantCoeff Y) → (ξ, η) ∈ T) :
    P6.ordAff (F.map (mapRingHom (rdS hS))) (a.map (mapRingHom (rdS hS))) (rdS hS c)
        (rdS hS (PowerSeries.constantCoeff Y)) ≤
      ∑ P ∈ T, P6.ordAff (F.map (mapRingHom S.subtype)) (a.map (mapRingHom S.subtype)) P.1 P.2 := by
  classical
  set g := (a.map (shSRH c)).eval Y
  set F' := F.map (mapRingHom S.subtype)
  set a' := a.map (mapRingHom S.subtype)
  rw [(ord_red_eq hS F a c Y hY hYu).2.2]
  -- Weierstrass
  obtain ⟨φ, hφ⟩ := rdS_factor hS
  have hres : g.map (IsLocalRing.residue S) ≠ 0 := fun h0 =>
    hg (by rw [← hφ, PowerSeries.map_comp, RingHom.comp_apply, h0, map_zero])
  obtain ⟨Z, h, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hres
  have hZ := hW.isDistinguishedAt
  rw [order_map_rdS hS hZ hW.isUnit hW.eq_mul]
  set Zk := Z.map S.subtype
  have hZk0 : Zk ≠ 0 := (hZ.monic.map _).ne_zero
  have hdeg : (Z.natDegree : ℕ∞) = ∑ β ∈ Zk.roots.toFinset, (Zk.rootMultiplicity β : ℕ∞) := by
    have h1 : Zk.roots.card = Z.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hZ.monic.natDegree_map]
    rw [← h1, ← Multiset.toFinset_sum_count_eq, Nat.cast_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [count_roots]
  rw [hdeg]
  have hroot : ∀ β ∈ Zk.roots.toFinset, aeval β Z = 0 := fun β hβ => by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots hZk0).1 (Multiset.mem_toFinset.1 hβ)
  set pt : 𝕂 → 𝕂 × 𝕂 := fun β => if h : aeval β Z = 0 then (β + c, evAtS Z hZ β h Y) else (0, 0)
  have hpt : ∀ β (h : aeval β Z = 0), pt β = (β + c, evAtS Z hZ β h Y) := fun β h => by simp only [pt, dif_pos h]
  have hdvd : (Z : PowerSeries S) ∣ g := ⟨h, hW.eq_mul⟩
  -- each root's multiplicity is at most the order at its point
  have hle : ∀ β ∈ Zk.roots.toFinset, (Zk.rootMultiplicity β : ℕ∞) ≤ P6.ordAff F' a' (pt β).1 (pt β).2 := by
    intro β hβ
    have hμ1 : 1 ≤ Zk.rootMultiplicity β :=
      (rootMultiplicity_pos hZk0).2 ((mem_roots hZk0).1 (Multiset.mem_toFinset.1 hβ))
    rw [hpt β (hroot β hβ)]
    exact ordAff_ge_of_dvd hS F a c Y hY hYu Z hZ hdvd β _ hμ1 (pow_rootMultiplicity_dvd _ _) (hroot β hβ)
  refine (Finset.sum_le_sum hle).trans ?_
  have hinj : Set.InjOn pt Zk.roots.toFinset := fun β hβ β' hβ' he => by
    rw [hpt β (hroot β hβ), hpt β' (hroot β' hβ')] at he
    exact add_right_cancel (congrArg Prod.fst he)
  rw [← Finset.sum_image (f := fun P : 𝕂 × 𝕂 => P6.ordAff F' a' P.1 P.2) hinj]
  refine Finset.sum_le_sum_of_subset fun P hP => ?_
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hP
  have hβ0 := hroot β hβ
  have hβ1 : ‖β‖ < 1 := norm_lt_one_of_root_dist_gen (fun x hx => (hS.mem_max x).1 hx) hZ
    (by rw [← eval₂_eq_eval_map]; exact hβ0)
  have hdegZ : 1 ≤ Z.natDegree := by
    have := Polynomial.card_roots' Zk
    rw [hZ.monic.natDegree_map] at this
    have h2 : 0 < Zk.roots.card := Multiset.card_pos_iff_exists_mem.2 ⟨β, Multiset.mem_toFinset.1 hβ⟩
    omega
  obtain ⟨hon, hFy, hη1, hηrd⟩ := branch_pt hS F c Y hY hYu Z hZ β hβ0 hβ1 hdegZ
  rw [hpt β hβ0]
  have hc1 := hS.norm_le c
  have hξ1 : ‖β + (c : 𝕂)‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hβ1.le hc1)
  refine hT _ _ hon ?_ hξ1 ?_ hη1 hηrd
  · -- `a` vanishes at the point: its order there is `≥ 1`
    have hμ1 : 1 ≤ Zk.rootMultiplicity β :=
      (rootMultiplicity_pos hZk0).2 ((mem_roots hZk0).1 (Multiset.mem_toFinset.1 hβ))
    have hge := ordAff_ge_of_dvd hS F a c Y hY hYu Z hZ hdvd β _ hμ1 (pow_rootMultiplicity_dvd _ _) hβ0
    have hpar : P6.parP F' (β + c) (evAtS Z hZ β hβ0 Y) =
        (PowerSeries.C (β + (c : 𝕂)) + PowerSeries.X, P6.brY F' (β + c) (evAtS Z hZ β hβ0 Y)) := by
      rw [P6.parP, if_pos hFy]
    rw [P6.ordAff, hpar] at hge
    have h0 := PowerSeries.coeff_of_lt_order 0 (lt_of_lt_of_le (by exact_mod_cast hμ1) hge)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evalSerL,
      (P6.brY_spec F' _ _ hon hFy).2] at h0
    simpa using h0
  · rw [rdS_apply, rd_eq_iff hξ1 hc1, add_sub_cancel_right]; exact hβ1

end Risch.AlgC.M4.P7
