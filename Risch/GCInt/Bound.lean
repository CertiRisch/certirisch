import Risch.GCInt.Lin
import Risch.GC.Div.G4a

/-!
# ADR 0032 stage GI4: GI-S5, the bound — orders of an antiderivative

* `NN_of_ld`: a Laurent series whose derivative has no pole has no pole.
* `GReal.NN_v_finite`: an antiderivative `v` of `r` (`v′ = r`) has no pole at any place where `x`
  has none (`r dx` has none there: `GReal.NN_r_finite`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

lemma NN_of_ld {Ck : Type*} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] {f : LaurentSeries Ck}
    (h : NN (ld f)) : NN f := by
  by_cases hf : f = 0
  · exact Or.inl hf
  by_cases ho : 0 ≤ f.order
  · exact Or.inr ho
  push Not at ho
  obtain ⟨hne, hord⟩ := order_ld hf (by omega)
  rcases h with h | h
  · exact absurd h hne
  · omega

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- **An antiderivative of `r` has no finite poles** (at every place where `x` has none). -/
theorem GReal.NN_v_finite (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    {v : L} (hv : v′ = R.eVal c.B c.hw.r) (p : DPlace Ck L) (hx : NN (p.φ R.x)) : NN (p.φ v) := by
  refine NN_of_ld ?_
  rw [p.deriv, hv]
  exact R.NN_r_finite c hc hh hn p hx

/-! ## At infinity: `ord_P v ≥ -D∞(P)` -/

lemma order_lmap {K K' : Type*} [Field K] [Field K'] (ρ : K →+* K') {f : LaurentSeries K} (hf : f ≠ 0) :
    lmap ρ f ≠ 0 ∧ (lmap ρ f).order = f.order := by
  have hc : (lmap ρ f).coeff f.order ≠ 0 := by
    rw [lmap_coeff, Ne, map_eq_zero_iff ρ ρ.injective]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf
  have hne : lmap ρ f ≠ 0 := fun h => hc (by rw [h]; rfl)
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := HahnSeries.coeff_order_eq_zero.not.mpr hne
  rw [lmap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero] at h1
  exact h1 rfl

lemma order_of_orderTop {K : Type*} [Field K] {f : LaurentSeries K} {o : ℤ}
    (h : f.orderTop = (o : WithTop ℤ)) : f ≠ 0 ∧ f.order = o := by
  have hne : f ≠ 0 := fun h0 => by rw [h0, HahnSeries.orderTop_zero] at h; simp at h
  refine ⟨hne, ?_⟩
  have := HahnSeries.order_eq_orderTop_of_ne_zero hne
  rw [h] at this; exact_mod_cast this

local notation "tp" => CPolynomial.toPoly

/-- `eVal` of a `BElt` with all-zero coordinates is `0`. -/
lemma GReal.eVal_zero_of_all {B : OrderBasis} {e : BElt} (h : e.c.all (· == 0) = true) :
    R.eVal B e = 0 := by
  rw [GReal.eVal]
  have : ∀ j, lget e.c j = 0 := by
    intro j
    simp only [List.all_eq_true, beq_iff_eq] at h
    by_cases hj : j < e.c.length
    · rw [lget, List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
    · exact lget_eq_zero (by omega)
  simp [this, GReal.vx]

/-- **The bound at infinity (GI-S5, step B).** At a witnessed place over `∞` (place witness `i` of
S9's fibre, any expansion `ε`, a root `θ` of `μᵢ`), an antiderivative `v` of `r` has
`ord v ≥ -D∞(Pᵢ)`, `D∞(Pᵢ) = max(0, eᵢ - ord r)` as `dInf` computes it. It reads only the basis facts and `0 < n`
(generalized from `checkCurveG` in place, ADR 0060 §11ag route R2, so K1's run certificate can use it). -/
theorem GReal.v_bound_inf [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hmax : BasisFacts inp.C c.B c.mc) (hn : 0 < inp.C.n)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) {mD : Mults} (hD : dInf inp.C c = some mD) {v : L} (hv : v′ = R.eVal c.B c.hw.r)
    (i : Fin c.s.inf.places.length) [Fact (Irreducible (tp (c.s.inf.places.get i).μ))]
    (pc : PlaceCheck inp.C.atInf c.Bi pX (c.s.inf.places.get i))
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ (c.s.inf.places.get i).μ)}
    (hε : IsExpansion inp.C.atInf (c.s.inf.places.get i) (RingEquiv.refl _) ε)
    (θ : Ck) (hθ : (tp (c.s.inf.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0) (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom) :
    p.φ v = 0 ∨ -(mD.inf.getD i 0) ≤ (p.φ v).order := by
  set w := c.s.inf.places.get i with hwdef
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ := ⟨_, rfl⟩
  rw [← hρ] at hp
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hc' : ρ (ev w.μ w.c) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ρ ρ.injective]
    intro h0
    have := congrArg (ev w.μ) pc.c_unit
    rw [ev_nred hμm, map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  -- `w = ld (φ x)`, of order `-e-1`
  have hφx : p.φ R.x = HahnSeries.single (-(w.e : ℤ)) (ρ (ev w.μ w.c))⁻¹ := by
    rw [← R.toFF_xF, ← RingHom.comp_apply, hp, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_xF, map_inv₀, map_inv₀,
      eps_t_eq hε pc, lmap_single, single_inv' _ hc']
  have hw : p.w = HahnSeries.single (-(w.e : ℤ) - 1) (((-(w.e : ℤ)) : Ck) * (ρ (ev w.μ w.c))⁻¹) := by
    rw [DPlace.w_eq R p, hφx, ld_single]
    congr 1; push_cast; ring
  have hwne : p.w ≠ 0 := p.w_ne
  have hword : p.w.order = -(w.e : ℤ) - 1 := by
    rw [hw, HahnSeries.order_single]
    refine mul_ne_zero ?_ (inv_ne_zero hc')
    have := pc.e_pos
    exact_mod_cast (show (-(w.e : ℤ)) ≠ 0 by omega)
  -- the case split of `dInf`
  unfold dInf at hD
  split_ifs at hD with hz
  · -- `r = 0`: `v` is a constant
    have hr0 : R.eVal c.B c.hw.r = 0 := R.eVal_zero_of_all hz
    rw [hr0] at hv
    obtain ⟨k, hk⟩ := R.constants v hv
    rw [← hk, p.φ_C]
    right
    rw [← Option.some_inj.1 hD]
    have h0 : (c.s.inf.places.map fun _ => (0 : ℤ)).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD]
    simp only [h0, neg_zero]
    by_cases hk0 : k = 0
    · rw [hk0, map_zero, HahnSeries.order_zero]
    · rw [HahnSeries.C_apply, HahnSeries.order_single hk0]
  -- the exact order of `r` at `Pᵢ`
  dsimp only at hD
  split_ifs at hD with hsome
  have hgi : ∃ o, ordInf inp.C c.B c.hw.r.d w c.hw.r.c = some o ∧
      mD.inf.getD i 0 = max 0 ((w.e : ℤ) - o) := by
    simp only [List.all_eq_true] at hsome
    have hi := hsome _ (List.getElem_mem (l := c.s.inf.places.map fun w =>
      (ordInf inp.C c.B c.hw.r.d w c.hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)) (n := i) (by simp))
    simp only [List.getElem_map, Option.isSome_map] at hi
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hi
    refine ⟨o, ho, ?_⟩
    rw [← Option.some_inj.1 hD]
    simp [List.getD_eq_getElem?_getD, ho, w]
  obtain ⟨o, ho, hmD⟩ := hgi
  rw [hmD]
  have hrd : c.hw.r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh; exact hh.1.1.2
  have hδ : tp c.hw.r.d ≠ 0 := fun h => hrd (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  -- `ordInf`, unfolded
  have hoi := ho
  unfold ordInf at hoi
  generalize hic : infCoords inp.C c.B (c.hw.r.c.map fun c => [c]) c.hw.r.d [0] = P at hoi
  obtain ⟨S, As⟩ := P
  dsimp only at hoi
  split_ifs at hoi with hk
  have hoeq := (Option.some_inj.1 hoi).symm
  -- the identity at infinity
  have hid := phiInf_basis inp.C hmax (c.hw.r.c.map fun c => [c]) c.hw.r.d hδ [0] 0
    hn
  rw [hic] at hid
  simp only [List.getD_cons_zero, zpow_zero, one_mul] at hid
  set b := vecL c.B inp.C c.hw.r.c / algebraMap (Polynomial ℚ) (FF inp.C) (tp c.hw.r.d)
  have hb : vecL c.B inp.C (colN (c.hw.r.c.map fun c => [c]) inp.C.n 0) = vecL c.B inp.C c.hw.r.c := by
    refine vecL_congr fun i hi => ?_
    simp only [colN, mget, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases c.hw.r.c[i]? <;> rfl
  rw [hb] at hid
  set Qd := c.hw.r.d * denExcept c.B inp.C.n inp.C.n
  have hQd : tp Qd ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  have hord := ord_inf_exact hμm hε pc b S (As.getD 0 []) _ (coeff_zero_recip Qd hQd) hid hk
  rw [← hoeq] at hord
  -- `φ(r)` has order `o`
  have hφr : p.φ (R.eVal c.B c.hw.r) = lmap ρ (ε (phiInf inp.C b)) := by
    rw [← R.toFF_val, val_eq_vecL, ← div_eq_mul_inv]
    exact RingHom.congr_fun hp b
  obtain ⟨hε0, hεo⟩ := order_of_orderTop hord
  obtain ⟨hr0, hro⟩ := order_lmap ρ hε0
  rw [← hφr] at hr0 hro
  -- compare orders in `ld (φ v) = φ(r) w`
  by_cases hv0 : p.φ v = 0
  · exact Or.inl hv0
  right
  by_cases hneg : 0 ≤ (p.φ v).order
  · have : (0 : ℤ) ≤ max 0 ((w.e : ℤ) - o) := le_max_left _ _
    omega
  push Not at hneg
  obtain ⟨-, hld⟩ := order_ld hv0 (by omega)
  rw [p.deriv, hv, HahnSeries.order_mul hr0 hwne, hro, hword] at hld
  have : (w.e : ℤ) - o ≤ max 0 ((w.e : ℤ) - o) := le_max_right _ _
  omega

end Risch.GCInt
