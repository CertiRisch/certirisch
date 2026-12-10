import Risch.AlgC.M4.P4.S1
import Risch.AlgC.M1.ResRational

/-!
# ADR 0062 P4-S2 `resZeroP_iff`, P4-S3 `resRatP_iff`

Over `Ck`, `resFinP` and `resInfP` are `∏ (Z − zᵢ)` over the values `a(P)` and `ρ(β)` (`resFinP_map`, `resInfP_map`).
- `→`: every residue is `m·z` with `z` zero or one of these values (P4-S1), so zero (rational) values give zero
  (rational) residues.
- `←`: in a realization over `ℚ̄`, every value is `1/m` times the residue at a place (the branches of L2/L3), so zero
  (rational) residues give zero (rational) values.
-/

open Polynomial

namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3

local notation "tp" => CompPoly.CPolynomial.toPoly

section Gen

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

theorem roots_of_prod {P : PQ} {s : Multiset Ck} (hP : (tp P).map (algebraMap ℚ Ck) = (s.map fun z => X - C z).prod) :
    ((tp P).map (algebraMap ℚ Ck)).roots = s := by
  rw [hP, roots_multiset_prod_X_sub_C]

/-- A polynomial whose image is `∏ (Z − zᵢ)` is a monomial iff every `zᵢ` is `0`. -/
theorem isMonoZ_iff_zero {P : PQ} {s : Multiset Ck} (hP : (tp P).map (algebraMap ℚ Ck) = (s.map fun z => X - C z).prod) :
    isMonoZ P = true ↔ ∀ z ∈ s, z = 0 := by
  rw [isMonoZ_iff]
  constructor
  · intro hm z hz
    have he := hm.eq
    have hr := roots_of_prod hP
    rw [he, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, roots_C_mul_X_pow] at hr
    · rw [← hr] at hz
      exact Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hz).2
    · rw [_root_.map_ne_zero_iff _ (algebraMap ℚ Ck).injective, Ne, leadingCoeff_eq_zero]; exact hm.1
  · intro h0
    have hX : (tp P).map (algebraMap ℚ Ck) = (X ^ Multiset.card s).map (algebraMap ℚ Ck) := by
      rw [hP, Polynomial.map_pow, map_X]
      rw [Multiset.map_congr rfl (g := fun _ => X) fun z hz => by rw [h0 z hz, C_0, sub_zero], Multiset.map_const',
        Multiset.prod_replicate]
    have hE := Polynomial.map_injective _ (algebraMap ℚ Ck).injective hX
    rw [hE]
    exact ⟨pow_ne_zero _ X_ne_zero, fun j hj => by rw [natDegree_X_pow] at hj; rw [coeff_X_pow, if_neg (by omega)]⟩

/-- A polynomial whose image is `∏ (Z − zᵢ)` has only linear `factorQ` factors iff every `zᵢ` is rational. -/
theorem linear_iff_rat {P : PQ} {s : Multiset Ck} (hP : (tp P).map (algebraMap ℚ Ck) = (s.map fun z => X - C z).prod) :
    (factorQ P).all (fun fe => fe.1.natDegree == 1) = true ↔ ∀ z ∈ s, z ∈ Set.range (algebraMap ℚ Ck) := by
  have hP0 : P ≠ 0 := fun h => (monic_multiset_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)).ne_zero
    (by rw [← hP, h, CPolynomial.toPoly_zero, Polynomial.map_zero])
  rw [Risch.AlgC.M1.factorQ_linear_iff (Ck := Ck) P hP0]
  have hr := roots_of_prod hP
  exact ⟨fun h z hz => h z (hr ▸ hz), fun h z hz => h z (hr ▸ hz)⟩

end Gen

section Real

open Risch.Hyp

/-- **A realization over `ℚ̄` exists** for a class P input (GI-S9 with L1's irreducibility). -/
theorem exists_algReal_P {inp : AlgInput} (hC : ClassP inp.C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (AlgReal inp (AlgebraicClosure ℚ) L) := by
  have hirr := irreducible_RatFunc (AlgebraicClosure ℚ) inp.C hC
  obtain ⟨L, i1, i2, i3, i4, ⟨G⟩⟩ := exists_gReal_of (inp := gin inp) hirr
  exact ⟨L, i1, i2, i3, i4, ⟨⟨G.x, G.y, G.x_deriv, G.curve, G.const, G.constants, G.gen⟩⟩⟩

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- **Every finite value is `1/m` times a residue.** At a root `α` of `V` and a root `β` of `F(α, ·)` there is a place with
residue `m·a(α, β)`, `m ≥ 1`. -/
theorem fin_value (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (α β : Ck)
    (hα : ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval α = 0)
    (hβ : ((FCk Ck inp.C).map (evalRingHom α)).IsRoot β) :
    ∃ (p : DPlace Ck L) (m : ℕ), 0 < m ∧ p.res R.gVal = (m : Ck) * aEvalP inp α β := by
  classical
  have hf0 : (FCk Ck inp.C).map (evalRingHom α) ≠ 0 := ((FCk_monic Ck inp.C).map _).ne_zero
  have he0 : 0 < rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) := (rootMultiplicity_pos hf0).2 hβ
  generalize he : rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) = e at he0
  obtain ⟨Rs, hRc, hRs⟩ := root_data (inp := gin inp) hC α β ((mem_roots hf0).2 hβ)
  rw [show (gin inp).C = inp.C from rfl, he] at hRc hRs
  obtain ⟨ζ, hζ⟩ : Rs.Nonempty := Finset.card_pos.1 (by rw [hRc]; exact he0)
  obtain ⟨p, hpx, hp0, -⟩ := exists_place_fin (toGP R hC) α β ζ hf0 e he.symm he0 (hRs ζ hζ).1 (hRs ζ hζ).2 e he0
    dvd_rfl
  have hpx' : p.φ R.x = algebraMap Ck (LaurentSeries Ck) α + T ^ e := hpx
  have hTe : (T : LaurentSeries Ck) ^ e = HahnSeries.single (e : ℤ) 1 := by
    rw [T, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  have hc0 : (p.φ R.x).coeff 0 = α := by
    rw [hpx', HahnSeries.coeff_add, hTe, HahnSeries.coeff_single_of_ne (by omega), add_zero,
      ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  have hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    rw [hpx', hTe, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply]
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · by_cases h : α = 0
      · simp [h]
      · simp [HahnSeries.orderTop_single h]
    · rw [HahnSeries.orderTop_single one_ne_zero]; exact_mod_cast Nat.zero_le e
  have hse : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).orderTop = ((e : ℤ) : WithTop ℤ) := by
    rw [hc0, hpx', ← Risch.GCInt.C_eq_algebraMap, add_sub_cancel_left, hTe, HahnSeries.orderTop_single one_ne_zero]
  have hp0' : (p.φ R.y).coeff 0 = β := hp0
  refine ⟨p, e, he0, ?_⟩
  rw [res_g_fin R hC hd p hx (by exact_mod_cast he0) hse, hc0, if_pos hα, aEvalP_eq hC hd α _ hα, hp0', mul_div_assoc]
  push_cast; rfl

/-- **Every value at infinity is a residue.** -/
theorem inf_value (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (β : Ck)
    (hβ : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β) :
    ∃ p : DPlace Ck L, p.res R.gVal = rhoEvP inp β := by
  obtain ⟨p, hpx, hpy⟩ := exists_place_inf (toGP R hC) hC β hβ
  have hpy' : (p.φ R.y).coeff (-1) = β := hpy
  exact ⟨p, by rw [rho_res R hC hd p hpx, hpy']; rfl⟩

end Real

/-! ### The iffs -/

section Iff

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- The finite values `a(P)`, as a multiset. -/
noncomputable def sFin (inp : AlgInput) : Multiset Ck :=
  (((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).roots).bind fun α =>
    (((FCk Ck inp.C).map (evalRingHom α)).roots).map fun β => aEvalP inp α β

/-- The values `ρ(β)` at infinity, as a multiset. -/
noncomputable def sInf (inp : AlgInput) : Multiset Ck :=
  (((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).roots).map fun β => rhoEvP inp β

theorem resFinP_prod {inp : AlgInput} (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) :
    (tp (resFinP inp)).map (algebraMap ℚ Ck) = ((sFin inp).map fun z => X - C z).prod := by
  rw [resFinP_map inp hC hd, pFin, sFin, Multiset.map_bind, Multiset.prod_bind]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  rw [Multiset.map_map]; rfl

theorem resInfP_prod {inp : AlgInput} (hC : ClassP inp.C) :
    (tp (resInfP inp)).map (algebraMap ℚ Ck) = ((sInf inp).map fun z => X - C z).prod := by
  rw [resInfP_map inp hC, sInf, Multiset.map_map]; rfl

theorem mem_of_cval {P : PQ} {s : Multiset Ck} (hP : (tp P).map (algebraMap ℚ Ck) = (s.map fun z => X - C z).prod)
    {z : Ck} (hz : cval z P = 0) : z ∈ s := by
  rw [← roots_of_prod hP, mem_roots (by rw [hP]; exact (monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z).ne_zero),
    IsRoot, eval_map]
  exact hz

/-- **P4-S2 (signed off 2026-12-10).** On class P, the residue-free test decides `ResidueFree`. -/
theorem resZeroP_iff (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0) :
    resZeroP inp = true ↔ ResidueFree inp := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  simp only [resZeroP, Bool.and_eq_true]
  constructor
  · rintro ⟨hF, hI⟩ Ck L _ _ _ _ _ _ _ R p
    obtain ⟨m, z, -, hres, hz⟩ := res_root_P' hC hd R p
    have hz0 : z = 0 := by
      rcases hz with hz | hz | hz
      · exact hz
      · exact (isMonoZ_iff_zero (resFinP_prod (Ck := Ck) hC hd)).1 hF z (mem_of_cval (resFinP_prod hC hd) hz)
      · exact (isMonoZ_iff_zero (resInfP_prod (Ck := Ck) hC)).1 hI z (mem_of_cval (resInfP_prod hC) hz)
    rw [hres, hz0, mul_zero]
  · intro hres
    obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal_P hC
    refine ⟨(isMonoZ_iff_zero (resFinP_prod (Ck := AlgebraicClosure ℚ) hC hd)).2 fun z hz => ?_,
      (isMonoZ_iff_zero (resInfP_prod (Ck := AlgebraicClosure ℚ) hC)).2 fun z hz => ?_⟩
    · obtain ⟨α, hα, hz'⟩ := Multiset.mem_bind.1 hz
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz'
      have hVm := hermV_monic inp.C hC inp.den hd
      obtain ⟨p, m, hm, hpm⟩ := fin_value R hC hd α β ((mem_roots (hVm.map _).ne_zero).1 hα)
        ((mem_roots ((FCk_monic _ inp.C).map _).ne_zero).1 hβ)
      have h0 := hres _ L R p
      rw [hpm] at h0
      exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hm.ne')
    · obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz
      have hv : inp.C.low.length = inp.C.n := hC.1.2.1
      have hTm : (topF inp.C.n inp.C.toPoly).Monic := Risch.AlgC.M4.PB.toPoly_topB inp.C hv ▸ topB_monic inp.C hv
      obtain ⟨p, hp⟩ := inf_value R hC hd β ((mem_roots (hTm.map _).ne_zero).1 hβ)
      rw [← hp]; exact hres _ L R p

/-- **P4-S3 (signed off 2026-12-10).** On class P, the rational-residue test decides `RationalResidues`. -/
theorem resRatP_iff (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0) :
    resRatP inp = true ↔ RationalResidues inp := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_toPolyK inp.C hC⟩
  simp only [resRatP, Bool.and_eq_true]
  constructor
  · rintro ⟨hF, hI⟩ Ck L _ _ _ _ _ _ _ R p
    obtain ⟨m, z, -, hres, hz⟩ := res_root_P' hC hd R p
    have hzq : z ∈ Set.range (algebraMap ℚ Ck) := by
      rcases hz with hz | hz | hz
      · exact ⟨0, by rw [hz, map_zero]⟩
      · exact (linear_iff_rat (resFinP_prod (Ck := Ck) hC hd)).1 hF z (mem_of_cval (resFinP_prod hC hd) hz)
      · exact (linear_iff_rat (resInfP_prod (Ck := Ck) hC)).1 hI z (mem_of_cval (resInfP_prod hC) hz)
    obtain ⟨q, rfl⟩ := hzq
    exact ⟨m * q, by rw [hres, map_mul, map_intCast]⟩
  · intro hrat
    obtain ⟨L, _, _, _, _, ⟨R⟩⟩ := exists_algReal_P hC
    refine ⟨(linear_iff_rat (resFinP_prod (Ck := AlgebraicClosure ℚ) hC hd)).2 fun z hz => ?_,
      (linear_iff_rat (resInfP_prod (Ck := AlgebraicClosure ℚ) hC)).2 fun z hz => ?_⟩
    · obtain ⟨α, hα, hz'⟩ := Multiset.mem_bind.1 hz
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz'
      have hVm := hermV_monic inp.C hC inp.den hd
      obtain ⟨p, m, hm, hpm⟩ := fin_value R hC hd α β ((mem_roots (hVm.map _).ne_zero).1 hα)
        ((mem_roots ((FCk_monic _ inp.C).map _).ne_zero).1 hβ)
      obtain ⟨q, hq⟩ := hrat _ L R p
      rw [hpm] at hq
      refine ⟨q / m, ?_⟩
      rw [map_div₀, hq, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hm.ne')]
    · obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz
      have hv : inp.C.low.length = inp.C.n := hC.1.2.1
      have hTm : (topF inp.C.n inp.C.toPoly).Monic := Risch.AlgC.M4.PB.toPoly_topB inp.C hv ▸ topB_monic inp.C hv
      obtain ⟨p, hp⟩ := inf_value R hC hd β ((mem_roots (hTm.map _).ne_zero).1 hβ)
      rw [← hp]; exact hrat _ L R p

end Iff

end Risch.AlgC.M4.P4
