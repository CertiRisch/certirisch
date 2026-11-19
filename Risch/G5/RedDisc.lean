import Risch.G5.RedSheets

/-!
# G5c milestone 2 (C2bc): D-S1 at a non-branch point, given a centre over `𝒪_r`

**`spec_disc`.** Let `S` be a complete `IntSub` (K6's `𝒪_r`), `c ∈ S`, `Y` a branch of `yⁿ = f`
over `S` at `c` (`Yⁿ = f(c + t)`, `Y(0)` a unit), `ζ ∈ S` a primitive `n`-th root of unity with
primitive reduction, and suppose the reduced norm is nonzero. Then at the point `P̄ = (c̄, Ȳ(0))` of
`C̄` the order of `b̄` is the sum of `b`'s orders at the points of `C` over `𝕂` reducing to `P̄`.

Proof (the spike's one-sided route, sheet by sheet): the sheet expansions `gⱼ` have Weierstrass
factors `Zⱼ` with `ord ḡⱼ = deg Zⱼ` (`sheets_factor`); the roots `β` of `∏ Zⱼ` are the roots of
`N(c + t)` in the open disc. At each such `β` the point `(c + β, ζⁱy_β)` (`y_β` the value of `Y` at
`β`) has order `≥ mult_β Zᵢ` (`ordK_ge_of_dvd`), and the orders over the fibre add up to
`mult_{c+β} N = Σᵢ mult_β Zᵢ` (`ordK_fibre`), so each bound is an equality. Summed over `β` on sheet
`0`: `Σ_β mult_β Z₀ = deg Z₀ = ord ḡ₀`, the order at `P̄`.
-/

namespace Risch.G5

open Polynomial Valued Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- Termwise equality from termwise bounds and equal (finite) sums. -/
lemma eq_of_le_of_sum_eq {ι : Type*} (s : Finset ι) (a : ι → WithTop ℤ) (b : ι → ℕ)
    (hle : ∀ i ∈ s, ((b i : ℤ) : WithTop ℤ) ≤ a i)
    (hsum : ∑ i ∈ s, a i = (((∑ i ∈ s, b i : ℕ) : ℤ) : WithTop ℤ)) :
    ∀ i ∈ s, a i = ((b i : ℤ) : WithTop ℤ) := by
  have hfin : ∀ i ∈ s, a i ≠ ⊤ := fun i hi h => by
    have : ∑ i ∈ s, a i = ⊤ := WithTop.sum_eq_top.2 ⟨i, hi, h⟩
    rw [this] at hsum; exact WithTop.coe_ne_top hsum.symm
  set g : ι → ℤ := fun i => (a i).untopD 0
  have hag : ∀ i ∈ s, a i = ((g i : ℤ) : WithTop ℤ) := fun i hi => by
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (hfin i hi)
    simp only [g, ← hx, WithTop.untopD_coe]
  have hle' : ∀ i ∈ s, (b i : ℤ) ≤ g i := fun i hi => by
    have := hle i hi; rw [hag i hi] at this; exact WithTop.coe_le_coe.1 this
  have hsum' : ∑ i ∈ s, (b i : ℤ) = ∑ i ∈ s, g i := by
    rw [Finset.sum_congr rfl hag, ← WithTop.coe_sum, Nat.cast_sum] at hsum
    exact (WithTop.coe_injective hsum).symm
  intro i hi
  rw [hag i hi, ((Finset.sum_eq_sum_iff_of_le hle').1 hsum' i hi).symm]

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

omit [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
lemma map_shS (hS : IntSub S) (c : S) (A : S[X]) :
    (shS c A).map (rdS hS) = shiftK (A.map (rdS hS)) (rdS hS c) := by
  rw [shS, ← Polynomial.polynomial_map_coe, map_comp, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, shiftK]

lemma rootMult_comp_shift (N : 𝕂[X]) (c β : 𝕂) :
    rootMultiplicity β (N.comp (X + C c)) = rootMultiplicity (β + c) N := by
  rw [rootMultiplicity_eq_natTrailingDegree, rootMultiplicity_eq_natTrailingDegree, comp_assoc]
  congr 2
  simp only [add_comp, X_comp, C_comp, C_add]; ring

lemma shiftK_ne_zero {K : Type*} [Field K] (Q : K[X]) (hQ : Q ≠ 0) (ξ : K) : shiftK Q ξ ≠ 0 := by
  intro h0
  have h1 : (shiftK Q ξ).order = Q.rootMultiplicity ξ := order_shiftK Q hQ ξ
  rw [h0, PowerSeries.order_zero] at h1
  exact ENat.top_ne_natCast _ h1

omit [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S] in
lemma rootMult_prod_map {n : ℕ} (Z : Fin n → S[X]) (β : 𝕂) (hZ : ∀ j, (Z j).Monic) :
    rootMultiplicity β ((∏ j, Z j).map S.subtype) = ∑ j, rootMultiplicity β ((Z j).map S.subtype) := by
  classical
  have hne : ∀ j, (Z j).map S.subtype ≠ 0 := fun j => ((hZ j).map _).ne_zero
  rw [Polynomial.map_prod, ← count_roots, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun j _ => hne j),
    Multiset.count_bind]
  rw [show (Finset.univ : Finset (Fin n)).val.map (fun j => Multiset.count β ((Z j).map S.subtype).roots) =
    (Finset.univ.val.map fun j => rootMultiplicity β ((Z j).map S.subtype)) by
      congr 1; funext j; exact count_roots _]
  rfl

/-- **D-S1 at a non-branch point, given a centre and a branch over `S`.** -/
theorem spec_disc (hS : IntSub S) (n : ℕ) (hnK : (n : 𝕂) ≠ 0) (hnk : (n : 𝓀[𝕂]) ≠ 0)
    (fS : S[X]) (BS : Fin n → S[X]) (c : S) (Y : PowerSeries S) (hY : Y ^ n = shS c fS)
    (hY0 : IsUnit (PowerSeries.constantCoeff Y)) (ζ : S) (hζ : IsPrimitiveRoot ζ n)
    (hζk : IsPrimitiveRoot (rdS hS ζ) n)
    (hNb : nrmK n (fS.map (rdS hS)) (fun k => (BS k).map (rdS hS)) ≠ 0) :
    ordK n (fS.map (rdS hS)) (fun k => (BS k).map (rdS hS))
        (some (rdS hS c, rdS hS (PowerSeries.constantCoeff Y))) =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK n (fS.map S.subtype) P ∧
          redPt P = some (rdS hS c, rdS hS (PowerSeries.constantCoeff Y))),
        ordK n (fS.map S.subtype) (fun k => (BS k).map S.subtype) P := by
  classical
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hnK (by rw [h, Nat.cast_zero])
  set F := fS.map S.subtype
  set Fb := fS.map (rdS hS)
  set D := (mulMatG n fS BS).det
  have hND : nrmK n F (fun k => (BS k).map S.subtype) = D.map S.subtype := by
    rw [nrmK, mulMatK_eq, ← coe_mapRingHom, RingHom.map_det, map_mulMatG]; rfl
  have hNbD : nrmK n Fb (fun k => (BS k).map (rdS hS)) = D.map (rdS hS) := by
    rw [nrmK, mulMatK_eq, ← coe_mapRingHom, RingHom.map_det, map_mulMatG]; rfl
  have hD0 : D ≠ 0 := fun h => hNb (by rw [hNbD, h, Polynomial.map_zero])
  set N := nrmK n F (fun k => (BS k).map S.subtype)
  have hN0 : N ≠ 0 := by
    rw [hND]; exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hD0
  set ξb := rdS hS c
  set η0 : 𝕂 := ((PowerSeries.constantCoeff Y : S) : 𝕂)
  set ηb := rdS hS (PowerSeries.constantCoeff Y)
  have hη0n : ‖η0‖ = 1 := (hS.isUnit_iff _).1 hY0
  have hηb : ηb ≠ 0 := by
    show rd η0 ≠ 0
    rw [Ne, rd_eq_zero_iff hη0n.le, hη0n]; exact lt_irrefl _
  have hY0ne : PowerSeries.constantCoeff Y ≠ 0 := hY0.ne_zero
  have hIntF : IntPoly F := fun k => by rw [coeff_map]; exact hS.norm_le _
  -- the reduced side
  set Yb := Y.map (rdS hS)
  have hYb : Yb ^ n = shiftK Fb ξb := by rw [← map_pow, hY, map_shS]
  have hYb0 : PowerSeries.constantCoeff Yb = ηb := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set ζb := rdS hS ζ
  have hζb0 : ζb ≠ 0 := hζk.ne_zero (by omega)
  have hsheet_red : ∀ j : ℕ, (sheetG n BS c Y ζ j).map (rdS hS) =
      ∑ k : Fin n, shiftK ((BS k).map (rdS hS)) ξb * (PowerSeries.C ζb ^ j * Yb) ^ (k : ℕ) := by
    intro j
    simp only [sheetG, map_sum, map_mul, map_pow, map_shS, PowerSeries.map_C]
    rfl
  have hordb : ∀ j : ℕ, ordK n Fb (fun k => (BS k).map (rdS hS)) (some (ξb, ζb ^ j * ηb)) =
      ofENat ((sheetG n BS c Y ζ j).map (rdS hS)).order := by
    intro j
    have hbr : brK n Fb ξb (ζb ^ j * ηb) = PowerSeries.C ζb ^ j * Yb :=
      brK_eq n hnk Fb ξb _ (mul_ne_zero (pow_ne_zero _ hζb0) hηb) _
        (by rw [mul_pow, ← pow_mul, mul_comm j n, pow_mul, ← map_pow, hζk.pow_eq_one, map_one,
          one_pow, one_mul, hYb])
        (by rw [map_mul, map_pow, PowerSeries.constantCoeff_C, hYb0])
    rw [ordK, if_pos (mul_ne_zero (pow_ne_zero _ hζb0) hηb), hbr, hsheet_red]
  -- no sheet reduces to `0`
  have hred : ∀ j : Fin n, (sheetG n BS c Y ζ j).map (rdS hS) ≠ 0 := by
    intro j h0
    have hprod := congrArg (PowerSeries.map (rdS hS)) (shS_det_eq_prod n fS BS c Y hY hY0ne ζ hζ)
    rw [map_prod, map_shS, ← hNbD, Finset.prod_eq_zero (Finset.mem_univ j) h0] at hprod
    exact shiftK_ne_zero _ hNb ξb hprod
  obtain ⟨Z, hZd, hZdvd, hZord, q, hq0, hDq⟩ := sheets_factor hS n fS BS c Y hY hY0ne ζ hζ hred
  set Zt := ∏ j, Z j
  have hZt : Zt.IsDistinguishedAt (IsLocalRing.maximalIdeal S) :=
    isDistinguishedAt_prod _ _ fun j _ => hZd j
  have hNc : N.comp (X + C (c : 𝕂)) = Zt.map S.subtype * q.map S.subtype := by
    rw [hND, show (X + C (c : 𝕂) : 𝕂[X]) = (X + C c).map S.subtype by simp, ← map_comp, hDq,
      Polynomial.map_mul]
  have hq_ne : ∀ β : 𝕂, ‖β‖ < 1 → (q.map S.subtype).eval β ≠ 0 := fun β hβ h0 =>
    absurd (one_le_norm_of_root_unit_gen hS hq0 h0) (not_le.2 hβ)
  have hZtm : Zt.map S.subtype ≠ 0 := (hZt.monic.map _).ne_zero
  have hqm : q.map S.subtype ≠ 0 := by
    intro h0
    have := congrArg (fun Q => Q.coeff 0) h0
    simp only [coeff_map, coeff_zero] at this
    exact hq0.ne_zero (Subtype.val_injective this)
  have hmult : ∀ β : 𝕂, ‖β‖ < 1 → rootMultiplicity (β + c) N =
      ∑ j, rootMultiplicity β ((Z j).map S.subtype) := by
    intro β hβ
    rw [← rootMult_comp_shift, hNc, rootMultiplicity_mul (mul_ne_zero hZtm hqm),
      rootMultiplicity_eq_zero (hq_ne β hβ), add_zero]
    exact rootMult_prod_map Z β fun j => (hZd j).monic
  -- the value of `Y` at a root of `∏ Zⱼ`
  have hroot : ∀ β : 𝕂, aeval β Zt = 0 → ‖β‖ < 1 ∧ 1 ≤ Zt.natDegree := fun β hβ => by
    refine ⟨norm_lt_one_of_root_dist_gen (fun x hx => (hS.mem_max x).1 hx) hZt
      (by rw [← eval₂_eq_eval_map]; exact hβ), ?_⟩
    by_contra h0
    push Not at h0
    have hdeg : (Zt.map S.subtype).natDegree = 0 := by rw [hZt.monic.natDegree_map]; omega
    have hmon := hZt.monic.map S.subtype
    have h1 := eq_one_of_monic_natDegree_zero hmon hdeg
    rw [aeval_def, eval₂_eq_eval_map, show algebraMap S 𝕂 = S.subtype from rfl, h1,
      eval_one] at hβ
    exact one_ne_zero hβ
  have hyval : ∀ β (hβ : aeval β Zt = 0),
      ‖evAtS Zt hZt β hβ Y‖ ≤ 1 ∧ rd (evAtS Zt hZt β hβ Y) = rd η0 ∧
      (evAtS Zt hZt β hβ Y) ^ n = F.eval (β + c) := fun β hβ => by
    obtain ⟨h1, h2⟩ := hroot β hβ
    obtain ⟨h3, h4⟩ := evAtS_integral hZt hβ hS h1 h2 Y
    exact ⟨h3, h4, by rw [← map_pow, hY, evAtS_shS]⟩
  have hζK : IsPrimitiveRoot (ζ : 𝕂) n := hζ.map_of_injective (f := S.subtype) Subtype.val_injective
  -- the key equality on sheet `0`
  have hkey : ∀ β (hβ : aeval β Zt = 0),
      ordK n F (fun k => (BS k).map S.subtype) (some (β + c, evAtS Zt hZt β hβ Y)) =
        ((rootMultiplicity β ((Z ⟨0, hn1⟩).map S.subtype) : ℤ) : WithTop ℤ) := by
    intro β hβ
    obtain ⟨hβ1, -⟩ := hroot β hβ
    obtain ⟨hy1, hyrd, hyn⟩ := hyval β hβ
    set y := evAtS Zt hZt β hβ Y
    have hyn1 : ‖y‖ = 1 := norm_eq_one_of_rd_ne_zero hy1 (by rw [hyrd]; exact hηb)
    have hy0 : y ≠ 0 := by rintro h; rw [h, norm_zero] at hyn1; exact zero_ne_one hyn1
    have hyc : ‖y - η0‖ < 1 := (rd_eq_iff hy1 hη0n.le).1 hyrd
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ((rootMultiplicity β ((Z i).map S.subtype) : ℤ) : WithTop ℤ) ≤
          ordK n F (fun k => (BS k).map S.subtype) (some (β + c, (ζ : 𝕂) ^ (i : ℕ) * y)) := by
      intro i _
      rcases Nat.eq_zero_or_pos (rootMultiplicity β ((Z i).map S.subtype)) with h0 | hpos
      · rw [h0, Nat.cast_zero, WithTop.coe_zero]; exact ordK_nonneg_aff _ _ _ _ _
      · exact ordK_ge_of_dvd hS n hnK hnk fS BS c Y hY hY0 ζ hζ.pow_eq_one i (Z i) (hZd i) (hZdvd i)
          β _ hpos (pow_rootMultiplicity_dvd _ _) y hyn hyc
    have hsum : ∑ i : Fin n, ordK n F (fun k => (BS k).map S.subtype)
        (some (β + c, (ζ : 𝕂) ^ (i : ℕ) * y)) =
          (((∑ i : Fin n, rootMultiplicity β ((Z i).map S.subtype) : ℕ) : ℤ) : WithTop ℤ) := by
      rw [ordK_fibre n hnK F _ (β + c) y hy0 hyn _ hζK, order_shiftK _ hN0, ← hmult β hβ1]; rfl
    have := eq_of_le_of_sum_eq _ _ _ hle hsum ⟨0, hn1⟩ (Finset.mem_univ _)
    simpa using this
  -- the points over `P̄`
  set T := (Zt.map S.subtype).roots.toFinset
  have hT : ∀ β ∈ T, aeval β Zt = 0 := fun β hβ => by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots hZtm).1 (Multiset.mem_toFinset.1 hβ)
  set g : 𝕂 → PtK 𝕂 := fun β => if h : aeval β Zt = 0 then some (β + c, evAtS Zt hZt β h Y) else none
  set cond : PtK 𝕂 → Prop := fun P => onCurveK n F P ∧ redPt P = some (ξb, ηb)
  have hcond_g : ∀ β ∈ T, cond (g β) := by
    intro β hβT
    have hβ := hT β hβT
    obtain ⟨hβ1, -⟩ := hroot β hβ
    obtain ⟨hy1, hyrd, hyn⟩ := hyval β hβ
    simp only [cond, g, dif_pos hβ, onCurveK, redPt]
    have hc1 : ‖(c : 𝕂)‖ ≤ 1 := hS.norm_le c
    have hξ1 : ‖β + (c : 𝕂)‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hβ1.le hc1)
    refine ⟨hyn, ?_⟩
    rw [if_pos hξ1, rd_add hβ1.le hc1, (rd_eq_zero_iff hβ1.le).2 hβ1, zero_add, hyrd]
    rfl
  have hsupp : Function.support (fun P => ∑ᶠ (_ : cond P),
      ordK n F (fun k => (BS k).map S.subtype) P) ⊆ ↑(T.image g) := by
    intro P hP
    rw [Function.mem_support, finsum_eq_if] at hP
    split_ifs at hP with hc
    · obtain ⟨hon, hred'⟩ := hc
      rcases P with _ | ⟨ξ, η⟩
      · simp [redPt] at hred'
      simp only [onCurveK] at hon
      simp only [redPt] at hred'
      split_ifs at hred' with hξ1
      simp only [Option.some.injEq, Prod.mk.injEq] at hred'
      obtain ⟨hrξ, hrη⟩ := hred'
      set β := ξ - c
      have hβ1 : ‖β‖ < 1 := (rd_eq_iff hξ1 (hS.norm_le c)).1 hrξ
      have hξβ : ξ = β + c := by simp [β]
      -- `ξ` is a root of the norm
      have hξN : N.eval ξ = 0 := by
        by_contra hNξ
        apply hP
        have hm : N.rootMultiplicity ξ = 0 := rootMultiplicity_eq_zero hNξ
        have hs := sum_fibre n hnK F _ hN0 ξ
        rw [hm, Nat.cast_zero, WithTop.coe_zero] at hs
        have hmem : η ∈ (nthRoots n (F.eval ξ)).toFinset :=
          Multiset.mem_toFinset.2 ((mem_nthRoots hn1).2 hon)
        exact le_antisymm ((Finset.single_le_sum (fun i _ => ordK_nonneg_aff n F _ ξ i) hmem).trans
          hs.le) (ordK_nonneg_aff n F _ ξ η)
      have hβZt : aeval β Zt = 0 := by
        have hpos : 0 < N.rootMultiplicity ξ := (rootMultiplicity_pos hN0).2 hξN
        rw [hξβ, hmult β hβ1] at hpos
        by_contra hne
        apply (Nat.lt_irrefl 0)
        convert hpos using 1
        refine (Finset.sum_eq_zero fun j _ => rootMultiplicity_eq_zero fun hj => hne ?_).symm
        rw [aeval_def, eval₂_eq_eval_map, show algebraMap S 𝕂 = S.subtype from rfl,
          Polynomial.map_prod, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) hj
      obtain ⟨hy1, hyrd, hyn⟩ := hyval β hβZt
      have hη1 : ‖η‖ ≤ 1 := by
        have h := norm_eval_le_one hIntF hξ1
        rw [← hon, norm_pow] at h
        exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
      have hηn : ‖η‖ = 1 := norm_eq_one_of_rd_ne_zero hη1 (by rw [hrη]; exact hηb)
      have hηy : η = evAtS Zt hZt β hβZt Y := by
        refine eq_of_pow_eq_close n hnk ?_ hηn ?_
        · rw [hon, hyn, hξβ]
        · rw [← rd_eq_iff hη1 hy1, hyrd, hrη]; rfl
      refine Finset.mem_image.2 ⟨β, Multiset.mem_toFinset.2 ((mem_roots hZtm).2 ?_), ?_⟩
      · rw [IsRoot, ← eval₂_eq_eval_map]; exact hβZt
      · simp only [g, dif_pos hβZt, hηy, ← hξβ]
    · exact absurd rfl hP
  have hinj : Set.InjOn g ↑T := by
    intro β₁ h₁ β₂ h₂ h
    simp only [g, dif_pos (hT β₁ h₁), dif_pos (hT β₂ h₂), Option.some.injEq, Prod.mk.injEq] at h
    exact add_right_cancel h.1
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image hinj]
  have hterm : ∀ β ∈ T, ∑ᶠ (_ : cond (g β)), ordK n F (fun k => (BS k).map S.subtype) (g β) =
      ((rootMultiplicity β ((Z ⟨0, hn1⟩).map S.subtype) : ℤ) : WithTop ℤ) := fun β hβ => by
    rw [finsum_eq_if, if_pos (hcond_g β hβ)]
    simp only [g, dif_pos (hT β hβ)]
    exact hkey β (hT β hβ)
  rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum, ← Nat.cast_sum]
  have hsub : ∀ a ∈ ((Z ⟨0, hn1⟩).map S.subtype).roots, a ∈ T := fun a ha => by
    have ha' := (mem_roots ((hZd _).monic.map _).ne_zero).1 ha
    refine Multiset.mem_toFinset.2 ((mem_roots hZtm).2 ?_)
    rw [IsRoot, Polynomial.map_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ _) ha'
  rw [Finset.sum_congr rfl fun a _ => (count_roots _).symm, Multiset.sum_count_eq_card hsub,
    IsAlgClosed.card_roots_eq_natDegree, (hZd _).monic.natDegree_map]
  have h0 := hordb 0
  rw [pow_zero, one_mul] at h0
  rw [h0, show ((sheetG n BS c Y ζ 0).map (rdS hS)).order =
    ((sheetG n BS c Y ζ ((⟨0, hn1⟩ : Fin n) : ℕ)).map (rdS hS)).order from rfl, hZord]
  rfl

end Risch.G5
