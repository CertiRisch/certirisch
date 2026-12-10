import Risch.AlgC.M4.P4.BranchInf
import Risch.AlgC.M4.P3.HermProof
import Risch.AlgC.M1.ResAt
import Risch.AlgC.M1.LinIff
import Risch.AlgC.M3.BiInfMax

/-!
# ADR 0062 P4, L7 (finite): the residue at a finite place

On class P: `F` is irreducible over `ℚ(x)`; the integrand `gP` (the numerator reduced mod `F`) has value `g`; Hermite
(`hermP`, P3-S2) gives `g = h′ + G/V` in every realization; at a `DPlace` with `ord φ(x) ≥ 0`, `φ(y)` is regular (`F` is
monic in `y`), and the residue is `m·G(α, β)/V′(α)` when `V(α) = 0` (`m = ord(φ(x) − α)`), else `0` (milestone 1's
`res_FD`).
-/

open Polynomial

namespace Risch.AlgC.M4.P4

open Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4.P3
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- **P4-D0.** The integrand on the power basis: the numerator reduced modulo `F`. -/
def gP (inp : AlgInput) : BElt := ⟨yreduce inp.C.n inp.C.low inp.num, inp.den⟩

/-- On class P, `F` is irreducible over `ℚ(x)` (over `Ck[x]` by `irreducible_Ck`, so over `ℚ[x]`, so over `ℚ(x)`). -/
theorem irreducible_toPolyK (C : Curve) (hC : ClassP C) : Irreducible C.toPolyK := by
  have hm := Risch.GC.K.toPoly_monic C
  refine (Monic.irreducible_iff_irreducible_map_fraction_map hm).1 ?_
  have hI := irreducible_Ck (AlgebraicClosure ℚ) C hC
  refine (Monic.irreducible_iff_natDegree hm).2 ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · apply hI.not_isUnit
    rw [FCk, h1, Polynomial.map_one]; exact isUnit_one
  · have h := (Monic.irreducible_iff_natDegree (FCk_monic _ C)).1 hI
    rcases h.2 (f.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))
      (g.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))) (hf.map _) (hg.map _)
      (by rw [← Polynomial.map_mul, hfg]) with h0 | h0
    · left; rwa [hf.natDegree_map] at h0
    · right; rwa [hg.natDegree_map] at h0

section Series

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- A Laurent series of order `≥ 0` is a power series. -/
theorem exists_ofPS {x : LaurentSeries Ck} (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    ∃ x₀ : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck x₀ = x := by
  refine ⟨PowerSeries.mk fun n => x.coeff n, HahnSeries.ext (funext fun k => ?_)⟩
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hk) hx)]
    have h0 : (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.mk fun n => x.coeff n)).orderTop := by
      by_cases h : HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.mk fun n => x.coeff n) = 0
      · rw [h, HahnSeries.orderTop_zero]; exact le_top
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h]
        exact_mod_cast Risch.Hyp.order_ofPowerSeries_nonneg _
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hk) h0)

end Series

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- `gP`'s value is the integrand. -/
theorem eVal_gP (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] :
    (toGP R hC).eVal (powB inp.C.n) (gP inp) = R.gVal := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := toGP R hC
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  have hlen : (yreduce inp.C.n inp.C.low inp.num).length = inp.C.n := by simp [yreduce]
  have h1 : (∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget (yreduce inp.C.n inp.C.low inp.num) j) *
      G.bL (powB (gin inp).C.n) j) = G.vy (yreduce inp.C.n inp.C.low inp.num) := by
    rw [GReal.vy, hlen]
    exact Finset.sum_congr rfl fun j hj => by rw [G.bL_powB j (Finset.mem_range.1 hj)]
  show (∑ j ∈ Finset.range (gin inp).C.n, G.vx (lget (yreduce inp.C.n inp.C.low inp.num) j) *
      G.bL (powB (gin inp).C.n) j) / G.vx inp.den = _
  rw [h1, ← G.toFF_yval, show yval (gin inp).C (yreduce inp.C.n inp.C.low inp.num) =
      yval (gin inp).C inp.num from yval_yreduce (C := (gin inp).C) hv _, G.toFF_yval]
  rfl

/-- **Hermite in a realization (P3-S2 transported).** `g = h′ + (Σ Gₖ(x) yᵏ)/V(x)`. -/
theorem gVal_herm (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) :
    R.gVal = ((toGP R hC).eVal (powB inp.C.n) (hermP inp.C (gP inp)).h)′ +
      (∑ k ∈ Finset.range inp.C.n, R.ψ (ι ((tp (lget (hermP inp.C (gP inp)).r.c k)).map (algebraMap ℚ Ck))) *
        R.y ^ k) / R.ψ (ι ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck))) := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  set G := toGP R hC
  have hh := Risch.AlgC.M4.P3.checkHerm_hermP inp.C hC (gP inp) hd
  obtain ⟨hHval, -⟩ := herm_sound (C := (gin inp).C) hh
  have hHL := congrArg G.toFF hHval
  rw [map_add, G.toFF_deriv, G.toFF_val, G.toFF_val, G.toFF_val, eVal_gP R hC] at hHL
  rw [hHL]
  congr 1
  erw [G.eVal_powB (hermP inp.C (gP inp)).r]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_div₀, div_mul_eq_mul_div]; rfl

theorem φ_curve (p : DPlace Ck L) :
    inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (p.φ R.x)) (p.φ R.y) = 0 := by
  have := congrArg p.φ R.curve
  rwa [map_zero, map_eval₂₂] at this

/-- **At a finite place `φ(y)` is regular, and `(α, β)` is on the curve** (`F` monic in `y`). -/
theorem y_reg_P (p : DPlace Ck L) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) :
    (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop ∧
      ((FCk Ck inp.C).map (evalRingHom ((p.φ R.x).coeff 0))).IsRoot ((p.φ R.y).coeff 0) := by
  obtain ⟨X₀, hX₀⟩ := exists_ofPS hx
  set ψ0 : ℚ[X] →+* PowerSeries Ck := Polynomial.eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) X₀
  have hcomp : (HahnSeries.ofPowerSeries ℤ Ck).comp ψ0 =
      Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (p.φ R.x) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((HahnSeries.ofPowerSeries ℤ Ck).comp ψ0).comp C)
        ((Polynomial.eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (p.φ R.x)).comp C))
    · simp [ψ0, hX₀]
  have hY : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
    refine Risch.AlgC.M3.orderTop_nonneg_of_root (p.φ R.y) (inp.C.toPoly.map ψ0) ((Risch.GC.K.toPoly_monic _).map _) ?_
    rw [eval₂_map, show algebraMap (PowerSeries Ck) (LaurentSeries Ck) = HahnSeries.ofPowerSeries ℤ Ck from rfl,
      hcomp]
    exact φ_curve R p
  refine ⟨hY, ?_⟩
  obtain ⟨Y₀, hY₀⟩ := exists_ofPS hY
  have h0 : (inp.C.toPoly.map ψ0).eval Y₀ = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, ← φ_curve R p, ← hcomp, ← hY₀, eval_map, hom_eval₂, ← hom_eval₂]
  have h1 := congrArg PowerSeries.constantCoeff h0
  rw [map_zero, eval_map, hom_eval₂] at h1
  rw [IsRoot, FCk, Polynomial.map_map, eval_map, ← hX₀, ← hY₀]
  have hc : ∀ Z : PowerSeries Ck, (HahnSeries.ofPowerSeries ℤ Ck Z).coeff 0 = PowerSeries.constantCoeff Z := fun Z => by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hc, hc]
  have he : (evalRingHom (PowerSeries.constantCoeff X₀)).comp (mapRingHom (algebraMap ℚ Ck)) =
      PowerSeries.constantCoeff.comp ψ0 := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((evalRingHom (PowerSeries.constantCoeff X₀)).comp
        (mapRingHom (algebraMap ℚ Ck))).comp C) ((PowerSeries.constantCoeff.comp ψ0).comp C))
    · simp [ψ0]
  rw [he]; exact h1

/-- **L7 (finite): the residue of `(Σ cₖ(x) yᵏ)/D(x)` at a finite place** (milestone 1's `DPlace.res_fin_of`, with
`φ(y)` regular from `F` monic instead of `superF`). -/
theorem res_fin_P (p : DPlace Ck L) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) (m : ℕ) (c : ℕ → Ck[X])
    {D : Ck[X]} (hD : D.Separable) [DecidableEq Ck] :
    p.res ((∑ k ∈ Finset.range m, R.ψ (ι (c k)) * R.y ^ k) / R.ψ (ι D)) =
      if D.eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * (∑ k ∈ Finset.range m, (c k).eval ((p.φ R.x).coeff 0) * (p.φ R.y).coeff 0 ^ k) /
          D.derivative.eval ((p.φ R.x).coeff 0)
      else 0 := by
  obtain ⟨hY0, -⟩ := y_reg_P R p hx
  have hnear := one_le_orderTop_sub_C hx
  have hφψ : ∀ q : Ck[X], p.φ (R.ψ (ι q)) = aeval (p.φ R.x) q := fun q => by
    rw [R.ψ_algebraMap, DPlace.φ_aeval]
  set F := ∑ k ∈ Finset.range m, aeval (p.φ R.x) (c k) * (p.φ R.y) ^ k
  have hF : (0 : WithTop ℤ) ≤ F.orderTop ∧ F.coeff 0 =
      ∑ k ∈ Finset.range m, (c k).eval ((p.φ R.x).coeff 0) * (p.φ R.y).coeff 0 ^ k := by
    simp only [F]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      obtain ⟨h1, h2⟩ := aeval_near hnear (c m)
      obtain ⟨h3, h4⟩ := coeff_zero_pow hY0 m
      refine ⟨le_trans (le_min ih.1 (nonneg_mul h1 h3)) HahnSeries.min_orderTop_le_orderTop_add, ?_⟩
      rw [HahnSeries.coeff_add, ih.2, coeff_zero_mul h1 h3, h2, h4]
  rw [DPlace.res, map_div₀, map_sum, DPlace.w_eq R p]
  simp only [map_mul, map_pow, hφψ]
  exact res_FD he hse hF.1 hD ▸ (by rw [hF.2])

/-- **P4-S1 (finite part): the residue of `g` at a finite place.** With `r = G/V` `hermP`'s remainder (on `gP`),
`α = φ(x)₀`, `β = φ(y)₀` and `e = ord(φ(x) − α)`: `res_p(g dx) = e·G(α, β)/V′(α)` if `V(α) = 0`, else `0`. -/
theorem res_g_fin (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (p : DPlace Ck L)
    (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) {e : ℤ} (he : 1 ≤ e)
    (hse : (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (e : WithTop ℤ)) [DecidableEq Ck] :
    p.res R.gVal =
      if ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval ((p.φ R.x).coeff 0) = 0 then
        (e : Ck) * (∑ k ∈ Finset.range inp.C.n, ((tp (lget (hermP inp.C (gP inp)).r.c k)).map
          (algebraMap ℚ Ck)).eval ((p.φ R.x).coeff 0) * (p.φ R.y).coeff 0 ^ k) /
          ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).derivative.eval ((p.φ R.x).coeff 0)
      else 0 := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  have hh := Risch.AlgC.M4.P3.checkHerm_hermP inp.C hC (gP inp) hd
  obtain ⟨-, hcop⟩ := herm_sound (C := (gin inp).C) hh
  have hDs : ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).Separable :=
    Polynomial.Separable.map (show (tp (hermP inp.C (gP inp)).r.d).Separable from hcop)
  rw [gVal_herm R hC hd, DPlace.res_add, DPlace.res_deriv, zero_add]
  exact res_fin_P R p hx he hse _ _ hDs

end Real

end Risch.AlgC.M4.P4
