import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Risch.Lint.DroppedHyp

/-!
# ADR 0060 stage S4: the infinity datum (M3-D34, M3-D34b, M3-S13; §11b–§11d, signed off 2026-12-04)

M3-D34 `InfDatum` with its specification M3-S13 `InfDatum.Spec` (general), and K1's producer `infDatumK1`
(M3-D34b, cyclic-specific). The reduction model's definitions read the producer at this single point
(option (B)); every infinity-side proof reads M3-S13 only.

M3-S13K1 (`infDatumK1_spec`, weakened to `F ≠ 0`, lead 2026-12-04) comes with its proof; its constant case
`infDatumK1_spec_const` (`F = c ≠ 0`: `g = n`, `e = 1`, `R = Yⁿ − c`, `z = y`, `x⁻¹` the uniformizer) is
proved first, as the sign-off's condition.
-/

namespace Risch.AlgC.M3

/-! ### M3-D34, M3-S13 (v4, §11b; lead 2026-12-04, option (B)): the infinity datum and its specification -/

section InfDatum

open Polynomial

/-- **M3-D34. An infinity datum** for `yⁿ = F` over `K`: the coordinate `z = yᵃ/xᵇ` whose values name the
points at infinity, its residue polynomial `R` (the points are `R`'s roots), the ramification `e` of `x`
there, and a branch `(X, Y)` at each point (`x ↦ X`, `y ↦ Y` in `K⸨s⸩`). General: class P gives its own
(`z = y/x`). -/
structure InfDatum (K : Type*) [Field K] where
  a : ℕ
  b : ℕ
  e : ℕ
  R : K[X]
  br : K → LaurentSeries K × LaurentSeries K

/-- `Σ bₖ(x)·yᵏ` along a branch `(X, Y)`. -/
noncomputable def evalBr {K : Type*} [Field K] {n : ℕ} (b : Fin n → K[X])
    (B : LaurentSeries K × LaurentSeries K) : LaurentSeries K :=
  ∑ k : Fin n, (b k).eval₂ (HahnSeries.C : K →+* LaurentSeries K) B.1 * B.2 ^ (k : ℕ)

/-- **M3-D34c.** The order of `Σ bₖ(x)·yᵏ` at the point at infinity `u` of a datum (`⊤` for `0`). -/
noncomputable def ordInfDatum {K : Type*} [Field K] {n : ℕ} (D : InfDatum K) (b : Fin n → K[X]) (u : K) :
    WithTop ℤ :=
  (evalBr b (D.br u)).orderTop

/-- **M3-S13. The infinity datum's specification** (general; every infinity-side proof reads only this).
1. `x`'s ramification `e > 0`; 2. `R` separable; 3. **completeness** `e·deg R = n`: the named points carry
`x`'s whole pole divisor (degree `n`); and at every root `u` of `R`, with `(X, Y) = br u`: 4. the curve
equation `Yⁿ = F(X)`; 5. `ord X = −e`; 6. `z = YᵃX⁻ᵇ` has order `0` and value `u`; 7. a uniformizer: some
`YᵅX⁻ᵝ` has order `1` (the branch is the place, not a ramified cover of it). -/
def InfDatum.Spec {K : Type*} [Field K] (n : ℕ) (F : K[X]) (D : InfDatum K) : Prop :=
  0 < D.e ∧ D.R.Separable ∧ D.e * D.R.natDegree = n ∧
  ∀ u : K, D.R.IsRoot u →
    (D.br u).2 ^ n = F.eval₂ (HahnSeries.C : K →+* LaurentSeries K) (D.br u).1 ∧
    (D.br u).1.orderTop = ((-(D.e : ℤ) : ℤ) : WithTop ℤ) ∧
    ((D.br u).2 ^ D.a * ((D.br u).1 ^ D.b)⁻¹).orderTop = 0 ∧
    ((D.br u).2 ^ D.a * ((D.br u).1 ^ D.b)⁻¹).coeff 0 = u ∧
    ∃ α β : ℕ, ((D.br u).2 ^ α * ((D.br u).1 ^ β)⁻¹).orderTop = 1

end InfDatum

/-! ### The K1 producer (cyclic-specific): `infDatumK1` and M3-S13K1 -/

section InfDatumK1

open Polynomial

/-- `z₀`'s exponents on K1: `(n/g, d/g)`, `g = gcd(n, d)`. -/
def zExpK1 (n d : ℕ) : ℕ × ℕ := (n / Nat.gcd n d, d / Nat.gcd n d)

/-- `T̃(sᵉ)`, `T̃(t) = t^{deg F}·F(1/t)` (v3's M3-D28, moved into the producer). -/
noncomputable def revSer {K : Type*} [Field K] (F : K[X]) (e : ℕ) : PowerSeries K :=
  ((F.reverse.comp (X ^ e) : K[X]) : PowerSeries K)

open Classical in
/-- The branch series at `u` (v3's `brInfK`, moved into the producer): some `U` with `Uⁿ = T̃(sᵉ)` and
`U(0)^{n/g} = u`; `0` where none exists (re-review H-1). -/
noncomputable def brInfK {K : Type*} [Field K] (n : ℕ) (F : K[X]) (u : K) : PowerSeries K :=
  if h : ∃ U : PowerSeries K, U ^ n = revSer F (n / Nat.gcd n F.natDegree) ∧
      PowerSeries.constantCoeff U ^ (n / Nat.gcd n F.natDegree) = u then h.choose else 0

/-- **M3-D34b. K1's infinity datum** (cyclic-specific producer): `z = z₀ = y^{n/g}/x^{d/g}`, `R = Yᵍ − lc F`,
`e = n/g`, and at `u` the branch `x = s^{−e}`, `y = s^{−d/g}·U`, `U = brInfK n F u`. -/
noncomputable def infDatumK1 {K : Type*} [Field K] (n : ℕ) (F : K[X]) : InfDatum K where
  a := (zExpK1 n F.natDegree).1
  b := (zExpK1 n F.natDegree).2
  e := n / Nat.gcd n F.natDegree
  R := X ^ Nat.gcd n F.natDegree - C F.leadingCoeff
  br := fun u => (HahnSeries.single (-((n / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1,
    HahnSeries.single (-((F.natDegree / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K (brInfK n F u))

end InfDatumK1


section Root

open Polynomial

variable {K : Type*} [Field K]

/-- **An `n`-th root of a power series with a prescribed constant term** (`n ≠ 0` in `K`; Hensel). -/
lemma exists_root_ps_of {n : ℕ} (hn : (n : K) ≠ 0) (G : PowerSeries K) (r : K)
    (hr : r ^ n = PowerSeries.constantCoeff G) (hr0 : r ≠ 0) :
    ∃ H : PowerSeries K, H ^ n = G ∧ PowerSeries.constantCoeff H = r := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  let f : (PowerSeries K)[X] := X ^ n - Polynomial.C G
  have hm : f.Monic := monic_X_pow_sub_C _ hn0
  have hI : f.eval (PowerSeries.C r) ∈ Ideal.span {(PowerSeries.X : PowerSeries K)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hr]
  have hU : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K)})
      (f.derivative.eval (PowerSeries.C r))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [f, derivative_X_pow, hr0, hn]
  obtain ⟨H, hH, hHr⟩ := HenselianRing.is_henselian f hm _ hI hU
  refine ⟨H, ?_, ?_⟩
  · have := hH.eq_zero
    simp only [f, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      sub_eq_zero] at hHr
    exact hHr

end Root

section Const

open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **The constant case of M3-S13K1** (lead's condition, 2026-12-04): `F = c ≠ 0`. Then `g = n`, `e = 1`,
`R = Yⁿ − c`, `z = y`, `x = s⁻¹`, `y = U` with `Uⁿ = c`, `U(0) = u`; the uniformizer is `x⁻¹`. -/
theorem infDatumK1_spec_const (n : ℕ) (hn : (n : K) ≠ 0) (c : K) (hc : c ≠ 0) :
    (infDatumK1 n (C c)).Spec n (C c) := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hdeg : (C c : K[X]).natDegree = 0 := natDegree_C c
  have hg : Nat.gcd n (C c : K[X]).natDegree = n := by rw [hdeg, Nat.gcd_zero_right]
  have he : n / Nat.gcd n (C c : K[X]).natDegree = 1 := by rw [hg, Nat.div_self (Nat.pos_of_ne_zero hn0)]
  have hd0 : (C c : K[X]).natDegree / Nat.gcd n (C c : K[X]).natDegree = 0 := by rw [hdeg, Nat.zero_div]
  have hlc : (C c : K[X]).leadingCoeff = c := leadingCoeff_C c
  have hrev : revSer (C c : K[X]) 1 = PowerSeries.C c := by
    simp [revSer, reverse_C]
  refine ⟨?_, ?_, ?_, fun u hu => ?_⟩
  · show 0 < n / Nat.gcd n (C c : K[X]).natDegree; rw [he]; exact one_pos
  · show (X ^ Nat.gcd n (C c : K[X]).natDegree - C (C c : K[X]).leadingCoeff).Separable
    rw [hg, hlc]; exact separable_X_pow_sub_C c hn hc
  · show n / Nat.gcd n (C c : K[X]).natDegree *
      (X ^ Nat.gcd n (C c : K[X]).natDegree - C (C c : K[X]).leadingCoeff).natDegree = n
    rw [he, hg, natDegree_X_pow_sub_C, one_mul]
  · -- the root `u`: `uⁿ = c`
    have hu' : u ^ n = c := by
      have : (X ^ Nat.gcd n (C c : K[X]).natDegree - C (C c : K[X]).leadingCoeff).IsRoot u := hu
      rw [hg, hlc] at this
      simpa [sub_eq_zero] using this
    have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hu'; exact hc hu'.symm
    -- the branch series
    have hex : ∃ U : PowerSeries K, U ^ n = revSer (C c : K[X]) (n / Nat.gcd n (C c : K[X]).natDegree) ∧
        PowerSeries.constantCoeff U ^ (n / Nat.gcd n (C c : K[X]).natDegree) = u :=
      ⟨PowerSeries.C u, by rw [he, hrev, ← map_pow, hu'], by rw [he, pow_one, PowerSeries.constantCoeff_C]⟩
    obtain ⟨hUn, hU0⟩ := hex.choose_spec
    have hbr : brInfK n (C c : K[X]) u = hex.choose := by unfold brInfK; rw [dif_pos hex]
    obtain ⟨U, hUdef⟩ : ∃ U, U = hex.choose := ⟨_, rfl⟩
    rw [← hUdef] at hUn hU0 hbr
    rw [he, hrev] at hUn
    rw [he, pow_one] at hU0
    have hX : ((infDatumK1 n (C c : K[X])).br u).1 = HahnSeries.single (-1 : ℤ) (1 : K) := by
      show HahnSeries.single (-((n / Nat.gcd n (C c : K[X]).natDegree : ℕ) : ℤ)) 1 = _
      rw [he]; rfl
    have hY : ((infDatumK1 n (C c : K[X])).br u).2 = HahnSeries.ofPowerSeries ℤ K U := by
      show HahnSeries.single (-(((C c : K[X]).natDegree / Nat.gcd n (C c : K[X]).natDegree : ℕ) : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ K (brInfK n (C c : K[X]) u) = _
      rw [hd0, hbr]; simp
    have ha : (infDatumK1 n (C c : K[X])).a = 1 := by
      show (zExpK1 n (C c : K[X]).natDegree).1 = 1; exact he
    have hb : (infDatumK1 n (C c : K[X])).b = 0 := by
      show (zExpK1 n (C c : K[X]).natDegree).2 = 0; exact hd0
    have heK : (infDatumK1 n (C c : K[X])).e = 1 := he
    have hYo : (HahnSeries.ofPowerSeries ℤ K U).orderTop = 0 := by
      apply le_antisymm
      · apply HahnSeries.orderTop_le_of_coeff_ne_zero
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_zero_eq_constantCoeff, hU0]
        exact hu0
      · refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
        have hj' : j < 0 := by exact_mod_cast hj
        rw [HahnSeries.ofPowerSeries_apply]
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨m, hm⟩
        have : (m : ℤ) = j := by simpa using hm
        omega
    have hinv : (HahnSeries.single (-1 : ℤ) (1 : K))⁻¹ = HahnSeries.single (1 : ℤ) (1 : K) := by
      apply inv_eq_of_mul_eq_one_right
      rw [HahnSeries.single_mul_single]; simp
    rw [hX, hY, ha, hb, heK]
    refine ⟨?_, ?_, ?_, ?_, 0, 1, ?_⟩
    · rw [eval₂_C, ← map_pow, hUn, HahnSeries.ofPowerSeries_C]
    · rw [HahnSeries.orderTop_single one_ne_zero]; norm_num
    · rw [pow_one, pow_zero, inv_one, mul_one]; exact hYo
    · rw [pow_one, pow_zero, inv_one, mul_one,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_zero_eq_constantCoeff, hU0]
    · rw [pow_zero, one_mul, pow_one, hinv, HahnSeries.orderTop_single one_ne_zero]; rfl

end Const

section General

open Polynomial

variable {K : Type*} [Field K]

local notation "sg" => fun (a : ℤ) => (HahnSeries.single a (1 : K) : LaurentSeries K)

lemma single_inv_one (a : ℤ) : (HahnSeries.single a (1 : K) : LaurentSeries K)⁻¹ = HahnSeries.single (-a) 1 := by
  apply inv_eq_of_mul_eq_one_right
  rw [HahnSeries.single_mul_single]; simp

lemma single_pow_one (a : ℤ) (k : ℕ) :
    (HahnSeries.single a (1 : K) : LaurentSeries K) ^ k = HahnSeries.single ((k : ℤ) * a) 1 := by
  rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]

/-- `ofPS V` has order `0` when `V(0) ≠ 0`. -/
lemma orderTop_ofPS_unit {V : PowerSeries K} (hV : PowerSeries.constantCoeff V ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ K V).orderTop = 0 := by
  apply le_antisymm
  · apply HahnSeries.orderTop_le_of_coeff_ne_zero
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact hV
  · refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
    have hj' : j < 0 := by exact_mod_cast hj
    rw [HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have : (m : ℤ) = j := by simpa using hm
    omega

lemma orderTop_single_mul_ofPS (a : ℤ) {V : PowerSeries K} (hV : PowerSeries.constantCoeff V ≠ 0) :
    (HahnSeries.single a (1 : K) * HahnSeries.ofPowerSeries ℤ K V).orderTop = a := by
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, orderTop_ofPS_unit hV, add_zero]

/-- `F(s^{−e}) = s^{−e·deg F}·T̃(sᵉ)`. -/
lemma eval₂_single_eq {e : ℕ} (he : 0 < e) (F : K[X]) :
    F.eval₂ (HahnSeries.C : K →+* LaurentSeries K) (HahnSeries.single (-(e : ℤ)) 1) =
      HahnSeries.single (-((e * F.natDegree : ℕ) : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K (revSer F e) := by
  have hx0 : (HahnSeries.single (-(e : ℤ)) (1 : K) : LaurentSeries K) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  letI : Invertible (HahnSeries.single (-(e : ℤ)) (1 : K) : LaurentSeries K) := invertibleOfNonzero hx0
  have h := Polynomial.eval₂_reverse_mul_pow (HahnSeries.C : K →+* LaurentSeries K)
    (HahnSeries.single (-(e : ℤ)) (1 : K)) F
  rw [← h, invOf_eq_inv, single_inv_one, neg_neg, single_pow_one]
  have hrev : HahnSeries.ofPowerSeries ℤ K (revSer F e) =
      F.reverse.eval₂ (HahnSeries.C : K →+* LaurentSeries K) (HahnSeries.single (e : ℤ) 1) := by
    have key : ∀ q : K[X], HahnSeries.ofPowerSeries ℤ K (q : PowerSeries K) =
        q.eval₂ (HahnSeries.C : K →+* LaurentSeries K) (HahnSeries.single (1 : ℤ) 1) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, eval₂_add]
      | monomial k a =>
        rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
          Polynomial.coe_X, map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
          eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [revSer, key, eval₂_comp, eval₂_X_pow, single_pow_one, mul_one]
  rw [hrev, mul_comm]
  congr 2
  push_cast; ring

/-- **M3-S13K1. K1's producer meets the specification** (cyclic-specific; signed off 2026-12-04 with
`F ≠ 0`): over an algebraically closed `K` with `n ≠ 0` in `K` (on the reduced side `p ∤ n`). -/
theorem infDatumK1_spec [IsAlgClosed K] (n : ℕ) (F : K[X]) (hn : (n : K) ≠ 0) (hF : F ≠ 0) :
    (infDatumK1 n F).Spec n F := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  set d := F.natDegree with hd
  set g := Nat.gcd n d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  set e := n / g with he
  set d' := d / g with hd'
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hdg : d' * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hcop : Nat.Coprime e d' := Nat.coprime_div_gcd_div_gcd hg0
  have hgK : (g : K) ≠ 0 := fun h0 => hn (by rw [← heg, Nat.cast_mul, h0, mul_zero])
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF
  have hD : infDatumK1 n F = ⟨e, d', e, X ^ g - C F.leadingCoeff, fun u =>
      (HahnSeries.single (-(e : ℤ)) 1, HahnSeries.single (-(d' : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ K (brInfK n F u))⟩ := rfl
  rw [hD]
  refine ⟨he0, separable_X_pow_sub_C _ hgK hlc, by rw [natDegree_X_pow_sub_C, heg], fun u hu => ?_⟩
  simp only at hu ⊢
  have hug : u ^ g = F.leadingCoeff := by
    have : (X ^ g - C F.leadingCoeff : K[X]).IsRoot u := hu
    simpa [sub_eq_zero] using this
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hg0.ne'] at hug; exact hlc hug.symm
  -- the branch series
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq u he0
  have hw0 : w₀ ≠ 0 := by rintro rfl; rw [zero_pow he0.ne'] at hw₀; exact hu0 hw₀.symm
  have hrev0 : PowerSeries.constantCoeff (revSer F e) = F.leadingCoeff := by
    rw [revSer, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow he0.ne',
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_reverse]
  obtain ⟨U₁, hU₁n, hU₁0⟩ := exists_root_ps_of hn (revSer F e) w₀
    (by rw [hrev0, ← heg, pow_mul, hw₀, hug]) hw0
  have hex : ∃ U : PowerSeries K, U ^ n = revSer F (n / Nat.gcd n F.natDegree) ∧
      PowerSeries.constantCoeff U ^ (n / Nat.gcd n F.natDegree) = u :=
    ⟨U₁, hU₁n, by rw [hU₁0]; exact hw₀⟩
  have hbr : brInfK n F u = hex.choose := by unfold brInfK; rw [dif_pos hex]
  obtain ⟨hUn, hU0⟩ := hex.choose_spec
  obtain ⟨U, hUdef⟩ : ∃ U, U = hex.choose := ⟨_, rfl⟩
  rw [← hUdef] at hUn hU0 hbr
  rw [hbr]
  change U ^ n = revSer F e at hUn
  change PowerSeries.constantCoeff U ^ e = u at hU0
  have hUc : PowerSeries.constantCoeff U ≠ 0 := by
    intro h0; rw [h0, zero_pow he0.ne'] at hU0; exact hu0 hU0.symm
  set V := HahnSeries.ofPowerSeries ℤ K U with hV
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the curve equation
    rw [eval₂_single_eq he0, mul_pow, single_pow_one, hV, ← map_pow, hUn]
    have h1 : (n : ℤ) * -(d' : ℤ) = -((e * d : ℕ) : ℤ) := by
      rw [← hdg, ← heg]; push_cast; ring
    rw [h1]
  · rw [HahnSeries.orderTop_single one_ne_zero]
  · -- `z`'s order
    rw [mul_pow, single_pow_one, single_pow_one, single_inv_one, mul_comm, ← mul_assoc,
      HahnSeries.single_mul_single, show -((d' : ℤ) * -(e : ℤ)) + (e : ℤ) * -(d' : ℤ) = 0 by ring,
      one_mul, HahnSeries.single_zero_one, one_mul, hV, ← map_pow]
    exact orderTop_ofPS_unit (by rw [map_pow]; exact pow_ne_zero _ hUc)
  · -- `z`'s value
    rw [mul_pow, single_pow_one, single_pow_one, single_inv_one, mul_comm, ← mul_assoc,
      HahnSeries.single_mul_single, show -((d' : ℤ) * -(e : ℤ)) + (e : ℤ) * -(d' : ℤ) = 0 by ring,
      one_mul, HahnSeries.single_zero_one, one_mul, hV, ← map_pow,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hU0]
  · -- a uniformizer: `d'·α + 1 = e·β`
    obtain ⟨α, β, hαβ⟩ : ∃ α β : ℕ, d' * α + 1 = e * β := by
      rcases Nat.lt_or_ge 1 e with h1 | h1
      · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm h1
        refine ⟨m * (e - 1), (d' * (m * (e - 1)) + 1) / e, ?_⟩
        have hdiv : e ∣ d' * (m * (e - 1)) + 1 := by
          have h2 : d' * (m * (e - 1)) + 1 = (d' * m) * (e - 1) + 1 := by ring
          rw [h2, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hm]
          rw [Nat.mod_eq_of_lt (show e - 1 < e by omega), one_mul, Nat.mod_eq_of_lt (show e - 1 < e by omega),
            Nat.mod_eq_of_lt h1]
          rw [show e - 1 + 1 = e by omega, Nat.mod_self]
        exact (Nat.mul_div_cancel' hdiv).symm
      · have : e = 1 := by omega
        exact ⟨0, 1, by rw [this]; ring⟩
    refine ⟨α, β, ?_⟩
    rw [mul_pow, single_pow_one, single_pow_one, single_inv_one, mul_comm, ← mul_assoc,
      HahnSeries.single_mul_single, one_mul, hV, ← map_pow,
      orderTop_single_mul_ofPS _ (by rw [map_pow]; exact pow_ne_zero _ hUc)]
    have : -((β : ℤ) * -(e : ℤ)) + (α : ℤ) * -(d' : ℤ) = 1 := by
      have := congrArg (fun k : ℕ => (k : ℤ)) hαβ; push_cast at this; linarith
    rw [this]; rfl

end General

end Risch.AlgC.M3
