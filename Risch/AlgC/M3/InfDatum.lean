import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic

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
noncomputable def ordInf {K : Type*} [Field K] {n : ℕ} (D : InfDatum K) (b : Fin n → K[X]) (u : K) :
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

end Risch.AlgC.M3
