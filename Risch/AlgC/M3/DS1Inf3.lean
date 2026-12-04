import Risch.AlgC.M3.PNorm3
import Risch.AlgC.M3.InfNormal3
import Risch.AlgC.M3.RedCompat3
import Risch.AlgC.M3.SanityGcd3

/-!
# ADR 0060 stage S4: D-S1 at the points at infinity (`ds1inf_plan.md`)

Part 1 (this section): the expansion `T ↦ sᵉ` of Laurent series (`ee`), and the facts about `lres` the
conjugate argument reads.
-/

namespace Risch.AlgC.M3

open Polynomial

section Expand

variable {L : Type*} [Field L]

/-- `ℤ →+ ℤ`, multiplication by `e`. -/
def mulE (e : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (e : ℤ)

lemma mulE_injective {e : ℕ} (he : 0 < e) : Function.Injective (mulE e) := fun a b h => by
  simp only [mulE, AddMonoidHom.coe_mulLeft] at h
  exact mul_left_cancel₀ (by exact_mod_cast he.ne') h

lemma mulE_le {e : ℕ} (he : 0 < e) (a b : ℤ) : mulE e a ≤ mulE e b ↔ a ≤ b := by
  simp only [mulE, AddMonoidHom.coe_mulLeft]
  exact mul_le_mul_iff_of_pos_left (by exact_mod_cast he)

/-- **The expansion `T ↦ sᵉ`** of Laurent series. -/
noncomputable def ee (e : ℕ) (he : 0 < e) : LaurentSeries L →+* LaurentSeries L :=
  HahnSeries.embDomainRingHom (mulE e) (mulE_injective he) (mulE_le he)

lemma ee_C {e : ℕ} (he : 0 < e) (a : L) : ee e he (HahnSeries.C a) = HahnSeries.C a :=
  HahnSeries.embDomainRingHom_C

lemma orderTop_ee {e : ℕ} (he : 0 < e) (x : LaurentSeries L) :
    (ee e he x).orderTop = WithTop.map (fun k : ℤ => (e : ℤ) * k) x.orderTop := by
  show (HahnSeries.embDomain _ x).orderTop = _
  rw [HahnSeries.orderTop_embDomain]
  rfl

lemma ee_coeff_mul {e : ℕ} (he : 0 < e) (x : LaurentSeries L) (k : ℤ) :
    (ee e he x).coeff ((e : ℤ) * k) = x.coeff k := by
  show (HahnSeries.embDomain _ x).coeff _ = _
  exact HahnSeries.embDomain_coeff (f := ⟨⟨mulE e, mulE_injective he⟩, mulE_le he _ _⟩) (a := k)

lemma ee_coeff_not_dvd {e : ℕ} (he : 0 < e) (x : LaurentSeries L) (k : ℤ) (hk : ¬ (e : ℤ) ∣ k) :
    (ee e he x).coeff k = 0 := by
  show (HahnSeries.embDomain _ x).coeff _ = _
  refine HahnSeries.embDomain_notin_range ?_
  rintro ⟨j, rfl⟩
  exact hk ⟨j, rfl⟩

lemma ee_single {e : ℕ} (he : 0 < e) (k : ℤ) (a : L) :
    ee e he (HahnSeries.single k a) = HahnSeries.single ((e : ℤ) * k) a := by
  show HahnSeries.embDomain _ _ = _
  rw [HahnSeries.embDomain_single]; rfl

lemma ee_eval₂ {e : ℕ} (he : 0 < e) (P : L[X]) (x : LaurentSeries L) :
    ee e he (P.eval₂ (HahnSeries.C : L →+* LaurentSeries L) x) =
      P.eval₂ (HahnSeries.C : L →+* LaurentSeries L) (ee e he x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  ext a
  simp only [RingHom.comp_apply, ee_C]

/-- `lres λ` fixes the expansions when `λᵉ = 1`. -/
lemma lres_ee {e : ℕ} (he : 0 < e) {c : L} (hc : c ≠ 0) (hce : c ^ e = 1) (x : LaurentSeries L) :
    lres c hc (ee e he x) = ee e he x := by
  ext k
  rw [lres_coeff]
  by_cases hk : (e : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hk
    rw [zpow_mul, zpow_natCast, hce, one_zpow, one_mul]
  · rw [ee_coeff_not_dvd he x k hk, mul_zero]

lemma lres_lres {c c' : L} (hc : c ≠ 0) (hc' : c' ≠ 0) (x : LaurentSeries L) :
    lres c hc (lres c' hc' x) = lres (c * c') (mul_ne_zero hc hc') x := by
  ext k
  simp only [lres_coeff, mul_zpow]
  ring

lemma lres_eq_of_eq {c c' : L} (h : c = c') (hc : c ≠ 0) (hc' : c' ≠ 0) (x : LaurentSeries L) :
    lres c hc x = lres c' hc' x := by subst h; rfl

end Expand

section ClaimA

variable {L : Type*} [Field L]

lemma ofPS_poly (P : L[X]) :
    HahnSeries.ofPowerSeries ℤ L (P : PowerSeries L) =
      P.eval₂ (HahnSeries.C : L →+* LaurentSeries L) (HahnSeries.single 1 1) := by
  have : (HahnSeries.ofPowerSeries ℤ L).comp (Polynomial.coeToPowerSeries.ringHom (R := L)) =
      Polynomial.eval₂RingHom (HahnSeries.C : L →+* LaurentSeries L) (HahnSeries.single 1 1) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [HahnSeries.ofPowerSeries_C]
    · simp [HahnSeries.ofPowerSeries_X]
  exact RingHom.congr_fun this P

lemma ee_ofPS_poly {e : ℕ} (he : 0 < e) (P : L[X]) :
    ee e he (HahnSeries.ofPowerSeries ℤ L (P : PowerSeries L)) =
      P.eval₂ (HahnSeries.C : L →+* LaurentSeries L) (HahnSeries.single (e : ℤ) 1) := by
  rw [ofPS_poly, ee_eval₂, ee_single, mul_one]

lemma ofPS_revSer {e : ℕ} (he : 0 < e) (F : L[X]) :
    HahnSeries.ofPowerSeries ℤ L (revSer F e) =
      ee e he (HahnSeries.ofPowerSeries ℤ L (F.reverse : PowerSeries L)) := by
  rw [ee_ofPS_poly, revSer, ofPS_poly, eval₂_comp, eval₂_X_pow, HahnSeries.single_pow, one_pow]
  simp

/-- A Laurent series of order `0` is a power series. -/
lemma eq_ofPS_of_orderTop_zero (x : LaurentSeries L) (hx : x.orderTop = 0) :
    x = HahnSeries.ofPowerSeries ℤ L x.powerSeriesPart := by
  have hx0 : x ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hx; exact WithTop.top_ne_zero hx
  have hord : x.order = 0 := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hx0
    rw [hx] at this; exact_mod_cast this
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, hord, neg_zero, ← HahnSeries.C_apply, map_one, one_mul]

/-- **Roots of order `0` are unique** (`g ≠ 0` in `L`). -/
lemma laurent_root_unique (g : ℕ) (hg : (g : L) ≠ 0) (x y : LaurentSeries L) (hx : x.orderTop = 0)
    (hy : y.orderTop = 0) (hpow : x ^ g = y ^ g) (hc : x.coeff 0 = y.coeff 0) : x = y := by
  have hc0 : x.coeff 0 ≠ 0 := HahnSeries.coeff_orderTop_ne (by rw [hx]; rfl)
  rw [eq_ofPS_of_orderTop_zero x hx] at hpow hc hc0 ⊢
  rw [eq_ofPS_of_orderTop_zero y hy] at hpow hc ⊢
  congr 1
  rw [← map_pow, ← map_pow] at hpow
  have hpow' := HahnSeries.ofPowerSeries_injective hpow
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    HahnSeries.ofPowerSeries_apply_coeff] at hc
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff] at hc0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc0
  exact Risch.G5.pow_eq_pow_unique' g hg _ _ hpow' hc hc0

end ClaimA

section ClaimAMain

variable {L : Type*} [Field L]

/-- **Claim A.** On the normalized branch at a point at infinity (`x = s^{−e}`, `yⁿ = F(x)`, `w = yᵉ x^{−β}`
of order `0` with value `u`), `w` is the expansion of the auxiliary branch: `w = W(sᵉ)`,
`W = brK g (rev F) 0 u`. Also `uᵍ = lc F`. -/
theorem w_eq_ee (n : ℕ) (F : L[X]) (hF0 : F ≠ 0) (hn : (n : L) ≠ 0)
    (hg : 0 < Nat.gcd n F.natDegree) (he : 0 < n / Nat.gcd n F.natDegree)
    (Y : LaurentSeries L)
    (hcur : Y ^ n = F.eval₂ (HahnSeries.C : L →+* LaurentSeries L)
      (HahnSeries.single (-((n / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1))
    (u : L)
    (hz : (Y ^ (n / Nat.gcd n F.natDegree) * ((HahnSeries.single (-((n / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1 :
      LaurentSeries L) ^ (F.natDegree / Nat.gcd n F.natDegree))⁻¹).orderTop = 0)
    (hzv : (Y ^ (n / Nat.gcd n F.natDegree) * ((HahnSeries.single (-((n / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1 :
      LaurentSeries L) ^ (F.natDegree / Nat.gcd n F.natDegree))⁻¹).coeff 0 = u) :
    u ^ Nat.gcd n F.natDegree = F.leadingCoeff ∧
    Y ^ (n / Nat.gcd n F.natDegree) * ((HahnSeries.single (-((n / Nat.gcd n F.natDegree : ℕ) : ℤ)) 1 :
      LaurentSeries L) ^ (F.natDegree / Nat.gcd n F.natDegree))⁻¹ =
      ee _ he (HahnSeries.ofPowerSeries ℤ L (Risch.G5.brK (Nat.gcd n F.natDegree) F.reverse 0 u)) := by
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  set X : LaurentSeries L := HahnSeries.single (-(e : ℤ)) 1 with hX
  set w := Y ^ e * (X ^ β)⁻¹ with hw
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = F.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hgL : (g : L) ≠ 0 := by
    intro h0; apply hn; rw [← heg, Nat.cast_mul, h0, mul_zero]
  -- `wᵍ = rev F(sᵉ)`
  have hwg : w ^ g = HahnSeries.ofPowerSeries ℤ L (revSer F e) := by
    rw [hw, mul_pow, ← pow_mul, heg, inv_pow, ← pow_mul, hβg, hcur, eval₂_single_eq he F,
      single_pow_one, single_inv_one]
    rw [mul_comm (HahnSeries.single _ _) _, mul_assoc, HahnSeries.single_mul_single, one_mul]
    have : (-((e * F.natDegree : ℕ) : ℤ)) + -(((F.natDegree : ℕ) : ℤ) * (-((e : ℕ) : ℤ))) = 0 := by
      push_cast; ring
    rw [this, ← HahnSeries.C_apply, map_one, mul_one]
  -- the value `u`
  have hwU := eq_ofPS_of_orderTop_zero w hz
  have hu : u ^ g = F.leadingCoeff := by
    have h1 := congrArg (fun x : LaurentSeries L => x.coeff 0) hwg
    rw [hwU, ← map_pow, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, revSer_constantCoeff he] at h1
    have h2 := hzv
    rw [hwU, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
    rw [← h2]; exact h1
  refine ⟨hu, ?_⟩
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hF0
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hg.ne'] at hu; exact hlc hu.symm
  have hP : u ^ g = F.reverse.eval 0 := by rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hu]
  obtain ⟨hW, hW0⟩ := Risch.G5.brK_spec' g hgL F.reverse 0 u hu0 hP
  set W := Risch.G5.brK g F.reverse 0 u
  have hsh : Risch.G5.shiftK F.reverse 0 = (F.reverse : PowerSeries L) := by
    simp [Risch.G5.shiftK]
  refine laurent_root_unique g hgL _ _ hz ?_ ?_ ?_
  · rw [orderTop_ee, orderTop_ofPS_unit (by rw [hW0]; exact hu0)]; rfl
  · rw [hwg, ← map_pow, ← map_pow, hW, hsh, ofPS_revSer he]
  · rw [hzv]
    have := ee_coeff_mul he (HahnSeries.ofPowerSeries ℤ L W) 0
    rw [mul_zero] at this
    rw [this, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hW0]

end ClaimAMain

end Risch.AlgC.M3
