import Risch.AlgC.M3.PNorm3
import Risch.AlgC.M3.InfNormal3
import Risch.AlgC.M3.RedCompat3
import Risch.AlgC.M3.SanityGcd3
import Risch.GC.K.Band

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

section ClaimC

variable {L : Type*} [Field L]

lemma lres_evalBr {c : L} (hc : c ≠ 0) {n : ℕ} (b : Fin n → L[X]) (B : LaurentSeries L × LaurentSeries L) :
    lres c hc (evalBr b B) = evalBr b (lres c hc B.1, lres c hc B.2) := by
  rw [evalBr, evalBr, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow]
  congr 1
  have := lres_eval₂ hc (RingHom.id L) (b k) B.1
  rwa [RingHom.comp_id] at this

/-- **Claim C (conjugate branches).** On a normalized branch (`x = s^{−e}`) with `w = yᵉx^{−β}` an expansion
and a uniformizer, there is a primitive `e`-th root `ρ` such that every conjugate branch `(x, ρⁱy)` gives the
same orders as `(x, y)`. -/
theorem conj_orders [IsAlgClosed L] (e β : ℕ) (he : 0 < e) (heL : (e : L) ≠ 0) (Y : LaurentSeries L)
    (W : LaurentSeries L)
    (hw : Y ^ e * ((HahnSeries.single (-(e : ℤ)) 1 : LaurentSeries L) ^ β)⁻¹ = ee e he W)
    (hY0 : Y ≠ 0)
    (hunif : ∃ α β' : ℕ, (Y ^ α * ((HahnSeries.single (-(e : ℤ)) 1 : LaurentSeries L) ^ β')⁻¹).orderTop = 1) :
    ∃ ρ : L, IsPrimitiveRoot ρ e ∧ ∀ (n : ℕ) (b : Fin n → L[X]) (i : ℕ),
      (evalBr b (HahnSeries.single (-(e : ℤ)) 1, HahnSeries.C (ρ ^ i) * Y)).orderTop =
        (evalBr b (HahnSeries.single (-(e : ℤ)) 1, Y)).orderTop := by
  classical
  haveI : NeZero (e : L) := ⟨heL⟩
  haveI : NeZero e := ⟨he.ne'⟩
  obtain ⟨l0, hl0⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L e
  have hl0ne : l0 ≠ 0 := hl0.ne_zero he.ne'
  set X : LaurentSeries L := HahnSeries.single (-(e : ℤ)) 1 with hX
  have hX0 : X ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  -- every `λ₀ᵏ` fixes `X` and `W(sᵉ)`
  have hfixX : ∀ k : ℕ, lres (l0 ^ k) (pow_ne_zero k hl0ne) X = X := by
    intro k
    rw [hX, lres_single, mul_one, zpow_neg, zpow_natCast, ← pow_mul, mul_comm, pow_mul, hl0.pow_eq_one,
      one_pow, inv_one]
  have hfixW : ∀ k : ℕ, lres (l0 ^ k) (pow_ne_zero k hl0ne) (ee e he W) = ee e he W := fun k =>
    lres_ee he _ (by rw [← pow_mul, mul_comm, pow_mul, hl0.pow_eq_one, one_pow]) W
  have hYe : Y ^ e = ee e he W * X ^ β := by
    rw [← hw, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hX0), mul_one]
  have hfixYe : ∀ k : ℕ, (lres (l0 ^ k) (pow_ne_zero k hl0ne) Y) ^ e = Y ^ e := by
    intro k
    rw [← map_pow, hYe, map_mul, map_pow, hfixW, hfixX]
  -- `lres λ₀ y = ρ·y`
  have hCprim : IsPrimitiveRoot (HahnSeries.C l0 : LaurentSeries L) e :=
    hl0.map_of_injective (HahnSeries.C_injective)
  have hratio : ∀ k : ℕ, ∃ ρk : L, lres (l0 ^ k) (pow_ne_zero k hl0ne) Y = HahnSeries.C ρk * Y := by
    intro k
    have hr : (lres (l0 ^ k) (pow_ne_zero k hl0ne) Y * Y⁻¹) ^ e = 1 := by
      rw [mul_pow, hfixYe, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hY0)]
    obtain ⟨i, -, hi⟩ := hCprim.eq_pow_of_pow_eq_one hr
    refine ⟨l0 ^ i, ?_⟩
    rw [map_pow, hi, mul_assoc, inv_mul_cancel₀ hY0, mul_one]
  obtain ⟨ρ, hρ⟩ := hratio 1
  have hρpow : ∀ k : ℕ, lres (l0 ^ k) (pow_ne_zero k hl0ne) Y = HahnSeries.C (ρ ^ k) * Y := by
    intro k
    induction k with
    | zero =>
      rw [lres_eq_of_eq (pow_zero l0) (pow_ne_zero 0 hl0ne) one_ne_zero Y, pow_zero, map_one, one_mul]
      ext j; simp
    | succ k ih =>
      have h1 := lres_lres (c := l0) (c' := l0 ^ k) hl0ne (pow_ne_zero k hl0ne) Y
      rw [lres_eq_of_eq (show l0 * l0 ^ k = l0 ^ (k + 1) by ring) _ (pow_ne_zero _ hl0ne)] at h1
      rw [← h1, ih, map_mul, lres_C, lres_eq_of_eq (pow_one l0).symm hl0ne (pow_ne_zero 1 hl0ne), hρ,
        pow_succ, map_mul]
      ring
  -- `ρ` is primitive: a nontrivial rescaling moves the uniformizer
  obtain ⟨α, β', hπ⟩ := hunif
  set π := Y ^ α * (X ^ β')⁻¹
  have hπ1 : π.coeff 1 ≠ 0 := HahnSeries.coeff_orderTop_ne (by rw [hπ]; rfl)
  have hρprim : IsPrimitiveRoot ρ e := by
    refine ⟨?_, fun k hk => ?_⟩
    · have h1 := hfixYe 1
      rw [hρ, mul_pow, ← map_pow] at h1
      have h2 : HahnSeries.C (ρ ^ e) = (1 : LaurentSeries L) := by
        have := mul_right_cancel₀ (pow_ne_zero e hY0) (h1.trans (one_mul _).symm)
        exact this
      rw [← map_one HahnSeries.C] at h2
      exact HahnSeries.C_injective h2
    · have hY : lres (l0 ^ k) (pow_ne_zero k hl0ne) Y = Y := by rw [hρpow, hk, map_one, one_mul]
      have hπfix : lres (l0 ^ k) (pow_ne_zero k hl0ne) π = π := by
        simp only [π, map_mul, map_pow, map_inv₀, hY, hfixX]
      have hc := congrArg (fun x : LaurentSeries L => x.coeff 1) hπfix
      simp only [lres_coeff, zpow_one] at hc
      have : l0 ^ k = 1 := by
        have := mul_right_cancel₀ hπ1 (hc.trans (one_mul _).symm)
        exact this
      exact hl0.dvd_of_pow_eq_one k this
  refine ⟨ρ, hρprim, fun n b i => ?_⟩
  have h := orderTop_lres (pow_ne_zero i hl0ne) (evalBr b (X, Y))
  rw [lres_evalBr] at h
  simp only [hfixX i, hρpow i] at h
  exact h

end ClaimC

section Identity1

variable {L : Type} [Field L]

lemma orderTop_ofPS_ofENat (G : PowerSeries L) :
    (HahnSeries.ofPowerSeries ℤ L G).orderTop = Risch.G5.ofENat G.order := by
  by_cases hG : G = 0
  · subst hG; simp [Risch.G5.ofENat]; rfl
  obtain ⟨o, ho⟩ := ENat.ne_top_iff_exists.1 (fun h => hG (PowerSeries.order_eq_top.1 h))
  rw [Risch.GC.K.orderTop_ofPS ho.symm, ← ho]
  rfl

/-- **Identity (1): the order at a point at infinity is the auxiliary curve's order at `(0, u)`, shifted by
`M`.** For a datum meeting M3-S13 and M3-S13n with K1's discrete data (`a = e = n/g`, `b = d/g`). -/
theorem ordInfDatum_add_M [IsAlgClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0) (D : InfDatum L)
    (hS : D.Spec n F) (hN : D.Normal) (he : D.e = n / Nat.gcd n F.natDegree)
    (ha : D.a = n / Nat.gcd n F.natDegree) (hb : D.b = F.natDegree / Nat.gcd n F.natDegree)
    (u : L) (hu : D.R.IsRoot u) (b : Fin n → L[X]) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M) :
    ordInfDatum D b u + ((M : ℤ) : WithTop ℤ) =
      Risch.G5.ordK (Nat.gcd n F.natDegree) F.reverse
        (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b)
        (some (0, u)) := by
  classical
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; exact hn0 heg.symm
  have heL : (e : L) ≠ 0 := by intro h0; apply hn; rw [← heg, Nat.cast_mul, h0, zero_mul]
  obtain ⟨-, -, -, hpt⟩ := hS
  obtain ⟨hcur, -, hz, hzv, hunif⟩ := hpt u hu
  have hX : (D.br u).1 = HahnSeries.single (-(e : ℤ)) 1 := by rw [hN u hu, he]
  set Y := (D.br u).2 with hYdef
  rw [hX] at hcur
  rw [hX, ha, hb] at hz hzv
  rw [hX] at hunif
  set X : LaurentSeries L := HahnSeries.single (-(e : ℤ)) 1 with hXdef
  have hX0 : X ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  -- claim A
  obtain ⟨hulc, hw⟩ := w_eq_ee n F hF0 hn hg he0 Y hcur u hz hzv
  set W := Risch.G5.brK g F.reverse 0 u with hWdef
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [zero_pow hg.ne'] at hulc; exact leadingCoeff_ne_zero.2 hF0 hulc.symm
  have hY0 : Y ≠ 0 := by
    rintro h; rw [h, zero_pow he0.ne', zero_mul, HahnSeries.orderTop_zero] at hz; exact WithTop.top_ne_zero hz
  -- claim C
  obtain ⟨ρ, hρ, hconj⟩ := conj_orders e β he0 heL Y _ hw hY0 hunif
  -- the evaluation identity
  have hρC : IsPrimitiveRoot (HahnSeries.C ρ : LaurentSeries L) e := hρ.map_of_injective HahnSeries.C_injective
  have hev := pn_eval n e g heg.symm hg F b (HahnSeries.C : L →+* LaurentSeries L) X Y _ hY0 hρC hcur
  have hXi : X⁻¹ * X = 1 := inv_mul_cancel₀ hX0
  have hT := pnC_eval n e g β M F b hM (HahnSeries.C : L →+* LaurentSeries L) X X⁻¹ (Y ^ e) hXi
  rw [← hev] at hT
  -- the auxiliary series
  set G : PowerSeries L := ∑ m : Fin g, ((pnC n e g β M F b m : L[X]) : PowerSeries L) * W ^ (m : ℕ) with hG
  have hXinv : X⁻¹ = HahnSeries.single (e : ℤ) 1 := by rw [hXdef, single_inv_one, neg_neg]
  have heeG : ee e he0 (HahnSeries.ofPowerSeries ℤ L G) =
      ∑ m : Fin g, (pnC n e g β M F b m).eval₂ (HahnSeries.C : L →+* LaurentSeries L) X⁻¹ *
        (Y ^ e * X⁻¹ ^ β) ^ (m : ℕ) := by
    rw [hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ee_ofPS_poly, ← hXinv, ← hw, inv_pow]
  rw [← heeG] at hT
  -- orders
  have hord := congrArg HahnSeries.orderTop hT
  rw [orderTop_ee, HahnSeries.orderTop_mul, orderTop_prod, hXinv, single_pow_one,
    HahnSeries.orderTop_single one_ne_zero] at hord
  have hsum : ∑ i : Fin e, (evalBr b (X, HahnSeries.C ρ ^ (i : ℕ) * Y)).orderTop =
      (e : ℕ) • (evalBr b (X, Y)).orderTop := by
    have hc : ∀ i : Fin e, (evalBr b (X, HahnSeries.C ρ ^ (i : ℕ) * Y)).orderTop =
        (evalBr b (X, Y)).orderTop := fun i => by rw [← map_pow]; exact hconj n b i
    rw [Finset.sum_congr rfl (fun i _ => hc i), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hprodEq : ∀ i : Fin e, (∑ k : Fin n, (b k).eval₂ (HahnSeries.C : L →+* LaurentSeries L) X *
      (HahnSeries.C ρ ^ (i : ℕ) * Y) ^ (k : ℕ)) = evalBr b (X, HahnSeries.C ρ ^ (i : ℕ) * Y) := fun i => rfl
  simp only [hprodEq] at hord
  rw [hsum] at hord
  -- conclude
  have hK : Risch.G5.ordK g F.reverse (pnC n e g β M F b) (some (0, u)) =
      (HahnSeries.ofPowerSeries ℤ L G).orderTop := by
    rw [orderTop_ofPS_ofENat, Risch.G5.ordK, if_pos hu0]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Risch.G5.shiftK, hWdef]
  rw [hK]
  have hbr : D.br u = (X, Y) := Prod.ext hX rfl
  rw [ordInfDatum, hbr]
  generalize hA : (HahnSeries.ofPowerSeries ℤ L G).orderTop = A at hord ⊢
  generalize hB : (evalBr b (X, Y)).orderTop = B at hord ⊢
  have he' : (0 : ℤ) < e := by exact_mod_cast he0
  induction B using WithTop.recTopCoe with
  | top =>
    have h1 : (e : ℕ) • (⊤ : WithTop ℤ) = ⊤ := by
      obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      rw [hk, succ_nsmul, WithTop.add_top]
    rw [h1, WithTop.add_top] at hord
    rw [WithTop.top_add]
    induction A using WithTop.recTopCoe with
    | top => rfl
    | coe a => rw [WithTop.map_coe] at hord; exact absurd hord WithTop.coe_ne_top
  | coe B =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at hord
    induction A using WithTop.recTopCoe with
    | top => rw [WithTop.map_top] at hord; exact absurd hord.symm WithTop.coe_ne_top
    | coe a =>
      rw [WithTop.map_coe, WithTop.coe_inj, nsmul_eq_mul] at hord
      rw [← WithTop.coe_add, WithTop.coe_inj]
      have : (e : ℤ) * a = (e : ℤ) * (B + M) := by push_cast at hord; linarith
      exact (mul_right_inj' he'.ne' |>.1 this).symm

end Identity1

end Risch.AlgC.M3
