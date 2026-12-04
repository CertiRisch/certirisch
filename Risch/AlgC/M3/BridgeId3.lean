import Risch.AlgC.M3.AtInfK3
import Risch.AlgC.M3.DescInf3
import Risch.AlgC.M3.DescInfPl3

/-!
# ADR 0060 stage S4: the bridge at infinity, second half: the branch's place is `OverPlσ3`'s place

For `yⁿ = f` over `K` and a branch `(X, Y)` at `u` (`x ↦ X`, `y ↦ Y`, constants through `σ`, `z₀ ↦ u + …`),
the branch is an infinite place `w''` (`branch_place`). If `w` is an infinite place whose `z₀`-ideal vanishes
at `u` (`OverPlσ3`'s condition), then `w = w''`: the residue maps `OC(C at ∞) → Ck` of the branch and of `w`
(through an embedding of `w`'s residue field sending `z̄₀ ↦ u`) agree on `K`, `t` and `z₀`, so they are equal
(`ringHom_eq_of_u`, local maximality at `t`) and have one kernel.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Setup

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- The arithmetic at infinity on `yⁿ = f`: `g = gcd(n, d)`, `e = n/g`, `d' = d/g`, `r = nE − d`, `r' = r/g`. -/
lemma infK_arith {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    let g := Nat.gcd C.n f.natDegree
    let e := C.n / g
    let r := C.n * C.infExp - f.natDegree
    0 < g ∧ e * g = C.n ∧ f.natDegree / g * g = f.natDegree ∧ r / g * g = r ∧ 0 < e ∧
      Nat.Coprime e (r / g) ∧ r / g * C.n = e * r ∧ e * C.infExp = r / g + f.natDegree / g := by
  intro g e r
  obtain ⟨hV, -, -⟩ := superF_validK hf
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  obtain ⟨-, hdk⟩ := atInfK_U hf
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have heg : e * g = C.n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hdg : f.natDegree / g * g = f.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hgr : g ∣ r := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
  have hrg : r / g * g = r := Nat.div_mul_cancel hgr
  have he : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hgr' : Nat.gcd C.n r = g := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have h1 : Nat.gcd C.n r ∣ C.n * C.infExp := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
      have h2 : Nat.gcd C.n r ∣ r := Nat.gcd_dvd_right _ _
      have : f.natDegree = C.n * C.infExp - r := by omega
      rw [this]; exact Nat.dvd_sub h1 h2
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hgr
  have hcop : Nat.Coprime e (r / g) := by
    have := Nat.coprime_div_gcd_div_gcd (m := C.n) (n := r) (by rw [hgr']; exact hg)
    rwa [hgr'] at this
  refine ⟨hg, heg, hdg, hrg, he, hcop, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_right hg
    calc r / g * C.n * g = r / g * g * C.n := by ring
      _ = r * C.n := by rw [hrg]
      _ = e * r * g := by rw [← heg]; ring
  · apply Nat.eq_of_mul_eq_mul_right hg
    calc e * C.infExp * g = C.n * C.infExp := by rw [← heg]; ring
      _ = r + f.natDegree := by omega
      _ = (r / g + f.natDegree / g) * g := by rw [add_mul, hrg, hdg]

lemma infK_E {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    C.atInf.toPolyK = X ^ C.atInf.n - Polynomial.C (algebraMap K[X] (RatFunc K)
      (X ^ (C.n * C.infExp - f.natDegree) * (tp f).reverse)) := by
  rw [Curve.toPolyK, Risch.G5.K.toPoly_of_superFK C.atInf (superF_atInfK hf), (atInfK_U hf).1,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

lemma phiInf_z0FK {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    Risch.GC.K.phiInf C (z0FK C f) = yF C.atInf ^ (C.n / Nat.gcd C.n f.natDegree) *
      ((xF C.atInf) ^ ((C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree))⁻¹ := by
  obtain ⟨-, -, -, -, -, -, -, hE⟩ := infK_arith hf
  have hx0 : xF C.atInf ≠ 0 := Risch.GC.K.xF_ne_zero _
  rw [z0FK, zExpK1, div_eq_mul_inv, map_mul, map_pow, map_inv₀, map_pow, Risch.GC.K.phiInf_yF,
    Risch.GC.K.phiInf_xF, mul_pow, inv_pow, ← pow_mul, mul_comm C.infExp, hE, pow_add, inv_pow, inv_inv]
  field_simp

lemma z0FK_integral {f : Poly K} (hf : Risch.GC.K.superF C = some f) :
    IsIntegral K[X] (Risch.GC.K.phiInf C (z0FK C f)) := by
  obtain ⟨hg, heg, -, hrg, he, -, hrn, -⟩ := infK_arith hf
  obtain ⟨hV, -, -⟩ := superF_validK hf
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have := b_integral (E := C.atInf) (infK_E hf) rfl (show 0 < C.atInf.n by show 0 < C.n; omega) he
    (show (C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree * C.atInf.n = _ * _ from hrn)
    (C.n / Nat.gcd C.n f.natDegree)
  rw [Nat.mul_div_cancel_left _ he] at this
  rw [phiInf_z0FK hf]; exact this

end Setup

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

lemma phiInf_eval₂K (P : K[X]) (z : FF C) :
    Risch.GC.K.phiInf C (P.eval₂ (algebraMap K (FF C)) z) =
      P.eval₂ (algebraMap K (FF C.atInf)) (Risch.GC.K.phiInf C z) := by
  rw [show Risch.GC.K.phiInf C (P.eval₂ (algebraMap K (FF C)) z) =
    ((Risch.GC.K.phiInf C : FF C →+* FF C.atInf)) (P.eval₂ (algebraMap K (FF C)) z) from rfl,
    Polynomial.hom_eval₂]
  congr 1
  ext c
  exact Risch.GC.K.phiInf_const C c

set_option maxHeartbeats 800000 in
/-- **The branch's place is `w`** when `w`'s `z₀`-ideal vanishes at `u`. -/
theorem branch_overPl {f : Poly K} (hf : Risch.GC.K.superF C = some f) (hf0 : f ≠ 0) (σ : K →+* Ck)
    (X Y : LaurentSeries Ck) (hX : Risch.Hyp.IsTransc X)
    (hY : Y ^ C.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) X) (u : Ck)
    (hXo : X.orderTop = ((-((C.n / Nat.gcd C.n f.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hz : (Y ^ (zExpK1 C.n f.natDegree).1 * (X ^ (zExpK1 C.n f.natDegree).2)⁻¹).orderTop = 0)
    (hzv : (Y ^ (zExpK1 C.n f.natDegree).1 * (X ^ (zExpK1 C.n f.natDegree).2)⁻¹).coeff 0 = u)
    (hunif : ∃ α β : ℕ, (Y ^ α * (X ^ β)⁻¹).orderTop = 1) (w : Risch.GC.K.InfPlace C)
    (hw : ∀ P : K[X], Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (z0FK C f) P) < 1 → P.eval₂ σ u = 0) :
    ∀ a : FF C, a ≠ 0 →
      (branchEmb hf σ X Y hX hY a).order = -WithZero.log (Risch.GC.K.Place.val C (.inr w) a) := by
  classical
  obtain ⟨hg, heg, hdg, hrg, he, hcop, hrn, -⟩ := infK_arith hf
  obtain ⟨w'', hw''⟩ := branch_place hf σ X Y hX hY he hXo hunif
  suffices hww : w'' = w by subst hww; exact hw''
  set Φ := branchEmb hf σ X Y hX hY with hΦ
  -- the branch's residue map on `OC(C at ∞)`
  have hvne : ∀ c : FF C.atInf, c ≠ 0 → w''.1.valuation (FF C.atInf) c ≠ 0 := fun c hc =>
    (Valuation.ne_zero_iff _).2 hc
  have hord : ∀ c : Risch.GC.K.OC C.atInf, (c : FF C.atInf) ≠ 0 →
      (Φ ((Risch.GC.K.phiInf C).symm c)).order = -WithZero.log (w''.1.valuation (FF C.atInf) c) := by
    intro c hc
    have hc' : (Risch.GC.K.phiInf C).symm c ≠ 0 := (RingEquiv.map_ne_zero_iff _).2 hc
    rw [hw'' _ hc']
    simp only [Risch.GC.K.Place.val, RingEquiv.apply_symm_apply]
  have hnn : ∀ c : Risch.GC.K.OC C.atInf, (0 : WithTop ℤ) ≤ (Φ ((Risch.GC.K.phiInf C).symm c)).orderTop := by
    intro c
    by_cases hc : (c : FF C.atInf) = 0
    · rw [hc, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
    have hΦ0 : Φ ((Risch.GC.K.phiInf C).symm c) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((RingEquiv.map_ne_zero_iff _).2 hc)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΦ0, hord c hc]
    have hle : w''.1.valuation (FF C.atInf) (c : FF C.atInf) ≤ 1 := w''.1.valuation_le_one c
    have : WithZero.log (w''.1.valuation (FF C.atInf) (c : FF C.atInf)) ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log (hvne _ hc), WithZero.exp_zero]; exact hle
    exact_mod_cast (show (0 : ℤ) ≤ -WithZero.log (w''.1.valuation (FF C.atInf) (c : FF C.atInf)) by omega)
  obtain ⟨ψ₁, hψ₁⟩ : ∃ ψ₁ : Risch.GC.K.OC C.atInf →+* Ck,
      ∀ c, ψ₁ c = (Φ ((Risch.GC.K.phiInf C).symm c)).coeff 0 := ⟨
    { toFun := fun c => (Φ ((Risch.GC.K.phiInf C).symm c)).coeff 0
      map_one' := by
        show (Φ ((Risch.GC.K.phiInf C).symm ((1 : Risch.GC.K.OC C.atInf) : FF C.atInf))).coeff 0 = 1
        rw [OneMemClass.coe_one, map_one, map_one, HahnSeries.coeff_one]; simp
      map_mul' := fun a b => by
        show (Φ ((Risch.GC.K.phiInf C).symm ((a * b : Risch.GC.K.OC C.atInf) : FF C.atInf))).coeff 0 = _
        rw [MulMemClass.coe_mul, map_mul, map_mul]
        exact coeff_zero_mul (hnn a) (hnn b)
      map_zero' := by
        show (Φ ((Risch.GC.K.phiInf C).symm ((0 : Risch.GC.K.OC C.atInf) : FF C.atInf))).coeff 0 = 0
        rw [ZeroMemClass.coe_zero, map_zero, map_zero, HahnSeries.coeff_zero]
      map_add' := fun a b => by
        show (Φ ((Risch.GC.K.phiInf C).symm ((a + b : Risch.GC.K.OC C.atInf) : FF C.atInf))).coeff 0 = _
        rw [AddMemClass.coe_add, map_add, map_add, HahnSeries.coeff_add] }, fun _ => rfl⟩
  -- its kernel is `w''`
  have hker₁ : ∀ c : Risch.GC.K.OC C.atInf, c ∈ w''.1.asIdeal ↔ ψ₁ c = 0 := by
    intro c
    by_cases hc : (c : FF C.atInf) = 0
    · have : c = 0 := Subtype.ext hc
      subst this; simp
    have hΦ0 : Φ ((Risch.GC.K.phiInf C).symm c) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((RingEquiv.map_ne_zero_iff _).2 hc)
    have hnn' : 0 ≤ (Φ ((Risch.GC.K.phiInf C).symm c)).order := by
      have := hnn c; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΦ0] at this; exact_mod_cast this
    rw [hψ₁, coeff0_eq_zero_iff hΦ0 (e' := 1) le_rfl (by rw [hord c hc, Nat.cast_one, one_mul]) hnn',
      ← w''.1.valuation_lt_one_iff_mem (K := FF C.atInf)]
    have key : w''.1.valuation (FF C.atInf) (c : FF C.atInf) < 1 ↔
        WithZero.log (w''.1.valuation (FF C.atInf) (c : FF C.atInf)) < 0 := by
      conv_lhs => rw [← WithZero.exp_log (hvne _ hc)]
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    show w''.1.valuation (FF C.atInf) (c : FF C.atInf) < 1 ↔ _
    rw [key]; omega
  -- `w`'s residue field, embedded with `z̄₀ ↦ u`
  have hmaxw := w.1.isMaximal
  letI : Field (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC C.atInf) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC C.atInf) inferInstance inferInstance
  have hfin : Module.Finite K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal)
  letI : Algebra K Ck := σ.toAlgebra
  set uO : Risch.GC.K.OC C.atInf := ⟨Risch.GC.K.phiInf C (z0FK C f), z0FK_integral hf⟩ with huO
  set mk := Ideal.Quotient.mkₐ K w.1.asIdeal
  set zb := mk uO with hzb
  have hzbI : IsIntegral K zb := IsIntegral.of_finite K zb
  -- `minpoly z̄₀` vanishes at `u` (`hw`)
  have hmu : Polynomial.aeval u (minpoly K zb) = 0 := by
    have hmem : Polynomial.aeval uO (minpoly K zb) ∈ w.1.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, ← Polynomial.aeval_algHom_apply,
        ← hzb, minpoly.aeval]
    have hval : Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (z0FK C f) (minpoly K zb)) < 1 := by
      show w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C (Polynomial.aeval (z0FK C f) (minpoly K zb))) < 1
      rw [Polynomial.aeval_def, phiInf_eval₂K]
      have hco : algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf) (Polynomial.aeval uO (minpoly K zb)) =
          (minpoly K zb).eval₂ (algebraMap K (FF C.atInf)) (Risch.GC.K.phiInf C (z0FK C f)) := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
      rw [← hco]
      exact (w.1.valuation_lt_one_iff_mem _).2 hmem
    have := hw _ hval
    rw [Polynomial.aeval_def]; exact this
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := K)
    (E := Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) (K := Ck)
    (fun s => ⟨IsIntegral.of_finite K s, IsAlgClosed.splits _⟩) hmu
  set ψ₂ : Risch.GC.K.OC C.atInf →+* Ck := (τ : _ →+* Ck).comp (Ideal.Quotient.mk w.1.asIdeal) with hψ₂
  -- the two residue maps agree
  have hC : ∀ c : K, Risch.GC.K.phiInf C (algebraMap K[X] (FF C) (Polynomial.C c)) =
      algebraMap K[X] (FF C.atInf) (Polynomial.C c) := by
    intro c
    have h1 : algebraMap K[X] (FF C) (Polynomial.C c) = algebraMap K (FF C) c := by
      rw [IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq]
    have h2 : algebraMap K[X] (FF C.atInf) (Polynomial.C c) = algebraMap K (FF C.atInf) c := by
      rw [IsScalarTower.algebraMap_apply K K[X] (FF C.atInf), Polynomial.algebraMap_eq]
    rw [h1, h2, Risch.GC.K.phiInf_const]
  have hK' : ∀ c : K, ψ₁ (algebraMap K[X] (Risch.GC.K.OC C.atInf) (Polynomial.C c)) =
      ψ₂ (algebraMap K[X] (Risch.GC.K.OC C.atInf) (Polynomial.C c)) := by
    intro c
    rw [hψ₁]
    have h1 : (Risch.GC.K.phiInf C).symm
        ((algebraMap K[X] (Risch.GC.K.OC C.atInf) (Polynomial.C c) : Risch.GC.K.OC C.atInf) : FF C.atInf) =
        algebraMap K[X] (FF C) (Polynomial.C c) := by
      rw [RingEquiv.symm_apply_eq, hC]; rfl
    rw [h1, branchEmb_C, HahnSeries.C_apply, HahnSeries.coeff_single_same, hψ₂, RingHom.comp_apply]
    have h2 : Ideal.Quotient.mk w.1.asIdeal (algebraMap K[X] (Risch.GC.K.OC C.atInf) (Polynomial.C c)) =
        algebraMap K (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) c := by
      rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC C.atInf),
        Polynomial.algebraMap_eq]
    rw [h2]
    exact (τ.commutes c).symm
  have hX1 : ψ₁ (algebraMap K[X] (Risch.GC.K.OC C.atInf) Polynomial.X) = 0 := by
    rw [hψ₁]
    have h1 : (Risch.GC.K.phiInf C).symm
        ((algebraMap K[X] (Risch.GC.K.OC C.atInf) Polynomial.X : Risch.GC.K.OC C.atInf) : FF C.atInf) = (xF C)⁻¹ := by
      rw [RingEquiv.symm_apply_eq, map_inv₀, Risch.GC.K.phiInf_xF, inv_inv, Risch.GC.K.xF_eq_algebraMap]; rfl
    rw [h1, map_inv₀, branchEmb_x]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    have hX0 : X ≠ 0 := by intro h0; rw [h0, HahnSeries.orderTop_zero] at hXo; exact WithTop.top_ne_coe hXo
    have := Risch.GC.orderTop_zpow hXo (-1)
    rw [zpow_neg_one] at this
    rw [this]
    have he1 : (1 : ℤ) ≤ (C.n / Nat.gcd C.n f.natDegree : ℕ) := by exact_mod_cast he
    exact WithTop.coe_lt_coe.2 (by nlinarith)
  have hX2 : ψ₂ (algebraMap K[X] (Risch.GC.K.OC C.atInf) Polynomial.X) = 0 := by
    rw [hψ₂, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 w.2, map_zero]
  have hu1 : ψ₁ uO = u := by
    rw [hψ₁, huO]
    show (Φ ((Risch.GC.K.phiInf C).symm (Risch.GC.K.phiInf C (z0FK C f)))).coeff 0 = u
    rw [RingEquiv.symm_apply_apply, z0FK, div_eq_mul_inv, map_mul, map_pow, map_inv₀, map_pow, branchEmb_y,
      branchEmb_x]
    exact hzv
  have hu2 : ψ₂ uO = u := by
    rw [hψ₂, RingHom.comp_apply]
    exact hτ
  have hψ := ringHom_eq_of_u (E := C.atInf) (infK_E hf) rfl
    (by rw [Polynomial.coeff_zero_reverse]
        exact leadingCoeff_ne_zero.2 (fun h => hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))))
    (show 0 < C.atInf.n by show 0 < C.n; rw [← heg]; exact Nat.mul_pos he hg) he
    (show (C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree * C.atInf.n = _ from hrn) hcop
    (biInfK C.atInf.n fun j => j * ((C.n * C.infExp - f.natDegree) / Nat.gcd C.n f.natDegree) /
      (C.n / Nat.gcd C.n f.natDegree)) (fun j => biInfK_elem _ j)
    ψ₁ ψ₂ hK' hX1 hX2 uO (phiInf_z0FK hf) (hu1.trans hu2.symm)
  -- one kernel
  have hmem : ∀ c : Risch.GC.K.OC C.atInf, c ∈ w''.1.asIdeal ↔ c ∈ w.1.asIdeal := by
    intro c
    rw [hker₁, hψ, hψ₂, RingHom.comp_apply]
    exact (map_eq_zero_iff (τ : (Risch.GC.K.OC C.atInf ⧸ w.1.asIdeal) →+* Ck) (RingHom.injective _)).trans
      Ideal.Quotient.eq_zero_iff_mem
  exact Subtype.ext (HeightOneSpectrum.ext (Ideal.ext hmem))

end Main

end Risch.AlgC.M3
