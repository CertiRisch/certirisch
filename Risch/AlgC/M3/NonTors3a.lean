import Risch.AlgC.M3.RedPrinK3
import Risch.G5.K.CompMath
import Risch.G5.K.RedOverPl2
import Risch.AlgC.M3.RedDeg3

/-!
# ADR 0060 stage S4: helpers for F-S2 on the K1 model (`nontorsion_redσ3`)

* **Linear equivalence subtracts on `PtK3`** (`linEqK3_sub`, milestone 2's `linEqK_sub`): orders are additive
  on `K[x, y]/(yⁿ − F)` at every point (`ordK3_mul`; at `.inr u` the branch satisfies `Yⁿ = F(X)`), finite where
  the norm is nonzero (`ordK3_ne_top`; at infinity from `sum_ordInfDatum`).
* **Degrees** (milestone 2's `CompDeg` on `PtK3`): the pullback and the reduction have the same degree,
  principal divisors have degree `0` (from `degK3_liftDiv_nonnegσ`, no `gcd`), reduction keeps effectivity,
  an effective divisor of degree `0` is `0`, and the points over the places of `E ≥ 0` reducing to `d·Q̄`
  reduce to `Q̄`.
* **A rational affine place** (`exists_ratPlaceσ3`, `overPl_rat_eqσ3`, `redDiv_singleσ3`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial

section LinSub

variable {L : Type*} [Field L] [IsAlgClosed L]

omit [IsAlgClosed L] in
lemma evalBr_eq_sumCX {n : ℕ} (b : Fin n → L[X]) (B : LaurentSeries L × LaurentSeries L) :
    evalBr b B = (Risch.G5.sumCX b).eval₂ (Polynomial.eval₂RingHom (HahnSeries.C : L →+* LaurentSeries L) B.1)
      B.2 := by
  simp only [evalBr, Risch.G5.sumCX, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_X_pow,
    Polynomial.coe_eval₂RingHom]

/-- **Orders are additive on `K[x, y]/(yⁿ − F)`** at every point of `PtK3`. -/
theorem ordK3_mul (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X]) (hF : F ≠ 0) (b₁ b₂ b₃ : Fin n → L[X])
    (h : Risch.G5.IsProdRep n F b₁ b₂ b₃) (P : PtK3 L) (hP : onCurveK3 n F P) :
    ordK3 n F b₃ P = ordK3 n F b₁ P + ordK3 n F b₂ P := by
  rcases P with ⟨ξ, η⟩ | u
  · exact Risch.G5.ordK_mul n hn F hF b₁ b₂ b₃ h (some (ξ, η)) hP
  · obtain ⟨-, -, -, hpt⟩ := infDatumK1_spec n F hn hF
    obtain ⟨hc, -⟩ := hpt u hP
    show ordInfDatum _ b₃ u = ordInfDatum _ b₁ u + ordInfDatum _ b₂ u
    simp only [ordInfDatum]
    rw [← HahnSeries.orderTop_mul]
    congr 1
    obtain ⟨g, hg⟩ := h
    set φ := Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (HahnSeries.C : L →+* LaurentSeries L) ((infDatumK1 n F).br u).1)
      ((infDatumK1 n F).br u).2 with hφ
    have h0 : φ (X ^ n - Polynomial.C F) = 0 := by
      rw [map_sub, map_pow, hφ, Polynomial.coe_eval₂RingHom, eval₂_X, eval₂_C, Polynomial.coe_eval₂RingHom,
        hc, sub_self]
    have := congrArg φ hg
    rw [map_mul, h0, zero_mul, map_sub, map_mul, sub_eq_zero] at this
    rw [evalBr_eq_sumCX, evalBr_eq_sumCX, evalBr_eq_sumCX]
    exact this.symm

lemma infR_ne_zero (n : ℕ) (hn : 0 < n) (F : L[X]) : (infDatumK1 n F).R ≠ 0 := by
  have hg0 : 0 < Nat.gcd n F.natDegree := Nat.gcd_pos_of_pos_left _ hn
  intro h
  have := congrArg natDegree h
  rw [show (infDatumK1 n F).R = Polynomial.X ^ Nat.gcd n F.natDegree - Polynomial.C F.leadingCoeff from rfl,
    natDegree_X_pow_sub_C, natDegree_zero] at this
  omega

/-- **Orders are finite on the curve where the norm is nonzero.** -/
lemma ordK3_ne_top (n : ℕ) (hn2 : 2 ≤ n) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0) (b : Fin n → L[X])
    (hN : Risch.G5.nrmK n F b ≠ 0) (P : PtK3 L) (hP : onCurveK3 n F P) : ordK3 n F b P ≠ ⊤ := by
  classical
  rcases P with ⟨ξ, η⟩ | u
  · exact Risch.G5.ordK_ne_top_aff n hn F b hN ξ η hP
  · intro htop
    have hs := sum_ordInfDatum n hn2 hn F hF0 b hN
    have hmem : u ∈ (infDatumK1 n F).R.roots.toFinset :=
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (infR_ne_zero n (by omega) F)).2 hP)
    have : ∑ u ∈ (infDatumK1 n F).R.roots.toFinset, ordInfDatum (infDatumK1 n F) b u = ⊤ :=
      WithTop.sum_eq_top.2 ⟨u, hmem, htop⟩
    rw [this] at hs; exact WithTop.top_ne_coe hs

/-- `b ≠ 0` in a principal relation on `PtK3` (the order at a point at infinity is finite for `cstK q`). -/
lemma prinK3_b_ne_zero (n : ℕ) (hn : 0 < n) (F : L[X]) (D : PtK3 L →₀ ℤ) (b : Fin n → L[X]) (q : L[X])
    (h : PrinK3 n F D b q) : b ≠ 0 := by
  rintro rfl
  have hg0 : 0 < Nat.gcd n F.natDegree := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq F.leadingCoeff hg0
  have hR : (infDatumK1 n F).R.IsRoot u := by
    rw [show (infDatumK1 n F).R = Polynomial.X ^ Nat.gcd n F.natDegree - Polynomial.C F.leadingCoeff from rfl,
      IsRoot, eval_sub, eval_pow, eval_X, eval_C, hu, sub_self]
  have h1 := h.2.2 (.inr u) hR
  rw [ordK3_cstK_inr hn F q h.1 u] at h1
  have h0 : ordK3 n F (0 : Fin n → L[X]) (.inr u) = ⊤ := by
    show ordInfDatum _ 0 u = ⊤
    simp [ordInfDatum, evalBr]
  rw [h0, ← WithTop.coe_add] at h1
  exact WithTop.top_ne_coe h1

/-- **The difference of two principal divisors is principal** on `PtK3` (`F` with a simple root). -/
theorem prinK3_sub (n : ℕ) (hn2 : 2 ≤ n) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0) (a : L)
    (ha : X - Polynomial.C a ∣ F) (ha2 : ¬ (X - Polynomial.C a) ^ 2 ∣ F)
    {D₁ D₂ : PtK3 L →₀ ℤ} {b₁ b₂ : Fin n → L[X]} {q₁ q₂ : L[X]}
    (h₁ : PrinK3 n F D₁ b₁ q₁) (h₂ : PrinK3 n F D₂ b₂ q₂) :
    ∃ (b : Fin n → L[X]) (q : L[X]), PrinK3 n F (D₁ - D₂) b q := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨hq₁, hs₁, he₁⟩ := h₁
  obtain ⟨hq₂, hs₂, he₂⟩ := h₂
  have hb₁ := prinK3_b_ne_zero n hn0 F D₁ b₁ q₁ ⟨hq₁, hs₁, he₁⟩
  have hb₂ := prinK3_b_ne_zero n hn0 F D₂ b₂ q₂ ⟨hq₂, hs₂, he₂⟩
  have hN₁ := Risch.G5.nrmK_ne_zero n hn0 F a ha ha2 b₁ hb₁
  have hN₂ := Risch.G5.nrmK_ne_zero n hn0 F a ha ha2 b₂ hb₂
  obtain ⟨c, hc⟩ := Risch.G5.exists_invRep n hn0 F b₂
  obtain ⟨e, he⟩ := Risch.G5.exists_prodRep n hn0 F b₁ c
  obtain ⟨b, hb⟩ := Risch.G5.exists_prodRep n hn0 F e (Risch.G5.cstK n q₂)
  refine ⟨b, q₁ * Risch.G5.nrmK n F b₂, mul_ne_zero hq₁ hN₂, fun P hP => ?_, fun P hP => ?_⟩
  · by_contra hc'
    have : D₁ P ≠ 0 ∨ D₂ P ≠ 0 := by
      by_contra h0; push Not at h0; exact hP (by simp [h0.1, h0.2])
    rcases this with h | h
    · exact hc' (hs₁ P h)
    · exact hc' (hs₂ P h)
  have hfin : ∀ v : Fin n → L[X], Risch.G5.nrmK n F v ≠ 0 → ordK3 n F v P ≠ ⊤ :=
    fun v hv => ordK3_ne_top n hn2 hn F hF0 v hv P hP
  have hNc : Risch.G5.nrmK n F (Risch.G5.cstK n (Risch.G5.nrmK n F b₂)) ≠ 0 := by
    rw [Risch.G5.cstK_eq_polyB, Risch.G5.nrmK_polyB]; exact pow_ne_zero _ hN₂
  have hNc' : Risch.G5.nrmK n F c ≠ 0 := by
    intro h0
    have := Risch.G5.nrmK_mul n hn F hF0 _ _ _ hc
    rw [h0, mul_zero] at this; exact hNc this
  have o1 := ordK3_mul n hn F hF0 _ _ _ hb P hP
  have o2 := ordK3_mul n hn F hF0 _ _ _ he P hP
  have o3 := ordK3_mul n hn F hF0 _ _ _ hc P hP
  have o4 := ordK3_mul n hn F hF0 _ _ _ (Risch.G5.isProdRep_cstK n hn0 F q₁ (Risch.G5.nrmK n F b₂)) P hP
  rw [o1, o2, o4]
  have e1 := he₁ P hP
  have e2 := he₂ P hP
  rw [Finsupp.coe_sub, Pi.sub_apply]
  have f1 := hfin b₁ hN₁
  have f2 := hfin b₂ hN₂
  have f3 := hfin c hNc'
  have fq₁ := hfin (Risch.G5.cstK n q₁) (by rw [Risch.G5.cstK_eq_polyB, Risch.G5.nrmK_polyB]; exact pow_ne_zero _ hq₁)
  have fq₂ := hfin (Risch.G5.cstK n q₂) (by rw [Risch.G5.cstK_eq_polyB, Risch.G5.nrmK_polyB]; exact pow_ne_zero _ hq₂)
  rw [o3] at *
  generalize ordK3 n F b₁ P = x₁ at *
  generalize ordK3 n F b₂ P = x₂ at *
  generalize ordK3 n F c P = x₃ at *
  generalize ordK3 n F (Risch.G5.cstK n q₁) P = y₁ at *
  generalize ordK3 n F (Risch.G5.cstK n q₂) P = y₂ at *
  induction x₁ using WithTop.recTopCoe with
  | top => exact absurd rfl f1
  | coe x₁ =>
  induction x₂ using WithTop.recTopCoe with
  | top => exact absurd rfl f2
  | coe x₂ =>
  induction x₃ using WithTop.recTopCoe with
  | top => exact absurd rfl f3
  | coe x₃ =>
  induction y₁ using WithTop.recTopCoe with
  | top => exact absurd rfl fq₁
  | coe y₁ =>
  induction y₂ using WithTop.recTopCoe with
  | top => exact absurd rfl fq₂
  | coe y₂ =>
  simp only [← WithTop.coe_add] at e1 e2 ⊢
  have e1' := WithTop.coe_injective e1
  have e2' := WithTop.coe_injective e2
  have key : x₁ + x₃ + y₂ = y₁ + (x₂ + x₃) + (D₁ P - D₂ P) := by linarith
  rw [key]

/-- **Linear equivalence subtracts** on `PtK3`. -/
theorem linEqK3_sub (n : ℕ) (hn2 : 2 ≤ n) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0) (a : L)
    (ha : X - Polynomial.C a ∣ F) (ha2 : ¬ (X - Polynomial.C a) ^ 2 ∣ F)
    {D E D' E' : PtK3 L →₀ ℤ} (h : LinEqK3 n F D E) (h' : LinEqK3 n F D' E') :
    LinEqK3 n F (D - D') (E - E') := by
  obtain ⟨b, q, hp⟩ := h
  obtain ⟨b', q', hp'⟩ := h'
  obtain ⟨b'', q'', hp''⟩ := prinK3_sub n hn2 hn F hF0 a ha ha2 hp hp'
  refine ⟨b'', q'', ?_⟩
  have : D - D' - (E - E') = D - E - (D' - E') := by abel
  rw [this]; exact hp''

end LinSub

end Risch.AlgC.M3

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly IsDedekindDomain Valued Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
lemma degK3_ptsK_eq (v : Risch.GC.K.Place C) :
    degK3 (ptsKσ3 (embσ σ₀) C f v) = ({P | OverPlσ3 (embσ σ₀) C f v P}.ncard : ℤ) := by
  classical
  have hfin := overPl3_finiteσ hf gw hgw (embσ σ₀) v
  rw [ptsKσ3, dif_pos hfin, degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp only [Finsupp.sum_single_index, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Set.ncard_eq_toFinset_card _ hfin]

include hf gw hgw in
/-- **The pullback and the reduction have the same degree.** -/
lemma degK3_liftDiv_eq_redDiv (D : Risch.GC.K.Divisor C) :
    degK3 (liftDivσ3 (embσ σ₀) C f D) = degK3 (redDivσ3 σ₀ C f D) := by
  rw [degK3_redDivσ3, liftDivσ3, Finsupp.sum, degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl)
    (fun _ _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, ← degK3, degK3_ptsK_eq σ₀ C hf gw hgw]

omit [Fact (Irreducible C.toPolyK)] in
lemma degK3_sub' {Kc : Type*} (A B : PtK3 Kc →₀ ℤ) : degK3 (A - B) = degK3 A - degK3 B := by
  rw [sub_eq_add_neg, degK3_add, ← neg_one_smul ℤ B, degK3_zsmul]; ring

lemma liftDivσ3_sub (D E : Risch.GC.K.Divisor C) :
    liftDivσ3 (embσ σ₀) C f (D - E) = liftDivσ3 (embσ σ₀) C f D - liftDivσ3 (embσ σ₀) C f E := by
  rw [sub_eq_add_neg, liftDivσ3_add, ← neg_one_smul ℤ E, liftDivσ3_zsmul, neg_one_smul, ← sub_eq_add_neg]

include hf gw hgw in
/-- **Principal divisors have degree `0`** (on the pullback; no `gcd`). -/
lemma degK3_liftDiv_eq_of_principal (D E : Risch.GC.K.Divisor C) (a : FF C)
    (h : Risch.GC.K.PrincipalRel C D E a) :
    degK3 (liftDivσ3 (embσ σ₀) C f D) = degK3 (liftDivσ3 (embσ σ₀) C f E) := by
  obtain ⟨ha0, hv⟩ := h
  have h1 : a ∈ Risch.GC.K.LSpace C (E - D) := fun q => by rw [hv q]; simp
  have h2 : a⁻¹ ∈ Risch.GC.K.LSpace C (D - E) := fun q => by
    rw [Risch.GC.K.Place.val_inv, hv q, ← WithZero.exp_neg]; simp
  have d1 := degK3_liftDiv_nonnegσ C hf gw hgw (embσ σ₀) _ a h1 ha0
  have d2 := degK3_liftDiv_nonnegσ C hf gw hgw (embσ σ₀) _ a⁻¹ h2 (inv_ne_zero ha0)
  rw [liftDivσ3_sub, degK3_sub'] at d1 d2
  linarith

lemma ptsRed3_nonneg (v : Risch.GC.K.Place C) (Q : PtK3 𝓀[𝕂]) : 0 ≤ ptsRedσ3 σ₀ C f v Q := by
  classical
  unfold ptsRedσ3
  split_ifs with h
  · rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun P _ => by rw [Finsupp.single_apply]; split_ifs <;> simp
  · simp

/-- **Reduction keeps effectivity.** -/
lemma redDivσ3_nonneg (E : Risch.GC.K.Divisor C) (hE : 0 ≤ E) : 0 ≤ redDivσ3 σ₀ C f E := by
  classical
  intro Q
  rw [Finsupp.coe_zero, Pi.zero_apply, redDiv_applyσ3 σ₀ C f E Q E.support subset_rfl]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hE v) (ptsRed3_nonneg σ₀ C v Q)

include hf gw hgw in
/-- **An effective divisor of degree `0` is `0`.** -/
lemma eq_zero_of_degK3_redDiv (E : Risch.GC.K.Divisor C) (hE : 0 ≤ E) (h0 : degK3 (redDivσ3 σ₀ C f E) = 0) :
    E = 0 := by
  classical
  rw [degK3_redDivσ3, Finsupp.sum] at h0
  have hterm : ∀ v ∈ E.support,
      0 ≤ E v * ({P | OverPlσ3 (embσ σ₀) C f v P}.ncard : ℤ) := fun v _ =>
    mul_nonneg (hE v) (Nat.cast_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0
  ext v
  by_contra hne
  have hv : v ∈ E.support := Finsupp.mem_support_iff.2 hne
  have h1 : (1 : ℤ) ≤ ({P | OverPlσ3 (embσ σ₀) C f v P}.ncard : ℤ) := by
    rw [← degK3_ptsK_eq σ₀ C hf gw hgw]; exact one_le_degK3_ptsKσ3 C hf gw hgw (embσ σ₀) v
  have := hz v hv
  rcases mul_eq_zero.1 this with h | h
  · exact hne h
  · rw [h] at h1; exact absurd h1 (by norm_num)

include hf gw hgw in
/-- **Every point over a place of `E` reduces to `Q̄`** when `E ≥ 0` reduces to `d·Q̄`. -/
lemma redPt3_eq_of_redDiv (E : Risch.GC.K.Divisor C) (hE : 0 ≤ E) (d : ℤ) (Q₀ : PtK3 𝓀[𝕂])
    (hred : redDivσ3 σ₀ C f E = d • Finsupp.single Q₀ 1) (v : Risch.GC.K.Place C) (hv : E v ≠ 0)
    (P : PtK3 𝕂) (hP : OverPlσ3 (embσ σ₀) C f v P) : redPt3 C.n f.natDegree P = Q₀ := by
  classical
  have hfin := overPl3_finiteσ hf gw hgw (embσ σ₀) v
  have hpos : 1 ≤ ptsRedσ3 σ₀ C f v (redPt3 C.n f.natDegree P) := by
    rw [ptsRed_applyσ3 σ₀ C f v hfin]
    have hmem : P ∈ hfin.toFinset.filter (fun P' => redPt3 C.n f.natDegree P' = redPt3 C.n f.natDegree P) :=
      Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hP, rfl⟩
    have hc := Finset.card_pos.2 ⟨P, hmem⟩
    exact_mod_cast hc
  have hvs : v ∈ E.support := Finsupp.mem_support_iff.2 hv
  have hge : E v * ptsRedσ3 σ₀ C f v (redPt3 C.n f.natDegree P) ≤
      redDivσ3 σ₀ C f E (redPt3 C.n f.natDegree P) := by
    rw [redDiv_applyσ3 σ₀ C f E _ E.support subset_rfl]
    exact Finset.single_le_sum (f := fun w => E w * ptsRedσ3 σ₀ C f w (redPt3 C.n f.natDegree P))
      (fun w _ => mul_nonneg (hE w) (ptsRed3_nonneg σ₀ C w _)) hvs
  have hEv : 1 ≤ E v := by have := hE v; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
  have hne : redDivσ3 σ₀ C f E (redPt3 C.n f.natDegree P) ≠ 0 := by nlinarith
  rw [hred] at hne
  by_contra hQ
  apply hne
  rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hQ), smul_zero]

include hf gw hgw in
/-- **A place over a `K`-point** (`OverPlσ3`). -/
theorem exists_ratPlaceσ3 (σ : K →+* 𝕂) (xA yA : K) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) :
    ∃ v : HeightOneSpectrum (Risch.GC.K.OC C), OverPlσ3 σ C f (.inl v) (.inl (σ xA, σ yA)) := by
  obtain ⟨v, hv⟩ := exists_ratPlaceσ C hf gw hgw σ xA yA hA
  exact ⟨v, (overPlσ3_inl_iff σ C f (.inl v) _).2 hv⟩

include hf gw hgw in
/-- The only point over a rational affine place. -/
theorem overPl_rat_eqσ3 (σ : K →+* 𝕂) (v : HeightOneSpectrum (Risch.GC.K.OC C)) (xA yA : K)
    (hA : OverPlσ3 σ C f (.inl v) (.inl (σ xA, σ yA))) (P : PtK3 𝕂) (hP : OverPlσ3 σ C f (.inl v) P) :
    P = .inl (σ xA, σ yA) := by
  rcases P with x | u
  · have h := overPl_rat_eqσ C hf gw hgw σ v xA yA ((overPlσ3_inl_iff σ C f (.inl v) _).1 hA) (some x)
      ((overPlσ3_inl_iff σ C f (.inl v) x).1 hP)
    rw [Option.some.injEq] at h; rw [h]
  · exact absurd hP (by simp [OverPlσ3])

include hf gw hgw in
/-- **The reduction of a rational affine place** with an integral point. -/
theorem redDiv_singleσ3 (v : HeightOneSpectrum (Risch.GC.K.OC C)) (xA yA : K)
    (hA : OverPlσ3 (embσ σ₀) C f (.inl v) (.inl (embσ σ₀ xA, embσ σ₀ yA))) (hx : ‖σ₀ xA‖ ≤ 1) :
    redDivσ3 σ₀ C f (Finsupp.single (.inl v) 1) = Finsupp.single (ptBarσ3 σ₀ xA yA) 1 := by
  classical
  have hfin := overPl3_finiteσ hf gw hgw (embσ σ₀) (.inl v)
  have hset : hfin.toFinset = {.inl (embσ σ₀ xA, embσ σ₀ yA)} := by
    ext P
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
    exact ⟨fun h => overPl_rat_eqσ3 C hf gw hgw (embσ σ₀) v xA yA hA P h, fun h => h ▸ hA⟩
  have hred : redPt3 C.n f.natDegree (.inl (embσ σ₀ xA, embσ σ₀ yA)) = ptBarσ3 σ₀ xA yA := by
    have hx' : ‖embσ σ₀ xA‖ ≤ 1 := by rw [norm_embσ]; exact hx
    simp only [redPt3, hx', if_true, ptBarσ3]
    rfl
  rw [redDivσ3, Finsupp.sum_single_index (by simp), one_smul, ptsRedσ3, dif_pos hfin, hset,
    Finset.sum_singleton, hred]

end Risch.G5.K
