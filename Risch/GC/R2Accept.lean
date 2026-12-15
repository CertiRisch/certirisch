import Risch.GC.CheckMap
import Risch.GC.K.MaximalRed
import Risch.GC.K.Infinity

/-!
# C1: acceptance soundness of the absolute-irreducibility decision (ADR 0065 §11.5, row "accept, h = 1")

The acceptance certificate is `(B, mc, Bi, mci, δ)`: a finite integral basis `B` with `checkMax`, a basis `Bi` of
`C.atInf` with `checkMaxAt` at `t` (`mci.p = t`), the exponents `δ` with `δ₀ = 0`, `δᵢ ≥ 1` (`i ≥ 1`), `B`'s first
element `1`, and `Bi_j = t^{δ_j}·φ(B_j)` coefficientwise (`deltaRelJ`), where `φ : FF C → FF C.atInf` is
`x ↦ 1/t`, `y ↦ w/t^E`. `checkAccept` tests all of it.

**Soundness** (`irreducible_of_checkAccept`, over any field of characteristic 0; `accept_sound` gives `AbsIrr` by
base change to `K̄`, L1): a nontrivial factorization of `F` gives an idempotent `ε ≠ 0, 1` of `FF C` (the factors are
coprime because a nonzero nilpotent would make the trace form degenerate, against the certificate's discriminant
`a·w ≠ 0`). `ε` is integral, so by L2 its coordinates `εⱼ` in `B` are polynomials; `φ(ε)` is integral over `K[t]`, so
by the local certificate at `t`, `w·φ(ε)` (with `w(0) ≠ 0`) has polynomial coordinates in `Bi`. Comparing coordinates
through `Bi_j = t^{δ_j}φ(B_j)`: `deg εⱼ ≤ −δⱼ`, so `εⱼ = 0` for `j ≥ 1` and `ε₀ ∈ K`: an idempotent constant is
`0` or `1`.
-/

open Polynomial CompPoly

namespace Risch.GC.AC

variable {K : Type} [Field K] [DecidableEq K]

/-! ## The acceptance check -/

/-- `Bi_j = t^δ·φ(B_j)` coefficientwise in `wʳ`, with `φ(num_r/den) = recip(num_r, N)/recip(den, N)` and
`φ(y)ʳ = wʳ t^{−E r}`: `recip(num_r, N)·deni·t^{(δ − E r)⁺} = numi_r·recip(den, N)·t^{(E r − δ)⁺}`. -/
def deltaRelJ (E n : ℕ) (num : List (Poly K)) (den : Poly K) (numi : List (Poly K)) (deni : Poly K) (δ : ℤ) :
    Bool :=
  let N := (num.map (·.natDegree)).foldl max den.natDegree
  (List.range n).all fun r =>
    let a := δ - ((E * r : ℕ) : ℤ)
    recip (lget num r) N * deni * pXK ^ a.toNat == lget numi r * recip den N * pXK ^ (-a).toNat

/-- **The acceptance check** (§11.5, row "accept"; for sign-off): both certificates, `mci.p = t`, the δ check
(`δ₀ = 0`, `δᵢ ≥ 1` for `i ≥ 1`), `B`'s first element is `1`, and `Bi = z^δ·B` (`deltaRelJ`). -/
def checkAccept (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) : Bool :=
  let n := C.n
  checkMax C B mc && checkMaxAt C.atInf Bi mci && mci.p == pXK &&
  δ.length == n && δ.getD 0 1 == 0 && (List.range n).all (fun i => i == 0 || decide (1 ≤ δ.getD i 0)) &&
  lget (B.num.getD 0 []) 0 == lget B.den 0 &&
  (List.range n).all (fun r => r == 0 || lget (B.num.getD 0 []) r == 0) &&
  (List.range n).all fun j =>
    deltaRelJ C.infExp n (B.num.getD j []) (lget B.den j) (Bi.num.getD j []) (lget Bi.den j) (δ.getD j 0)

/-! ## A nontrivial factorization gives a nontrivial idempotent -/

section Idem

variable (C : Curve K)

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

/-- A non-unit factor of the monic `F` has positive degree in `y`. -/
lemma natDegree_pos_of_factor {G H : Polynomial (Polynomial K)} (hGH : C.toPoly = G * H) (hG : ¬ IsUnit G) :
    0 < G.natDegree := by
  have hlc : G.leadingCoeff * H.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hGH, (Risch.GC.K.toPoly_monic C).leadingCoeff]
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | h0
  · exfalso; apply hG
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    have : G.coeff 0 = G.leadingCoeff := by rw [Polynomial.leadingCoeff, h0]
    rw [this]
    exact Polynomial.isUnit_C.2 ⟨⟨_, _, hlc, by rw [mul_comm]; exact hlc⟩, rfl⟩
  · exact h0

/-- A nonzero nilpotent of `FF C` from a repeated factor `d² ∣ F` (`d` non-constant). -/
lemma nilpotent_of_sq_dvd {d r : Polynomial (RatFunc K)} (hf : C.toPolyK = d ^ 2 * r) (hd : 0 < d.natDegree) :
    ∃ z : FF C, IsNilpotent z ∧ z ≠ 0 := by
  have hf0 : C.toPolyK ≠ 0 := Risch.GC.KR.toPolyK_ne_zero' C
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hf0 hf
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  refine ⟨AdjoinRoot.mk _ (d * r), ⟨2, ?_⟩, ?_⟩
  · rw [← map_pow, AdjoinRoot.mk_eq_zero, hf]
    exact ⟨r, by ring⟩
  · rw [Ne, AdjoinRoot.mk_eq_zero, hf]
    intro ⟨q, hq⟩
    have h2 : 1 = d * q :=
      mul_left_cancel₀ (mul_ne_zero hd0 hr0) (by linear_combination hq)
    have := congrArg Polynomial.natDegree h2
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hd0 (by rintro rfl; simp at h2)] at this
    omega

/-- **The idempotent.** If `FF C` has no nonzero nilpotent and `F = G·H` with non-units `G, H`, then `FF C` has an
idempotent other than `0` and `1`. -/
lemma exists_idem (hred : ∀ z : FF C, IsNilpotent z → z = 0) {G H : Polynomial (Polynomial K)}
    (hGH : C.toPoly = G * H) (hG : ¬ IsUnit G) (hH : ¬ IsUnit H) :
    ∃ ε : FF C, IsIdempotentElem ε ∧ ε ≠ 0 ∧ ε ≠ 1 := by
  classical
  set g := G.map ι
  set h := H.map ι
  have hf : C.toPolyK = g * h := by rw [Curve.toPolyK, hGH, Polynomial.map_mul]
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hgd : 0 < g.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj]; exact natDegree_pos_of_factor C hGH hG
  have hhd : 0 < h.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj]
    exact natDegree_pos_of_factor C (show C.toPoly = H * G by rw [hGH, mul_comm]) hH
  -- coprime: otherwise a repeated factor gives a nonzero nilpotent
  have hcop : IsCoprime g h := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hu
    set d := EuclideanDomain.gcd g h
    have hd : 0 < d.natDegree := by
      by_contra h0; push_neg at h0
      apply hu
      have hd0 : d ≠ 0 := by
        intro h0'; rw [EuclideanDomain.gcd_eq_zero_iff] at h0'
        rw [h0'.1] at hgd; simp at hgd
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hd0]
      exact_mod_cast (Nat.le_zero.1 h0)
    obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_left g h
    obtain ⟨h', hh'⟩ := EuclideanDomain.gcd_dvd_right g h
    have hgh : g * h = d ^ 2 * (g' * h') := by
      rw [show d ^ 2 * (g' * h') = (d * g') * (d * h') by ring, ← hg', ← hh']
    obtain ⟨z, hz, hz0⟩ := nilpotent_of_sq_dvd C (d := d) (r := g' * h') (by rw [hf]; exact hgh) hd
    exact hz0 (hred z hz)
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨AdjoinRoot.mk _ (b * h), ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero, hf]
    exact ⟨-(a * b), by linear_combination (b * h) * hab⟩
  · rw [Ne, AdjoinRoot.mk_eq_zero, hf]
    intro hdv
    have hgb : g ∣ b := (show IsCoprime g h from ⟨a, b, hab⟩).dvd_of_dvd_mul_right
      (dvd_trans (dvd_mul_right g h) hdv)
    have : g ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hgb _)
    have := Polynomial.natDegree_le_of_dvd this one_ne_zero
    simp at this; omega
  · intro h1
    have : AdjoinRoot.mk C.toPolyK (a * g) = 0 := by
      have e : a * g = 1 - b * h := by linear_combination hab
      rw [e, map_sub, map_one, h1, sub_self]
    rw [AdjoinRoot.mk_eq_zero, hf] at this
    have hha : h ∣ a := (show IsCoprime h g from ⟨b, a, by linear_combination hab⟩).dvd_of_dvd_mul_right
      (dvd_trans (dvd_mul_left h g) this)
    have : h ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_left hha _) (dvd_mul_left _ _)
    have := Polynomial.natDegree_le_of_dvd this one_ne_zero
    simp at this; omega

end Idem

/-! ## The certificate makes `FF C` reduced -/

section Reduced

open Risch.GC.KR

variable {C : Curve K} [Nontrivial (FF C)]

/-- The trace of a nilpotent element is `0`. -/
lemma trace_nil {z : FF C} (hz : IsNilpotent z) : Algebra.trace (RatFunc K) (FF C) z = 0 := by
  rw [Algebra.trace_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (hz.map (Algebra.lmul (RatFunc K) (FF C)))).eq_zero

/-- A basis with nonzero discriminant leaves no nonzero nilpotent. -/
lemma reduced_of_discr {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (RatFunc K) (FF C))
    (hd : Algebra.discr (RatFunc K) b ≠ 0) (z : FF C) (hz : IsNilpotent z) : z = 0 := by
  by_contra hz0
  apply hd
  rw [Algebra.discr_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨b.repr z, fun h0 => hz0 ?_, ?_⟩
  · rw [← b.sum_repr z]; simp [show ⇑(b.repr z) = 0 from h0]
  · funext i
    simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Pi.zero_apply]
    rw [show ∑ j, Algebra.trace (RatFunc K) (FF C) (b i * b j) * b.repr z j =
        Algebra.trace (RatFunc K) (FF C) (b i * ∑ j, b.repr z j • b j) by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]]
    rw [b.sum_repr z]
    exact trace_nil (by simpa [mul_comm] using (Commute.all z (b i)).isNilpotent_mul_right hz)

/-- **`checkMax` makes `FF C` reduced** (its discriminant `a·w` is nonzero). -/
lemma reduced_of_checkMax {B : OrderBasis K} {c : MaxCert K} (h : checkMax C B c = true) (z : FF C)
    (hz : IsNilpotent z) : z = 0 := by
  simp only [checkMax, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h, -⟩, hw⟩ := h
  have cf := checkMaxAt_cert h
  have hd : Algebra.discr (RatFunc K) (bK (checkMaxAt_basis h)) ≠ 0 := by
    rw [discr_bK (checkMaxAt_basis h), cf.disc, CPolynomial.toPoly_mul]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr (mul_ne_zero ?_ ?_)
    · intro ha
      have := congrArg CPolynomial.toPoly cf.aa
      rw [CPolynomial.toPoly_mul, ha, zero_mul, CPolynomial.toPoly_pow] at this
      exact p_ne_zero h (pow_eq_zero_iff'.mp this.symm).1
    · intro h0; apply hw; exact CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])
  exact reduced_of_discr _ hd z hz

end Reduced

/-! ## `φ : FF C → FF C.atInf`, `x ↦ 1/t`, `y ↦ w/t^E` (no irreducibility) -/

section Phi

open Risch.GC.K

variable (C : Curve K)

/-- `t^{−E}` in `FF C.atInf`. -/
noncomputable def tInvE : FF C.atInf := AdjoinRoot.of C.atInf.toPolyK (((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹)

lemma phi_root : eval₂ ((AdjoinRoot.of C.atInf.toPolyK).comp sigK) (tInvE C * yF C.atInf) C.toPolyK = 0 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h0 := (congrArg (eval₂ (AdjoinRoot.of C.atInf.toPolyK) (yF C.atInf))
    (toPolyK_atInf C)).symm.trans (AdjoinRoot.eval₂_root _)
  rw [eval₂_mul, eval₂_C, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval₂_map] at h0
  have hu : IsUnit (AdjoinRoot.of C.atInf.toPolyK ((RatFunc.X : RatFunc K) ^ (C.n * C.infExp))) :=
    (isUnit_iff_ne_zero.2 (pow_ne_zero _ hX)).map _
  exact (hu.mul_right_eq_zero).1 h0

/-- **φ**: the ring map `FF C → FF C.atInf` with `x ↦ 1/t` (via `σ`) and `y ↦ t^{−E}·w`. -/
noncomputable def phiInf : FF C →+* FF C.atInf := AdjoinRoot.lift _ _ (phi_root C)

lemma phiInf_of (r : RatFunc K) :
    phiInf C (algebraMap (RatFunc K) (FF C) r) = algebraMap (RatFunc K) (FF C.atInf) (sigK r) := by
  rw [AdjoinRoot.algebraMap_eq, phiInf, AdjoinRoot.lift_of, AdjoinRoot.algebraMap_eq]; rfl

lemma phiInf_y : phiInf C (yF C) = tInvE C * yF C.atInf := by
  exact AdjoinRoot.lift_root (phi_root C)

end Phi

/-! ## Local maximality at `t`: `w·z` lies in the local span for `z` integral over `K[t]` -/

section Local

open Risch.GC.KR

variable {C : Curve K} [Nontrivial (FF C)]

local notation "tp" => CPolynomial.toPoly
local notation "A" => Polynomial K

/-- With a local certificate at `p = t`, an integral `z` has `w·z` in the span, `w(0) ≠ 0`. -/
lemma local_mem {B : OrderBasis K} {c : MaxCert K} (h : checkMaxAt C B c = true) (hp : c.p = pXK) (z : FF C)
    (hz : IsIntegral A z) :
    algebraMap A (FF C) (tp c.w) * z ∈ B.spanR C ∧ (tp c.w).coeff 0 ≠ 0 := by
  have cf := checkMaxAt_cert h
  have hpX : tp c.p = Polynomial.X := by rw [hp, pXK, CPolynomial.X_toPoly]
  have hcop : tp c.al' * tp c.w + tp c.be' * Polynomial.X = 1 := by
    rw [← hpX, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_add, cf.cop,
      CPolynomial.toPoly_one]
  have hw0 : (tp c.w).coeff 0 ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.coeff · 0) hcop
    simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, h0, mul_zero, Polynomial.coeff_X_zero, zero_add,
      Polynomial.coeff_one_zero] at this
    exact zero_ne_one this
  refine ⟨?_, hw0⟩
  have hw : tp c.w ≠ 0 := fun h0 => hw0 (by rw [h0, Polynomial.coeff_zero])
  have : Module.Finite A (ord (checkMaxAt_basis h)) := Module.Finite.of_basis (bO (checkMaxAt_basis h))
  have hOint : ∀ x ∈ ord (checkMaxAt_basis h), IsIntegral A x := fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := A) (⟨x, hx⟩ : ord (checkMaxAt_basis h))).map (ord (checkMaxAt_basis h)).val
  have hwz : IsIntegral A (algebraMap A (FF C) (tp c.w) * z) := (isIntegral_algebraMap).mul hz
  refine mem_span_of_checkMaxAt C B c h _ hwz ⟨c.e, ?_⟩
  rw [← ord_toSubmodule (checkMaxAt_basis h), Subalgebra.mem_toSubmodule]
  have hBint : ∀ i, IsIntegral A (bK (checkMaxAt_basis h) i) := fun i => by
    rw [bK_apply]; exact hOint _ (bv_mem C h i)
  have hd : Algebra.discr (RatFunc K) (bK (checkMaxAt_basis h)) ≠ 0 := by
    rw [discr_bK (checkMaxAt_basis h), cf.disc, CPolynomial.toPoly_mul]
    refine (map_ne_zero_iff _ (IsFractionRing.injective A (RatFunc K))).mpr (mul_ne_zero ?_ hw)
    intro ha
    have := congrArg CPolynomial.toPoly cf.aa
    rw [CPolynomial.toPoly_mul, ha, zero_mul, CPolynomial.toPoly_pow] at this
    exact p_ne_zero h (pow_eq_zero_iff'.mp this.symm).1
  have hmem := DiscBound.discr_smul_mem_span (bK (checkMaxAt_basis h)) hd hBint hz
  have hspan : Submodule.span A (Set.range (bK (checkMaxAt_basis h))) ≤
      Subalgebra.toSubmodule (ord (checkMaxAt_basis h)) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [bK_apply]; exact bv_mem C h i
  have h1 : algebraMap A (FF C) (tp c.a * tp c.w) * z ∈ ord (checkMaxAt_basis h) := by
    have := hspan hmem
    rwa [discr_bK (checkMaxAt_basis h), cf.disc, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      CPolynomial.toPoly_mul, Subalgebra.mem_toSubmodule] at this
  have : tp c.p ^ c.e • (algebraMap A (FF C) (tp c.w) * z) =
      algebraMap A (FF C) (tp c.a₂) * (algebraMap A (FF C) (tp c.a * tp c.w) * z) := by
    rw [Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [← CPolynomial.toPoly_pow, ← cf.aa, CPolynomial.toPoly_mul]; ring
  rw [this]
  exact (ord (checkMaxAt_basis h)).mul_mem ((ord (checkMaxAt_basis h)).algebraMap_mem _) h1

end Local

/-! ## The δ relation: `Bi_j = t^{δ_j}·φ(B_j)` -/

section Delta

open Risch.GC.K

variable (C : Curve K)

local notation "κ" => algebraMap (Polynomial K) (RatFunc K)
local notation "tp" => CPolynomial.toPoly

lemma le_foldl_max (l : List ℕ) (b : ℕ) : b ≤ l.foldl max b ∧ ∀ x ∈ l, x ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (max b a)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

/-- The scalar identity behind one coordinate. -/
lemma coord_eq {S D ni di : RatFunc K} (N : ℕ) (a : ℤ) (hD : D ≠ 0) (hdi : di ≠ 0)
    (h : RatFunc.X ^ N * S * di * RatFunc.X ^ a.toNat = ni * (RatFunc.X ^ N * D) * RatFunc.X ^ (-a).toNat) :
    RatFunc.X ^ a * S * D⁻¹ = ni / di := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hXN : (RatFunc.X : RatFunc K) ^ N ≠ 0 := pow_ne_zero _ hX
  have h' : S * di * RatFunc.X ^ a.toNat = ni * D * RatFunc.X ^ (-a).toNat :=
    mul_left_cancel₀ hXN (by linear_combination h)
  rw [eq_div_iff hdi]
  rcases le_or_gt 0 a with ha | ha
  · have h1 : (-a).toNat = 0 := by omega
    rw [h1, pow_zero, mul_one] at h'
    have h2 : (RatFunc.X : RatFunc K) ^ a = RatFunc.X ^ a.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg ha]
    rw [h2]
    field_simp
    linear_combination h'
  · have h1 : a.toNat = 0 := by omega
    rw [h1, pow_zero, mul_one] at h'
    have h2 : (RatFunc.X : RatFunc K) ^ a = (RatFunc.X ^ (-a).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -a), zpow_neg, inv_inv]
    rw [h2]
    field_simp
    linear_combination h'

/-- One coordinate of the δ relation, from `deltaRelJ`'s identity. -/
lemma delta_coord (num : List (Poly K)) (den : Poly K) (numi : List (Poly K)) (deni : Poly K) (δ : ℤ) (n : ℕ)
    (hrel : deltaRelJ C.infExp n num den numi deni δ = true) (hden : den ≠ 0) (hdeni : deni ≠ 0) (r : ℕ)
    (hr : r < n) :
    (RatFunc.X : RatFunc K) ^ δ * sigK (κ (tp (lget num r))) * (((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹) ^ r *
        (sigK (κ (tp den)))⁻¹ = κ (tp (lget numi r)) / κ (tp deni) := by
  set N := (num.map (·.natDegree)).foldl max den.natDegree
  have hN := le_foldl_max (num.map (·.natDegree)) den.natDegree
  have hdegd : (tp den).natDegree ≤ N := by rw [CPolynomial.toPoly_natDegree]; exact hN.1
  have hdegn : (tp (lget num r)).natDegree ≤ N := by
    by_cases hl : r < num.length
    · rw [CPolynomial.toPoly_natDegree]
      have hm : lget num r ∈ num := by rw [lget, List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
      exact hN.2 _ (List.mem_map.2 ⟨_, hm, rfl⟩)
    · rw [lget, List.getD_eq_default _ _ (by omega), CPolynomial.toPoly_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  set a : ℤ := δ - ((C.infExp * r : ℕ) : ℤ) with ha
  have he : recip (lget num r) N * deni * pXK ^ a.toNat = lget numi r * recip den N * pXK ^ (-a).toNat := by
    unfold deltaRelJ at hrel
    rw [List.all_eq_true] at hrel
    have h1 := hrel r (List.mem_range.2 hr)
    dsimp only at h1
    exact beq_iff_eq.1 h1
  have he' := congrArg (fun q => κ (tp q)) he
  simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pXK, CPolynomial.X_toPoly, map_mul, map_pow,
    RatFunc.algebraMap_X] at he'
  rw [ι_recip _ _ hdegn, ι_recip _ _ hdegd] at he'
  have hD : sigK (κ (tp den)) ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (fun h0 => hden (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))
  have hdi : κ (tp deni) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (fun h0 => hdeni (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero])))
  have key := coord_eq (S := sigK (κ (tp (lget num r)))) (D := sigK (κ (tp den)))
    (ni := κ (tp (lget numi r))) (di := κ (tp deni)) N a hD hdi (by linear_combination he')
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have e : (RatFunc.X : RatFunc K) ^ δ * sigK (κ (tp (lget num r))) * (((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹) ^ r *
      (sigK (κ (tp den)))⁻¹ = RatFunc.X ^ a * sigK (κ (tp (lget num r))) * (sigK (κ (tp den)))⁻¹ := by
    rw [ha, zpow_sub₀ hX, zpow_natCast, inv_pow, ← pow_mul]; ring
  rw [e]; exact key

/-- **The δ relation** in `FF C.atInf`: `Bi_j = t^δ·φ(B_j)`. -/
lemma delta_elem (B Bi : OrderBasis K) (j : Fin C.n) (δ : ℤ)
    (hrel : deltaRelJ C.infExp C.n (B.num.getD j []) (lget B.den j) (Bi.num.getD j []) (lget Bi.den j) δ = true)
    (hden : lget B.den j ≠ 0) (hdeni : lget Bi.den j ≠ 0) :
    Bi.elemR C.atInf j =
      algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ δ) * phiInf C (B.elemR C j) := by
  unfold OrderBasis.elemR
  rw [map_mul, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc := delta_coord C (B.num.getD j []) (lget B.den j) (Bi.num.getD j []) (lget Bi.den j) δ C.n hrel hden
    hdeni i (Finset.mem_range.1 hi)
  rw [map_mul, map_pow, phiInf_of, phiInf_of, phiInf_y, tInvE, ← AdjoinRoot.algebraMap_eq]
  calc algebraMap (RatFunc K) (FF C.atInf) (κ (tp (lget (Bi.num.getD j []) i))) * yF C.atInf ^ i *
        algebraMap (RatFunc K) (FF C.atInf) (κ (tp (lget Bi.den j)))⁻¹
      = algebraMap (RatFunc K) (FF C.atInf) (κ (tp (lget (Bi.num.getD j []) i)) / κ (tp (lget Bi.den j))) *
          yF C.atInf ^ i := by rw [div_eq_mul_inv, map_mul]; ring
    _ = algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ δ * sigK (κ (tp (lget (B.num.getD j []) i))) *
          (((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹) ^ i * (sigK (κ (tp (lget B.den j))))⁻¹) * yF C.atInf ^ i := by
          rw [hc]
    _ = _ := by simp only [map_mul, map_pow, map_inv₀]; ring

end Delta

/-! ## The degree argument and the assembly -/

section Final

open Risch.GC.K Risch.GC.KR

local notation "κ" => algebraMap (Polynomial K) (RatFunc K)
local notation "tp" => CPolynomial.toPoly

/-- An idempotent is integral. -/
lemma isIntegral_of_idem {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S] {e : S}
    (he : IsIdempotentElem e) :
    IsIntegral R e :=
  ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; norm_num), by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_two, he.eq, sub_self]⟩



/-- **The degree bound at infinity.** If `w(0) ≠ 0` and `w·e(1/t)·t^{−d}` is a polynomial in `t`, then
`deg e + d ≤ 0` (for `e ≠ 0`). -/
lemma deg_bound {e w c : Polynomial K} {d : ℤ} (he : e ≠ 0) (hw : w.coeff 0 ≠ 0)
    (h : κ c = κ w * sigK (κ e) * (RatFunc.X : RatFunc K) ^ (-d)) : (e.natDegree : ℤ) + d ≤ 0 := by
  obtain ⟨e', he'⟩ : ∃ e' : Poly K, tp e' = e := ⟨CPolynomial.ringEquiv.symm e, by
    have := CPolynomial.ringEquiv_apply (R := K) (CPolynomial.ringEquiv.symm e)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm⟩
  set N := e.natDegree
  have hR := ι_recip e' N (by rw [he'])
  set R := tp (recip e' N)
  have hR0 : R.coeff 0 ≠ 0 := by
    show (tp (recip e' N)).coeff 0 ≠ 0
    rw [toPoly_recip, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Polynomial.coeff_X_pow, Ne.symm hj]) (by simp)]
    simp only [pow_zero, mul_one, Polynomial.coeff_C_zero, Nat.sub_zero, he']
    exact Polynomial.leadingCoeff_ne_zero.2 he
  by_contra hlt
  push Not at hlt
  set m := ((N : ℤ) + d).toNat with hm
  have hm1 : 1 ≤ m := by omega
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hsig : sigK (κ e) = κ R * ((RatFunc.X : RatFunc K) ^ N)⁻¹ := by
    rw [hR, he']; field_simp
  have key : κ (c * Polynomial.X ^ m) = κ (w * R) := by
    rw [map_mul, map_mul, map_pow, RatFunc.algebraMap_X, h, hsig]
    have : (RatFunc.X : RatFunc K) ^ (-d) * (RatFunc.X : RatFunc K) ^ m = (RatFunc.X : RatFunc K) ^ N := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hX, hm, Int.toNat_of_nonneg (by omega)]; congr 1; ring
    calc κ w * (κ R * ((RatFunc.X : RatFunc K) ^ N)⁻¹) * (RatFunc.X : RatFunc K) ^ (-d) * (RatFunc.X : RatFunc K) ^ m
        = κ w * κ R * ((RatFunc.X : RatFunc K) ^ N)⁻¹ * ((RatFunc.X : RatFunc K) ^ (-d) * RatFunc.X ^ m) := by ring
      _ = κ w * κ R := by rw [this, mul_assoc (κ w * κ R), inv_mul_cancel₀ (pow_ne_zero _ hX), mul_one]
  have key' := IsFractionRing.injective (Polynomial K) (RatFunc K) key
  have := congrArg (Polynomial.coeff · 0) key'
  simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ m by omega, if_false,
    mul_zero] at this
  exact mul_ne_zero hw hR0 this.symm

/-- `B`'s first element is `1` when its numerators are `(den₀, 0, …, 0)`. -/
lemma elemR_zero (C : Curve K) (B : OrderBasis K) (hn : 0 < C.n) (h0 : lget (B.num.getD 0 []) 0 = lget B.den 0)
    (hr : ∀ r < C.n, r ≠ 0 → lget (B.num.getD 0 []) r = 0) (hd : lget B.den 0 ≠ 0) :
    B.elemR C ⟨0, hn⟩ = 1 := by
  unfold OrderBasis.elemR
  rw [Finset.sum_eq_single 0 (fun r hr' hr0 => by rw [hr r (Finset.mem_range.1 hr') hr0]; simp)
    (by simp [hn]), pow_zero, mul_one, h0, ← map_mul, mul_inv_cancel₀, map_one]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (fun h' => hd (CPolynomial.toPoly_injective (by rw [h', CPolynomial.toPoly_zero])))

/-- **Acceptance soundness over any field of characteristic 0**: a passing acceptance certificate makes `F`
irreducible in `K[x][y]`. -/
theorem irreducible_of_checkAccept (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (h : checkAccept C B mc Bi mci δ = true) : Irreducible C.toPoly := by
  classical
  unfold checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, hloc⟩, hp⟩, hlen⟩, hδ0⟩, hδi⟩, hone0⟩, hone⟩, hrel⟩ := h
  -- validity
  have hval : C.Valid = true := by
    have := hmax; simp only [checkMax, checkMaxAt, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  obtain ⟨hn2, hl⟩ := hval
  haveI : Nontrivial (FF C) := nontrivial_FF C hl (by omega)
  have hlI : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf, hl]
  haveI : Nontrivial (FF C.atInf) := nontrivial_FF C.atInf hlI (by show 1 ≤ C.n; omega)
  have hfB := checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1)
  have hfI := checkMaxAt_basis hloc
  refine ⟨fun hu => ?_, fun G H hGH => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_curve C hl] at this; omega
  by_contra hc
  push Not at hc
  obtain ⟨ε, hε, hε0, hε1⟩ := exists_idem C (reduced_of_checkMax hmax) hGH hc.1 hc.2
  -- finite coordinates
  have hεspan : ε ∈ B.spanR C := by
    rw [span_eq_integralClosure_red C B mc hmax]; exact isIntegral_of_idem (R := Polynomial K) hε
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 hεspan
  -- at infinity
  have hφε : IsIdempotentElem (phiInf C ε) := by
    rw [IsIdempotentElem, ← map_mul, hε.eq]
  obtain ⟨hwmem, hw0⟩ := local_mem hloc hp (phiInf C ε) (isIntegral_of_idem (R := Polynomial K) hφε)
  obtain ⟨cI, hcI⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 hwmem
  -- φ(B_j) = t^{−δ_j}·Bi_j
  have hden : ∀ j : Fin C.n, lget B.den j ≠ 0 := fun j => hfB.order.den_ne j j.2
  have hdenI : ∀ j : Fin C.n, lget Bi.den j ≠ 0 := fun j => hfI.order.den_ne j j.2
  have hφB : ∀ j : Fin C.n, phiInf C (B.elemR C j) =
      algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j := by
    intro j
    rw [delta_elem C B Bi j _ (hrel j j.2) (hden j) (hdenI j), ← mul_assoc, ← map_mul, ← zpow_add₀ RatFunc.X_ne_zero,
      neg_add_cancel, zpow_zero, map_one, one_mul]
  -- scalar multiplication through `RatFunc K`
  have hsmulI : ∀ (c : Polynomial K) (x : FF C.atInf), c • x = algebraMap (RatFunc K) (FF C.atInf) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
  have hsmulF : ∀ (c : Polynomial K) (x : FF C), c • x = algebraMap (RatFunc K) (FF C) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C)]
  -- the two expansions of w·φ(ε) in the basis `Bi`
  set r : Fin C.n → RatFunc K := fun j => κ (tp mci.w) * sigK (κ (e j)) * (RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))
  have h1 : algebraMap (Polynomial K) (FF C.atInf) (tp mci.w) * phiInf C ε =
      ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (r j) * Bi.elemR C.atInf j := by
    rw [← he, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulF, map_mul, phiInf_of, hφB j, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
    simp only [r, map_mul]; ring
  have h2 : (∑ j : Fin C.n, cI j • Bi.elemR C.atInf j) =
      ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (κ (cI j)) * Bi.elemR C.atInf j :=
    Finset.sum_congr rfl fun j _ => hsmulI _ _
  have hexp : ∑ j : Fin C.n, (r j - κ (cI j)) • Bi.elemR C.atInf j = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← h1, ← h2]
    exact sub_eq_zero.2 hcI.symm
  have hli : LinearIndependent (RatFunc K) (fun j : Fin C.n => Bi.elemR C.atInf j) := by
    have := (bK hfI).linearIndependent
    rwa [show ⇑(bK hfI) = fun j => Bi.elemR C.atInf j from funext fun j => by rw [bK_apply, bv_eq_elem hfI]] at this
  have hcoef : ∀ j : Fin C.n, κ (cI j) = r j := fun j =>
    (sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ hexp j)).symm
  -- the degree bound: e_j = 0 for j ≥ 1, e_0 constant
  have hdeg : ∀ j : Fin C.n, e j ≠ 0 → ((e j).natDegree : ℤ) + δ.getD j 0 ≤ 0 := fun j hej =>
    deg_bound hej hw0 (hcoef j)
  have hn0 : 0 < C.n := by omega
  have hδ00 : δ.getD 0 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; rw [List.getD_eq_getElem _ _ (by omega)] at hδ0; exact hδ0
  have hej : ∀ j : Fin C.n, (j : ℕ) ≠ 0 → e j = 0 := fun j hj => by
    by_contra hne
    have := hdeg j hne
    rcases hδi j j.2 with h0 | h0
    · exact hj h0
    · omega
  have he0 : (e ⟨0, hn0⟩).natDegree = 0 := by
    by_cases hz : e ⟨0, hn0⟩ = 0
    · rw [hz, Polynomial.natDegree_zero]
    · have := hdeg ⟨0, hn0⟩ hz; simp only [hδ00] at this; omega
  -- so ε is a constant
  have hεc : ε = algebraMap K (FF C) ((e ⟨0, hn0⟩).coeff 0) := by
    rw [← he, Finset.sum_eq_single ⟨0, hn0⟩ (fun j _ hj => by
      rw [hej j (fun h0 => hj (Fin.ext h0)), zero_smul]) (by simp),
      elemR_zero C B hn0 hone0 (fun r hr hr0 => (hone r hr).resolve_left hr0) (hden ⟨0, hn0⟩),
      Polynomial.eq_C_of_natDegree_eq_zero he0, Algebra.smul_def, mul_one,
      IsScalarTower.algebraMap_apply K (Polynomial K) (FF C), Polynomial.algebraMap_eq]
    simp
  set a := (e ⟨0, hn0⟩).coeff 0
  have hinjK : Function.Injective (algebraMap K (FF C)) := (algebraMap K (FF C)).injective
  have haa : a * a = a := hinjK (by rw [map_mul, ← hεc]; exact hε.eq)
  have ha1 : a * (a - 1) = 0 := by linear_combination haa
  rcases mul_eq_zero.1 ha1 with h0 | h0
  · exact hε0 (by rw [hεc, h0, map_zero])
  · exact hε1 (by rw [hεc, sub_eq_zero.1 h0, map_one])

end Final

/-! ## Base change and `AbsIrr` -/

section BaseChange

open Risch.GC.CM

variable {L : Type} [Field L] [DecidableEq L] (φ : K →+* L)

lemma deltaRelJ_map (E n : ℕ) (num : List (Poly K)) (den : Poly K) (numi : List (Poly K)) (deni : Poly K) (δ : ℤ) :
    deltaRelJ E n (LM φ num) (pm φ den) (LM φ numi) (pm φ deni) δ = deltaRelJ E n num den numi deni δ := by
  simp only [deltaRelJ, List.map_map, Function.comp_def, natDegree_pm, lget_LM, recip_pm, ← pXK_pm φ, ← map_pow,
    ← map_mul, beq_pm]

lemma checkAccept_map (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) :
    checkAccept (mapC φ C) (mapB φ B) (mapMC φ mc) (mapB φ Bi) (mapMC φ mci) δ =
      checkAccept C B mc Bi mci δ := by
  unfold checkAccept
  rw [checkMax_map, checkMaxAt_atInf_map]
  simp only [mapB, mapC, getD_LM, lget_LM, infExp_map, deltaRelJ_map, beq_pm, beq_zero_pm,
    show (mapMC φ mci).p = pm φ mci.p from rfl, ← pXK_pm φ]
  rw [show ({ n := C.n, low := LM φ C.low } : Curve L) = mapC φ C from rfl, infExp_map]

lemma toPoly_mapC (C : Curve K) : (mapC φ C).toPoly = C.toPoly.map (Polynomial.mapRingHom φ) := by
  simp only [Curve.toPoly, mapC, getD0_LM, toPoly_pm, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom]

end BaseChange

/-- **Acceptance soundness over any field** (ADR 0065 D-C5-2): a passing acceptance certificate proves `AbsIrr C`. The
certificate's `w ≠ 0` supplies the separability `CharZero` used to give. -/
theorem accept_sound_any (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (h : checkAccept C B mc Bi mci δ = true) : AbsIrr C := by
  letI := Classical.decEq (AlgebraicClosure K)
  set ιc := algebraMap K (AlgebraicClosure K)
  have h' : checkAccept (CM.mapC ιc C) (CM.mapB ιc B) (CM.mapMC ιc mc) (CM.mapB ιc Bi) (CM.mapMC ιc mci) δ = true := by
    rw [checkAccept_map]; exact h
  have hirr := irreducible_of_checkAccept _ _ _ _ _ _ h'
  rw [toPoly_mapC] at hirr
  exact hirr

/-- **Acceptance soundness** (ADR 0065 §11.5, row "accept"): a passing acceptance certificate proves `AbsIrr C`. -/
theorem accept_sound [CharZero K] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (h : checkAccept C B mc Bi mci δ = true) : AbsIrr C :=
  accept_sound_any C B mc Bi mci δ h

end Risch.GC.AC
