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

end Risch.GC.AC
