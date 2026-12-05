import Risch.AlgC.M3.ReducedK3
import Risch.AlgC.M3.InfWdeg3
import Risch.AlgC.M3.DS1Main3
import Risch.G5.K.RedPrincipal2

/-!
# ADR 0060 stage S4: D-S3e on the K1 model, the core (`red_principalσ3_core`)

Milestone 2's `red_principalσ` on `PtK3`, with no `gcd` condition: D-S1 at every point
(`specialization_cases3`), the bridge (`ordK_bridgeσ3`, `overPl_uniqueσ3`), finiteness and uniqueness of the
place under a point (`overPl3_finiteσ`, `overPl3_atMostOneσ`), nonzero norms from `Yⁿ − f` prime
(`nrmK_toKKσ_ne_zero`), and the points that matter now include the `g` points at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued Risch.AlgC.M3

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Apply

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)

local notation "𝕂" => PadicAlgCl p

open Classical in
lemma ptsRed_applyσ3 (v : Risch.GC.K.Place C) (hfin : {P : PtK3 𝕂 | OverPlσ3 (embσ σ₀) C f v P}.Finite)
    (Pb : PtK3 𝓀[𝕂]) :
    ptsRedσ3 σ₀ C f v Pb = ((hfin.toFinset.filter fun P => redPt3 C.n f.natDegree P = Pb).card : ℤ) := by
  rw [ptsRedσ3, dif_pos hfin, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

lemma redDiv_applyσ3 (D : Risch.GC.K.Divisor C) (Pb : PtK3 𝓀[𝕂]) (U : Finset (Risch.GC.K.Place C))
    (hU : D.support ⊆ U) :
    redDivσ3 σ₀ C f D Pb = ∑ v ∈ U, D v * ptsRedσ3 σ₀ C f v Pb := by
  rw [redDivσ3, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_subset hU (fun v _ hv => by rw [Finsupp.notMem_support_iff.1 hv, zero_smul,
    Finsupp.zero_apply])]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]

/-- Ultrametric: `‖a − b‖ < ‖b‖ ⇒ ‖a‖ = ‖b‖`. -/
lemma norm_eq_of_sub_lt {a b : 𝕂} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    have := IsUltrametricDist.norm_add_le_max (a - b) b; rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    have := IsUltrametricDist.norm_add_le_max (b - a) a; rwa [sub_add_cancel] at this
  rw [norm_sub_rev] at h2
  refine le_antisymm (h1.trans (max_le h.le le_rfl)) ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h3 (not_le.2 h)
  · exact h3

/-- **A point of `C ⊗ 𝕂` reduces to a point of `C̄`** on the K1 model (`F` integral, `lc F` a unit): an
integral affine point as D-D2; a non-integral one goes to `.inr ū`, `ū = rd(ηᵉ/ξᵝ)`, and `ūᵍ = rd(lc)` since
`‖F(ξ)/ξᵈ − lc‖ < 1`; a point at infinity `u` (`uᵍ = lc`) to `.inr (rd u)`. -/
lemma redPt3_onCurveσ (n : ℕ) (hn : 0 < n) (P : K[X]) (hP : QIntσ σ₀ P)
    (hlc : ‖(toKKσ (embσ σ₀) P).leadingCoeff‖ = 1) (Q : PtK3 𝕂)
    (hQ : onCurveK3 n (toKKσ (embσ σ₀) P) Q) : onCurveK3 n (redPolyσ σ₀ P) (redPt3 n P.natDegree Q) := by
  classical
  set F := toKKσ (embσ σ₀) P with hF
  have hint := intPoly_toKKσ σ₀ P hP
  have hFd : F.natDegree = P.natDegree := by
    rw [hF, toKKσ, natDegree_map_eq_of_injective (embσ σ₀).injective]
  set d := P.natDegree with hd
  have hlc0 : Risch.JacK.rd F.leadingCoeff ≠ 0 := by
    rw [Ne, Risch.JacK.rd_eq_zero_iff hlc.le, hlc]; exact lt_irrefl 1
  have hFb : (redPolyσ σ₀ P).natDegree = d ∧ (redPolyσ σ₀ P).leadingCoeff = Risch.JacK.rd F.leadingCoeff := by
    have hc : ∀ k, (redPolyσ σ₀ P).coeff k = Risch.JacK.rd (F.coeff k) := fun k => Risch.JacK.coeff_redP _ k
    have hdeg : (redPolyσ σ₀ P).natDegree = d := by
      refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
        rw [hc, coeff_eq_zero_of_natDegree_lt (by rw [hFd]; exact_mod_cast hk), rd_zeroK]
      · rw [hc, ← hFd]; exact hlc0
    exact ⟨hdeg, by rw [leadingCoeff, hdeg, hc, ← hFd]; rfl⟩
  have hRb : ∀ v, (infDatumK1 n (redPolyσ σ₀ P)).R.IsRoot v ↔
      v ^ Nat.gcd n d = Risch.JacK.rd F.leadingCoeff := by
    intro v
    rw [show (infDatumK1 n (redPolyσ σ₀ P)).R = Polynomial.X ^ Nat.gcd n (redPolyσ σ₀ P).natDegree -
      Polynomial.C (redPolyσ σ₀ P).leadingCoeff from rfl, hFb.1, hFb.2, IsRoot, eval_sub, eval_pow, eval_X,
      eval_C, sub_eq_zero]
  have hg0 : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left _ hn
  rcases Q with ⟨ξ, η⟩ | u
  · by_cases hξ : ‖ξ‖ ≤ 1
    · have h := redPt_onCurveσ σ₀ n hn P hP (some (ξ, η)) hQ
      simp only [G5.redPt, hξ, if_true] at h
      simp only [redPt3, hξ, if_true]
      exact h
    · push Not at hξ
      simp only [redPt3, not_le.2 hξ, if_false, zExpK1]
      show (infDatumK1 n (redPolyσ σ₀ P)).R.IsRoot _
      rw [hRb]
      set g := Nat.gcd n d
      set e := n / g
      set β := d / g
      have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hβg : β * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hξ0 : ξ ≠ 0 := by rintro rfl; rw [norm_zero] at hξ; linarith
      set t := η ^ e / ξ ^ β with ht
      have htg : t ^ g = F.eval ξ / ξ ^ d := by
        rw [ht, div_pow, ← pow_mul, ← pow_mul, heg, hβg]; rw [show η ^ n = F.eval ξ from hQ]
      -- `‖F(ξ)/ξᵈ − lc‖ < 1`
      have hsub : ‖F.eval ξ - F.leadingCoeff * ξ ^ d‖ < ‖ξ‖ ^ d := by
        have hsplit : F.eval ξ - F.leadingCoeff * ξ ^ d = ∑ k ∈ Finset.range d, F.coeff k * ξ ^ k := by
          rw [eval_eq_sum_range, hFd, Finset.sum_range_succ, leadingCoeff, hFd]; ring
        rw [hsplit]
        rcases Nat.eq_zero_or_pos d with h0 | hpos
        · rw [h0, Finset.sum_range_zero, norm_zero, pow_zero]; exact one_pos
        · have hb : ‖∑ k ∈ Finset.range d, F.coeff k * ξ ^ k‖ ≤ ‖ξ‖ ^ (d - 1) :=
            IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => by
              rw [norm_mul, norm_pow]
              calc ‖F.coeff k‖ * ‖ξ‖ ^ k ≤ 1 * ‖ξ‖ ^ k := by gcongr; exact hint k
                _ ≤ ‖ξ‖ ^ (d - 1) := by
                  rw [one_mul]; exact pow_le_pow_right₀ hξ.le (by have := Finset.mem_range.1 hk; omega)
          refine hb.trans_lt ?_
          exact pow_lt_pow_right₀ hξ (by omega)
      have hξd : 0 < ‖ξ‖ ^ d := by positivity
      have hlt : ‖t ^ g - F.leadingCoeff‖ < 1 := by
        rw [htg, show F.eval ξ / ξ ^ d - F.leadingCoeff = (F.eval ξ - F.leadingCoeff * ξ ^ d) / ξ ^ d by
          field_simp, norm_div, norm_pow, div_lt_one hξd]
        exact hsub
      have hng : ‖t ^ g‖ = 1 := by rw [← hlc]; exact norm_eq_of_sub_lt (by rw [hlc]; exact hlt)
      have hnt : ‖t‖ = 1 := by
        rw [norm_pow] at hng; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hg0.ne').1 hng
      rw [← Risch.JacK.rd_pow hnt.le, (Risch.JacK.rd_eq_iff hng.le hlc.le).2 hlt]
  · have hu : u ^ Nat.gcd n d = F.leadingCoeff := by
      have : (infDatumK1 n F).R.IsRoot u := hQ
      rw [show (infDatumK1 n F).R = Polynomial.X ^ Nat.gcd n F.natDegree - Polynomial.C F.leadingCoeff from rfl,
        IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, hFd] at this
      exact this
    have hnu : ‖u‖ = 1 := by
      have := congrArg norm hu
      rw [norm_pow, hlc] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hg0.ne').1 this
    simp only [redPt3]
    show (infDatumK1 n (redPolyσ σ₀ P)).R.IsRoot _
    rw [hRb, ← Risch.JacK.rd_pow hnu.le, hu]

lemma redDivσ3_add (D E : Risch.GC.K.Divisor C) :
    redDivσ3 σ₀ C f (D + E) = redDivσ3 σ₀ C f D + redDivσ3 σ₀ C f E :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma redDivσ3_nsmul (D : Risch.GC.K.Divisor C) (N : ℕ) :
    redDivσ3 σ₀ C f (N • D) = N • redDivσ3 σ₀ C f D := by
  induction N with
  | zero => rw [zero_smul, zero_smul]; simp [redDivσ3]
  | succ N ih => rw [succ_nsmul, redDivσ3_add, ih, succ_nsmul]

lemma redDivσ3_zsmul (r : ℤ) (D : Risch.GC.K.Divisor C) :
    redDivσ3 σ₀ C f (r • D) = r • redDivσ3 σ₀ C f D := by
  unfold redDivσ3
  rw [Finsupp.sum_of_support_subset (r • D) Finsupp.support_smul
    (fun v m => m • ptsRedσ3 σ₀ C f v) (fun _ _ => zero_smul _ _), Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

lemma exists_ptsRed_neσ3 (D : Risch.GC.K.Divisor C) (Q : PtK3 𝓀[𝕂]) (h : redDivσ3 σ₀ C f D Q ≠ 0) :
    ∃ v, D v ≠ 0 ∧ ptsRedσ3 σ₀ C f v Q ≠ 0 := by
  classical
  rw [redDiv_applyσ3 σ₀ C f D Q D.support subset_rfl] at h
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, Finsupp.mem_support_iff.1 hv, right_ne_zero_of_mul hne⟩

lemma ptsRed_onCurveσ3 (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hfi : QIntσ σ₀ (CPolynomial.toPoly f))
    (hlc : ‖(toKKσ (embσ σ₀) (CPolynomial.toPoly f)).leadingCoeff‖ = 1)
    (v : Risch.GC.K.Place C) (Q : PtK3 𝓀[𝕂]) (h : ptsRedσ3 σ₀ C f v Q ≠ 0) :
    onCurveK3 C.n (redPolyσ σ₀ (CPolynomial.toPoly f)) Q := by
  classical
  have hfin := overPl3_finiteσ hf gw hgw (embσ σ₀) v
  rw [ptsRed_applyσ3 σ₀ C f v hfin Q] at h
  have hne : (hfin.toFinset.filter fun P => redPt3 C.n f.natDegree P = Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; rw [h0, Finset.card_empty, Nat.cast_zero] at h; exact h rfl
  obtain ⟨P, hP⟩ := hne
  obtain ⟨hP1, rfl⟩ := Finset.mem_filter.1 hP
  have hon := overPl3_onCurveσ C (embσ σ₀) v P (hfin.mem_toFinset.1 hP1)
  have := redPt3_onCurveσ σ₀ C.n (by have := two_le_n_of_superFK hf; omega) _ hfi hlc P hon
  rwa [← CPolynomial.natDegree_toPoly] at this

end Apply

variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

local notation "𝕂" => PadicAlgCl R.p

/-- **D-S3e over `K` on the K1 model** (`red_principalσ3`'s core). -/
theorem red_principalσ3_core (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (hdeg : 1 ≤ f.natDegree)
    (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true)
    (D E : Risch.GC.K.Divisor C) (a : FF C) (hDE : Risch.GC.K.PrincipalRel C D E a)
    (b : Fin C.n → Polynomial K) (q : Polynomial K) (hq : q ≠ 0)
    (hz : InRK C (a * algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) q)) b)
    (Pb : PtK3 𝓀[𝕂]) (hPb : onCurveK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) Pb) :
    ordK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) (redFnσ σ₀ b q).1 Pb =
      ordK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f))
          (fun k => if (k : ℕ) = 0 then (redFnσ σ₀ b q).2 else 0) Pb +
        ((redDivσ3 σ₀ C f D Pb - redDivσ3 σ₀ C f E Pb : ℤ) : WithTop ℤ) := by
  classical
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  obtain ⟨hmod, -, -, -, -, hgw⟩ := goodRed5_unpackK R hp
  have hnK : (C.n : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ιq := algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) q)
  have hιq : ιq = algebraMap K[X] (FF C) q := (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have ha0 : a ≠ 0 := hDE.1
  have hιq0 : ιq ≠ 0 := by
    rw [hιq]; exact (map_ne_zero_iff _ (Risch.GC.K.algebraMap_injective C)).2 hq
  set z := a * ιq
  have hz0 : z ≠ 0 := mul_ne_zero ha0 hιq0
  have hb0 : b ≠ 0 := by
    rintro rfl; apply hz0; rw [hz]; simp
  have hbex : ∃ k, b k ≠ 0 := by by_contra h; push Not at h; exact hb0 (funext h)
  have hbq : InRK C ιq (polyB C.n q) := by rw [hιq]; exact inR_polyBK C q
  have hqex : ∃ k, polyB C.n q k ≠ 0 := ⟨⟨0, by omega⟩, by simp [polyB, hq]⟩
  -- Step 1: D-S1 for `primB b`
  have hcpos : ∀ c : ℤ, embσ σ₀ ((R.p : K) ^ c) ≠ 0 := fun c => by
    rw [map_ne_zero_iff _ (embσ σ₀).injective]
    exact zpow_ne_zero _ (by exact_mod_cast (Fact.out : R.p.Prime).ne_zero)
  have hL := specialization_cases3 R hR hp hdeg (primBσ σ₀ b) (primB_pIntK R hR b) (primB_pUnitK R hR b hb0) Pb hPb
  have hsc : ∀ P, ordK3 C.n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (primBσ σ₀ b k)) P =
      ordK3 C.n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (b k)) P := fun P => by
    simp_rw [toKK_primBσ]; exact ordK3_smul _ _ _ _ (hcpos _) P
  -- Step 2: D-S1 for `polyB (primB q)`
  set qq : Fin 1 → K[X] := fun _ => q
  have hqq0 : qq ≠ 0 := fun h => hq (congrFun h 0)
  set q' := primBσ σ₀ qq 0
  set B2 := polyB C.n q'
  have hB2int : ∀ k i, pIntK R ((B2 k).coeff i) = true := by
    intro k i
    by_cases hk : (k : ℕ) = 0
    · simp only [B2, polyB, hk, if_true]; exact primB_pIntK R hR qq 0 i
    · simp only [B2, polyB, hk, if_false, coeff_zero]; exact (hR.isInt_iff 0).2 (by simp)
  have hB2unit : ∃ k i, pUnitK R ((B2 k).coeff i) = true := by
    obtain ⟨k, i, h⟩ := primB_pUnitK R hR qq hqq0
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    exact ⟨⟨0, by omega⟩, i, by simpa [B2, polyB] using h⟩
  have hQ := specialization_cases3 R hR hp hdeg B2 hB2int hB2unit Pb hPb
  have hLHS2 : (fun k : Fin C.n => if (k : ℕ) = 0 then (redFnσ σ₀ b q).2 else 0) =
      fun k => redPolyσ σ₀ (B2 k) := by
    funext k
    by_cases hk : (k : ℕ) = 0
    · simp [B2, polyB, hk, redFnσ, q', qq]
    · simp [B2, polyB, hk, redPoly_zeroσ σ₀]
  have hsc2 : ∀ P, ordK3 C.n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (B2 k)) P =
      ordK3 C.n (toKKσ (embσ σ₀) (CPolynomial.toPoly f)) (fun k => toKKσ (embσ σ₀) (polyB C.n q k)) P := fun P => by
    have : (fun k => toKKσ (embσ σ₀) (B2 k)) = fun k =>
        Polynomial.C (embσ σ₀ ((R.p : K) ^ (-pContσ σ₀ qq))) * toKKσ (embσ σ₀) (polyB C.n q k) := by
      funext k
      by_cases hk : (k : ℕ) = 0
      · simp only [B2, polyB, hk, ite_true, q']; exact toKK_primBσ σ₀ qq (embσ σ₀) 0
      · simp only [B2, polyB, hk, ite_false]; unfold toKKσ; rw [Polynomial.map_zero, mul_zero]
    rw [this]; exact ordK3_smul _ _ _ _ (hcpos _) P
  rw [show (redFnσ σ₀ b q).1 = fun k => redPolyσ σ₀ (primBσ σ₀ b k) from rfl, hL, hLHS2, hQ]
  simp_rw [hsc, hsc2]
  -- the two orders, the norms, the points that matter
  set F := toKKσ (embσ σ₀) (CPolynomial.toPoly f) with hFdef
  set L : PtK3 𝕂 → WithTop ℤ := fun P => ordK3 C.n F (fun k => toKKσ (embσ σ₀) (b k)) P
  set Q : PtK3 𝕂 → WithTop ℤ := fun P => ordK3 C.n F (fun k => toKKσ (embσ σ₀) (polyB C.n q k)) P
  set cond : PtK3 𝕂 → Prop := fun P => onCurveK3 C.n F P ∧ redPt3 C.n f.natDegree P = Pb
  have hinj := (embσ σ₀).injective
  have hbK : (fun k => toKKσ (embσ σ₀) (b k)) ≠ 0 := fun h =>
    hb0 (funext fun k => (Polynomial.map_eq_zero_iff hinj).1 (congrFun h k))
  set Nb := G5.nrmK C.n F (fun k => toKKσ (embσ σ₀) (b k))
  set Nq := G5.nrmK C.n F (fun k => toKKσ (embσ σ₀) (polyB C.n q k))
  have hNb : Nb ≠ 0 := Risch.AlgC.M3.nrmK_toKKσ_ne_zero C hf (embσ σ₀) b hb0
  have hqB0 : polyB C.n q ≠ 0 := fun h0 => hq (by simpa [polyB] using congrFun h0 ⟨0, by omega⟩)
  have hNq : Nq ≠ 0 := Risch.AlgC.M3.nrmK_toKKσ_ne_zero C hf (embσ σ₀) _ hqB0
  have hroot : ∀ (c : Fin C.n → 𝕂[X]), G5.nrmK C.n F c ≠ 0 → ∀ ξ η : 𝕂, η ^ C.n = F.eval ξ →
      ordK3 C.n F c (.inl (ξ, η)) ≠ 0 → (G5.nrmK C.n F c).eval ξ = 0 := fun c hc ξ η hP h0 => by
    by_contra h; exact h0 (G5.ordK_eq_zero_of_not_root C.n hnK F c hc ξ η hP h)
  have hF0 : F ≠ 0 := by
    have hf0 := Risch.AlgC.M3.superF_ne_zero3 hf
    exact (Polynomial.map_ne_zero_iff hinj).2 fun h =>
      hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  have hR0 : (infDatumK1 C.n F).R ≠ 0 := by
    have hg0 : 0 < Nat.gcd C.n F.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
    intro h
    have := congrArg natDegree h
    rw [show (infDatumK1 C.n F).R = Polynomial.X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff from rfl,
      natDegree_X_pow_sub_C, natDegree_zero] at this
    omega
  set fA : G5.PtK 𝕂 → PtK3 𝕂 := fun P => Option.elim P (.inr 0) Sum.inl
  set T : Finset (PtK3 𝕂) := (G5.ptsOver C.n F ((Nb * Nq).roots.toFinset)).image fA ∪
    (infDatumK1 C.n F).R.roots.toFinset.image Sum.inr
  have hT : ∀ P, cond P → (L P ≠ 0 ∨ Q P ≠ 0) → P ∈ T := by
    rintro (⟨ξ, η⟩ | u) hc h
    · have hon : η ^ C.n = F.eval ξ := hc.1
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨some (ξ, η), ?_, rfl⟩)
      apply G5.mem_ptsOver C.n (by omega) F _ ξ η _ hon
      rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hNb hNq), IsRoot, eval_mul]
      rcases h with h | h
      · rw [hroot _ hNb ξ η hon h, zero_mul]
      · rw [hroot _ hNq ξ η hon h, mul_zero]
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨u, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hR0).2 hc.1), rfl⟩)
  -- the per-point identity
  set δ : PtK3 𝕂 → ℤ := fun P =>
    if h : ∃ v, OverPlσ3 (embσ σ₀) C f v P then D h.choose - E h.choose else 0
  have hpt : ∀ P, cond P → L P = Q P + ((δ P : ℤ) : WithTop ℤ) := by
    intro P hc
    by_cases h : ∃ v, OverPlσ3 (embσ σ₀) C f v P
    · have hv : OverPlσ3 (embσ σ₀) C f h.choose P := h.choose_spec
      have hLv := ordK_bridgeσ3 C (embσ σ₀) f hf gw hgw h.choose P hv z b hz hz0
      have hQv := ordK_bridgeσ3 C (embσ σ₀) f hf gw hgw h.choose P hv ιq (polyB C.n q) hbq hιq0
      have hδ : δ P = D h.choose - E h.choose := by simp only [δ, dif_pos h]
      have hlog : WithZero.log (Risch.GC.K.Place.val C h.choose z) =
          WithZero.log (Risch.GC.K.Place.val C h.choose a) + WithZero.log (Risch.GC.K.Place.val C h.choose ιq) := by
        rw [Place.val_mul'K, WithZero.log_mul (Place.val_ne_zero'K C _ ha0)
          (Place.val_ne_zero'K C _ hιq0)]
      have ha : WithZero.log (Risch.GC.K.Place.val C h.choose a) = E h.choose - D h.choose := by
        rw [hDE.2 h.choose, WithZero.log_exp]
      show ordK3 C.n F (fun k => toKKσ (embσ σ₀) (b k)) P =
        ordK3 C.n F (fun k => toKKσ (embσ σ₀) (polyB C.n q k)) P + _
      rw [hLv, hQv, hδ, ← WithTop.coe_add]
      congr 1
      rw [hlog, ha]; ring
    · have hδ : δ P = 0 := by simp only [δ, dif_neg h]
      have hL0 : L P = 0 := by
        by_contra h0
        obtain ⟨v, hv, -⟩ := overPl_uniqueσ3 C (embσ σ₀) f hf gw hgw P hc.1 b hbex h0
        exact h ⟨v, hv⟩
      have hQ0 : Q P = 0 := by
        by_contra h0
        obtain ⟨v, hv, -⟩ := overPl_uniqueσ3 C (embσ σ₀) f hf gw hgw P hc.1 (polyB C.n q) hqex h0
        exact h ⟨v, hv⟩
      rw [hL0, hQ0, hδ]; rfl
  -- reduce to finite sums over `T`
  have hsupp : ∀ R : PtK3 𝕂 → WithTop ℤ, (∀ P, cond P → R P ≠ 0 → P ∈ T) →
      Function.support (fun P => ∑ᶠ (_ : cond P), R P) ⊆ ↑T := by
    intro R hR P hP
    rw [Function.mem_support, finsum_eq_if] at hP
    split_ifs at hP with hc
    · exact hR P hc hP
    · exact absurd rfl hP
  show ∑ᶠ (P : PtK3 𝕂) (_ : cond P), L P = ∑ᶠ (P : PtK3 𝕂) (_ : cond P), Q P + _
  rw [finsum_eq_sum_of_support_subset _ (hsupp L fun P hc h => hT P hc (Or.inl h)),
    finsum_eq_sum_of_support_subset _ (hsupp Q fun P hc h => hT P hc (Or.inr h))]
  simp only [finsum_eq_if]
  have hsum : ∑ P ∈ T, (if cond P then L P else 0) = ∑ P ∈ T, (if cond P then Q P else 0) +
      ((∑ P ∈ T, if cond P then δ P else 0 : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with hc
    · exact hpt P hc
    · simp
  rw [hsum]
  congr 2
  -- the regrouping by places
  set U := D.support ∪ E.support
  rw [redDiv_applyσ3 σ₀ C f D Pb U Finset.subset_union_left, redDiv_applyσ3 σ₀ C f E Pb U Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  have hcnt : ∀ v ∈ U, D v * ptsRedσ3 σ₀ C f v Pb - E v * ptsRedσ3 σ₀ C f v Pb =
      ∑ P ∈ T, (if cond P ∧ OverPlσ3 (embσ σ₀) C f v P then D v - E v else 0) := by
    intro v _
    rw [← sub_mul, ptsRed_applyσ3 σ₀ C f v (overPl3_finiteσ hf gw hgw (embσ σ₀) v)]
    by_cases hc0 : D v - E v = 0
    · rw [hc0, zero_mul]; simp
    · have hset : (overPl3_finiteσ hf gw hgw (embσ σ₀) v).toFinset.filter (fun P => redPt3 C.n f.natDegree P = Pb) =
          T.filter (fun P => cond P ∧ OverPlσ3 (embσ σ₀) C f v P) := by
        ext P
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hv, hred⟩
          have hcP : cond P := ⟨overPl3_onCurveσ C (embσ σ₀) v P hv, hred⟩
          refine ⟨hT P hcP ?_, hcP, hv⟩
          by_contra hboth
          push Not at hboth
          have hδv : δ P = D v - E v := by
            have h : ∃ v, OverPlσ3 (embσ σ₀) C f v P := ⟨v, hv⟩
            simp only [δ, dif_pos h]
            rw [overPl3_atMostOneσ hf gw hgw (embσ σ₀) _ v P h.choose_spec hv]
          have := hpt P hcP
          rw [hboth.1, hboth.2, hδv, zero_add] at this
          exact hc0 (WithTop.coe_eq_zero.1 this.symm)
        · rintro ⟨-, ⟨-, hred⟩, hv⟩; exact ⟨hv, hred⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hset,
        mul_comm]
  rw [Finset.sum_congr rfl hcnt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hc : cond P
  · rw [if_pos hc]
    by_cases h : ∃ v, OverPlσ3 (embσ σ₀) C f v P
    · have hv0 : OverPlσ3 (embσ σ₀) C f h.choose P := h.choose_spec
      have hδ : δ P = D h.choose - E h.choose := by simp only [δ, dif_pos h]
      rw [hδ, Finset.sum_eq_single h.choose]
      · rw [if_pos ⟨hc, hv0⟩]
      · intro v _ hne
        rw [if_neg (fun (h' : cond P ∧ OverPlσ3 (embσ σ₀) C f v P) =>
          hne (overPl3_atMostOneσ hf gw hgw (embσ σ₀) _ _ P h'.2 hv0))]
      · intro hnot
        rw [if_pos ⟨hc, hv0⟩]
        simp only [U, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        rw [hnot.1, hnot.2, sub_self]
    · have hδ : δ P = 0 := by simp only [δ, dif_neg h]
      rw [hδ]
      exact (Finset.sum_eq_zero fun v _ =>
        if_neg fun (h' : cond P ∧ OverPlσ3 (embσ σ₀) C f v P) => h ⟨v, h'.2⟩).symm
  · rw [if_neg hc]
    exact (Finset.sum_eq_zero fun v _ =>
      if_neg fun (h' : cond P ∧ OverPlσ3 (embσ σ₀) C f v P) => hc h'.1).symm

/-- `‖lc f^σ‖ = 1` at a good prime. -/
lemma norm_lc_toKKσ (C : Curve K) (f : Poly K) (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true) :
    ‖(toKKσ (embσ σ₀) (CompPoly.CPolynomial.toPoly f)).leadingCoeff‖ = 1 := by
  obtain ⟨-, -, -, -, hpu, -⟩ := goodRed5_unpackK R hp
  rw [toKKσ, leadingCoeff_map_of_injective (embσ σ₀).injective, leadingCoeff]
  have h1 : (CompPoly.CPolynomial.toPoly f).coeff (CompPoly.CPolynomial.toPoly f).natDegree =
      f.coeff f.natDegree := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact (CompPoly.CPolynomial.coeff_toPoly f _).symm
  rw [h1]
  exact norm_eq_one_of_pUnitσ R hR _ hpu

/-- **D-S3e as linear equivalence on the K1 model** (`linEqK_redDivσ3`'s core). -/
theorem linEqK_redDivσ3_core (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hdeg : 1 ≤ f.natDegree) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true)
    (D E : Risch.GC.K.Divisor C) (a : FF C) (hDE : Risch.GC.K.PrincipalRel C D E a) :
    LinEqK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) (redDivσ3 σ₀ C f D) (redDivσ3 σ₀ C f E) := by
  classical
  obtain ⟨hmod, hfp, -, -, -, hgw⟩ := goodRed5_unpackK R hp5
  have hfi := qInt_toPolyσ R hR f hfp
  have hlc := norm_lc_toKKσ R hR C f gw hp5
  obtain ⟨q, hq, b, hb⟩ := exists_coords_mulK C hf gw hgw a
  have hb' : InRK C (a * algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) q)) b := by
    rw [← IsScalarTower.algebraMap_apply, mul_comm]; exact hb
  have hq1 : (fun _ : Fin 1 => q) ≠ 0 := fun h => hq (congrFun h 0)
  have hqbar : (redFnσ σ₀ b q).2 ≠ 0 := by
    have := redPoly_ne_zero_of_pUnitσ R hR (primBσ σ₀ (fun _ : Fin 1 => q)) (primB_pUnitK R hR _ hq1)
    intro h0
    apply this
    funext k
    rw [Subsingleton.elim k 0]
    exact h0
  refine ⟨(redFnσ σ₀ b q).1, (redFnσ σ₀ b q).2, hqbar, fun P hP => ?_, fun P hP => ?_⟩
  · rw [Finsupp.coe_sub, Pi.sub_apply] at hP
    have : redDivσ3 σ₀ C f D P ≠ 0 ∨ redDivσ3 σ₀ C f E P ≠ 0 := by
      by_contra h0; push Not at h0; exact hP (by rw [h0.1, h0.2, sub_zero])
    rcases this with h | h <;>
    · obtain ⟨v, -, hne⟩ := exists_ptsRed_neσ3 σ₀ C f _ P h
      exact ptsRed_onCurveσ3 σ₀ C f hf gw hgw hfi hlc v P hne
  · have := red_principalσ3_core R hR C f hf hdeg gw hp5 D E a hDE b q hq hb' P hP
    rw [this, Finsupp.coe_sub, Pi.sub_apply]
    rfl

end Risch.G5.K
